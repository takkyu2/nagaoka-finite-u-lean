module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Local audit of all declarations, definitions, and public signatures

Adapted for the full electronic model from Kou Misaki, nagaoka-two-holes-lean,
9eece8513aefb6923fd75844b3d1456f997b5cc7, scripts/Interface.lean (Apache-2.0).

This local diagnostic inspects the constant maps of the two independently built
modules (`Challenge` and `Solution`) before export serialization. It should only
be run on trusted local builds. Independent replay of exported declarations is
performed separately by Lake Comparator and the proof kernels. This script is
never imported by any proof module.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge ||
        (`Nagaoka).isPrefixOf mod || (`FiniteU).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      for x in data.constNames do
        if locals.contains x then throw (IO.userError s!"Repeated local name {x} in {mod}")
        locals := locals.push x
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Start the same Lake traversal at *every* local kernel declaration, including
private lemmas, generated auxiliaries, constructors, and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Unexpected implementation {n}")
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := locals, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  IO.println s!"{label} checked all {locals.size} kernel declarations, including {proofs} theorems and {models} definitions."

/-- Run the same dependency walk from each theorem individually, writing a sorted
inventory of all transitive dependencies and a second list for local declarations. -/
private def reportProof (env : LeanExport.ExportedEnv) (locals allowed : Array Name)
    (goal : Name) (folder : System.FilePath) : IO Unit := do
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := #[goal], checked := {} }
  let mut ax := #[]
  for dep in checked.checked do
    let some ci := env.constMap[dep]? | throw (IO.userError s!"Missing {dep}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Rejected implementation dependency of {goal}: {dep}")
    if let .axiomInfo _ := ci then ax := ax.push dep
  unless ax.qsort Name.quickLt == allowed.qsort Name.quickLt do
    throw (IO.userError s!"Unexpected logical basis at {goal}: {ax}")
  let here := locals.filter (fun n => checked.checked.contains n)
  let dump := fun (ns : Array Name) => String.join
    (((ns.map (·.toString)).qsort (· < ·)).toList.map (· ++ "\n"))
  IO.FS.writeFile (folder / s!"{goal}.txt") (dump checked.checked.toArray)
  IO.FS.writeFile (folder / s!"{goal}.local") (dump here)
  IO.println s!"{goal} reaches {checked.checked.size} declarations ({here.size} local), logical basis {ax}."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory, reports] := args | throw (IO.userError "Expected config, module inventory and output directory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib.Analysis.Complex.Basic},
        {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic},
        {module := `Mathlib.Data.ZMod.Basic}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  for goal in names do
    let some (.thmInfo q) := challenge.constMap[goal]?
      | throw (IO.userError s!"Missing statement {goal}")
    let some (.thmInfo t) := solution.constMap[goal]?
      | throw (IO.userError s!"Missing proof {goal}")
    unless q.levelParams.isEmpty && t.levelParams.isEmpty &&
        q.value.getLambdaBody.isSorry && !q.value.getLambdaBody.isSyntheticSorry do
      throw (IO.userError s!"Unexpected shape of the statement or proof for {goal}")
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
  let model := #[`Hubbard.Site, `Hubbard.Mode, `Hubbard.Cfg, `Hubbard.Ket,
    `Hubbard.Op, `Hubbard.rank, `Hubbard.index, `Hubbard.sites,
    `Hubbard.A, `Hubbard.B, `Hubbard.D, `Hubbard.toggle,
    `Hubbard.sign, `Hubbard.bit, `Hubbard.create, `Hubbard.destroy,
    `Hubbard.diag, `Hubbard.right, `Hubbard.up, `Hubbard.shifts,
    `Hubbard.hop, `Hubbard.T, `Hubbard.Valid, `Hubbard.cut,
    `Hubbard.H, `Hubbard.raise, `Hubbard.lower, `Hubbard.sMax,
    `Hubbard.Sz, `Hubbard.casimir, `Hubbard.Physical, `Hubbard.Weight,
    `Hubbard.Spin, `Hubbard.pair, `Hubbard.mass, `Hubbard.energy,
    `Hubbard.units, `Hubbard.sector, `Hubbard.E₀, `Hubbard.ES,
    `Hubbard.EF, `Hubbard.w, `Hubbard.X, `Hubbard.n,
    `Hubbard.number, `Hubbard.interaction, `Hubbard.block, `Hubbard.color,
    `Hubbard.shade, `Hubbard.gauge, `Hubbard.Hminus]
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println s!"{model.size} model declarations match, including their definition bodies."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  for goal in names do reportProof solution locals permitted goal reports
  IO.println s!"Verified types and dependencies for all {names.size} comparison targets."
  IO.println "Local interface check only. No export or kernel replay."

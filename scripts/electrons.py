"""Independent, exact checks using the usual electron occupation basis."""
from collections import Counter
from itertools import combinations, product
from math import comb


def parity(bits):
    return -1 if bits.bit_count() % 2 else 1


def lattice(L):
    """Undirected nearest-neighbor bonds, down first within every site."""
    for x, y in product(range(L), repeat=2):
        for a, b in (((x + 1) % L, y), (x, (y + 1) % L)):
            for spin in (0, 1):
                i, j = sorted((2 * (x * L + y) + spin, 2 * (a * L + b) + spin))
                # A hopping matrix element has the parity of *interior* bits.
                yield (1 << i) | (1 << j), (1 << j) - (1 << (i + 1))


def up_sites(V):
    return sum(2 << (2 * j) for j in range(V))


def bits(indices, spin):
    return sum(1 << (2 * j + spin) for j in indices)


def relative_phase(c):
    # Count occupied reference modes below each toggled bit.
    # There are j such modes for either spin at site j.
    value = 1
    while c:
        bit = c & -c
        if ((bit.bit_length() - 1) // 2) % 2:
            value = -value
        c ^= bit
    return value


def check_hopping():
    V = 16
    ref = up_sites(V)
    bonds = list(lattice(4))
    stagger = sum(3 << (2 * j) for j in range(V) if (j // 4 + j % 4) % 2)

    def doublons(occ):
        return ((occ >> 1) & occ & (ref >> 1)).bit_count()

    counts, moves = Counter(), Counter()
    for m in (0, 1):
        for vac, down in product(combinations(range(V), m + 2), combinations(range(V), m)):
            c = bits(vac, 1) | bits(down, 0)
            occ = ref ^ c
            phase = relative_phase(c)
            d = doublons(occ)
            assert occ.bit_count() == 14 and d == len(set(down) - set(vac))
            counts[m, d] += 1
            row = Counter()
            for flip, interior in bonds:
                if occ & flip in (0, flip):
                    continue
                dst = occ ^ flip
                assert parity(c & stagger) == -parity((c ^ flip) & stagger)
                electron = parity(occ & interior)
                # Swapping an up vacancy reverses the normal-ordering sign.
                relative = (-1 if flip & ref else 1) * parity(c & interior)
                assert relative == phase * relative_phase(dst ^ ref) * electron
                row[doublons(dst) - d] += 1
            assert set(row) <= {-1, 0, 1}
            assert row[0] <= 8 + 8 * d and row[1] <= 8 * m and row[-1] <= 8 * d
            moves.update(row)
    assert counts == {(0, 0): comb(16, 2), (1, 0): 1680, (1, 1): 7280}
    assert moves[1] == moves[-1] and moves[1] > 0
    print(f"L=4 N=14 m=0,1 states={counts.total()} hops={moves.total()} "
          f"deltaD(-,0,+)={moves[-1]},{moves[0]},{moves[1]}")


def check_trial():
    # At L=8 both nonzero strip amplitudes are sqrt(3)/2. Remove their
    # common product and scale by 2^8 so all coefficients are integers.
    # The eight independent vertical pairs have r=1/2 at u=3/2.
    ref = up_sites(64)
    down = bits(range(49, 64, 2), 0)
    coeff = {}
    for i, j, mask in product(range(8, 24), range(32, 48), range(256)):
        vac = [i, j] + [49 + 2 * k - ((mask >> k) & 1) for k in range(8)]
        c = bits(vac, 1) | down
        occ = c ^ ref
        d = mask.bit_count()
        assert occ.bit_count() == 62 and (occ & (occ >> 1) & down).bit_count() == d
        coeff[occ] = relative_phase(c) * (-1) ** d * 2 ** (8 - d)
    assert len(coeff) == 65536
    bonds = list(lattice(8))
    assert len(bonds) == 256
    for occ, a in coeff.items():
        # Flipping two empty or two filled modes changes N and has zero lookup.
        kinetic = 0
        for flip, interior in bonds:
            b = coeff.get(occ ^ flip)
            if b is not None:
                kinetic += parity(occ & interior) * b
        d = (occ & (occ >> 1) & down).bit_count()
        assert 2 * kinetic + 3 * d * a == -20 * a
    norm2 = sum(a * a for a in coeff.values())
    assert norm2 == 256 * 5 ** 8
    print(f"L=8 N=62 m=8 u=3/2 support={len(coeff)} scaled_mass={norm2} "
          "Rayleigh=-10 (exact on support)")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    check_hopping()
    check_trial()

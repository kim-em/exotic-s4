#!/usr/bin/env python3
"""Which relation kills the two-dot top class of the return torus (PI-005x).

Same simplicial model as check-pants-return-dots.py: the circle has one vertex,
an n-simplex of the torus is a pair (longitude jump, meridian jump), and two
unordered dots are a sorted pair of such simplices.

Three relative complexes are compared.
  collision   dots at the same point are discarded          (Sym^2 T, Delta)
  longitude   dots on the same meridian circle are discarded (Sym^2 T, W)
  projected   only the longitudes of the two dots are kept   (Sym^2 S^1, Delta)
The top class survives the first two and dies in the third for want of chains.
Also: Hochschild homology of k[x]/(x^2) by weight, the cut reading of dots on
a product sheet over an essential strand (F 254-266).
"""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


def face(j, n, i):
    if j == 0 or (i, j) in ((0, 1), (n, n)):
        return 0
    return j - int(i < j)


def cells(n, keep, circles=2):
    points = product(range(n + 1), repeat=circles)
    return [(a, b) for a, b in combinations_with_replacement(points, 2)
            if keep(a, b) and set(range(1, n + 1)) <= set(a + b)]


def boundary(n, source, target):
    rows = [[0] * len(source) for _ in target]
    index = {w: i for i, w in enumerate(target)}
    for c, w in enumerate(source):
        for i in range(n + 1):
            f = tuple(sorted(tuple(face(j, n, i) for j in p) for p in w))
            if f in index:
                rows[index[f]][c] += (-1) ** i
    return rows


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j in sorted(basis):
            if v[j]:
                v = [a - v[j] * b for a, b in zip(v, basis[j])]
        pivot = next((j for j, x in enumerate(v) if x), None)
        if pivot is not None:
            basis[pivot] = [a / v[pivot] for a in v]
    return len(basis)


def betti(keep, circles=2, top=6):
    groups = [cells(n, keep, circles) for n in range(top + 1)]
    ds = [[]] + [boundary(n, groups[n], groups[n - 1]) for n in range(1, top + 1)]
    for n in range(2, top + 1):
        for row in ds[n - 1]:
            for col in zip(*ds[n]):
                assert sum(a * b for a, b in zip(row, col)) == 0
    ranks = list(map(rank, ds)) + [0]
    return groups, ds, [len(groups[n]) - ranks[n] - ranks[n + 1] for n in range(top)]


def top_cycle(groups):
    cycle = dict.fromkeys(groups[4], 0)
    for p in permutations(range(1, 5)):
        w = tuple(sorted((p[:2], p[2:])))
        inversions = sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        cycle[w] += (-1) ** inversions
    return cycle


def hochschild_dual_numbers(top=5):
    """Unnormalized Hochschild chains of Q[x]/(x^2) on words in the basis 1, x,
    split by the number of letters x. Returns {weight: {degree: rank}}."""
    def words(n, weight):
        return [w for w in product((0, 1), repeat=n + 1) if sum(w) == weight]

    def b(n, source, target):
        rows = [[0] * len(source) for _ in target]
        index = {w: i for i, w in enumerate(target)}
        for c, w in enumerate(source):
            for i in range(n + 1):
                j = (i + 1) % (n + 1)
                if w[i] + w[j] == 2:
                    continue  # x * x = 0
                merged = w[i] + w[j]
                f = (merged,) + w[1:n] if i == n else w[:i] + (merged,) + w[i + 2:]
                rows[index[f]][c] += (-1) ** i
        return rows

    out = {}
    for weight in range(top + 1):
        groups = [words(n, weight) for n in range(top + 2)]
        ds = [[]] + [b(n, groups[n], groups[n - 1]) for n in range(1, top + 2)]
        for n in range(2, top + 2):
            for row in ds[n - 1]:
                for col in zip(*ds[n]):
                    assert sum(x * y for x, y in zip(row, col)) == 0
        ranks = list(map(rank, ds))
        out[weight] = {n: r for n in range(top + 1)
                       if (r := len(groups[n]) - ranks[n] - ranks[n + 1])}
    return out


def main():
    collision = lambda a, b: a != b
    same_meridian_circle = lambda a, b: a[0] != b[0]

    g1, d1, b1 = betti(collision)
    z = top_cycle(g1)
    assert all(sum(a * z[w] for a, w in zip(row, g1[4])) == 0 for row in d1[4])
    assert not g1[5] and b1[:5] == [0, 0, 1, 2, 1]

    # Every simplex of the cycle already has two different longitudes.
    assert all(a[0] != b[0] for (a, b), c in z.items() if c)
    g2, d2, b2 = betti(same_meridian_circle)
    assert set(w for w, c in z.items() if c) <= set(g2[4]) and not g2[5]
    assert all(sum(a * z[w] for a, w in zip(row, g2[4])) == 0 for row in d2[4])
    assert b2[4] == 1

    g3, d3, b3 = betti(lambda a, b: a != b, circles=1)
    assert list(map(len, g3[:5])) == [0, 1, 1, 0, 0] and b3[:5] == [0, 0, 0, 0, 0]

    hh = hochschild_dual_numbers()
    assert hh[0] == {0: 1} and hh[1] == {0: 1, 1: 1} and hh[2] == {}
    assert hh[3] == {2: 1, 3: 1} and hh[4] == {} and hh[5] == {4: 1, 5: 1}

    print("(Sym^2 T, Delta) Betti numbers", b1[:5])
    print("(Sym^2 T, W)     Betti numbers", b2[:5])
    print("(Sym^2 S^1, Delta) chain ranks", list(map(len, g3[:5])), "Betti", b3[:5])
    print("top class: nonzero rel collisions, nonzero rel equal longitudes, no target chains after projection")
    print("HH of k[x]/(x^2) by weight (degree: rank)", hh)


if __name__ == "__main__":
    main()

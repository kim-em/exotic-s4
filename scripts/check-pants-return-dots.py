#!/usr/bin/env python3
"""Relative two-dot chains of the auxiliary return torus, F 354–368, 378–385."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


def cells(n, circles=2):
    """A simplex of the minimal circle is constant or jumps at 1 <= j <= n."""
    points = product(range(n + 1), repeat=circles)
    return [(a, b) for a, b in combinations_with_replacement(points, 2)
            if a != b and set(range(1, n + 1)) <= set(a + b)]


def face(j, n, i):
    if j == 0 or (i, j) in ((0, 1), (n, n)):
        return 0
    return j - int(i < j)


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
    """Exact Gaussian elimination."""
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


def main():
    groups = [cells(n) for n in range(6)]
    ds = [[]] + [boundary(n, groups[n], groups[n - 1]) for n in range(1, 6)]
    for n in range(2, 6):
        for row in ds[n - 1]:
            for col in zip(*ds[n]):
                assert sum(a * b for a, b in zip(row, col)) == 0

    cycle = dict.fromkeys(groups[4], 0)
    for p in permutations(range(1, 5)):
        w = tuple(sorted((p[:2], p[2:])))
        inversions = sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        cycle[w] += (-1) ** inversions
    # Interchange of the two oriented two-dimensional factors has positive sign.
    assert len(cycle) == 12 and set(cycle.values()) == {-2, 2}
    assert all(sum(a * cycle[w] for a, w in zip(row, groups[4])) == 0 for row in ds[4])
    assert not groups[5]  # four coordinates supply at most four different jumps
    # Forget the meridian. In the normalized two-dot matrix reading the only
    # longitude words are X[X] and 1[X|X], with boundary 2 X[X].
    longitude = [cells(n, circles=1) for n in range(6)]
    dl = [[]] + [boundary(n, longitude[n], longitude[n - 1]) for n in range(1, 6)]
    assert list(map(len, longitude)) == [0, 1, 1, 0, 0, 0] and dl[2] == [[2]]

    def project(w):
        return tuple(sorted((p[0],) for p in w))

    for n in range(1, 6):
        for c, w in enumerate(groups[n]):
            image = project(w)
            for r, v in enumerate(longitude[n - 1]):
                before = sum(ds[n][j][c] for j, t in enumerate(groups[n - 1]) if project(t) == v)
                after = dl[n][r][longitude[n].index(image)] if image in longitude[n] else 0
                assert before == after

    ranks = list(map(rank, ds))
    homology = [len(groups[n]) - ranks[n] - ranks[n + 1] for n in range(5)]
    assert homology == [0, 0, 1, 2, 1]
    print("relative chain dimensions", list(map(len, groups[:5])))
    print("relative Q-Betti numbers", homology)
    print("12-term integral top cycle and longitude chain map verified")


if __name__ == "__main__":
    main()

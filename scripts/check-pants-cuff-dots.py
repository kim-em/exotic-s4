#!/usr/bin/env python3
"""Check the signed shuffle into triangulated cuff configurations over Q (U08)."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def configurations(weight):
    """A step increases ordered track parameters on one or both semicircles."""
    cells, simplices = defaultdict(list), defaultdict(list)
    for upper, lower in product(range(2), repeat=2):
        remaining = weight - upper - lower
        for alpha in range(remaining + 1):
            cells[remaining].append((upper, lower, alpha, remaining - alpha))

        def visit(tracks, left):
            if left == 0:
                simplices[len(tracks)].append((upper, lower, tracks))
            for step in (1, 2, 3):
                size = step.bit_count()
                if size <= left:
                    visit(tracks + (step,), left - size)

        visit((), remaining)
    return cells, simplices


def bar_boundary(cell):
    upper, lower, alpha, front = cell
    result = Counter()
    for slot, length in enumerate((alpha, front)):
        if length == 0:
            continue
        sign = (-1) ** (alpha * slot)
        rest = (alpha - (slot == 0), front - (slot == 1))
        if upper == 0:
            result[(1, lower, *rest)] += sign
        if lower == 0:
            result[(upper, 1, *rest)] += sign * (-1) ** length
    return result


def simplex_boundary(simplex):
    upper, lower, steps = simplex
    result = Counter()
    if not steps:
        return result
    # Two tracks arriving together at a vertex collide, including across seams.
    if upper == 0 and steps[0] != 3:
        result[(1, lower, steps[1:])] += 1
    if lower == 0 and steps[-1] != 3:
        result[(upper, 1, steps[:-1])] += (-1) ** len(steps)
    for i in range(1, len(steps)):
        a, b = steps[i - 1 : i + 1]
        if a & b == 0:
            result[(upper, lower, steps[: i - 1] + (a | b,) + steps[i + 1 :])] += (-1) ** i
    return result


def shuffle(cell):
    upper, lower, alpha, front = cell
    result = Counter()
    for positions in combinations(range(alpha + front), alpha):
        steps = tuple(1 if i in positions else 2 for i in range(alpha + front))
        inversions = sum(p - i for i, p in enumerate(positions))
        result[(upper, lower, steps)] += (-1) ** inversions
    return result


def extend(mapping, chain):
    output = Counter()
    for x, coefficient in chain.items():
        for y, scalar in mapping(x).items():
            output[y] += coefficient * scalar
    return output


def same(left, right):
    return all(left[x] == right[x] for x in left.keys() | right.keys())


def rank(columns):
    pivots = {}
    for column in columns:
        v = {row: Fraction(value) for row, value in column.items() if value}
        while v:
            pivot = min(v)
            factor = v[pivot]
            if pivot not in pivots:
                pivots[pivot] = {row: value / factor for row, value in v.items()}
                break
            for row, value in pivots[pivot].items():
                new = v.get(row, 0) - factor * value
                if new:
                    v[row] = new
                elif row in v:
                    del v[row]
    return len(pivots)


def check(weight):
    cells, simplices = configurations(weight)
    bar_ranks, cone_ranks = [], []
    for d in range(weight + 2):
        bar_ranks.append(rank(map(bar_boundary, cells[d])))
        columns = []
        for s in simplices[d]:
            boundary = simplex_boundary(s)
            assert same(extend(simplex_boundary, boundary), Counter())
            columns.append({(0, y): a for y, a in boundary.items()})
        for cell in cells[d - 1]:
            boundary = bar_boundary(cell)
            image = shuffle(cell)
            assert same(extend(simplex_boundary, image), extend(shuffle, boundary))
            # Cone(f)_d = target_d + source_(d-1), d(t,s) = (dt + f(s), -ds).
            columns.append({**{(0, y): a for y, a in image.items()},
                            **{(1, y): -a for y, a in boundary.items()}})
        cone_ranks.append(rank(columns))
    for d in range(weight + 2):
        incoming = cone_ranks[d + 1] if d <= weight else 0
        assert len(simplices[d]) + len(cells[d - 1]) == cone_ranks[d] + incoming
    homology = [len(cells[d]) - bar_ranks[d] - bar_ranks[d + 1] for d in range(weight + 1)]
    expected = [int((weight == 0) or (weight % 2 == 1 and d in (weight - 1, weight)))
                for d in range(weight + 1)]
    assert homology == expected
    print(f"j={weight}  relative simplices={sum(map(len, simplices.values()))}"
          f"  Betti={homology}  shuffle cone acyclic")


if __name__ == "__main__":
    for j in range(7):
        check(j)

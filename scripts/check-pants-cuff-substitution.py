#!/usr/bin/env python3
"""Substitute reduced product strands on the two-seam cuff and its two one-edge readings."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path

cuff = run_path(str(Path(__file__).with_name("check-pants-cuff-dots.py")))
rank, same, extend = (cuff[name] for name in ("rank", "same", "extend"))

# In an n-simplex a nonconstant strand (edge, h) changes vertex after h zeros.
# Edge indices are positive. Constants are (0, vertex).
def indices(degree, edges):
    vertices = 1 if edges == 1 else 2
    return ([(0, v) for v in range(vertices)] +
            [(edge, h) for edge in range(1, edges + 1) for h in range(1, degree + 1)])


def normalized(dots, degree):
    return {h for edge, h in dots if edge} == set(range(1, degree + 1))


def fold(dots, degree, route=lambda x: x):
    """Multiply the inputs landing in each fibre, then normalize degeneracies."""
    outputs = tuple(sorted(map(route, dots)))
    if len(set(outputs)) < len(outputs) or not normalized(outputs, degree):
        return Counter()
    return Counter({outputs: 1})


def face(dot, degree, i, edges):
    edge, h = dot
    if edge == 0:
        return dot
    h -= i < h
    if h == 0:
        return (0, int(edges == 2))  # upper bank, or the single vertex
    if h == degree:
        return (0, 0)               # lower bank
    return (edge, h)


def boundary(dots, edges, raw=False):
    degree = max((h for edge, h in dots if edge), default=0)
    result = Counter()
    if degree:
        for i in range(degree + 1):
            output = tuple(sorted(face(x, degree, i, edges) for x in dots))
            if normalized(output, degree - 1) and (raw or len(set(output)) == len(output)):
                result[output] += (-1) ** i
    return result


def keep(dots, degree, edge):
    return fold(dots, degree, lambda x: (1, x[1]) if x[0] == edge else (0, 0))


def bar_image(cell, edge):
    # The oriented subdivision in #1063 supplies the singular word. Record
    # exactly which apertures receive dots before doing any disk multiplication.
    result = Counter()
    for (upper, lower, steps), scalar in cuff["shuffle"](cell).items():
        dots = [(0, 1)] * upper + [(0, 0)] * lower
        for h, step in enumerate(steps, 1):
            dots.extend((e, h) for e in (1, 2) if e & step)
        for term, coeff in keep(dots, len(steps), edge).items():
            result[term] += scalar * coeff
    return result


def check(weight):
    cells, _ = cuff["configurations"](weight)
    target = defaultdict(list)
    for d in range(weight + 1):
        for dots in combinations_with_replacement(indices(d, 1), weight):
            if fold(dots, d):
                target[d].append(dots)
        for dots in combinations_with_replacement(indices(d, 2), weight):
            if not normalized(dots, d):
                continue
            raw_d = boundary(dots, 2, raw=True)
            evaluated = fold(dots, d)
            assert same(extend(lambda x: fold(x, d-1), raw_d),
                        extend(lambda x: boundary(x, 2), evaluated))
            for edge in (1, 2):
                assert same(extend(lambda x: keep(x, d-1, edge), raw_d),
                            extend(lambda x: boundary(x, 1), keep(dots, d, edge)))

    for edge in (1, 2):
        cone_ranks = []
        for d in range(weight + 2):
            cols = [{(0, y): a for y, a in boundary(x, 1).items()} for x in target[d]]
            for cell in cells[d-1]:
                image = bar_image(cell, edge)
                bd = cuff["bar_boundary"](cell)
                assert same(extend(lambda x: boundary(x, 1), image),
                            extend(lambda x: bar_image(x, edge), bd))
                cols.append({**{(0, y): a for y, a in image.items()},
                             **{(1, y): -a for y, a in bd.items()}})
            cone_ranks.append(rank(cols))
        cone_ranks.append(0)
        for d in range(weight + 2):
            assert len(target[d]) + len(cells[d-1]) == sum(cone_ranks[d:d+2])

    # Compare both physical readings on the signed section, including its dotted version.
    for vertex in range(min(weight, 1) + 1):
        length = weight - vertex
        section = Counter({(vertex, 0, m, length-m): (-1)**(m*(m-1)//2 + m*length)
                           for m in range(length+1)})
        left, right = (extend(lambda x: bar_image(x, e), section) for e in (1, 2))
        sign = (-1)**(length*(length+1)//2)
        assert sum(right.values()) == 1 and same(left, Counter({y: sign*a for y, a in right.items()}))

    ranks = [rank(boundary(x, 1) for x in target[d]) for d in range(weight+2)]
    betti = [len(target[d]) - ranks[d] - ranks[d+1] for d in range(weight+1)]
    assert betti == [int(weight == 0 or (weight % 2 and d >= weight-1)) for d in range(weight+1)]
    print(f"weight {weight}: Betti {betti}, both strand-substitution cones acyclic")


if __name__ == "__main__":
    for weight in range(7):
        check(weight)

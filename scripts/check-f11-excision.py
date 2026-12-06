#!/usr/bin/env python3
"""Compare one- and two-cut presentations of the two-ended product-cap trace.

Pure Python. Matrices are split by quantum degree. Characteristic zero uses
rational row reduction, characteristic two is a control outside F:1.1.
"""

from fractions import Fraction
from itertools import product


def rank(columns, characteristic):
    """Column rank over Q or F2; sparse rows are basis labels."""
    pivots = {}
    for entries in columns:
        column = {r: Fraction(c) if characteristic == 0 else c % 2
                  for r, c in entries.items() if c}
        while column:
            row = min(column)
            lead = column[row]
            if not lead:
                del column[row]
            elif row not in pivots:
                pivots[row] = {r: c / lead if characteristic == 0 else c
                               for r, c in column.items()}
                break
            else:
                for r, c in pivots[row].items():
                    value = column.get(r, 0) - lead * c
                    column[r] = value if characteristic == 0 else value % 2
    return len(pivots)


def one_cut(length, q):
    """Normalized cyclic bar on R = k[X]/X^2; dot is the coefficient power."""
    return [(length, dot) for dot in range(2) if 2 * (length + dot) == q]


def two_cuts(length, q):
    """The two slots at the vertices are independently dotted."""
    return [(m, length - m, u, v) for m in range(length + 1)
            for u, v in product(range(2), repeat=2) if 2 * (length + u + v) == q]


def one_boundary(word):
    length, dot = word
    if not length or dot:
        return {}
    return {(length - 1, 1): 1 + (-1)**length}


def two_boundary(word):
    m, n, u, v = word
    entries = {}
    # The two edges of the cycle have opposite source vertices. The second
    # bar differential passes the first bar's m suspended letters.
    if m:
        if u == 0:
            entries[m - 1, n, 1, v] = 1
        if v == 0:
            entries[m - 1, n, u, 1] = (-1)**m
    if n:
        if v == 0:
            entries[m, n - 1, u, 1] = (-1)**m
        if u == 0:
            entries[m, n - 1, 1, v] = (-1)**(m + n)
    return entries


def contract(word):
    m, n, u, v = word
    return {(n, u + v): 1} if m == 0 and u + v <= 1 else {}


def apply(terms, linear_map):
    result = {}
    for source, weight in terms.items():
        for target, coefficient in linear_map(source).items():
            result[target] = result.get(target, 0) + weight * coefficient
    return {key: value for key, value in result.items() if value}


def cone(length, q):
    # Cone of contraction in homological bar-length notation.
    return [(0, w) for w in one_cut(length, q)] + [
        (1, w) for w in two_cuts(length - 1, q)]


def cone_boundary(word):
    side, w = word
    if side == 0:
        return {(0, k): c for k, c in one_boundary(w).items()}
    return {(0, k): c for k, c in contract(w).items()} | {
        (1, k): -c for k, c in two_boundary(w).items()}


def homology(basis, boundary, r, q, characteristic):
    words = basis(r, q)
    outgoing = rank((boundary(w) for w in words), characteristic)
    incoming = rank((boundary(w) for w in basis(r + 1, q)), characteristic)
    return len(words) - outgoing - incoming


def check_traces(max_length=8):
    for r in range(max_length + 2):
        for q in range(2 * r, 2 * r + 5, 2):
            for word in two_cuts(r, q):
                assert not apply(two_boundary(word), two_boundary)
                assert apply(two_boundary(word), contract) == apply(contract(word), one_boundary)
    # The two marked dot placements agree after contraction. Their difference
    # before contraction is precisely the boundary of one suspended letter.
    assert two_boundary((1, 0, 0, 0)) == {(0, 0, 1, 0): 1, (0, 0, 0, 1): -1}
    assert contract((0, 0, 1, 0)) == contract((0, 0, 0, 1)) == {(0, 1): 1}
    for characteristic in (0, 2):
        dimensions = []
        for r in range(max_length + 1):
            total = 0
            # Cone[r] also contains the shifted two-cut basis in length r-1.
            for q in range(max(0, 2 * r - 2), 2 * r + 5, 2):
                single = homology(one_cut, one_boundary, r, q, characteristic)
                double = homology(two_cuts, two_boundary, r, q, characteristic)
                assert single == double
                assert homology(cone, cone_boundary, r, q, characteristic) == 0
                expected_q = ((2*r, 2*r + 2) if r == 0 or characteristic == 2
                              else (2*r,) if r % 2 else (2*r + 2,))
                assert single == int(q in expected_q)
                total += single
            dimensions.append(total)
        print(f"char {characteristic}, trace dimensions at lengths 0..{max_length}: {dimensions}")
    print("Contraction cones acyclic in all tested bidegrees; the marked dot agrees.")


if __name__ == "__main__":
    check_traces()

#!/usr/bin/env python3
"""Check both pentagon paths on the three normalized bars of four disk kernels.

A basis vector has three bar lengths and the square-free monomial in the four
endpoint dots. All coefficients are integral. Internal degrees of R are zero.
"""

from collections import Counter
from itertools import product


# The two paths run between the left and right combs in the report’s table.
LEFT = (0, 1, 2)
RIGHT = (2, 1, 0)
SHORT = (LEFT, (0, 2, 1), RIGHT)
LONG = (LEFT, (1, 0, 2), (1, 2, 0), RIGHT)


def orientation(source, target, lengths):
    exponent = sum(
        lengths[i] * lengths[j]
        for k, i in enumerate(source)
        for j in source[k + 1 :]
        if target.index(i) > target.index(j)
    )
    return (-1) ** exponent


def boundary(order, lengths, dots):
    result = Counter()
    prefix = 0
    for seam in order:
        n = lengths[seam]
        if n:
            shorter = list(lengths)
            shorter[seam] -= 1
            for vertex, exponent in ((seam, prefix), (seam + 1, prefix + n)):
                dot = 1 << vertex
                if not dots & dot:
                    result[tuple(shorter), dots | dot] += (-1) ** exponent
        prefix += n
    return result


def check():
    count = 0
    for lengths in product(range(4), repeat=3):
        for dots in range(16):
            count += 1
            path_signs = []
            for path in (SHORT, LONG):
                sign = 1
                for source, target in zip(path, path[1:]):
                    edge = orientation(source, target, lengths)
                    before = boundary(source, lengths, dots)
                    after = boundary(target, lengths, dots)
                    for term in before.keys() | after.keys():
                        shorter_sign = orientation(source, target, term[0])
                        assert before[term] * shorter_sign == edge * after[term]
                    sign *= edge
                path_signs.append(sign)
            assert path_signs[0] == path_signs[1]
            assert path_signs[0] == orientation(LEFT, RIGHT, lengths)
            square = Counter()
            for term, coeff in boundary(LEFT, lengths, dots).items():
                for dest, inner in boundary(LEFT, *term).items():
                    square[dest] += coeff * inner
            assert not any(square.values())
    assert orientation(LEFT, RIGHT, (1, 1, 1)) == -1
    print(f"Three-seam pentagon: both paths, five chain maps and d² on {count} basis vectors.")


if __name__ == "__main__":
    check()

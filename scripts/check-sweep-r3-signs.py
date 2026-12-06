#!/usr/bin/env python3
"""Exact monochromatic coefficient obstruction in the signed RIII sweep cubes.

This specializes the nine-term delooping of ThreeSignedDelooping at r(false) = 2
and r(true) = 2i. It uses the all-false boundary colouring, +1 on the parallel
resolution, and the necessary degree/support constraints on arbitrary filtered
chain maps. No Gaussian-elimination choice for the RIII maps is assumed.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product


RESOLUTIONS = list(product((0, 1), repeat=3))
PARALLEL = (0, 0, 0)
CIRCLE = (1, 0, 1)
ORDINARY, HIGH, LOW = 0, 1, -1
STATES = [(r, ORDINARY) for r in RESOLUTIONS if r != CIRCLE]
STATES += [(CIRCLE, HIGH), (CIRCLE, LOW)]
CUTS = (0, 1, 8)


def matching(word, resolution):
    """Read the matching on the three cuts of ThreeResolution.successor."""
    top, middle, bottom = resolution
    pair = 0 if word else 1

    def switch(strand, active, turnback):
        if turnback and strand in (active, 2):
            return 2 + active - strand
        return strand

    successor = (
        6 + switch(0, pair, bottom),
        6 + switch(1, pair, bottom),
        3 + switch(2, 1 - pair, middle),
        switch(0, pair, top),
        switch(1, pair, top),
        6 + switch(2, pair, bottom),
        3 + switch(0, 1 - pair, middle),
        3 + switch(1, 1 - pair, middle),
        switch(2, pair, top),
    )
    path_ends = []
    for cut in CUTS:
        end = successor[cut]
        while end not in CUTS:
            end = successor[end]
        path_ends.append(CUTS.index(end))
    return tuple(path_ends)


def min_quantum_degree(src, dst):
    """The matching Hom starts in degree 3 minus the relative cycle count."""
    relative = tuple(dst[src.index(i)] for i in range(3))
    remaining = set(range(3))
    cycles = 0
    while remaining:
        start = min(remaining)
        end = start
        while end in remaining:
            remaining.remove(end)
            end = relative[end]
        cycles += 1
    return 3 - cycles


def differential(signs):
    """Specialized signed saddle entries after the two circle projections."""
    entries = {}
    for r in RESOLUTIONS:
        for j, positive in enumerate(signs):
            if r[j] != positive:
                continue
            s = r[:j] + (1 - r[j],) + r[j + 1 :]
            weight = (-1) ** sum(r[:j])
            # Every monochromatic saddle is 2 before delooping. The pivot
            # cap/cup is 1/2 and its dotted version is 1 at circle colour false.
            if r == CIRCLE:
                entries[(r, HIGH), (s, ORDINARY)] = weight
                entries[(r, LOW), (s, ORDINARY)] = 2 * weight
            elif s == CIRCLE:
                entries[(r, ORDINARY), (s, HIGH)] = 2 * weight
                entries[(r, ORDINARY), (s, LOW)] = weight
            else:
                entries[(r, ORDINARY), (s, ORDINARY)] = 2 * weight
    return entries


def homological_degree(signs, state):
    return sum((1 - 2 * p) * b for p, b in zip(signs, state[0]))


def quantum_shift(signs, state):
    return homological_degree(signs, state) + state[1]


def external_degree(word, signs, state):
    external = slice(1, 3) if word else slice(0, 2)
    return -homological_degree(signs[external], (state[0][external], ORDINARY))


def can_contribute(signs, src, dst):
    reversed_signs = signs[::-1]
    if homological_degree(signs, src) != homological_degree(reversed_signs, dst):
        return False
    if external_degree(0, signs, src) > external_degree(1, reversed_signs, dst):
        return False
    shift = quantum_shift(reversed_signs, dst) - quantum_shift(signs, src)
    minimum = min_quantum_degree(matching(0, src[0]), matching(1, dst[0]))
    return shift >= minimum and (shift - minimum) % 2 == 0


def chain_equations(signs, tag):
    source = differential(signs)
    target = differential(signs[::-1])
    variables = {
        (src, dst): (tag, src, dst)
        for src, dst in product(STATES, repeat=2)
        if can_contribute(signs, src, dst)
    }
    equations = []
    for src, dst in product(STATES, repeat=2):
        row = defaultdict(int)
        for via in STATES:
            if (via, dst) in variables:
                row[variables[via, dst]] += source.get((src, via), 0)
            if (src, via) in variables:
                row[variables[src, via]] -= target.get((via, dst), 0)
        equations.append((row, 0))
    parallel = (PARALLEL, ORDINARY)
    equations.append(({variables[parallel, parallel]: 1}, 1))
    return equations, variables


def reduce_row(pivots, coefficients, constant=0):
    """Reduce one linear equation against previously normalized pivot rows."""
    row = {k: Fraction(v) for k, v in coefficients.items() if v}
    rhs = Fraction(constant)
    for lead, (pivot, value) in sorted(pivots.items()):
        factor = row.get(lead, 0)
        if factor:
            rhs -= factor * value
            for k, v in pivot.items():
                row[k] = row.get(k, 0) - factor * v
                if not row[k]:
                    del row[k]
    return row, rhs


def row_echelon(equations):
    pivots = {}
    for coefficients, constant in equations:
        row, rhs = reduce_row(pivots, coefficients, constant)
        if row:
            lead = min(row)
            factor = row[lead]
            pivots[lead] = ({k: v / factor for k, v in row.items()}, rhs / factor)
        elif rhs:
            return None
    return pivots


def equal_external_degree(src, dst):
    a, b = src[0], dst[0]
    return a[2] == b[0] and sum(a[:2]) == sum(b[1:])


def main():
    for front, back, expected in (("+++", "--+", -4), ("++-", "---", 4)):
        f_equations, f = chain_equations(tuple(int(x == "+") for x in front), 0)
        b_equations, b = chain_equations(tuple(int(x == "+") for x in back), 1)
        equations = f_equations + b_equations
        pivots = row_echelon(equations)
        assert pivots is not None
        witnesses = (
            ("split circle", ((CIRCLE, LOW), (CIRCLE, HIGH)), expected),
            ("cylinder", (((0, 1, 1), ORDINARY), ((1, 1, 0), ORDINARY)), -expected // 4),
        )
        for name, entry, value in witnesses:
            assert reduce_row(pivots, {f[entry]: 1}, value) == ({}, 0)
            assert reduce_row(pivots, {b[entry]: 1}, -value) == ({}, 0)
            print(f"{front}/{back}: {name} coefficients {value:+d}, {-value:+d}")

        raw, rephased = [], []
        for src, dst in sorted(f.keys() | b.keys()):
            if not equal_external_degree(src, dst):
                continue
            lhs = {f[src, dst]: 1} if (src, dst) in f else {}
            if (src, dst) in b:
                raw.append((dict(lhs) | {b[src, dst]: -1}, 0))
                lhs[b[src, dst]] = -(-1) ** (src[0][0] + dst[0][1])
            else:
                raw.append((dict(lhs), 0))
            rephased.append((lhs, 0))
        assert row_echelon(equations + raw) is None
        assert row_echelon(equations + rephased) is not None
        print("The raw equations are inconsistent. The rephased equations are consistent.")


if __name__ == "__main__":
    main()

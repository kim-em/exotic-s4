#!/usr/bin/env python3
"""Check the signed equal-grade RIII equations in all boundary colourings.

Use physical turnback bits and the actual two circle summands. All coefficient
degrees are at most two, so the spanning monomials have at most one dot.
Normalize r(false) to 1 by dividing an entry of quantum degree d by r(false)^d.
The result uses i = r(true)/r(false); verify the equations in Z[i,1/2].
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from typing import NamedTuple


class Gaussian(NamedTuple):
    real: Q
    imag: Q

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.imag * other.real + self.real * other.imag)

    def __bool__(self):
        return bool(self.real or self.imag)

    def inverse(self):
        norm = self.real ** 2 + self.imag ** 2
        return Gaussian(self.real / norm, -self.imag / norm)

    def is_dyadic(self):
        return all(q.denominator & (q.denominator - 1) == 0 for q in self)


ZERO, ONE, I = Gaussian(Q(0), Q(0)), Gaussian(Q(1), Q(0)), Gaussian(Q(0), Q(1))
HALF = Gaussian(Q(1, 2), Q(0))
PIGMENT = (ONE, I)
RESOLUTIONS = list(product((0, 1), repeat=3))
PARALLEL, CIRCLE = (0, 0, 0), (1, 0, 1)
ORDINARY, HIGH, LOW = 0, 1, -1
STATES = [(r, ORDINARY) for r in RESOLUTIONS if r != CIRCLE]
STATES += [(CIRCLE, HIGH), (CIRCLE, LOW)]
CUTS = (0, 1, 8)


def successor(word, resolution):
    """The nine-arc permutation in ThreeResolution.successor."""
    top, middle, bottom = resolution
    pair = 0 if word else 1

    def switch(strand, active, turnback):
        if turnback and strand in (active, 2):
            return 2 + active - strand
        return strand

    return (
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


def matching(word, resolution):
    """Follow each exterior cut to the next exterior cut."""
    next_arc = successor(word, resolution)
    ends = []
    for cut in CUTS:
        end = next_arc[cut]
        while end not in CUTS:
            end = next_arc[end]
        ends.append(CUTS.index(end))
    return tuple(ends)


def relative_cycles(src, dst):
    """Relative matching cycles on outgoing boundary labels."""
    relative = tuple(dst[src.index(i)] for i in range(3))
    remaining, cycles = set(range(3)), []
    while remaining:
        end = min(remaining)
        cycle = []
        while end in remaining:
            cycle.append(end)
            remaining.remove(end)
            end = relative[end]
        cycles.append(cycle)
    return cycles


def admissible_colours(word, resolution):
    next_arc = successor(word, resolution)
    for colours in product((0, 1), repeat=9):
        if all(colours[i] == colours[next_arc[i]] for i in range(9) if i not in CUTS):
            yield colours


def differential(word, signs):
    """The signed saddles after subdivision and the two circle projections."""
    entries = defaultdict(lambda: ZERO)
    for src in RESOLUTIONS:
        admissible = tuple(admissible_colours(word, src))
        for crossing, positive in enumerate(signs):
            if src[crossing] != positive:
                continue
            dst = src[:crossing] + (1 - src[crossing],) + src[crossing + 1 :]
            active = 3 * crossing + (word if crossing == 1 else 1 - word)
            sign = -ONE if sum(src[:crossing]) % 2 else ONE
            target_admissible = set(admissible_colours(word, dst))
            for colours in admissible:
                if colours[active] != colours[3 * crossing + 2]:
                    continue
                assert colours in target_admissible
                boundary = tuple(colours[i] for i in CUTS)
                saddle = sign * PIGMENT[colours[active]]
                if src == CIRCLE or dst == CIRCLE:
                    circle = PIGMENT[colours[2]]
                    bare = saddle * circle.inverse()
                    dotted = saddle * circle * HALF
                    if src == CIRCLE:
                        entries[(src, HIGH), (dst, ORDINARY), boundary] += bare
                        entries[(src, LOW), (dst, ORDINARY), boundary] += dotted
                    else:
                        entries[(src, ORDINARY), (dst, HIGH), boundary] += dotted
                        entries[(src, ORDINARY), (dst, LOW), boundary] += bare
                else:
                    entries[(src, ORDINARY), (dst, ORDINARY), boundary] += saddle
    return entries


def homological_degree(signs, resolution):
    return sum((1 - 2 * p) * b for p, b in zip(signs, resolution))


def external_degree(word, signs, state):
    external = slice(1, 3) if word else slice(0, 2)
    return -homological_degree(signs[external], state[0][external])


def matching_monomials(cycles, degree):
    """Encode the degree d matching span using Theta times lambda times dots."""
    dot_degree = degree - (3 - len(cycles))
    if dot_degree < 0 or dot_degree % 2:
        return
    assert 0 <= degree <= 2
    for marked in combinations(range(len(cycles)), dot_degree // 2):
        values = {}
        for boundary in RESOLUTIONS:
            if any(any(boundary[i] != boundary[cycle[0]] for i in cycle) for cycle in cycles):
                continue
            weight = ONE
            for colour in boundary:
                weight *= PIGMENT[colour]
            for j, cycle in enumerate(cycles):
                colour = boundary[cycle[0]]
                weight *= PIGMENT[colour].inverse()
                if j in marked:
                    weight *= HALF if colour == 0 else -HALF
            values[boundary] = weight
        yield values


def chain_equations(signs, tag):
    reverse = signs[::-1]
    source = differential(0, signs)
    target = differential(1, reverse)
    variables = {}
    for src, dst in product(STATES, repeat=2):
        if homological_degree(signs, src[0]) != homological_degree(reverse, dst[0]):
            continue
        if external_degree(0, signs, src) > external_degree(1, reverse, dst):
            continue
        # The original quantum shift is the cohomological degree. Cancel it
        # on both ends using degree zero and retain the circle shifts.
        cycles = relative_cycles(matching(0, src[0]), matching(1, dst[0]))
        basis = matching_monomials(cycles, dst[1] - src[1])
        terms = {(tag, src, dst, i): v for i, v in enumerate(basis)}
        if terms:
            variables[src, dst] = terms
    equations = []
    for src, dst, boundary in product(STATES, STATES, RESOLUTIONS):
        row = defaultdict(lambda: ZERO)
        for via in STATES:
            for key, v in variables.get((via, dst), {}).items():
                row[key] += source[src, via, boundary] * v.get(boundary, ZERO)
            for key, v in variables.get((src, via), {}).items():
                row[key] -= target[via, dst, boundary] * v.get(boundary, ZERO)
        equations.append((row, ZERO))
    parallel = (PARALLEL, ORDINARY)
    for boundary in RESOLUTIONS:
        equations.append((
            {key: v.get(boundary, ZERO) for key, v in variables[parallel, parallel].items()}, ONE
        ))
    return equations, variables


def reduce_row(pivots, coefficients, constant=ZERO):
    """Reduce one linear equation using earlier normalized pivot rows."""
    row = {key: value for key, value in coefficients.items() if value}
    for lead, (pivot, value) in sorted(pivots.items()):
        if lead not in row:
            continue
        factor = row[lead]
        constant -= factor * value
        for key, v in pivot.items():
            row[key] = row.get(key, ZERO) - factor * v
            if not row[key]:
                del row[key]
    return row, constant


def row_echelon(equations):
    pivots = {}
    for coefficients, constant in equations:
        row, rhs = reduce_row(pivots, coefficients, constant)
        if not row:
            assert not rhs
            continue
        lead = min(row)
        factor = row[lead].inverse()
        # Every row operation must hold when only two is invertible.
        assert factor.is_dyadic()
        pivots[lead] = ({key: v * factor for key, v in row.items()}, rhs * factor)
    return pivots


def equal_grade(src, dst):
    a, b = src[0], dst[0]
    return a[2] == b[0] and sum(a[:2]) == sum(b[1:])


def verify(front, back, circle_value):
    f_equations, f = chain_equations(tuple(int(x == "+") for x in front), 0)
    b_equations, b = chain_equations(tuple(int(x == "+") for x in back), 1)
    pivots = row_echelon(f_equations + b_equations)
    for src, dst in product(STATES, repeat=2):
        if not equal_grade(src, dst):
            continue
        back_factor = ONE if (src[0][0] + dst[0][1]) % 2 else -ONE
        for boundary in RESOLUTIONS:
            row = {key: v.get(boundary, ZERO) for key, v in f.get((src, dst), {}).items()}
            row.update({key: back_factor * v.get(boundary, ZERO)
                        for key, v in b.get((src, dst), {}).items()})
            assert reduce_row(pivots, row) == ({}, ZERO), (front, back, src, dst, boundary)
    print(f"{front}/{back}: signed equality on all twelve resolution pairs")

    witnesses = (
        ("split circle", ((CIRCLE, LOW), (CIRCLE, HIGH)), circle_value, 2),
        ("cylinder", (((0, 1, 1), ORDINARY), ((1, 1, 0), ORDINARY)), -circle_value, 0),
    )
    for name, entry, value, degree in witnesses:
        for variables, coefficient in ((f, value), (b, -value)):
            row = {key: v.get(PARALLEL, ZERO) for key, v in variables[entry].items()}
            assert reduce_row(pivots, row, Gaussian(Q(coefficient), Q(0))) == ({}, ZERO)
        at_two = value * 2 ** degree
        print(f"{front}/{back}: raw {name} coefficients at r(false)=2: {at_two:+d}, {-at_two:+d}")


if __name__ == "__main__":
    verify("+++", "--+", -1)
    verify("++-", "---", 1)

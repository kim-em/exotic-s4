#!/usr/bin/env python3
"""Checks for blueprint/spikes/X-cut-complex-unit-class.md (paper X, Section 7).

Run `uv run --no-project python3 scripts/check-cut-complex-unit-class.py` (a few seconds).
Every claim is an assertion. The engine is `cut_complex.py`: the cut complex of
Proposition X:7.2 (X 4030-4046) on the pillowcase, for stacks with at most two feet on each
edge, over Q and over the prime fields F_2, F_3, F_5.

1. `hom(1, c_B c_B)` is the Hochschild homology of `W = k[X]/(X^2)`.
2. Bending: the cube of a stack and the complex of the two curves on two levels have the
   same cohomology (three stacks, both orders).
3. `hom(gamma_(2,1), c_C)` vanishes for `delta < 2`; in particular `Hom^{0,0} = 0`, as
   Proposition X:7.2(2) says.
4. The spectral sequence of the cube of `gamma_(2,1) (x) c_C` by resolution degree, at total
   quantum degree zero: `E2` is `k u` at `(j, R) = (0, 0)` and `k theta` at `(2, 1)`.
5. The secondary differential: `d2(u) = +-theta` for `u = (dot on O_1) - (dot on O_2)`, in
   every characteristic, with an explicit integral zig-zag.
6. Exact groups between small labels: pants and their dotted versions, no class of
   `delta = 1` and `h < 0` at these pairs.
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex import (Curve, Peripheral, PUNCTURE, Stack, Page, show,  # noqa: E402
                         surface_circles, dotted)

CB, CC = (1, 0), (0, 1)
PRIMES = (0, 2, 3, 5)


def line(v, k=0):
    return Curve(v, (Fr(1, 3) + Fr(k, 7), Fr(1, 7) + Fr(k, 11)))


def per(s):
    return [Peripheral(PUNCTURE[c]) for c in s]


def groups(S, p, hs=range(-3, 3), qs=range(-4, 7)):
    out = {}
    for h in hs:
        for q in qs:
            S.check_square(h, q, p)
            d = S.homology(h, q, p)
            if d:
                out[(h, q)] = d
    return out


# 1 ---------------------------------------------------------------------------------------
S = Stack([line(CB), line(CB, 1)])
HH0 = {(0, 0): 1, (0, 2): 1, (-1, 2): 1, (-2, 6): 1, (-3, 6): 1}
assert groups(S, 0) == HH0 and groups(S, 3) == HH0
HH2 = dict(HH0)
HH2.update({(-1, 4): 1, (-2, 4): 1})
assert groups(S, 2) == HH2
print("1. hom(1, c_B c_B) = HH(k[X]/X^2): the annulus, its dot, and dX in bidegree (-1, 2): ok")

# 2, 3 ------------------------------------------------------------------------------------
GEN = {(0, 2): 1, (0, 4): 1, (-1, 4): 3, (-2, 6): 3}
GEN2 = dict(GEN)
GEN2.update({(-1, 6): 3, (-2, 6): 6})
for (v1, v2) in (((2, 1), CC), ((1, 2), CB), ((1, 1), (-1, 1))):
    for cs in ([line(v1), line(v2, 1)], [line(v2, 1), line(v1)]):
        for p in (0, 2):
            want = GEN if p == 0 else GEN2
            flat = groups(Stack(cs, crossings=False), p)
            assert flat == want, (v1, v2, p, flat)
            cube = groups(Stack(cs), p, hs=range(-2, 3))
            assert cube == {k: v for k, v in want.items() if k[0] >= -2}, (v1, v2, p, cube)
print("2. bending: cube of the stack = two-level complex, for (g21, cC), (g12, cB), "
      "(g11, g-11), both orders, over Q and F_2: ok")
print("3. hom(g21, cC) is in delta >= 2: classes (0,2), (0,4), 3 x (-1,4), 3 x (-2,6); "
      "Hom^{0,0}(g21, cC) = 0: ok")

# 4, 5 ------------------------------------------------------------------------------------
for order in (0, 1):
    cs = [line((2, 1)), line(CC, 1)]
    if order:
        cs = cs[::-1]
    S = Stack(cs)
    assert S.n == 4 and S.edges == ["H0", "H1", "V0", "V1"]
    top = (1, 1, 1, 1)
    assert [len(c) for c in surface_circles(S, top)] == [8, 8]     # two parallels of c_B
    for p in PRIMES:
        P = Page(S, 0, p)
        dims = {(j, R): P.e2dim(j, R) for j in range(-2, 3) for R in range(0, 4)}
        e1 = {k: v[0] for k, v in dims.items() if v[0]}
        e2 = {k: v[1] for k, v in dims.items() if v[1]}
        assert e1 == {(-1, 0): 2, (0, 0): 6, (1, 0): 4, (2, 0): 1, (2, 1): 1}, e1
        assert e2 == {(0, 0): 1, (2, 1): 1}, e2
        assert S.homology(0, 0, p) == 0 and S.homology(1, 0, p) == 0
        # the generator theta of E1 at (2, 1) lives on the top state
        theta = P.tovec(2, 1, [1])
        assert all(ch[0] == top and ch[2] == (0, 0) and ch[3] == (0, 0) for ch in theta)
        # the unit class: a dot on O_1 minus a dot on O_2 on the state with two
        # contractible circles
        found = []
        for st in S.states():
            circ = surface_circles(S, st)
            if sum(st) != 2 or len(circ) != 2:
                continue
            u = {dotted(S, st, circ[0][0]): 1, dotted(S, st, circ[1][0]): -1}
            if p:
                u = {k: v % p for k, v in u.items()}
            try:
                v, Dv, c2, nonzero = P.d2(0, 0, u)
            except (AssertionError, KeyError):     # not a cocycle of d1 in degree (0, 0)
                continue
            found.append((st, u, v, Dv, c2, nonzero))
        assert len(found) == 1, [f[0] for f in found]
        st, u, v, Dv, c2, nonzero = found[0]
        assert nonzero and c2[0] in (1, -1, p - 1), c2
        if p == 0:
            print("   order %d, over Q, s0 = %s:" % (order, "".join(map(str, st))))
            print("     u     =", show(u))
            print("     v     =", show(v))
            print("     D v   =", show(Dv))
            print("     theta =", show(theta), "  [D v] = (%s) theta" % c2[0])
print("4. E1 at q = 0: Tor_0 of dimensions 2, 6, 4, 1 at heights -1, 0, 1, 2 and Tor_1 = k "
      "theta at the top state; E2 = k u at (0,0) and k theta at (2,1): ok")
print("5. d2(u) = +-theta over Q, F_2, F_3, F_5, and H^{0,0} = H^{1,0} = 0 for the total "
      "complex: ok")

# 6 ---------------------------------------------------------------------------------------
PANTS = {(0, 1): 1, (0, 3): 1, (-1, 3): 2, (-2, 5): 1}
for name, cs in (("cB,zy", [line(CB)] + per("zy")), ("cB,pq", [line(CB)] + per("pq")),
                 ("cC,zp", [line(CC)] + per("zp")), ("cC,yq", [line(CC)] + per("yq")),
                 ("g11,yp", [line((1, 1))] + per("yp")),
                 ("g11,zq", [line((1, 1))] + per("zq"))):
    assert groups(Stack(cs, crossings=False), 0) == PANTS, name
assert groups(Stack(per("zypq"), crossings=False), 0) == GEN
assert groups(Stack([line((1, 1)), line((1, 1), 1)], crossings=False), 0) == HH0
print("6. hom(g, ab) for a pair of pants: (0,1), (0,3), 2 x (-1,3), (-2,5); "
      "hom(1, zypq) = hom(g11, g-11); End(g11) = HH(W): ok")

#!/usr/bin/env python3
"""Checks for blueprint/spikes/X-cut-complex-weight-one.md (paper X, Sections 7 and 11): exact
Hom groups of the page category from the cut complex with arc algebras.

Run `uv run --no-project --with numpy python3 scripts/check-cut-complex-arc.py` (about one
minute; `--long` adds the cases `a = 2` and the labels `yp`, `zq`, a few minutes more).
Every claim is an assertion. The engine is `cut_complex_arc.py`. Arithmetic is modulo
32003, and modulo 2 and 3 where stated.

1. The bar resolution reproduces the periodic resolution of `cut_complex.py`.
2. Bending with `H^2`: the cube of `gamma_(3,1) (x) gamma_(1,1)` against two levels; a
   stack on the upper level against the cube of three curves, with nested peripheral
   circles on both levels.
3. Proposition X:7.2(2) on labels with two parallel strands: `Hom^{0,0}` is spanned by the
   Temperley-Lieb diagrams, and there is nothing else in `delta = 0`.
4. The weight-one pass at `mu = gamma_(a,1) [x] P`: `Hom^{delta <= 1}(L_mu, Phi L_mu)` is
   zero when `sigma L_mu` is stacked over `z`, and is one class of bidegree `(0, 1)` (two
   for `P = yp`) when `z` is stacked over `sigma L_mu`.
5. The neighbours of `mu = gamma_(1,1) [x] V_p`: the peripheral simples of the constant
   layer have no map of `delta <= 1` to `Phi L_mu`; the top layer has its class of bidegree
   `(2, -2)`.
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex_arc import ArcStack, Curve, Peripheral, PUNCTURE  # noqa: E402

CB, CC = (1, 0), (0, 1)
SIGMA = {"z": "z", "y": "y", "p": "q", "q": "p"}
LONG = "--long" in sys.argv


def line(v, k=0):
    return Curve(v, (Fr(1, 3) + Fr(k, 7), Fr(1, 7) + Fr(k, 11)))


def per(s, base=0):
    cnt, out = {}, []
    for c in s:
        cnt[c] = cnt.get(c, 0) + 1
        out.append(Peripheral(PUNCTURE[c], base + cnt[c]))
    return out


def low(S, dmax=1, hs=None, cap=40000):
    """Cohomology in delta <= dmax for h in the range of the cube (or in hs)."""
    n2 = S.n // 2
    out = {}
    for h in (hs if hs is not None else range(-n2, n2 + 1)):
        for d in range(-1, dmax + 1):
            q = d - h
            if not S.basis(h, q):
                continue
            assert max(len(S.basis(h + e, q)) for e in (-1, 0, 1)) <= cap, (h, q)
            x = S.homology(h, q)
            if x:
                out[(h, q)] = x
    return out


# 1 ---------------------------------------------------------------------------------------
HH = {(0, 0): 1, (0, 2): 1, (-1, 2): 1, (-2, 6): 1, (-3, 6): 1}
HH2 = dict(HH)
HH2.update({(-1, 4): 1, (-2, 4): 1})
for p, want in ((32003, HH), (3, HH), (2, HH2)):
    for S in (ArcStack([], [line(CB), line(CB, 1)], p), ArcStack([line(CB)], [line(CB, 1)], p)):
        assert S.table(range(-3, 1), range(-2, 7)) == want
    S = ArcStack([line(CC, 1)], [line((2, 1))], p)
    for h in range(-2, 1):
        for q in range(-2, 3):
            S.check_square(h, q)
    got = S.table(range(-2, 1), range(-2, 5))
    assert got == {(0, 2): 1, (0, 4): 1, (-1, 4): 3}, got
    S = ArcStack([line((2, 1)), line(CC, 1)], [], p)
    assert S.table(range(-1, 3), range(-2, 5)) == {(0, 2): 1, (0, 4): 1, (-1, 4): 3}
print("1. bar resolution: hom(1, cB cB) = End(cB) = HH(W), hom(g21, cC) and the cube of "
      "g21 (x) cC as in the periodic model, mod 32003, 3, 2: ok")

# 2 ---------------------------------------------------------------------------------------
for p in (32003, 2):
    a = low(ArcStack([line((1, 1), 1)], [line((3, 1))], p), dmax=2, hs=range(-2, 1))
    b = low(ArcStack([line((3, 1)), line((1, 1), 1)], [], p), dmax=2)
    c = low(ArcStack([line((1, 1), 1), line((3, 1))], [], p), dmax=2)
    assert a == b == c == {(0, 2): 1}, (a, b, c)
for order in (0, 1):
    st = [line((1, 1)), line(CC, 1)]
    if order:
        st = st[::-1]
    want = {(1, -1): 1, (0, 1): 3} if order == 0 else {}
    z1, z5 = Peripheral(PUNCTURE["z"], 1), Peripheral(PUNCTURE["z"], 5)
    assert low(ArcStack(st + [z1], [line(CB, 2), z5])) == want
    assert low(ArcStack(st + [z5], [line(CB, 2), z1])) == want
    if order == 0 or LONG:
        assert low(ArcStack(st + [line(CB, 2), z1, z5], [])) == want
print("2. bending with H^2: hom(g31, g11) = cube of g31 (x) g11 (both orders) = one class "
      "(0,2) in delta <= 2; hom(cB z, (g11 (x) cC) z) on two levels = cube of three "
      "curves: ok")

# 3 ---------------------------------------------------------------------------------------
TL2 = {(0, 0): 2, (0, 2): 3, (-1, 2): 3}
ONE = {(0, 0): 1, (0, 2): 2, (-1, 2): 2}
for p in (32003, 2, 3):
    def t(top, bottom):
        # delta <= 2 without the bidegree (-2, 4), which depends on the characteristic
        r = low(ArcStack(top, bottom, p), dmax=2, hs=range(-2, 1))
        return {k: v for k, v in r.items() if k != (-2, 4)}
    assert t([line(CB), line(CB, 1)], [line(CB, 2), line(CB, 3)]) == TL2
    assert t(per("zz"), per("zz", 5)) == TL2
    assert t([line(CC), line(CC, 1)], [line(CB, 2), line(CB, 3)]) == ONE
    assert t([line((1, 1)), line((1, 1), 1)], [line(CB, 2), line(CB, 3)]) == ONE
    assert t([line(CB)] + per("z"), [line(CB, 1)] + per("z", 5)) == ONE
    assert t([line((1, 1))] + per("z"), [line((1, 1), 1)] + per("z", 5)) == ONE
    assert t(per("pq"), per("zy")) == {(0, 2): 1}
    assert t(per("y"), [line(CB, 1)] + per("z", 5)) == {(0, 1): 1, (-1, 3): 2}
    got = t([line(CB), line(CB, 1)], per("zzyy", 5))
    assert got == {(0, 0): 1, (0, 2): 4, (-1, 2): 3}, got
print("3. End(cB cB) and End(zz): (0,0) of dimension 2 and three jets (-1,2); between "
      "S_2 labels on different axes only the map of the trivial summands; "
      "End(cB [x] V_z) = HH(W) (x) HH(W) in low degrees; mod 32003, 2, 3: ok")

# 4 ---------------------------------------------------------------------------------------
cases = [(1, "p"), (1, "q")]
if LONG:
    cases += [(1, "yp"), (1, "zq"), (2, "p"), (2, "q")]
for a, P in cases:
    for order in (0, 1):
        top = [line((a + 1, 1)), line(CC, 1)]
        if order:
            top = top[::-1]
        top += per("".join(SIGMA[c] for c in P) + "qy")
        S = ArcStack(top, [line((a, 1), 2)] + per(P, 5))
        got = low(S, hs=range(-1, 3) if a == 2 else None)
        want = {} if order == 0 else {(0, 1): 2 if P == "yp" else 1}
        assert got == want, (a, P, order, got)
print("4. Hom^{delta<=1}(L_mu, Phi L_mu), mu = g(a,1) [x] P (cases %s): zero for sigma L_mu "
      "over z; one class (0,1) (two for yp) for z over sigma L_mu: ok" % cases)

# 5 ---------------------------------------------------------------------------------------
for order in (0, 1):
    st = [line((2, 1)), line(CC, 1)]
    if order:
        st = st[::-1]
    top = st + per("qqy")
    assert low(ArcStack(top, per("y", 5))) == {}
    assert low(ArcStack(top, per("yqq", 5))) == {}
    lay = {(2, -2): 1, (1, 0): 4, (-1, 2): 1}
    g = low(ArcStack(top, [line((1, 1), 2), line((1, 1), 3)] + per("y", 5)))
    b = low(ArcStack(top, [line(CB, 2), line(CB, 3)] + per("y", 5)))
    assert (g, b) == (({}, lay) if order == 0 else (lay, {})), (order, g, b)
print("5. Phi L_mu at mu = g11 [x] V_p: no map of delta <= 1 from V_y or V_y qq; the top "
      "layer is S_2(cB) V_y for sigma L_mu over z and S_2(g11) V_y for z over sigma L_mu, "
      "with classes (2,-2), 4 x (1,0), (-1,2): ok")

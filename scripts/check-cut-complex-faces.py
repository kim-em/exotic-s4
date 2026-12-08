#!/usr/bin/env python3
"""Checks for blueprint/spikes/X-trace-handedness.md (paper X, Sections 9 and 11): the order
of stacking in the trace of `W_B`, and the faces of the first chains of positive bar length
at `mu = gamma_(1,1) [x] V_p`.

Run `uv run --no-project --with numpy python3 scripts/check-cut-complex-faces.py` (about
fifteen seconds; `--long`, one minute, adds the neighbours with three strands and the slopes
`a = -2, -3`).
Every claim is an assertion. The engine is `cut_complex_arc.py`. Arithmetic is modulo 32003,
and modulo 2 and 3 where stated.

In the engine the first curve of a stack is the lowest one for the orientation of X (the
engine has the earlier smoothing where X has the later one, F 1272-1283). The coefficient
of the trace of `W_B` is `hom(w, g o sigma w)` with `g` above `sigma w`, which is the
engine's stack `[sigma w, g]`.

1. Handedness. `sigma c_C = gamma_(1,1)`. The sum slope `gamma_(1,2)` is the top layer of
   `[c_C, gamma_(1,1)]` and the difference slope `c_B` is the top layer of
   `[gamma_(1,1), c_C]`: the first is the positive diagram (X 7136-7138), so the second
   curve of the list is the upper one.
2. Saddle sites: the pants `gamma_(1,1) u p -> y` on the lower level. The surgered curve has
   the Hom groups of `V_y`, the saddle is a chain map, and `theta o f != 0`.
3. Two sites: the composite of the pants `gamma_(1,1) [x] V_p -> V_y -> c_B [x] V_z` spans
   `E^{(0,2)}`.
4. The top layer of `Phi L_mu` and the vanishing groups at the neighbours of `mu`.
5. Diagonal groups of bar length zero in the decided order at the labels of small
   intersection with the node, and the symmetry `a <-> -1 - a`.
6. `Phi(c_B)`: its classes of `delta = 0` come from `gamma_(-1,1)`, and `E^1` vanishes
   between two different curves among `c_B`, `c_C`, `gamma_(1,1)`, `gamma_(-1,1)`.
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex_arc import (ArcStack, Curve, Peripheral, PUNCTURE, TopState,  # noqa: E402
                             cohomology, find_site, induced_rank, site_map)

CB, CC, G11 = (1, 0), (0, 1), (1, 1)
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


def low(S, dmax=1, hs=None):
    n2 = S.n // 2
    out = {}
    for h in (hs if hs is not None else range(-n2, n2 + 1)):
        for d in range(-1, dmax + 1):
            q = d - h
            if S.basis(h, q):
                x = S.homology(h, q)
                if x:
                    out[(h, q)] = x
    return out


def phi(v, P, k=0):
    """The engine's stack for Phi of the label (curve of direction v or None, peripheral
    word P) in the decided order: sigma of the label first, then the pass z."""
    top = [] if v is None else [line((v[0] + v[1], v[1]), k)]
    return top + [line(CC, 1)] + per("".join(SIGMA[c] for c in P) + "qy")


def label(v, P, k=2):
    return ([] if v is None else [line(v, k)]) + per(P, 5)


# 1 ---------------------------------------------------------------------------------------
LAYER = {(1, -1): 1, (0, 1): 2}
assert low(ArcStack([line(CC), line(G11, 1)], [line((1, 2), 2)])) == LAYER
assert low(ArcStack([line(G11), line(CC, 1)], [line((1, 2), 2)])) == {}
assert low(ArcStack([line(CC), line(G11, 1)], [line(CB, 2)])) == {}
assert low(ArcStack([line(G11), line(CC, 1)], [line(CB, 2)])) == LAYER
print("1. handedness: the sum slope g12 is the top layer of [cC, g11], the difference "
      "slope cB of [g11, cC]: the second curve of a list is the upper one for X: ok")

# 2 ---------------------------------------------------------------------------------------
mu = label(G11, "p")
for p in (32003, 2, 3):
    rk = {}
    for nm, top in (("y", per("y")), ("cBcB y", [line(CB), line(CB, 1)] + per("y"))):
        site = find_site(top, mu, len(top), len(top) + 1)
        S0 = ArcStack(top, mu, p, sites=[site], site_state=(0,))
        S1 = ArcStack(top, mu, p, sites=[site], site_state=(1,))
        if nm == "y":
            # the surgered curve is isotopic to the peripheral circle at y
            got = low(S1, dmax=2, hs=range(-2, 1))
            got.pop((-2, 4), None)          # depends on the characteristic
            assert got == {(0, 0): 1, (0, 2): 1, (-1, 2): 1}, got
        F = site_map(S1, S0)
        rk[nm] = (S1.homology(-1, 2), S0.homology(-1, 3), induced_rank(S1, S0, F, -1, 2, 1))
        assert induced_rank(S1, S0, F, 0, 0, 1) == 1
    assert rk == {"y": (1, 2, 1), "cBcB y": (2, 3, 2)}, rk
print("2. the pants f: g11 [x] V_p -> V_y as a saddle site; precomposition with f has rank "
      "2 on H^{(-1,2)} hom(y, cB cB y) and rank 1 on the trivial summand, so theta o f "
      "is not zero; mod 32003, 2, 3: ok")

# 3 ---------------------------------------------------------------------------------------
top = [line(CB)] + per("z")
A = find_site(top, mu, 2, 3)
done = False
ts = sorted(t for t, _ in mu[0].edge_events())
mids = [(ts[k] + f * ((ts[(k + 1) % len(ts)] + (1 if k == len(ts) - 1 else 0)) - ts[k])) % 1
        for k in range(len(ts)) for f in (Fr(1, 2), Fr(1, 3), Fr(2, 3))]
for t1 in mids:
    for t2 in mids:
        if t1 >= t2 or done:
            continue
        try:
            S11 = ArcStack(top, mu, sites=[A, (2, t1, 2, t2)], site_state=(1, 1))
        except AssertionError:
            continue
        if low(S11, dmax=0, hs=[0]) != {(0, 0): 1}:
            continue            # the band splits off c_C and q instead of c_B and z
        C = (2, t1, 2, t2)
        S10 = ArcStack(top, mu, sites=[A, C], site_state=(1, 0))
        S00 = ArcStack(top, mu, sites=[A, C], site_state=(0, 0))
        F2, F1 = site_map(S11, S10), site_map(S10, S00)

        def FF(ch):
            out = {}
            for k, v in F2(ch).items():
                for k2, v2 in F1(k).items():
                    out[k2] = out.get(k2, 0) + v * v2
            return out
        assert (S11.homology(0, 0), S10.homology(0, 1), S00.homology(0, 2)) == (1, 1, 1)
        assert induced_rank(S11, S10, F2, 0, 0, 1) == 1
        assert induced_rank(S11, S00, FF, 0, 0, 2) == 1
        done = True
assert done
print("3. two sites: the composite g11 [x] V_p -> V_y -> cB [x] V_z of two pants spans "
      "E^{(0,2)}: ok")

# 4 ---------------------------------------------------------------------------------------
PHI = phi(G11, "p")
S = ArcStack(PHI, [line(CB, 2), line(CB, 3)] + per("y", 5))
assert low(S) == {(2, -2): 1, (1, 0): 4, (-1, 2): 1}
T = TopState(S)
assert cohomology(T, 2, -2) == 2      # End^{0,0}(cB cB) (x) unit of qq, shifted
assert induced_rank(T, S, lambda ch: {ch: 1}, 2, -2) == 1
zero = [per("y", 5), per("yqq", 5), per("ppy", 5), per("pzq", 5), mu,
        [line(G11, 2), line(G11, 3)] + per("y", 5)]
if LONG:
    zero += [[line(G11, 2), line(G11, 3)] + per("ppy", 5),
             [line(G11, 2), line(G11, 3)] + per("pzq", 5),
             [line(G11, 2), line(G11, 3), line(G11, 4)] + per("p", 5),
             [line(G11, 2)] + per("ppp", 5)]
for b in zero:
    assert low(ArcStack(PHI, b)) == {}, b
assert low(ArcStack(PHI, [line(CB, 2)] + per("z", 5))) == {(0, 1): 1}
# E^1 and E^2 from mu to S_2(cB) V_y: nothing in delta = 1, one class (-1, 3)
a = low(ArcStack([line(CB), line(CB, 1)] + per("y"), mu), dmax=2, hs=range(-3, 1))
b = low(ArcStack(per("y"), mu), dmax=2, hs=range(-3, 1))
assert a == {(0, 1): 1, (-1, 3): 3} and b == {(0, 1): 1, (-1, 3): 2}, (a, b)
# E^1 from the neighbours of mu to S_2(cB) V_y: only theta from the summand V_y
for b, n in ((per("y", 5), 1), (per("ppy", 5), 1), (per("pzq", 5), 0),
             ([line(G11, 2), line(G11, 3)] + per("y", 5), 1)):
    for extra in ("", "qq"):
        a = low(ArcStack([line(CB), line(CB, 1)] + per("y" + extra), b), hs=range(-3, 1))
        t = low(ArcStack(per("y" + extra), b), hs=range(-3, 1))
        assert a.get((-1, 2), 0) - t.get((-1, 2), 0) == n, (b, extra, a, t)
        a.pop((-1, 2), None)
        t.pop((-1, 2), None)
        assert a == t
print("4. Phi L_mu at mu = g11 [x] V_p in the decided order: the top layer S_2(cB) V_y "
      "includes with rank 1 at (2,-2); no map of delta <= 1 from mu or from its "
      "neighbours by pants, jets and 1 -> S_2; E^1(mu, S_2(cB) V_y) = 0 and E^2 is one "
      "class (-1,3); from the neighbours the only arrow of delta = 1 to S_2(cB) V_y is "
      "theta on the summand V_y: ok")

# 5 ---------------------------------------------------------------------------------------
ONE = {"": 1, "z": 1, "y": 2, "zz": 2, "zy": 2, "pq": 2}
PASS = {"p": 1, "q": 1, "zp": 1, "yq": 2}
for v, want in ((None, ONE), (CB, ONE), (CC, PASS), ((-1, 1), PASS)):
    for P, n in want.items():
        got = low(ArcStack(phi(v, P), label(v, P)), hs=range(-3, 2))
        assert got == {(0, 1): n}, (v, P, got)
for P in ("p", "q", "yq"):
    assert low(ArcStack(phi(G11, P), label(G11, P))) == {}
if LONG:
    for a in (-2, -3):
        for P in ("p", "q"):
            S = None
            for k0, k2 in ((0, 2), (4, 3), (4, 2), (3, 5), (2, 0), (5, 2), (1, 3), (6, 4)):
                try:        # a base point in general position
                    S = ArcStack(phi((a, 1), P, k0), label((a, 1), P, k2))
                    break
                except AssertionError:
                    continue
            assert low(S, hs=range(-1, 3) if a == -3 else None) == {}, (a, P)
print("5. Hom^{delta<=1}(L, Phi L) in the decided order: classes (0,1) at the peripheral "
      "labels and at cB, cC, g(-1,1); nothing at g(1,1)%s: ok"
      % (" and at g(-2,1), g(-3,1)" if LONG else ""))

# 6 ---------------------------------------------------------------------------------------
PHIB = phi(CB, "")
assert low(ArcStack(PHIB, [line((-1, 1), 2)] + per("qy", 5))) == {(1, -1): 1, (0, 1): 4}
for b in ("zqqy", "ypqy", "zy", "pq"):
    assert low(ArcStack(PHIB, per(b, 5))) == {}
assert low(ArcStack(PHIB, [line(G11, 2)] + per("qy", 5))) == {}
WORDS = ["", "z", "y", "p", "q", "zy", "zp", "zq", "yp", "yq", "pq"]
count = 0
for v1, v2 in ((CB, (-1, 1)), (CC, CB), ((-1, 1), CC), (CC, G11)):
    for P in WORDS:
        for Q in WORDS:
            try:
                S = ArcStack([line(v2)] + per(Q), [line(v1, 2)] + per(P, 5))
            except AssertionError:
                continue        # the two labels differ modulo 2
            assert low(S, hs=range(-3, 1)) == {}, (v1, v2, P, Q)
            count += 1
assert count > 40
print("6. Phi(cB) in the decided order: classes of delta = 0 from g(-1,1) only, nothing of "
      "delta <= 1 from peripheral labels; E^1 = 0 between cB, cC, g(1,1), g(-1,1) with "
      "at most two peripheral circles (%d pairs): ok" % count)

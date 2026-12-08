#!/usr/bin/env python3
"""Checks for blueprint/spikes/X-page-node-relation.md (paper X, Sections 9 and 11): the
secondary product that hits the classes of bar length zero of the row `delta = 1` of the
trace of `W_B` at the labels `c_B [x] P`, for the weight-one pass `z = c_C [x] V_q [x] V_y`.

Run `uv run --no-project --with numpy python3 scripts/check-cut-complex-massey.py` (about
twenty seconds). Every claim is an assertion. The engine is `cut_complex_arc.py`; arithmetic is
modulo 32003, 2 and 3. The coefficient of the trace is `hom(w, z o sigma w)`, the engine's
stack `[sigma w, z]` (blueprint/spikes/X-trace-handedness.md).

1. The class of bidegree `(0, 1)` at `w = c_B [x] P` is `eta_z (x) id_w`: the two saddles
   from the contractible circle to `z = c_C u q u y` on the upper level, applied to the unit,
   span `H^{(0,1)} hom(w, Phi w)`.
2. The square of pants arrows

       c_B P --f_1--> p q P --f_2--> g(-1,1) q y P,      c_B P --f_1'--> z y P --f_2'--> g(-1,1) q y P,

   with `m` the inclusion of the top layer `g(-1,1) q y sigma(P) <1,-1>` of `Phi(c_B P)`:
   `m f_2 = d k`, `m f_2' = d k'`, and `rho(m) = k f_1 - k' f_1'` spans
   `H^{(0,1)} hom(c_B P, Phi(c_B P))`. So the class of 1 is, in the Hochschild complex of the
   trace, the component at `c_B [x] P` of the differential of a chain of bar length two and
   total degree `delta = 0`.
3. The same at `c_C [x] V_p`, with the square `c_C p -> p q y, z -> c_B y`.
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex_arc import (ArcStack, Curve, Peripheral, PUNCTURE, apply_map,  # noqa: E402
                             find_site, induced_rank, massey_square, site_map)

CB, CC, G11, GM = (1, 0), (0, 1), (1, 1), (-1, 1)
SIGMA = {"z": "z", "y": "y", "p": "q", "q": "p"}
PRIMES = (32003, 2, 3)


def line(v, k=0):
    return Curve(v, (Fr(1, 3) + Fr(k, 7), Fr(1, 7) + Fr(k, 11)))


def per(s, base=0):
    cnt, out = {}, []
    for c in s:
        cnt[c] = cnt.get(c, 0) + 1
        out.append(Peripheral(PUNCTURE[c], base + cnt[c]))
    return out


# 1 ---------------------------------------------------------------------------------------
for P in ("", "z"):
    conf = None
    for kb in range(7):
        for kc in range(7):
            top = [line(CB, kb), line(CC, kc)] + per("qy" + P)
            bot = [line(CB, 9)] + per(P, 5)
            for i, j in ((2, 3), (3, 2)):
                try:
                    s1 = find_site(top, bot, 1, i)
                    s2 = find_site(top, bot, 1, j, others=[s1])
                except (AssertionError, ValueError):
                    continue
                conf = conf or (top, bot, [s1, s2])
    top, bot, sites = conf
    for p in PRIMES:
        S = {st: ArcStack(top, bot, p, sites=sites, site_state=st)
             for st in ((1, 1), (0, 1), (0, 0))}
        F1, F2 = site_map(S[(1, 1)], S[(0, 1)]), site_map(S[(0, 1)], S[(0, 0)])

        def FF(ch, F1=F1, F2=F2, p=p):
            return apply_map(F2, {k: v % p for k, v in F1(ch).items()}, p)
        assert S[(1, 1)].homology(0, -1) == 1 and S[(0, 0)].homology(0, 1) == 1
        assert induced_rank(S[(1, 1)], S[(0, 0)], FF, 0, -1, 2) == 1
print("1. eta_z (x) id spans H^{(0,1)} hom(c_B P, Phi(c_B P)) for P = 1, z; mod 32003, 2, 3: ok")

# 2 ---------------------------------------------------------------------------------------
WANT = {"": 1, "z": 1, "y": 2, "zy": 2, "pq": 2}
for p in PRIMES:
    for P, n in WANT.items():
        top = [line(CB), line(CC, 1)] + per("".join(SIGMA[c] for c in P) + "qy")
        bot = [line(GM, 2)] + per(P + "qy", 5)
        k = len(top)
        B = find_site(top, bot, k, k + 2 + len(P))        # g(-1,1) with y: the label p q P
        A = find_site(top, bot, k, k + 1 + len(P), others=[B])   # with q: the label z y P
        assert massey_square(top, bot, [B, A], (0, 0), p) == (n, n, n), (p, P)
print("2. the secondary product of the square c_B P -> pq P, zy P -> g(-1,1) qy P spans the "
      "classes (0,1) at c_B [x] P for P = 1, z, y, zy, pq; mod 32003, 2, 3: ok")

# 3 ---------------------------------------------------------------------------------------
for p in PRIMES:
    top = [line(G11), line(CC, 1)] + per("qqy")
    bot = per("pqy", 5)
    k = len(top)
    s1 = find_site(top, bot, k, k + 1)                    # p with q: c_B
    s2 = find_site(top, bot, k + 1, k + 2, others=[s1])   # q with y: c_C
    assert massey_square(top, bot, [s1, s2], (1, 0), p) == (1, 1, 1), p
print("3. the same at c_C [x] V_p (square c_C p -> pqy, z -> c_B y); mod 32003, 2, 3: ok")

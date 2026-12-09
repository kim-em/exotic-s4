#!/usr/bin/env python3
"""Checks for blueprint/spikes/X-page-trace-support.md (paper X, Sections 7 and 11).

Run `python3 scripts/check-page-trace-support.py`. Every claim is an assertion. The state
sums are computed by `four_holed_skein.py`.

1. The engine reproduces the Bullock-Przytycki relations of the skein algebra of the
   four-holed sphere.
2. Positivity, a consequence of Proposition X:7.3 in the Grothendieck group: the stack of a
   planar generator on an irreducibly labelled curve has coefficients in N[A^2, A^-2] in the
   basis of irreducibly labelled multicurves.
3. Lemma X:11.4 on an example: the extreme layers of g(1,2) g(-1,2).
4. The three necessary conditions for a simple L_mu to contribute to the delta = 0 part of
   hom_{C(W_B)}(e, z) for a pass z = S_w(c_C), scanned over small mu and w <= 4.
5. The contributing class for w = 4 and the action of the node class.
"""
import os
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from four_holed_skein import bracket, stack_bands, norm_slope, pstr  # noqa: E402

CB, CC = (1, 0), (0, 1)
NOPER = (0, 0, 0, 0)


def ess(elt):
    """The set of essential parts (slope, weight) of the terms."""
    return {(k[0], k[1]) for k in elt}


def is_positive(elt):
    return all(v > 0 and e % 2 == 0 for f in elt.values() for e, v in f.items())


# 1. Bullock-Przytycki ---------------------------------------------------------------
e = bracket([(CB, 1), (CC, 1)])
#        order of peripheral exponents: z, y, p, q
assert e == {((1, 1), 1, NOPER): {2: 1}, ((-1, 1), 1, NOPER): {-2: 1},
             (None, 0, (0, 1, 1, 0)): {0: 1}, (None, 0, (1, 0, 0, 1)): {0: 1}}, e
e = bracket([(CB, 1), (CC, 1), ((1, 1), 1)])
assert e[(None, 0, NOPER)] == {2: -1, -2: -2, -6: -1}
assert e[(CB, 2, NOPER)] == {2: 1} and e[(CC, 2, NOPER)] == {-6: 1}
assert e[((1, 1), 2, NOPER)] == {2: 1} and e[(None, 0, (1, 1, 1, 1))] == {-2: 1}
print("1. Bullock-Przytycki relations: ok")

# 2. positivity ------------------------------------------------------------------------
tests = [(CB, 1, CC, 2), (CB, 2, CC, 2), (CB, 1, CC, 3), (CB, 2, CC, 3), (CB, 3, CC, 2),
         (CB, 1, (1, 2), 2), (CB, 2, (1, 2), 1), (CB, 1, (1, 3), 1), (CB, 3, CC, 3),
         (CB, 1, CC, 4), ((1, 2), 1, CC, 4)]
for (u, m, v, n) in tests:
    for kind in ("power", "band"):
        e = stack_bands((u, kind, m), (v, "band", n))
        assert is_positive(e), (u, m, v, n, kind)
print("2. positivity of %d stacks (generator on simple, simple on simple): ok" % (2 * len(tests)))

# 3. Lemma 11.4 on g(1,2) g(-1,2) ---------------------------------------------------------
e = stack_bands(((1, 2), "band", 1), ((-1, 2), "band", 1))
top = {k: f[8] for k, f in e.items() if 8 in f}
bot = {k: f[-8] for k, f in e.items() if -8 in f}
assert top == {(CC, 4, NOPER): 1} and bot == {(CB, 2, NOPER): 1}
assert all(-8 <= x <= 8 for f in e.values() for x in f)
print("3. extreme layers of g(1,2) g(-1,2) are S_4(c_C) and S_2(c_B): ok")

# 4. support scan ------------------------------------------------------------------------


def sigma(s):
    return norm_slope((s[0] + s[1], s[1]))


LIMIT = 16
survivors, covered, skipped = [], 0, 0
for w in (1, 2, 3, 4):
    for b in range(0, 4):
        for a in range(-4, 5):
            if gcd(abs(a), b) != 1 or (b == 0 and a != 1):
                continue
            s, ss = (a, b), sigma((a, b))
            for n in (1, 2):
                c1 = 2 * abs(ss[0]) * n * w   # sigma(mu) against z
                c2 = 2 * b * b * n * n        # sigma(mu) against mu
                c3 = 2 * abs(a) * n * w       # mu against z
                # cheap tests first
                conds = []
                for (c, x, y, target) in ((c2, (ss, n), (s, n), (CC, w)),
                                          (c1, (ss, n), (CC, w), (s, n)),
                                          (c3, (s, n), (CC, w), (ss, n))):
                    if c > LIMIT:
                        conds.append(None)
                        continue
                    if x[0] == y[0]:
                        f = {(x[0], k) for k in range(abs(x[1] - y[1]), x[1] + y[1] + 1, 2)}
                    else:
                        f = ess(stack_bands((x[0], "band", x[1]), (y[0], "band", y[1])))
                    conds.append(target in f)
                    if not conds[-1]:
                        break
                if False in conds:
                    covered += 1
                elif None in conds:
                    skipped += 1
                else:
                    covered += 1
                    survivors.append((w, s, n))
print("4. scan: %d cases decided, %d too large, survivors %s" % (covered, skipped, survivors))
assert survivors == [(4, (-1, 2), 1)]

# 5. the class for w = 4 -----------------------------------------------------------------
e = stack_bands(((1, 2), "band", 1), (CC, "band", 4))
assert e[((-1, 2), 1, NOPER)] == {-8: 1}
assert all(x >= -8 for f in e.values() for x in f)
assert [k for k, f in e.items() if -8 in f] == [((-1, 2), 1, NOPER)]
e = stack_bands((CC, "band", 4), ((1, 2), "band", 1))
assert e[((-1, 2), 1, NOPER)] == {8: 1}
e = stack_bands((CB, "band", 1), ((-1, 2), "band", 1))
assert not any(k[0] in ((-1, 2), (1, 2)) for k in e)
e = stack_bands((CB, "band", 2), ((-1, 2), "band", 1))
assert e[((-1, 2), 1, NOPER)] == {0: 1}
print("5. g(-1,2) is the top layer of g(1,2) S_4(c_C); c_B g(-1,2) has no factor on g(-1,2): ok")

#!/usr/bin/env python3
"""Checks for blueprint/spikes/X-page-first-extensions.md (paper X, Sections 7, 9 and 11).

Run `uv run --no-project --with numpy python3 scripts/check-page-first-extensions.py`
(about one minute). Every claim is an assertion. The engine is `four_holed_surfaces.py`: the
cube of a stack in the surface category of the four-holed sphere, with morphisms read through
the planar functor. `H0`, `H1` below are the groups on the second page of the filtration by
internal homological degree (Section 3 of the note): `H0[j]` bounds
`dim Hom^{delta=0}(L, stack)` in bidegree `(j, -j)` from above, `H1[j]` is the part of
`Hom^{delta=1}` in bidegree `(j + 1, -j)` carried by internal homological degree zero.

0. Every pants pattern gives a nonzero arrow between simples (352 patterns on g(1,1)).
1. The complex of `c_B (x) c_C`.
2. A class of the second page that Proposition X:7.2(2) and bending forbid: the unit in
   `gamma_(2,1) (x) c_C`.
3. Theorem B of X-page-trace-support at the level of morphisms, and the diagonal groups
   `Hom^1(L_mu, sigma L_mu (x) z)` for `mu = gamma_(a,1)`, `a = 1, 2`.
4. The same groups in the bent form `Hom(sigma L_mu, L_mu (x) z)`.
5. Chains of bar length one through the top layer `S_2(gamma_(1,1))`: the first face
   vanishes, the second face is injective.
6. `S_4(c_C)` in the stack of `gamma_(1,2)` and `gamma_(-1,2)`: in the socle for one order
   of stacking, only in the head for the other.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools  # noqa: E402

from four_holed_surfaces import (Cube, Simple, analyse, first_face, max_contractible,  # noqa: E402
                                 pants, projector, sides, mm)

CB, CC = (1, 0), (0, 1)
SLOPES = [(1, 1), (2, 1), (1, 0), (0, 1), (3, 1)]
SIGMA = {"z": "z", "y": "y", "p": "q", "q": "p"}


def lab(slope, k, per=""):
    d = {}
    if k:
        d[("ess", slope)] = k
    for c in per:
        d[("per", c)] = d.get(("per", c), 0) + 1
    return Simple(d)


def groups(cube, nu, rows=None):
    r = analyse(cube, nu, SLOPES, dmax=1 + max_contractible(cube), verbose=False, rows=rows)
    return ({h2 // 2: v[0] for h2, v in r.items() if v[0]},
            {h2 // 2: v[1] for h2, v in r.items() if v[1]})


# 0 ---------------------------------------------------------------------------------------
G = ("ess", (1, 1))
count = 0
for k, wy, wp, wz in itertools.product(range(3), range(3), range(3), range(2)):
    nu = Simple({G: k, ("per", "y"): wy, ("per", "p"): wp, ("per", "z"): wz})
    for pair in sides((1, 1)):
        for eps in itertools.product((1, -1), repeat=3):
            r = pants(nu, G, pair, eps)
            if r is None or r[0].n > 7:
                continue
            assert mm(projector(r[0]), mm(r[1], nu.basis())).any(), (nu, pair, eps)
            count += 1
assert count == 352
print("0. all %d pants patterns out of S_k(g(1,1)) with peripheral labels are nonzero: ok" % count)

# 1 ---------------------------------------------------------------------------------------
cube = Cube([(CB, 1), (CC, 1)])
assert groups(cube, lab((1, 1), 1)) == ({}, {})            # the head, at height -1
assert groups(cube, lab((-1, 1), 1)) == ({1: 1}, {-1: 1})   # the socle, at height +1
assert groups(cube, lab(None, 0, "yp")) == ({}, {})
assert groups(cube, lab(None, 0, "zq")) == ({}, {})
print("1. c_B c_C is uniserial-like: socle g(-1,1)<1>, middle yp + zq, head g(1,1)<-1>: ok")

# 2 ---------------------------------------------------------------------------------------
cube = Cube([((2, 1), 1), (CC, 1)])
h0, h1 = groups(cube, lab(None, 0))
assert h0 == {0: 1}, h0
print("2. second page: a class of bidegree (0,0) in Hom(1, g(2,1) c_C), which bending and "
      "Proposition X:7.2(2) exclude: ok")

# 3 ---------------------------------------------------------------------------------------
for a in (1, 2):
    for order in (0, 1):
        for P in ("p", "q", "yp", "zq"):
            fam = [((a + 1, 1), 1), (CC, 1)]
            if order:
                fam = fam[::-1]
            cube = Cube(fam, "".join(SIGMA[c] for c in P) + "qy")
            h0, h1 = groups(cube, lab((a, 1), 1, P))
            assert h0 == {}, (a, order, P, h0)
            assert h1 == {-1: 2 if P == "yp" else 1}, (a, order, P, h1)
print("3. Hom^0(L_mu, sigma L_mu z) = 0 and Hom^1 is one class in bidegree (0,1) "
      "(two for the label yp), mu = g(a,1), a = 1, 2, both orders: ok")

# 4 ---------------------------------------------------------------------------------------
for a in (1, 2):
    for order in (0, 1):
        for P in ("p", "q", "yp", "zq"):
            fam = [(CC, 1), ((a, 1), 1)]
            if order:
                fam = fam[::-1]
            cube = Cube(fam, P + "qy")
            h0, h1 = groups(cube, lab((a + 1, 1), 1, "".join(SIGMA[c] for c in P)))
            want = 2 if P == "yp" else 1
            assert h0 == {} and set(h1) == {-1}, (a, order, P, h0, h1)
            assert h1[-1] == want * (2 if (a, order) == (2, 1) else 1), (a, order, P, h1)
print("4. bent form Hom(sigma L_mu, L_mu z): the same groups, except a = 2 in one order "
      "where the second page is twice as large: ok")

# 5 ---------------------------------------------------------------------------------------
# z over sigma L_mu, mu = g(1,1) with label p or yp; nu = S_2(g(1,1)) with label y or 1.
for (P, Q) in (("p", "y"), ("yp", "")):
    cube = Cube([(CC, 1), ((2, 1), 1)], "".join(SIGMA[c] for c in P) + "qy")
    rows = first_face(cube, lab((1, 1), 1, P), SLOPES, dmax=1 + max_contractible(cube),
                      verbose=False)
    top = [r for r in rows if r[0] is not None and r[1] == 4]
    assert [(repr(r[0]), r[2], r[3]) for r in top if r[0].weight(("ess", (1, 1))) == 2
            and repr(r[0]) == repr(lab((1, 1), 2, Q))] == [(repr(lab((1, 1), 2, Q)), 1, 0)]
    # bent form of the second face: source sigma L_nu, classes at sigma L_mu
    cube = Cube([((1, 1), 2), (CC, 1)], Q + "qy")
    rows = first_face(cube, lab((2, 1), 2, "".join(SIGMA[c] for c in Q)), SLOPES,
                      dmax=1 + max_contractible(cube), verbose=False)
    joint = [r for r in rows if r[0] is None]
    assert joint and all(r[2] == r[3] for r in joint), joint
print("5. chains (f, m), m in the top layer S_2(g(1,1)): first face zero, second face "
      "injective on all chains with the same target: ok")

# 6 ---------------------------------------------------------------------------------------
res = {}
for fam in ([((1, 2), 1), ((-1, 2), 1)], [((-1, 2), 1), ((1, 2), 1)]):
    cube = Cube(fam)
    r = analyse(cube, lab(CC, 4), [(0, 1), (1, 0)], dmax=2, verbose=False, rows=[-8, 8])
    res[fam[0][0]] = {h2 // 2: v[0] for h2, v in r.items()}
assert res[(1, 2)] == {-4: 0, 4: 0} and res[(-1, 2)] == {-4: 0, 4: 1}, res
print("6. S_4(c_C) is a subobject of g(-1,2) g(1,2), at height 4, and is not a subobject of "
      "g(1,2) g(-1,2), where it is the bottom layer: ok")

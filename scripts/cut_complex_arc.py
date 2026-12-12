#!/usr/bin/env python3
"""The cut complex of Proposition X:7.2 on the four-holed sphere, with the arc algebras
`H^n` at the four edges of the pillowcase.

This removes the restriction of `cut_complex.py` to two feet on each edge. The setting is
the same (see the docstring there and blueprint/spikes/X-cut-complex-unit-class.md): the
pillowcase is cut along its four edges into the front and the back face.

An `ArcStack(top, bottom)` computes `hom_D(w, L)` for a planar multicurve `w` (the list
`bottom`, on the lower level of the vertex balls) and a stack `L` of curves (the list
`top`, the first curve uppermost, with its cube of resolutions on the upper level). At an
edge the feet are bent onto the cut disk (X 4030-4033): the feet of `L` in their order
along the edge, then the feet of `w` in the reverse order. For a state `s` of the cube and
a crossingless matching `a_e` of the feet at each edge, `M_f(s)(a)` is the Khovanov space
of the unlink made of the strands of both levels in the front face and the arcs of the
matchings, and `M_b(s)(a)` the same for the back face. The cut complex is

    Tot over the cube of   M_f(s)  (x)^L_H  M_b(s),      H = (x)_e H^{n_e},

computed with the normalized bar resolution at each edge relative to the matching
idempotents: a chain is a state, for each edge a word `a_0 -x_1-> a_1 ... -x_r-> a_r` of
reduced basis vectors `x_i` of `a_{i-1} H a_i` (every basis vector except the identities),
a basis vector of `M_f(a_0)` and one of `M_b(a_r)`.

Degrees (X 4036-4046, with `q = delta - h`), for `n` crossings and `N` feet:

    j = |s| - n/2,   h = j - (total bar length),
    q = sum over face circles (-1 or +1) + N/2 + sum of deg(x_i) - j,

where a basis vector of `a H^n b` has degree `n` + sum over its circles (-1 or +1).

The multiplication of the arc algebras and their actions on the face spaces are computed by
surgeries with the Frobenius algebra `k[X]/(X^2)` (Khovanov's unsigned convention). All
arithmetic is over `F_p`.

Handedness (blueprint/spikes/X-trace-handedness.md). The state 0 of a crossing joins the
regions swept by turning the strand of the earlier curve of the list counterclockwise, and it
is the earlier state. Papers X and F put the oriented smoothing of a positive crossing last
(F 1272-1283). So for the orientation `(x, y)` of the pillowcase the first curve of a stack
is the lowest one for X, and the coefficient `hom(w, g o sigma w)` of the trace of `W_B`
(`g` above `sigma w`) is `ArcStack([sigma w, g], [w])`.

Composition. `sites` are saddle bands on one level; `site_map` is the chain map of a saddle
(precomposition on the lower level, postcomposition on the upper one), `TopState` the
inclusion of the last state of a cube, and `induced_rank` the rank of an induced map on
cohomology. `Primitives` solves `d k = v` on chains, and `massey_square` computes the
secondary product of a commuting square of two saddles against the classes of the top
layer (blueprint/spikes/X-page-node-relation.md).

Bands under a strand (blueprint/spikes/X-page-pants-support.md). A site with a fifth entry
`k` is a band that crosses the curve `k` of another layer once. With the band applied the
stack has two more crossings (the edges of the band with `k`), and `site_map` is the second
Reidemeister move followed by the saddle at the tip of the finger. `dot_map` is a dot,
`class_reps` and `relations` are linear algebra on classes.

Needs numpy: `uv run --no-project --with numpy python3 scripts/...`.
"""
import itertools
import os
import sys
from fractions import Fraction as Fr

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex import Curve, Peripheral, PUNCTURE, curve_crossings, floor_fr  # noqa: E402,F401

# ------------------------------------------------------------------ linear algebra mod p


def rank_mod(M, p):
    """Rank of an integer matrix modulo the prime p."""
    M = np.array(M, dtype=np.int64) % p
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        others = np.nonzero(M[r + 1:, c])[0] + r + 1
        if len(others):
            M[others] = (M[others] - np.outer(M[others, c], M[r])) % p
        r += 1
    return r


def sparse_rank(rows, p):
    """Rank modulo p of a list of sparse rows {column: value}."""
    piv = {}
    for row in sorted(rows, key=len):
        row = {c: v % p for c, v in row.items() if v % p}
        while row:
            c = min(row)
            pr = piv.get(c)
            if pr is None:
                iv = pow(row[c], p - 2, p)
                piv[c] = {x: v * iv % p for x, v in row.items()}
                break
            f = row[c]
            for x, v in pr.items():
                w = (row.get(x, 0) - f * v) % p
                if w:
                    row[x] = w
                else:
                    row.pop(x, None)
    return len(piv)


# ------------------------------------------------------------------ matchings and circles

_match = {}


def matchings(k):
    """Crossingless perfect matchings of range(k), as sorted tuples of pairs."""
    if k not in _match:
        def rec(pts):
            if not pts:
                return [()]
            out = []
            a = pts[0]
            for i in range(1, len(pts), 2):
                for left in rec(pts[1:i]):
                    for right in rec(pts[i + 1:]):
                        out.append(tuple(sorted(((a, pts[i]),) + left + right)))
            return out
        _match[k] = rec(list(range(k)))
    return _match[k]


def components(arcs):
    """Circles of a closed one-manifold given as {arc name: (point, point) or None}, as a
    list of frozensets of arc names sorted by their least name."""
    at = {}
    out = []
    for nm, ends in arcs.items():
        if ends is None:
            out.append(frozenset([nm]))
        else:
            for x in ends:
                at.setdefault(x, []).append(nm)
    seen = set()
    for nm, ends in arcs.items():
        if ends is None or nm in seen:
            continue
        comp = set()
        todo = [nm]
        while todo:
            x = todo.pop()
            if x in comp:
                continue
            comp.add(x)
            for pt in arcs[x]:
                assert len(at[pt]) == 2, (pt, at[pt])
                todo.extend(y for y in at[pt] if y not in comp)
        seen |= comp
        out.append(frozenset(comp))
    out.sort(key=min)
    return out


def frobenius(A, B, vec):
    """Transport a vector {labels: coefficient} from the circles A to the circles B, which
    differ by one saddle (one merge or one split)."""
    ib = {x: k for k, x in enumerate(B)}
    sa = set(A)
    ia = [k for k, x in enumerate(A) if x not in ib]
    nb = [k for k, x in enumerate(B) if x not in sa]
    assert (len(ia), len(nb)) in ((2, 1), (1, 2)), (len(ia), len(nb))
    keep = [(k, ib[x]) for k, x in enumerate(A) if x in ib]
    res = {}
    for lab, co in vec.items():
        out = [None] * len(B)
        for k, k2 in keep:
            out[k2] = lab[k]
        if len(ia) == 2:
            x = lab[ia[0]] + lab[ia[1]]
            if x > 1:
                continue
            out[nb[0]] = x
            t = tuple(out)
            res[t] = res.get(t, 0) + co
        else:
            pairs = ((1, 1),) if lab[ia[0]] == 1 else ((0, 1), (1, 0))
            for (x, y) in pairs:
                out[nb[0]], out[nb[1]] = x, y
                t = tuple(out)
                res[t] = res.get(t, 0) + co
    return res


def surger(arcs, vec, saddles):
    """Apply saddles (name, name, {new name: ends}) in turn. Returns (arcs, circles, vec)."""
    comps = components(arcs)
    for (n1, n2, new) in saddles:
        arcs = dict(arcs)
        del arcs[n1], arcs[n2]
        arcs.update(new)
        comps2 = components(arcs)
        vec = frobenius(comps, comps2, vec)
        comps = comps2
    return arcs, comps, vec


def relabel(comps, vec, rename, target):
    """Rewrite a vector on the circles `comps` on the circles `target`, matched through
    the renaming of arc names (None drops an arc)."""
    def key(c):
        return frozenset(x for x in map(rename, c) if x is not None)
    it = {c: k for k, c in enumerate(target)}
    perm = [it[key(c)] for c in comps]
    assert sorted(perm) == list(range(len(target)))
    res = {}
    for lab, co in vec.items():
        out = [None] * len(target)
        for k, k2 in enumerate(perm):
            out[k2] = lab[k]
        res[tuple(out)] = co
    return res


# ------------------------------------------------------------------ arc algebras

_letter = {}
_mult = {}


def letter_circles(a, b):
    """Circles of the diagram of a H b: arcs ("A", i, j) of a and ("B", i, j) of b."""
    if (a, b) not in _letter:
        arcs = {("A", i, j): (i, j) for (i, j) in a}
        arcs.update({("B", i, j): (i, j) for (i, j) in b})
        _letter[(a, b)] = (arcs, components(arcs))
    return _letter[(a, b)]


def multiply(a, b, c, x, y):
    """Product of the basis vectors x of a H b and y of b H c, as {labels: coefficient}."""
    key = (a, b, c, x, y)
    if key not in _mult:
        A1, C1 = letter_circles(a, b)
        A2, C2 = letter_circles(b, c)
        arcs = {}
        for nm, (i, j) in A1.items():
            arcs[nm if nm[0] == "A" else ("x", nm[1], nm[2])] = (("P", i), ("P", j))
        for nm, (i, j) in A2.items():
            arcs[nm if nm[0] == "B" else ("y", nm[1], nm[2])] = (("Q", i), ("Q", j))
        c1 = [frozenset(n if n[0] == "A" else ("x", n[1], n[2]) for n in cc) for cc in C1]
        c2 = [frozenset(n if n[0] == "B" else ("y", n[1], n[2]) for n in cc) for cc in C2]
        comps = components(arcs)
        lab = [None] * len(comps)
        for cc, v in list(zip(c1, x)) + list(zip(c2, y)):
            lab[comps.index(cc)] = v
        saddles = [(("x", i, j), ("y", i, j),
                    {("v", i): (("P", i), ("Q", i)), ("v", j): (("P", j), ("Q", j))})
                   for (i, j) in b]
        arcs, comps, vec = surger(arcs, {tuple(lab): 1}, saddles)
        _mult[key] = relabel(comps, vec, lambda n: None if n[0] == "v" else n,
                             letter_circles(a, c)[1])
    return _mult[key]


def letter_degree(a, x):
    return len(a) + sum(2 * v - 1 for v in x)


# ------------------------------------------------------------------ stacks


def fold(u):
    u = u - 2 * floor_fr(u / 2)
    return 2 - u if u > 1 else u


def foot_position(C, t, name):
    """Position along the edge of the foot of the curve C at the parameter t."""
    if isinstance(C, Peripheral):
        e = Fr(C.rank, 1000)
        c = C.corner[1] if name[0] == "V" else C.corner[0]
        return e if c % 2 == 0 else 1 - e
    x, y = C.point(t)
    return fold(y) if name[0] == "V" else fold(x)


def canonical(P):
    """The element of the group of the pillowcase (translations by 2 Z^2 and the central
    symmetry) taking the point P of the unfolded plane into [0,2) x [0,1), as a function
    of a point and a direction."""
    x, y = Fr(P[0]), Fr(P[1])
    wx, wy = 2 * floor_fr(x / 2), 2 * floor_fr(y / 2)
    flip = (y - wy) >= 1

    def g(Q, d=None):
        u, v = Fr(Q[0]) - wx, Fr(Q[1]) - wy
        if flip:
            u, v = 2 - u, 2 - v
            if d is not None:
                d = (-d[0], -d[1])
        return (u, v), d
    return g


def crosses(A, B, C, D):
    """Do the segments AB and CD cross at an interior point of both?"""
    def orient(P, Q, R):
        v = (Q[0] - P[0]) * (R[1] - P[1]) - (Q[1] - P[1]) * (R[0] - P[0])
        return (v > 0) - (v < 0)
    o1, o2, o3, o4 = orient(A, B, C), orient(A, B, D), orient(C, D, A), orient(C, D, B)
    return o1 * o2 < 0 and o3 * o4 < 0


def hits_circle(A, B, corner, rho, skip=(False, False)):
    """Does the segment AB meet the circle of radius rho at the corner, away from an end
    that lies on that circle (skip)?"""
    def d2(P):
        return (P[0] - corner[0]) ** 2 + (P[1] - corner[1]) ** 2
    r2 = rho * rho
    ia, ib = d2(A) < r2, d2(B) < r2
    if skip[0] or skip[1]:
        # an end is on the circle (just inside it): the band leaves it outwards, or
        # inwards to a nested circle, and cannot come back
        return False
    if ia != ib:
        return True
    if ia and ib:
        return False
    # both outside: compare the distance from the corner to the segment
    w = (B[0] - A[0], B[1] - A[1])
    t = ((corner[0] - A[0]) * w[0] + (corner[1] - A[1]) * w[1]) / (w[0] ** 2 + w[1] ** 2)
    t = max(Fr(0), min(Fr(1), t))
    return d2((A[0] + t * w[0], A[1] + t * w[1])) < r2


class ArcStack:
    def __init__(self, top, bottom=(), p=32003, sites=(), site_state=None):
        """`sites` is a list of saddle sites `(i, t_i, j, t_j)`: a band joining the curve
        `i` at the parameter `t_i` to the curve `j` at `t_j` (indices in `top + bottom`,
        both on the same level, possibly `i = j`, both points in one face, the band a
        straight segment that meets no other strand of that level and no other band). `site_state[c]` is 0 before the saddle and 1
        after it. Two stacks that differ in the state of one site have the same feet, arc
        algebras and words, and `site_map` is the chain map of the saddle between them."""
        self.p = p
        curves = list(top) + list(bottom)
        self.curves = curves
        ntop = len(top)
        self.ntop = ntop
        self.sites = list(sites)
        self.site_state = tuple(site_state) if site_state is not None else (0,) * len(sites)
        assert len(self.site_state) == len(self.sites)
        ev = {i: [(t, ("edge", nm)) for (t, nm) in C.edge_events()]
              for i, C in enumerate(curves)}
        self.under = {}
        for c, site in enumerate(self.sites):
            i, ti, j, tj = site[:4]
            assert (i < ntop) == (j < ntop), "a site joins two points of one level"
            assert (i, Fr(ti)) != (j, Fr(tj))
            ev[i].append((Fr(ti), ("site", c, 0)))
            ev[j].append((Fr(tj), ("site", c, 1)))
            if len(site) == 5:
                k = site[4]
                assert (k < ntop) == (i < ntop) and (k > max(i, j) or k < min(i, j))
                tk, first, sgn = self._under_crossing(i, Fr(ti), j, Fr(tj), k)
                tiny = Fr(1, 10 ** 15)
                ev[k].append((tk - tiny, ("ucr", c, first)))
                ev[k].append((tk + tiny, ("ucr", c, 1 - first)))
                self.under[c] = (k, sgn)
        cr = []
        for i in range(ntop):
            for j in range(i + 1, ntop):
                for (t1, t2, sg) in curve_crossings(curves[i], curves[j]):
                    c = len(cr)
                    cr.append((i, t1, j, t2, sg))
                    ev[i].append((t1, ("cr", c)))
                    ev[j].append((t2, ("cr", c)))
        for i in ev:
            ev[i].sort(key=lambda x: x[0])
            ts = [t for t, _ in ev[i]]
            assert ts and len(set(ts)) == len(ts), "non generic position"
        self.ev, self.cr = ev, cr
        # the two crossings of the edges of an applied band with the strand over (under) it
        self.vcr = [(c, e) for c in sorted(self.under) if self.site_state[c] for e in (0, 1)]
        self.n = len(cr) + len(self.vcr)
        assert self.n % 2 == 0
        self.face = {}
        for i, C in enumerate(curves):
            m = len(ev[i])
            for k in range(m):
                t0 = ev[i][k][0]
                t1 = ev[i][(k + 1) % m][0] + (1 if k == m - 1 else 0)
                x, y = C.point((t0 + t1) / 2)
                self.face[(i, k)] = (floor_fr(x) + floor_fr(y)) % 2
        feet = {}
        self.crpos = {}
        self.sitepos = {}
        self.upos = {}
        for i in ev:
            for k, (t, what) in enumerate(ev[i]):
                if what[0] == "edge":
                    pos = foot_position(curves[i], t, what[1])
                    feet.setdefault(what[1], []).append((0 if i < ntop else 1, pos, (i, k)))
                elif what[0] == "cr":
                    self.crpos[(what[1], i)] = k
                elif what[0] == "ucr":
                    self.upos[(what[1], what[2])] = k
                else:
                    self.sitepos[(what[1], what[2])] = k
        for c, (k, _) in self.under.items():
            u0, u1 = sorted((self.upos[(c, 0)], self.upos[(c, 1)]))
            assert u1 - u0 in (1, len(ev[k]) - 1), "an event between the edges of a band"
        # a line that passes between a puncture and a peripheral circle of its own level
        # crosses that circle: such a position is not a planar multicurve
        for nm, fs in feet.items():
            for lev in (0, 1):
                ps = [f for f in fs if f[0] == lev and isinstance(curves[f[2][0]], Peripheral)]
                for f in fs:
                    if f[0] != lev or isinstance(curves[f[2][0]], Peripheral):
                        continue
                    lo = max([g[1] for g in ps if g[1] < Fr(1, 2)], default=Fr(0))
                    hi = min([g[1] for g in ps if g[1] > Fr(1, 2)], default=Fr(1))
                    assert lo < f[1] < hi, "a line crosses a peripheral circle on " + nm
        self.edges = sorted(feet)
        self.point = {}          # foot (i, k) -> (edge index, index on the cut disk)
        self.nfeet = []
        for e, nm in enumerate(self.edges):
            up = sorted(f for f in feet[nm] if f[0] == 0)
            down = sorted((f for f in feet[nm] if f[0] == 1), reverse=True)
            assert len({f[1] for f in feet[nm]}) == len(feet[nm]), "feet collide on " + nm
            for idx, f in enumerate(up + down):
                self.point[f[2]] = (e, idx)
            assert len(feet[nm]) % 2 == 0, "odd number of feet on " + nm
            self.nfeet.append(len(feet[nm]))
        self.N = sum(self.nfeet)
        self.crface = []
        for c, (i, t1, j, t2, sg) in enumerate(cr):
            self.crface.append(self.face[(i, self.crpos[(c, i)])])
        self.match = [matchings(k) for k in self.nfeet]
        self._strands, self._mod, self._act, self._sad = {}, {}, {}, {}
        self._pathc, self._basis = {}, {}
        self.sitegeo = [self._site_geometry(c) for c in range(len(self.sites))]
        for (c, e) in self.vcr:
            self.crface.append(self.sitegeo[c][0])

    # -------------------------------------------------------------- saddle sites

    def _segments(self, i):
        """The straight pieces of the curve i in the canonical squares:
        (face, endpoint, endpoint), or (face, corner, radius) for a peripheral circle."""
        C = self.curves[i]
        if isinstance(C, Peripheral):
            cx, cy = C.corner
            return [("circle", (cx % 2, cy % 2), Fr(C.rank, 1000))]
        out = []
        m = len(self.ev[i])
        for k in range(m):
            t0 = self.ev[i][k][0]
            t1 = self.ev[i][(k + 1) % m][0] + (1 if k == m - 1 else 0)
            g = canonical(C.point((t0 + t1) / 2))
            out.append(("line", g(C.point(t0))[0], g(C.point(t1))[0]))
        return out

    def _site_point(self, i, t):
        """(face, position, direction) of the curve i at the parameter t, in the canonical
        square of its face (front [0,1] x [0,1], back [1,2] x [0,1])."""
        C = self.curves[i]
        if isinstance(C, Peripheral):
            # the point at the angle pi/4 + pi t, slightly inside the circle
            assert (4 * t) % 1 != 0 or t in (0, Fr(1, 2)), "a site at a foot"
            rho = Fr(C.rank, 1000) * Fr(7, 10)
            cx, cy = C.corner
            if t == 0:
                P, d = (cx + rho, cy + rho), (-1, 1)
            elif t == Fr(1, 2):
                P, d = (cx - rho, cy + rho), (-1, -1)
            else:
                import math
                phi = math.pi / 4 + math.pi * float(t)
                co = Fr(math.cos(phi)).limit_denominator(1000)
                si = Fr(math.sin(phi)).limit_denominator(1000)
                rr = Fr(C.rank, 1000) * Fr(99, 100)
                P, d = (cx + rr * co, cy + rr * si), (-si, co)
            g = canonical(P)
            return g(P, d)
        P = C.point(Fr(t))
        g = canonical(P)
        return g(P, C.v)

    def _under_crossing(self, i, ti, j, tj, k):
        """The band from the curve i at ti to the curve j at tj crosses the curve k once:
        (parameter on k, which edge of the band comes first along k, sign of
        det(band, k)). The edge 0 of the band is the one on the side of the curve i before
        ti. For a peripheral circle k one end of the band is inside it."""
        C = self.curves[k]
        (A, da), (B, _) = self._site_point(i, ti), self._site_point(j, tj)
        w = (B[0] - A[0], B[1] - A[1])
        dwa = da[0] * w[1] - da[1] * w[0]
        assert dwa != 0
        fa = floor_fr(A[0])
        if isinstance(C, Peripheral):
            # the quarter of the circle in the face of the band, around its middle point
            mids = [(t, self._site_point(k, t)) for t in (Fr(0), Fr(1, 2))]
            (tm, (M, dm)), = [x for x in mids if floor_fr(x[1][0][0]) == fa]
            rho = Fr(C.rank, 1000)
            cen = min(((cx, cy) for cx in (fa, fa + 1) for cy in (0, 1)),
                      key=lambda c: (M[0] - c[0]) ** 2 + (M[1] - c[1]) ** 2)
            assert hits_circle(A, B, cen, rho) and (
                ((A[0] - cen[0]) ** 2 + (A[1] - cen[1]) ** 2 < rho * rho)
                != ((B[0] - cen[0]) ** 2 + (B[1] - cen[1]) ** 2 < rho * rho)), \
                "the band does not cross the circle %d exactly once" % k
            import math
            ax, ay = float(A[0] - cen[0]), float(A[1] - cen[1])
            wx, wy = float(w[0]), float(w[1])
            qa, qb, qc = wx * wx + wy * wy, 2 * (ax * wx + ay * wy), ax * ax + ay * ay - float(rho) ** 2
            disc = math.sqrt(qb * qb - 4 * qa * qc)
            s, = [x for x in ((-qb - disc) / (2 * qa), (-qb + disc) / (2 * qa)) if 0 < x < 1]
            X = (ax + s * wx, ay + s * wy)                 # relative to the centre
            mx, my = float(M[0] - cen[0]), float(M[1] - cen[1])
            ang = math.atan2(mx * X[1] - my * X[0], mx * X[0] + my * X[1])
            u = (-X[1], X[0])                               # counterclockwise tangent
            if u[0] * dm[0] + u[1] * dm[1] < 0:
                u, ang = (-u[0], -u[1]), -ang
            den = u[0] * wy - u[1] * wx
            tk = (tm + Fr(ang / math.pi).limit_denominator(10 ** 12)) % 1
            return (tk, 0 if (dwa > 0) == (den > 0) else 1,
                    1 if (wx * u[1] - wy * u[0]) > 0 else -1)
        ts = sorted(t for t, _ in C.edge_events())
        found = []
        for n in range(len(ts)):
            t0 = ts[n]
            t1 = ts[(n + 1) % len(ts)] + (1 if n == len(ts) - 1 else 0)
            g = canonical(C.point((t0 + t1) / 2))
            P0, P1 = g(C.point(t0))[0], g(C.point(t1))[0]
            if not crosses(A, B, P0, P1):
                continue
            u = (P1[0] - P0[0], P1[1] - P0[1])
            den = u[0] * w[1] - u[1] * w[0]
            fr = ((A[0] - P0[0]) * w[1] - (A[1] - P0[1]) * w[0]) / den
            assert 0 < fr < 1
            # the edge 0 is displaced by -da: it meets k at the parameter -(da x w)/(u x w)
            found.append(((t0 + fr * (t1 - t0)) % 1, 0 if (dwa > 0) == (den > 0) else 1,
                          1 if (w[0] * u[1] - w[1] * u[0]) > 0 else -1))
        assert len(found) == 1, "the band does not cross the line %d exactly once" % k
        return found[0]

    def _site_geometry(self, c):
        """Checks the band of the site c and returns (face, a_in joins b_in)."""
        i, ti, j, tj = self.sites[c][:4]
        kk = self.sites[c][4] if len(self.sites[c]) == 5 else None
        (A, da), (B, db) = self._site_point(i, Fr(ti)), self._site_point(j, Fr(tj))
        fa, fb = floor_fr(A[0]), floor_fr(B[0])
        assert fa == fb, "the two ends of a site lie in different faces"
        level = range(self.ntop) if i < self.ntop else range(self.ntop, len(self.curves))
        for k in level:
            for seg in self._segments(k):
                if seg[0] == "circle":
                    if k == kk:
                        continue
                    for corner in {(seg[1][0], seg[1][1]), (2 - seg[1][0], seg[1][1])}:
                        if corner[0] not in (fa, fa + 1):
                            continue
                        if hits_circle(A, B, corner, seg[2], skip=(k == i, k == j)):
                            raise AssertionError("the band of site %d meets curve %d" % (c, k))
                elif k != kk:
                    if crosses(A, B, seg[1], seg[2]):
                        raise AssertionError("the band of site %d meets curve %d" % (c, k))
        for c2 in range(c):
            i2, ti2, j2, tj2 = self.sites[c2][:4]
            (A2, _), (B2, _) = self._site_point(i2, Fr(ti2)), self._site_point(j2, Fr(tj2))
            if floor_fr(A2[0]) == fa and (i2 < self.ntop) == (i < self.ntop):
                assert not crosses(A, B, A2, B2), "two bands cross"
        w = (B[0] - A[0], B[1] - A[1])
        sa = w[0] * da[1] - w[1] * da[0]
        sb = w[0] * db[1] - w[1] * db[0]
        assert sa != 0 and sb != 0, "a band tangent to its curve"
        return fa, (sa > 0) == (sb > 0)

    # -------------------------------------------------------------- faces

    def _before(self, i, k):
        return (i, (k - 1) % len(self.ev[i]))

    def bits(self, face, st):
        return tuple(b for c, b in enumerate(st) if self.crface[c] == face)

    def strands(self, face, st):
        """{arc name: (ends or None, frozenset of segments)} for the strands of the face."""
        key = (face, self.bits(face, st))
        if key in self._strands:
            return self._strands[key]
        parent = {s: s for s, f in self.face.items() if f == face}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for c, (i, t1, j, t2, sg) in enumerate(self.cr):
            if self.crface[c] != face:
                continue
            ki, kj = self.crpos[(c, i)], self.crpos[(c, j)]
            o_in, o_out = self._before(i, ki), (i, ki)
            u_in, u_out = self._before(j, kj), (j, kj)
            if (sg > 0) == (st[c] == 0):
                pairs = ((u_out, o_in), (u_in, o_out))
            else:
                pairs = ((o_out, u_out), (o_in, u_in))
            for x, y in pairs:
                parent[find(x)] = find(y)
        for c, site in enumerate(self.sites):
            i, ti, j, tj = site[:4]
            ki, kj = self.sitepos[(c, 0)], self.sitepos[(c, 1)]
            a_in, a_out = self._before(i, ki), (i, ki)
            b_in, b_out = self._before(j, kj), (j, kj)
            if self.face[a_in] != face:
                continue
            assert self.sitegeo[c][0] == face
            if c in self.under:
                k = self.under[c][0]
                if self.site_state[c] == 0:
                    pairs = ((a_in, a_out), (b_in, b_out)) + tuple(
                        (self._before(k, self.upos[(c, e)]), (k, self.upos[(c, e)]))
                        for e in (0, 1))
                else:
                    pairs = ()
                    same = self.sitegeo[c][1]
                    for e in (0, 1):
                        v = len(self.cr) + self.vcr.index((c, e))
                        if e == 0:
                            s_a, s_b = a_in, (b_in if same else b_out)
                        else:
                            s_a, s_b = a_out, (b_out if same else b_in)
                        ku = self.upos[(c, e)]
                        k_in, k_out = self._before(k, ku), (k, ku)
                        sg = self.under[c][1]
                        if max(i, j) < k:
                            o_in, o_out, u_in, u_out = s_a, s_b, k_in, k_out
                        else:
                            o_in, o_out, u_in, u_out, sg = k_in, k_out, s_a, s_b, -sg
                        if (sg > 0) == (st[v] == 0):
                            pairs += ((u_out, o_in), (u_in, o_out))
                        else:
                            pairs += ((o_out, u_out), (o_in, u_in))
            elif self.site_state[c] == 0:
                pairs = ((a_in, a_out), (b_in, b_out))
            elif self.sitegeo[c][1]:
                pairs = ((a_in, b_in), (a_out, b_out))
            else:
                pairs = ((a_in, b_out), (a_out, b_in))
            for x, y in pairs:
                parent[find(x)] = find(y)
        cl = {}
        for s in parent:
            cl.setdefault(find(s), set()).add(s)
        ends = {}
        for (i, k), pt in self.point.items():
            a, b = self._before(i, k), (i, k)
            s = a if self.face[a] == face else b
            assert self.face[s] == face and self.face[a] != self.face[b]
            ends.setdefault(find(s), []).append(("P",) + pt)
        out = {}
        for r, segs in cl.items():
            if r in ends:
                assert len(ends[r]) == 2
                p1, p2 = sorted(ends[r])
                out[("F", p1, p2)] = ((p1, p2), frozenset(segs))
            else:
                out[("L", min(segs))] = (None, frozenset(segs))
        self._strands[key] = out
        return out

    def module(self, face, st, a):
        """(arcs, circles, keys) of the face with the matchings a (indices, one per edge).
        The key of a circle is its set of segments and matching arcs."""
        key = (face, self.bits(face, st), a)
        if key in self._mod:
            return self._mod[key]
        S = self.strands(face, st)
        arcs = {nm: v[0] for nm, v in S.items()}
        for e, ai in enumerate(a):
            for (i, j) in self.match[e][ai]:
                arcs[("M", e, i, j)] = (("P", e, i), ("P", e, j))
        comps = components(arcs)
        keys = []
        for c in comps:
            segs = frozenset().union(*[S[n][1] for n in c if n[0] in "FL"])
            keys.append((segs, frozenset(n for n in c if n[0] == "M")))
        self._mod[key] = (arcs, comps, keys)
        return self._mod[key]

    def act(self, face, st, a, e, other, x, lab):
        """Action of a letter at the edge e on the basis vector lab of the face space with
        matchings a. For the front face the letter x lies in a_e H other and the result is
        in the space with a_e replaced by other. For the back face x lies in other H a_e."""
        key = (face, self.bits(face, st), a, e, other, x, lab)
        if key in self._act:
            return self._act[key]
        arcs, comps, _ = self.module(face, st, a)
        ma, mo = self.match[e][a[e]], self.match[e][other]
        if face == 0:
            L, LC = letter_circles(ma, mo)
            glue, keepl = "A", "B"
        else:
            L, LC = letter_circles(mo, ma)
            glue, keepl = "B", "A"
        arcs = dict(arcs)
        for nm, (i, j) in L.items():
            arcs[nm] = (("Q", i), ("Q", j))
        allc = components(arcs)
        v = [None] * len(allc)
        for cc, val in list(zip(comps, lab)) + list(zip(LC, x)):
            v[allc.index(cc)] = val
        saddles = [(("M", e, i, j), (glue, i, j),
                    {("v", i): (("P", e, i), ("Q", i)), ("v", j): (("P", e, j), ("Q", j))})
                   for (i, j) in ma]
        arcs, allc, vec = surger(arcs, {tuple(v): 1}, saddles)
        a2 = a[:e] + (other,) + a[e + 1:]

        def rename(n):
            if n[0] == "v":
                return None
            if n[0] == keepl:
                return ("M", e, n[1], n[2])
            return n
        res = relabel(allc, vec, rename, self.module(face, st, a2)[1])
        self._act[key] = res
        return res

    def saddle(self, face, st, c, a, lab):
        key = (face, self.bits(face, st), c, a, lab)
        if key in self._sad:
            return self._sad[key]
        st2 = st[:c] + (1,) + st[c + 1:]
        A = self.module(face, st, a)[2]
        B = self.module(face, st2, a)[2]
        res = frobenius(A, B, {lab: 1})
        self._sad[key] = res
        return res

    # -------------------------------------------------------------- the complex

    def degree(self, ch):
        st, words, fl, bl = ch
        j = sum(st) - self.n // 2
        R = sum(len(w[1]) for w in words)
        q = sum(2 * v - 1 for v in fl + bl) + self.N // 2 - j
        for e, (seq, xs) in enumerate(words):
            for x in xs:
                q += self.nfeet[e] // 2 + sum(2 * v - 1 for v in x)
        return j - R, q

    def _paths(self, e, r, start, end, budget):
        """Words a_0 ... a_r of matchings at the edge e from start to end whose letters can
        have total degree at most budget: (sequence, circles of the letters, minimal
        degree with all labels 1). A letter between different matchings has degree at
        least 1, a reduced letter from a matching to itself at least 2."""
        key = (e, r, start, end, budget)
        if key in self._pathc:
            return self._pathc[key]
        M = self.match[e]
        n = self.nfeet[e] // 2
        if r == 0:
            res = [((start,), (), 0)] if start == end else []
        else:
            res = []
            for mid in range(len(M)):
                c = len(letter_circles(M[mid], M[end])[1])
                cost = n - c
                eff = 2 if mid == end else cost
                if eff + (r - 1) > budget:
                    continue
                for (seq, cs, deg) in self._paths(e, r - 1, start, mid, budget - eff):
                    res.append((seq + (end,), cs + (c,), deg + cost))
        self._pathc[key] = res
        return res

    def basis(self, h, q):
        key = (h, q)
        if key in self._basis:
            return self._basis[key]
        out = []
        ne = len(self.edges)
        allm = list(itertools.product(*[range(len(m)) for m in self.match]))
        for st in itertools.product((0, 1), repeat=self.n):
            j = sum(st) - self.n // 2
            R = j - h
            if R < 0:
                continue
            fr = [(a, len(self.module(0, st, a)[1])) for a in allm]
            bk = sorted(((a, len(self.module(1, st, a)[1])) for a in allm),
                        key=lambda x: -x[1])
            base = q + j - self.N // 2
            rvecs = [r for r in itertools.product(range(R + 1), repeat=ne) if sum(r) == R]
            for a0, nf in fr:
                for a1, nb in bk:
                    slack = base + nf + nb     # degree of the letters above all labels 1
                    if slack < R:
                        break
                    for r in rvecs:
                        if any(r[e] == 0 and a0[e] != a1[e] for e in range(ne)):
                            continue
                        per = [self._paths(e, r[e], a0[e], a1[e], slack - (R - r[e]))
                               for e in range(ne)]
                        if not all(per):
                            continue
                        for combo in itertools.product(*per):
                            deg = sum(c[2] for c in combo)
                            if deg > slack or (slack - deg) % 2:
                                continue
                            k = (slack - deg) // 2
                            lets = [(c, seq[i] == seq[i + 1]) for (seq, cs, _) in combo
                                    for i, c in enumerate(cs)]
                            sizes = [nf, nb] + [c for (c, _) in lets]
                            tot = sum(sizes)
                            if k > tot:
                                continue
                            for dots in itertools.combinations(range(tot), k):
                                flat = [0] * tot
                                for x in dots:
                                    flat[x] = 1
                                parts, o = [], 0
                                for sz in sizes:
                                    parts.append(tuple(flat[o:o + sz]))
                                    o += sz
                                if any(same and not any(parts[2 + i])
                                       for i, (_, same) in enumerate(lets)):
                                    continue
                                words, o = [], 2
                                for e in range(ne):
                                    words.append((combo[e][0], tuple(parts[o:o + r[e]])))
                                    o += r[e]
                                out.append((st, tuple(words), parts[0], parts[1]))
        self._basis[key] = out
        return out

    def d(self, ch):
        st, words, fl, bl = ch
        out = {}

        def add(k, v):
            out[k] = out.get(k, 0) + v

        a0 = tuple(w[0][0] for w in words)
        a1 = tuple(w[0][-1] for w in words)
        # cube
        for c in range(self.n):
            if st[c]:
                continue
            sign = -1 if sum(st[:c]) % 2 else 1
            st2 = st[:c] + (1,) + st[c + 1:]
            if self.crface[c] == 0:
                for l2, co in self.saddle(0, st, c, a0, fl).items():
                    add((st2, words, l2, bl), sign * co)
            else:
                for l2, co in self.saddle(1, st, c, a1, bl).items():
                    add((st2, words, fl, l2), sign * co)
        # bars
        s0 = -1 if sum(st) % 2 else 1
        pre = 0
        for e, (seq, xs) in enumerate(words):
            r = len(xs)
            sign = s0 * (-1 if pre % 2 else 1)
            pre += r
            if r == 0:
                continue
            M = self.match[e]

            def put(w):
                return words[:e] + (w,) + words[e + 1:]
            # first letter acts on the front face
            for l2, co in self.act(0, st, a0, e, seq[1], xs[0], fl).items():
                add((st, put((seq[1:], xs[1:])), l2, bl), sign * co)
            # inner products
            for i in range(1, r):
                sg = sign * (-1 if i % 2 else 1)
                prod = multiply(M[seq[i - 1]], M[seq[i]], M[seq[i + 1]], xs[i - 1], xs[i])
                for x2, co in prod.items():
                    if seq[i - 1] == seq[i + 1] and not any(x2):
                        continue            # an identity: zero in the normalized bar
                    add((st, put((seq[:i] + seq[i + 1:], xs[:i - 1] + (x2,) + xs[i + 1:])),
                         fl, bl), sg * co)
            # last letter acts on the back face
            sg = sign * (-1 if r % 2 else 1)
            for l2, co in self.act(1, st, a1, e, seq[-2], xs[-1], bl).items():
                add((st, put((seq[:-1], xs[:-1])), fl, l2), sg * co)
        return {k: v for k, v in out.items() if v % self.p}

    def rows(self, h, q):
        """The differential out of (h, q): sparse rows {column: value} and the number of
        columns."""
        src, tgt = self.basis(h, q), self.basis(h + 1, q)
        idx = {ch: k for k, ch in enumerate(tgt)}
        out = []
        for ch in src:
            out.append({idx[k]: v % self.p for k, v in self.d(ch).items()})
        return out, len(tgt)

    def check_square(self, h, q):
        idx = {}
        for ch in self.basis(h, q):
            acc = {}
            for k, v in self.d(ch).items():
                for k2, v2 in self.d(k).items():
                    acc[k2] = acc.get(k2, 0) + v * v2
            assert all(v % self.p == 0 for v in acc.values()), ch
        return idx

    def homology(self, h, q):
        A, n = self.rows(h - 1, q)
        B, m = self.rows(h, q)
        assert n == len(B)
        return n - sparse_rank(B, self.p) - sparse_rank(A, self.p)

    def table(self, hs, qs, dmax=None):
        """Dimensions of H^{h,q} in the window, restricted to delta = h + q <= dmax."""
        out = {}
        for h in hs:
            for q in qs:
                if dmax is not None and h + q > dmax:
                    continue
                d = self.homology(h, q)
                if d:
                    out[(h, q)] = d
        return out


# ------------------------------------------------------------------ chain maps


def site_map(S0, S1):
    """The chain map of the saddle between two stacks that differ in the state of exactly
    one site: a function from a chain of S0 to a sparse vector of chains of S1. It has
    bidegree (0, 1).

    For a band that passes under (over) a strand `k` the stack with the band has two more
    crossings, and the map is the second Reidemeister move followed by the saddle at the
    tip of the finger. On states: the two states of the new crossings of mixed type are
    the diagram without the band with `k` joined to one of the two curves of the band.
    Into the band the map is the sum of the two saddles; out of it, their difference on
    the mixed states and zero on the other two. The sign `(-1)^(bar length + later bits)`
    makes it commute with the differentials."""
    diff = [c for c in range(len(S0.sites)) if S0.site_state[c] != S1.site_state[c]]
    assert len(diff) == 1 and S0.sites == S1.sites
    c = diff[0]
    face = S0.sitegeo[c][0]
    if c in S0.under:
        on = S1 if S1.site_state[c] else S0
        pos = len(on.cr) + on.vcr.index((c, 0))
        # the piece of k between the two edges of the band changes circles: forget it
        k = S0.under[c][0]
        u0, u1 = sorted((S0.upos[(c, 0)], S0.upos[(c, 1)]))
        assert u1 - u0 in (1, len(S0.ev[k]) - 1), "an event between the edges of a band"
        mid = (k, u0 if u1 - u0 == 1 else u1)

        def strip(keys):
            return [(segs - {mid}, ms) for (segs, ms) in keys]

        def U(ch):
            st, words, fl, bl = ch
            a = (tuple(w[0][0] for w in words) if face == 0
                 else tuple(w[0][-1] for w in words))
            lab = fl if face == 0 else bl
            R = sum(len(w[1]) for w in words)
            out = {}
            if on is S1:
                sgn = -1 if (R + sum(st[pos:])) % 2 else 1
                todo = [(st[:pos] + b + st[pos:], sgn) for b in ((1, 0), (0, 1))]
            else:
                b = st[pos:pos + 2]
                if b not in ((1, 0), (0, 1)):
                    return out
                sgn = -1 if (R + sum(st[pos + 2:])) % 2 else 1
                todo = [(st[:pos] + st[pos + 2:], sgn if b == (1, 0) else -sgn)]
            A = strip(S0.module(face, st, a)[2])
            for st2, eps in todo:
                B = strip(S1.module(face, st2, a)[2])
                for l2, co in frobenius(A, B, {lab: 1}).items():
                    key = (st2, words, l2, bl) if face == 0 else (st2, words, fl, l2)
                    out[key] = out.get(key, 0) + eps * co
            return out
        return U

    def F(ch):
        st, words, fl, bl = ch
        a = tuple(w[0][0] for w in words) if face == 0 else tuple(w[0][-1] for w in words)
        A = S0.module(face, st, a)[2]
        B = S1.module(face, st, a)[2]
        res = frobenius(A, B, {(fl if face == 0 else bl): 1})
        if face == 0:
            return {(st, words, l2, bl): co for l2, co in res.items()}
        return {(st, words, fl, l2): co for l2, co in res.items()}
    return F


def dot_map(S, seg):
    """The chain map of a dot on the piece `seg = (curve, index)` of a curve of the stack
    S: multiplication by X on the circle through it. Bidegree (0, 2)."""
    face = S.face[seg]

    def F(ch):
        st, words, fl, bl = ch
        a = tuple(w[0][0] for w in words) if face == 0 else tuple(w[0][-1] for w in words)
        keys = S.module(face, st, a)[2]
        n, = [n for n, (segs, _) in enumerate(keys) if seg in segs]
        lab = fl if face == 0 else bl
        if lab[n]:
            return {}
        lab = lab[:n] + (1,) + lab[n + 1:]
        return {((st, words, lab, bl) if face == 0 else (st, words, fl, lab)): 1}
    return F


def is_chain_map(S0, S1, F, degrees, dq=1):
    """Does F d = d F hold on the chains of S0 in the given bidegrees?"""
    p = S0.p
    for (h, q) in degrees:
        for ch in S0.basis(h, q):
            x = apply_map(F, {k: v % p for k, v in S0.d(ch).items()}, p)
            y = apply_map(S1.d, {k: v % p for k, v in F(ch).items() if v % p}, p)
            if x != y:
                return False
    return True


class TopState:
    """The subcomplex of a stack on the state in which every crossing has the later
    smoothing, in the degrees of the stack."""

    def __init__(self, S):
        self.S, self.p = S, S.p

    def basis(self, h, q):
        return [ch for ch in self.S.basis(h, q) if all(ch[0])]

    def d(self, ch):
        return self.S.d(ch)


def _rows(S, h, q):
    tgt = S.basis(h + 1, q)
    idx = {ch: k for k, ch in enumerate(tgt)}
    return [{idx[k]: v % S.p for k, v in S.d(ch).items()} for ch in S.basis(h, q)], len(tgt)


def cohomology(S, h, q):
    A, n = _rows(S, h - 1, q)
    B, _ = _rows(S, h, q)
    return n - sparse_rank(A, S.p) - sparse_rank(B, S.p)


def induced_rank(S0, S1, F, h, q, dq=0, check=True):
    """Rank of the map H^{h,q}(S0) -> H^{h,q+dq}(S1) induced by the chain map F (a function
    from chains of S0 to sparse vectors of chains of S1). With `check`, F d = d F is
    asserted on the chains of degree (h, q) and (h - 1, q)."""
    p = S0.p
    src = S0.basis(h, q)
    t0 = S0.basis(h + 1, q)
    t1 = S1.basis(h, q + dq)
    i0 = {ch: k for k, ch in enumerate(t0)}
    i1 = {ch: k + len(t0) for k, ch in enumerate(t1)}

    def apply(vec, f):
        out = {}
        for ch, co in vec.items():
            for k, v in f(ch).items():
                out[k] = (out.get(k, 0) + co * v) % p
        return {k: v for k, v in out.items() if v}

    if check:
        for ch in src + S0.basis(h - 1, q):
            x = apply({k: v % p for k, v in S0.d(ch).items()}, F)
            y = apply({k: v % p for k, v in F(ch).items()}, S1.d)
            assert x == y, "not a chain map"
    rows = []
    for ch in src:
        r = {i0[k]: v % p for k, v in S0.d(ch).items()}
        for k, v in F(ch).items():
            r[i1[k]] = v % p
        rows.append(r)
    d0 = sparse_rank([{i0[k]: v % p for k, v in S0.d(ch).items()} for ch in src], p)
    low = [{i1[k]: v % p for k, v in S1.d(ch).items()} for ch in S1.basis(h - 1, q + dq)]
    d1 = sparse_rank(low, p)
    return sparse_rank(rows + low, p) - d0 - d1


def find_site(top, bottom, i, j, others=(), under=None, nth=0):
    """A site joining the curves i and j (indices in top + bottom): the first pair of
    parameters, among the midpoints of the pieces of the curves between their feet and
    the two free points of a peripheral circle, whose band is admissible. `others` are
    sites already chosen. With `under = k` the band crosses the curve k once (under or
    over it, according to the order of the stack); `nth` skips admissible bands."""
    curves = list(top) + list(bottom)

    def params(C):
        if isinstance(C, Peripheral):
            return [Fr(0), Fr(1, 2), Fr(1, 8), Fr(7, 8), Fr(3, 8), Fr(5, 8)]
        ts = sorted(t for t, _ in C.edge_events())
        out = []
        for k in range(len(ts)):
            t1 = ts[(k + 1) % len(ts)] + (1 if k == len(ts) - 1 else 0)
            for f in (Fr(1, 2), Fr(1, 3), Fr(2, 3), Fr(1, 5), Fr(4, 5)):
                out.append((ts[k] + f * (t1 - ts[k])) % 1)
        for k in range(len(ts)):
            t1 = ts[(k + 1) % len(ts)] + (1 if k == len(ts) - 1 else 0)
            for f in (Fr(2, 5), Fr(3, 5), Fr(2, 7), Fr(5, 7), Fr(3, 11), Fr(8, 11)):
                out.append((ts[k] + f * (t1 - ts[k])) % 1)
        return out
    for ti in params(curves[i]):
        for tj in params(curves[j]):
            if i == j and ti >= tj:
                continue
            site = (i, ti, j, tj) if under is None else (i, ti, j, tj, under)
            try:
                ArcStack(top, bottom, sites=list(others) + [site])
            except AssertionError:
                continue
            if nth:
                nth -= 1
                continue
            return site
    raise ValueError("no admissible band between the curves %d and %d" % (i, j))


# ------------------------------------------------------------------ chains and primitives


def add_to(a, b, c, p):
    """a += c b for sparse vectors modulo p."""
    for k, v in b.items():
        w = (a.get(k, 0) + c * v) % p
        if w:
            a[k] = w
        else:
            a.pop(k, None)


def apply_map(f, vec, p):
    """The image of a sparse vector of chains under a function from chains to sparse
    vectors (a differential `S.d` or a `site_map`)."""
    out = {}
    for ch, co in vec.items():
        add_to(out, f(ch), co, p)
    return out


class Primitives:
    """An echelon form of the differential `S(h, q) -> S(h + 1, q)` that remembers the
    combinations: `solve(v)` returns a chain `k` of degree `(h, q)` with `d k = v`, or
    `None` if `v` is not a coboundary."""

    def __init__(self, S, h, q):
        self.p = S.p
        self.piv = {}
        self.kernel = []          # a basis of the cocycles of degree (h, q)
        for b in S.basis(h, q):
            row, comb = self._reduce({k: v % S.p for k, v in S.d(b).items() if v % S.p},
                                     {b: 1})
            if row:
                c = next(iter(row))
                iv = pow(row[c], S.p - 2, S.p)
                self.piv[c] = ({k: v * iv % S.p for k, v in row.items()},
                               {k: v * iv % S.p for k, v in comb.items()})
            else:
                self.kernel.append(comb)

    def _reduce(self, row, comb):
        # a pivot row contains no earlier pivot column, so this terminates
        while True:
            c = next((c for c in row if c in self.piv), None)
            if c is None:
                return row, comb
            f = row[c]
            add_to(row, self.piv[c][0], -f, self.p)
            add_to(comb, self.piv[c][1], -f, self.p)

    def residue(self, v):
        """The normal form of `v` modulo the coboundaries: it vanishes exactly when `v` is
        a coboundary, and it is linear in `v`."""
        return self._reduce({k: x % self.p for k, x in v.items() if x % self.p}, {})[0]

    def solve(self, v):
        row, comb = self._reduce({k: x % self.p for k, x in v.items() if x % self.p}, {})
        if row:
            return None
        return {k: (-x) % self.p for k, x in comb.items()}


def relations(vectors, p):
    """A basis of the linear relations among sparse vectors modulo p: lists of
    coefficients c with sum c_i v_i = 0."""
    piv, out = {}, []
    for n, v in enumerate(vectors):
        row = {k: x % p for k, x in v.items() if x % p}
        comb = {n: 1}
        while True:
            c = next((c for c in row if c in piv), None)
            if c is None:
                break
            f = row[c]
            add_to(row, piv[c][0], -f, p)
            add_to(comb, piv[c][1], -f, p)
        if row:
            c = next(iter(row))
            iv = pow(row[c], p - 2, p)
            piv[c] = ({k: x * iv % p for k, x in row.items()},
                      {k: x * iv % p for k, x in comb.items()})
        else:
            out.append([comb.get(i, 0) for i in range(len(vectors))])
    return out


def signed(c, p):
    """Coefficients modulo p as integers of least absolute value."""
    return [x - p if x > p // 2 else x for x in c]


def class_reps(S, h, q):
    """Cocycles of degree (h, q) whose classes are a basis of the cohomology."""
    below = Primitives(S, h - 1, q)
    out, res = [], []
    for z in Primitives(S, h, q).kernel:
        r = below.residue(z)
        if r and sparse_rank(res + [r], S.p) > len(res):
            res.append(r)
            out.append(z)
    return out


def massey_square(top, bottom, sites, start, p=32003):
    """The secondary products of a commuting square of two saddle sites on the lower level.

    The four states of the two sites are labels `w_2` (the state `start`), `w_1`, `w_1'`
    (one site changed) and `w_0` (both changed), with saddles `f_2 : w_1 -> w_2`,
    `f_1 : w_0 -> w_1` and `f_2'`, `f_1'` on the other side, and `f_2 f_1 = f_2' f_1'` on
    chains. Let `m` be a class in `H^{(j,-j)} hom(w_2, L)` for the stack `L = top` with `j`
    half its number of crossings (an inclusion of the top layer), and suppose
    `H^{(j,1-j)} hom(w_1, L) = H^{(j,1-j)} hom(w_1', L) = 0`. Then `m f_2 = d k`,
    `m f_2' = d k'`, and

        rho(m) = k f_1 - k' f_1'   in   hom(w_0, L)^{(j-1, 2-j)}

    is a cocycle, well defined in cohomology when `H^{(j-1,1-j)} hom(w_1, L)` and
    `H^{(j-1,1-j)} hom(w_1', L)` vanish (asserted). In the Hochschild complex of the trace
    it is the component at `w_0` of the differential of
    `(f_1 | f_2 | m) - (f_1' | f_2' | m)` corrected by `(f_1 | k) - (f_1' | k')`.
    Returns `(dim H^{(j,-j)} hom(w_2, L), dim H^{(j-1,2-j)} hom(w_0, L), rank of rho)`."""
    opp = tuple(1 - x for x in start)
    sa, sb = (opp[0], start[1]), (start[0], opp[1])
    S2, Sa, Sb, S0 = (ArcStack(top, bottom, p, sites=sites, site_state=st)
                      for st in (start, sa, sb, opp))
    j = S2.n // 2
    for S in (Sa, Sb):
        assert S.homology(j, 1 - j) == 0 and S.homology(j - 1, 1 - j) == 0
    Fa, Fb = site_map(S2, Sa), site_map(S2, Sb)
    Ga, Gb = site_map(Sa, S0), site_map(Sb, S0)
    bound = Primitives(S2, j - 1, -j)
    pa, pb = Primitives(Sa, j - 1, 1 - j), Primitives(Sb, j - 1, 1 - j)
    p0 = Primitives(S0, j - 2, 2 - j)
    classes, rhos = [], []
    for b in S2.basis(j, -j):
        assert not S2.d(b)              # the top degree of the cube
        res = bound.residue({b: 1})
        if not res or sparse_rank(classes + [res], p) == len(classes):
            continue
        classes.append(res)
        m = {b: 1}
        v, v2 = apply_map(Fa, m, p), apply_map(Fb, m, p)
        k, k2 = pa.solve(v), pb.solve(v2)
        assert k is not None and k2 is not None
        assert apply_map(Sa.d, k, p) == v and apply_map(Sb.d, k2, p) == v2
        assert apply_map(Ga, v, p) == apply_map(Gb, v2, p), "the saddles do not commute"
        rho = apply_map(Ga, k, p)
        add_to(rho, apply_map(Gb, k2, p), -1, p)
        assert not apply_map(S0.d, rho, p)
        rhos.append(p0.residue(rho))
    assert len(classes) == S2.homology(j, -j)
    return len(classes), S0.homology(j - 1, 2 - j), sparse_rank(rhos, p)

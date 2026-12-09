#!/usr/bin/env python3
"""The cut complex of Proposition X:7.2 on the four-holed sphere, for stacks with at most
two feet on each edge of the pillowcase.

The four-holed sphere `F` is the pillowcase: two unit squares (front and back) glued along
their four edges `V0, V1, H0, H1`, with the punctures at the corners. The spine dual to this
decomposition has two vertices (the faces) and four edges, none a loop, as required in
X 3996-3999. For a stack `L` of straight curves in `F x I` whose projection meets every edge
in zero or two points, the arc algebra at an edge is `H^0 = k` or `H^1 = W = k[X]/(X^2)`,
and the cut complex (X 4030-4046) of `hom(1, L)` is

    Tot over the cube of   M_f(s)  (x)^L_{W^{(x) E}}  M_b(s),

where `M_f(s)` (resp. `M_b(s)`) is the Khovanov space of the unlink in the front (back)
face made of the arcs of the state `s` there and one closing arc at each edge, and
`X_e in W` acts by the dot on the closing arc. The derived tensor product is computed with
the periodic bimodule resolution of `W`,

    ... -> W(x)W{4} --(X(x)1 + 1(x)X)--> W(x)W{2} --(X(x)1 - 1(x)X)--> W(x)W -> W,

so a chain is `(s, r, a, b)`: a state, a resolution degree `r_e >= 0` for each edge with
feet, and basis vectors (0 for `1`, 1 for `X`) on the front and back circles.

Degrees (X 4036-4046, with `q = delta - h`): for `n` crossings and `N` feet,

    j = |s| - n/2,   h = j - |r|,   q = sum over circles (-1 or +1) + N/2 + 2 |r| - j.

With `crossings=False` the curves are put on two levels of the vertex balls without
crossings: this is the cut complex of `hom(w, w')` for two planar multicurves (the two
bent lists of feet of X 4030), and bending compares it with the cube of the stack.

Arithmetic is over `Q` (p = 0) or over the prime field `F_p`.
"""
import itertools
from fractions import Fraction as Fr

# ------------------------------------------------------------------ linear algebra


def _inv(a, p):
    return Fr(1) / a if p == 0 else pow(a, p - 2, p)


def _norm(a, p):
    return Fr(a) if p == 0 else a % p


def rref(rows, ncols, p):
    """Row reduce a list of sparse rows (dicts). Returns (reduced rows, pivot columns)."""
    rows = [dict(r) for r in rows if r]
    out, piv = [], []
    for c in range(ncols):
        k = next((i for i, r in enumerate(rows) if r.get(c)), None)
        if k is None:
            continue
        r = rows.pop(k)
        iv = _inv(r[c], p)
        r = {x: _norm(v * iv, p) for x, v in r.items()}
        for lst in (rows, out):
            for i, r2 in enumerate(lst):
                f = r2.get(c)
                if f:
                    for x, v in r.items():
                        w = _norm(r2.get(x, 0) - f * v, p)
                        if w:
                            r2[x] = w
                        else:
                            r2.pop(x, None)
        rows = [r2 for r2 in rows if r2]
        out.append(r)
        piv.append(c)
    return out, piv


def rank(rows, ncols, p):
    return len(rref(rows, ncols, p)[1])


def solve(cols, target, nrows, p):
    """A solution x of sum_i x_i cols[i] = target (sparse dict vectors), or None."""
    n = len(cols)
    rows = []
    for i in range(nrows):
        r = {j: cols[j][i] for j in range(n) if cols[j].get(i)}
        if target.get(i):
            r[n] = target[i]
        rows.append(r)
    red, piv = rref(rows, n + 1, p)
    if n in piv:
        return None
    x = {}
    for r, c in zip(red, piv):
        if r.get(n):
            x[c] = r[n]
    return x


# ------------------------------------------------------------------ geometry


def floor_fr(x):
    return x.numerator // x.denominator


class Curve:
    """The straight curve of direction v through the base point P of the unfolded plane:
    t in [0, 1) goes to P + 2 t v."""

    def __init__(self, v, P):
        self.v, self.P = v, (Fr(P[0]), Fr(P[1]))

    def point(self, t):
        return (self.P[0] + 2 * t * self.v[0], self.P[1] + 2 * t * self.v[1])

    def edge_events(self):
        out = []
        for ax, nm in ((0, "V"), (1, "H")):
            if self.v[ax] == 0:
                continue
            lo, hi = sorted([self.P[ax], self.P[ax] + 2 * self.v[ax]])
            for i in range(floor_fr(lo) - 1, floor_fr(hi) + 2):
                t = (Fr(i) - self.P[ax]) / (2 * self.v[ax])
                if 0 <= t < 1:
                    out.append((t, "%s%d" % (nm, i % 2)))
        return out


class Peripheral:
    """A small circle around the puncture at the lattice point `corner` (one of (0,0),
    (1,0), (0,1), (1,1)): in the unfolded plane, half a turn around the cone point. It
    meets the vertical and the horizontal edge at that corner once each and is assumed to
    be disjoint from the other curves."""

    def __init__(self, corner, rank=1):
        self.corner = corner
        self.rank = rank          # nested copies: rank 1 is nearest to the puncture
        self.v = None

    def point(self, t):
        # only the quadrant matters: t < 1/4 or t > 3/4 is x > corner, else x < corner
        e = Fr(1, 1000)
        dx = e if (t < Fr(1, 4) or t > Fr(3, 4)) else -e
        return (self.corner[0] + dx, self.corner[1] + e)

    def edge_events(self):
        return [(Fr(1, 4), "V%d" % (self.corner[0] % 2)),
                (Fr(3, 4), "H%d" % (self.corner[1] % 2))]


PUNCTURE = {"z": (0, 0), "y": (1, 0), "p": (0, 1), "q": (1, 1)}


def curve_crossings(C1, C2):
    """Crossings of the images of two curves in the pillowcase: (t1, t2, sign), where sign
    is the sign of det(direction of C1, direction of C2) in a common chart."""
    if C1.v is None or C2.v is None:
        return []
    (a1, b1), (a2, b2) = C1.v, C2.v
    det0 = a1 * b2 - b1 * a2
    if det0 == 0:
        return []
    out = []
    R = 2 * (abs(a1) + abs(b1) + abs(a2) + abs(b2)) + 6
    for eps in (1, -1):
        for wx in range(-R, R + 1):
            for wy in range(-R, R + 1):
                # P1 + 2 t1 v1 = eps (P2 + 2 t2 v2) + 2 w
                rx = eps * C2.P[0] + 2 * wx - C1.P[0]
                ry = eps * C2.P[1] + 2 * wy - C1.P[1]
                ua, ub = eps * a2, eps * b2
                # 2 t1 v1 - 2 t2 u = r
                d = a1 * (-ub) - b1 * (-ua)
                t1 = (rx * (-ub) - ry * (-ua)) / Fr(2 * d)
                t2 = (a1 * ry - b1 * rx) / Fr(2 * d)
                if 0 <= t1 < 1 and 0 <= t2 < 1:
                    out.append((t1, t2, 1 if (a1 * ub - b1 * ua) > 0 else -1))
    assert len(out) == 2 * abs(det0), (len(out), det0)
    return out


class Stack:
    """A stack of straight curves, the first on top. `crossings=False` puts the curves on
    levels of the vertex balls without resolving anything (the two-level cut complex)."""

    def __init__(self, curves, crossings=True):
        self.curves = curves
        ev = {i: [(t, ("edge", nm)) for (t, nm) in C.edge_events()]
              for i, C in enumerate(curves)}
        cr = []
        for i in range(len(curves)):
            for j in range(i + 1, len(curves)):
                for (t1, t2, sg) in curve_crossings(curves[i], curves[j]):
                    c = len(cr)
                    cr.append((i, t1, j, t2, sg))
                    ev[i].append((t1, ("cr", c)))
                    ev[j].append((t2, ("cr", c)))
        for i in ev:
            ev[i].sort(key=lambda x: x[0])
            ts = [t for t, _ in ev[i]]
            assert len(set(ts)) == len(ts), "non generic position"
        self.ev = ev
        self.cr = cr
        self.resolve = crossings
        self.n = len(cr) if crossings else 0
        # segment (i, k) runs from event k to event k + 1 of curve i
        self.face = {}
        for i, C in enumerate(curves):
            m = len(ev[i])
            assert m > 0
            for k in range(m):
                t0 = ev[i][k][0]
                t1 = ev[i][(k + 1) % m][0] + (1 if k == m - 1 else 0)
                x, y = C.point((t0 + t1) / 2)
                self.face[(i, k)] = (floor_fr(x) + floor_fr(y)) % 2
        # feet: edge name -> list of (curve, event index)
        self.feet = {}
        self.crpos = {}
        for i in ev:
            for k, (t, what) in enumerate(ev[i]):
                if what[0] == "edge":
                    self.feet.setdefault(what[1], []).append((i, k))
                else:
                    self.crpos[(what[1], i)] = k
        for nm, f in self.feet.items():
            assert len(f) == 2, "edge %s has %d feet: needs the arc algebra H^%d" % (
                nm, len(f), len(f) // 2)
        self.edges = sorted(self.feet)
        self.N = 2 * len(self.edges)
        self.crface = []
        for c, (i, t1, j, t2, sg) in enumerate(cr):
            k = self.crpos[(c, i)]
            self.crface.append(self.face[(i, k)])
            assert self.face[(i, k)] == self.face[(i, (k - 1) % len(ev[i]))]
        self._comps = {}

    def _before(self, i, k):
        return (i, (k - 1) % len(self.ev[i]))

    def comps(self, face, st):
        """Circles of the face in the state st: (sorted list of frozensets of segments,
        {edge: index of the circle through its closing arc})."""
        key = (face, tuple(b for c, b in enumerate(st) if self.crface[c] == face)
               if self.resolve else ())
        if key in self._comps:
            return self._comps[key]
        parent = {s: s for s, f in self.face.items() if f == face}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(x, y):
            parent[find(x)] = find(y)

        def side(i, k):
            """The segment of this face at the foot (i, k)."""
            a, b = self._before(i, k), (i, k)
            assert self.face[a] != self.face[b]
            return a if self.face[a] == face else b

        for nm in self.edges:
            (i1, k1), (i2, k2) = self.feet[nm]
            union(side(i1, k1), side(i2, k2))
        for c, (i, t1, j, t2, sg) in enumerate(self.cr):
            if self.crface[c] != face:
                continue
            ki, kj = self.crpos[(c, i)], self.crpos[(c, j)]
            o_in, o_out = self._before(i, ki), (i, ki)
            u_in, u_out = self._before(j, kj), (j, kj)
            if not self.resolve:
                union(o_in, o_out)
                union(u_in, u_out)
                continue
            # sg > 0: the under direction is counterclockwise from the over direction, and
            # the 0-smoothing (join the regions swept by turning the over strand
            # counterclockwise) is {u_out - o_in, u_in - o_out}.
            zero = (st[c] == 0)
            if (sg > 0) == zero:
                union(u_out, o_in)
                union(u_in, o_out)
            else:
                union(o_out, u_out)
                union(o_in, u_in)
        cl = {}
        for s in parent:
            cl.setdefault(find(s), set()).add(s)
        comps = sorted((frozenset(v) for v in cl.values()), key=lambda v: min(v))
        where = {}
        for nm in self.edges:
            i1, k1 = self.feet[nm][0]
            s = side(i1, k1)
            where[nm] = next(x for x, cc in enumerate(comps) if s in cc)
        self._comps[key] = (comps, where)
        return self._comps[key]

    # -------------------------------------------------------------- the complex

    def states(self):
        return list(itertools.product((0, 1), repeat=self.n))

    def degree(self, ch):
        st, r, a, b = ch
        j2 = 2 * sum(st) - self.n          # twice the cube height
        assert j2 % 2 == 0
        j = j2 // 2
        h = j - sum(r)
        q = sum(2 * x - 1 for x in a + b) + self.N // 2 + 2 * sum(r) - j
        return h, q

    def basis(self, h, q):
        out = []
        ne = len(self.edges)
        for st in self.states():
            j = sum(st) - self.n // 2
            R = j - h
            if R < 0:
                continue
            nf = len(self.comps(0, st)[0])
            nb = len(self.comps(1, st)[0])
            for r in itertools.product(range(R + 1), repeat=ne):
                if sum(r) != R:
                    continue
                for a in itertools.product((0, 1), repeat=nf):
                    for b in itertools.product((0, 1), repeat=nb):
                        ch = (st, r, a, b)
                        if self.degree(ch) == (h, q):
                            out.append(ch)
        return out

    def _saddle(self, face, st, c, v):
        """Image of the basis vector v of the circles of the face under the saddle at c."""
        st2 = st[:c] + (1,) + st[c + 1:]
        A = self.comps(face, st)[0]
        B = self.comps(face, st2)[0]
        ib = {x: k for k, x in enumerate(B)}
        ia = [k for k, x in enumerate(A) if x not in ib]
        nb = [k for k, x in enumerate(B) if x not in set(A)]
        assert (len(ia), len(nb)) in ((2, 1), (1, 2))
        out = [None] * len(B)
        for k, x in enumerate(A):
            if x in ib:
                out[ib[x]] = v[k]
        if len(ia) == 2:
            x = v[ia[0]] + v[ia[1]]
            if x > 1:
                return {}
            out[nb[0]] = x
            return {tuple(out): 1}
        res = {}
        pairs = [(1, 1)] if v[ia[0]] == 1 else [(0, 1), (1, 0)]
        for (x, y) in pairs:
            o = list(out)
            o[nb[0]], o[nb[1]] = x, y
            res[tuple(o)] = 1
        return res

    def d_cube(self, ch):
        st, r, a, b = ch
        out = {}
        for c in range(self.n):
            if st[c]:
                continue
            sign = -1 if sum(st[:c]) % 2 else 1
            st2 = st[:c] + (1,) + st[c + 1:]
            if self.crface[c] == 0:
                for a2, co in self._saddle(0, st, c, a).items():
                    k = (st2, r, a2, b)
                    out[k] = out.get(k, 0) + sign * co
            else:
                for b2, co in self._saddle(1, st, c, b).items():
                    k = (st2, r, a, b2)
                    out[k] = out.get(k, 0) + sign * co
        return out

    def d_bar(self, ch):
        st, r, a, b = ch
        out = {}
        wf, wb = self.comps(0, st)[1], self.comps(1, st)[1]
        s0 = -1 if sum(st) % 2 else 1
        for e, nm in enumerate(self.edges):
            if r[e] == 0:
                continue
            sign = s0 * (-1 if sum(r[:e]) % 2 else 1)
            r2 = r[:e] + (r[e] - 1,) + r[e + 1:]
            kf, kb = wf[nm], wb[nm]
            if a[kf] == 0:
                k = (st, r2, a[:kf] + (1,) + a[kf + 1:], b)
                out[k] = out.get(k, 0) + sign
            if b[kb] == 0:
                k = (st, r2, a, b[:kb] + (1,) + b[kb + 1:])
                out[k] = out.get(k, 0) + sign * (-1 if r[e] % 2 else 1)
        return out

    def d(self, ch, part="all"):
        out = {}
        for f in ((self.d_cube, self.d_bar) if part == "all" else
                  (self.d_cube,) if part == "cube" else (self.d_bar,)):
            for k, v in f(ch).items():
                out[k] = out.get(k, 0) + v
        return {k: v for k, v in out.items() if v}

    def matrix(self, h, q, p, part="all"):
        """Rows: the images of the basis of (h, q) in the basis of (h + 1, q)."""
        src, tgt = self.basis(h, q), self.basis(h + 1, q)
        idx = {ch: k for k, ch in enumerate(tgt)}
        rows = []
        for ch in src:
            row = {}
            for k, v in self.d(ch, part).items():
                assert self.degree(k) == (h + 1, q), (ch, k)
                w = _norm(v, p)
                if w:
                    row[idx[k]] = w
            rows.append(row)
        return rows, len(src), len(tgt)

    def homology(self, h, q, p=0):
        """dim H^{h,q} of the total complex."""
        r_in, _, n = self.matrix(h - 1, q, p)
        r_out, n2, m = self.matrix(h, q, p)
        assert n == n2
        return n - rank(r_out, m, p) - rank(r_in, n, p)

    def check_square(self, h, q, p=0):
        for ch in self.basis(h, q):
            acc = {}
            for k, v in self.d(ch).items():
                for k2, v2 in self.d(k).items():
                    acc[k2] = acc.get(k2, 0) + v * v2
            assert all(_norm(v, p) == 0 for v in acc.values()), ch

    def vec_d(self, vec, p, part="all"):
        out = {}
        for ch, v in vec.items():
            for k, w in self.d(ch, part).items():
                x = _norm(out.get(k, 0) + v * w, p)
                if x:
                    out[k] = x
                else:
                    out.pop(k, None)
        return out


# ------------------------------------------------------------------ the spectral sequence


class Page:
    """The spectral sequence of the filtration of the total complex by resolution degree, at
    a fixed total quantum degree q. `E1[(j, R)]` is `Tor_R` of the states of cube height j
    (total h = j - R), `d1` is induced by the cube differential, and `d2` goes from
    (j, R) to (j + 2, R + 1)."""
    def __init__(self, S, q, p):
        self.S, self.q, self.p = S, q, p
        self.cache = {}
    def basis(self, j, R):
        return [ch for ch in self.S.basis(j - R, self.q) if sum(ch[0]) - self.S.n // 2 == j]
    def e1(self, j, R):
        """(basis of C[j][R], its index, representatives of E1, boundaries, their sources)."""
        key = (j, R)
        if key in self.cache:
            return self.cache[key]
        S, p = self.S, self.p
        B = self.basis(j, R)
        idx = {c: k for k, c in enumerate(B)}
        # cycles
        Bt = self.basis(j, R - 1) if R > 0 else []
        idt = {c: k for k, c in enumerate(Bt)}
        rows = []
        for ch in B:
            rows.append({idt[k]: _norm(v, p) for k, v in S.d(ch, "bar").items() if _norm(v, p)})
        # kernel of the map B -> Bt given by rows: nullspace of transpose
        aug = [dict(list(r.items()) + [(len(Bt) + i, _norm(1, p))]) for i, r in enumerate(rows)]
        red, piv = rref(aug, len(Bt) + len(B), p)
        cyc = [{c - len(Bt): v for c, v in r.items()} for r, pc in zip(red, piv) if pc >= len(Bt)]
        # boundaries from (j, R+1)
        Bs = self.basis(j, R + 1)
        bd = []
        for ch in Bs:
            bd.append({idx[k]: _norm(v, p) for k, v in S.d(ch, "bar").items() if _norm(v, p)})
        bred, bpiv = rref(bd, len(B), p)
        # reps: cycles independent modulo boundaries
        reps = []
        cur = [dict(r) for r in bred]
        rk = len(bpiv)
        for z in cyc:
            r2 = rank(cur + [z], len(B), p)
            if r2 > rk:
                cur.append(z)
                reps.append(z)
                rk = r2
        self.cache[key] = (B, idx, reps, bd, Bs)
        return self.cache[key]
    def coords(self, j, R, vec):
        """For a cycle `vec` of the resolution differential in C[j][R]: its coordinates in
        the representatives of E1, and w with vec = sum c_i rep_i + d_bar(w)."""
        B, idx, reps, bd, Bs = self.e1(j, R)
        tgt = {idx[k]: v for k, v in vec.items()}
        cols = reps + bd
        x = solve(cols, tgt, len(B), self.p)
        assert x is not None, "not a cycle"
        c = [x.get(i, 0) for i in range(len(reps))]
        w = {Bs[i - len(reps)]: v for i, v in x.items() if i >= len(reps)}
        return c, w
    def tovec(self, j, R, coeffs):
        B, idx, reps, bd, Bs = self.e1(j, R)
        out = {}
        for c, z in zip(coeffs, reps):
            for k, v in z.items():
                x = _norm(out.get(B[k], 0) + c * v, self.p)
                if x:
                    out[B[k]] = x
                else:
                    out.pop(B[k], None)
        return out
    def d1(self, j, R):
        B, idx, reps, bd, Bs = self.e1(j, R)
        rows = []
        for z in reps:
            vec = {B[k]: v for k, v in z.items()}
            c, w = self.coords(j + 1, R, self.S.vec_d(vec, self.p, "cube"))
            rows.append({i: v for i, v in enumerate(c) if v})
        return rows
    def e2dim(self, j, R):
        n = len(self.e1(j, R)[2])
        m = len(self.e1(j + 1, R)[2])
        ro = rank(self.d1(j, R), m, self.p)
        ri = rank(self.d1(j - 1, R), n, self.p)
        return n, n - ro - ri

    def e2_classes(self, j, R):
        """Coefficient vectors (in the representatives of E1) of a basis of E2[(j, R)]."""
        p = self.p
        reps = self.e1(j, R)[2]
        rows = self.d1(j, R)
        m = len(self.e1(j + 1, R)[2])
        aug = [dict(list(r.items()) + [(m + i, _norm(1, p))]) for i, r in enumerate(rows)]
        red, piv = rref(aug, m + len(rows), p)
        ker = [{c - m: v for c, v in r.items()} for r, pc in zip(red, piv) if pc >= m]
        cur = self.d1(j - 1, R)
        rk = rank(cur, len(reps), p)
        out = []
        for k in ker:
            if rank(cur + [k], len(reps), p) > rk:
                cur = cur + [k]
                rk += 1
                out.append([k.get(i, 0) for i in range(len(reps))])
        return out

    def d2(self, j, R, u):
        """For a chain u in C[j][R] representing a class of E2: (v, D v, coordinates of
        [D v] in E1[(j + 2, R + 1)], whether it is nonzero in E2), where D u + d_bar v = 0."""
        S, p = self.S, self.p
        c, w = self.coords(j + 1, R, S.vec_d(u, p, "cube"))
        assert not any(c), "not a cocycle of d1"
        v = {k: _norm(-x, p) for k, x in w.items()}
        total = S.vec_d(u, p)
        for k, x in S.vec_d(v, p, "bar").items():
            y = _norm(total.get(k, 0) + x, p)
            if y:
                total[k] = y
            else:
                total.pop(k, None)
        assert not total
        Dv = S.vec_d(v, p, "cube")
        c2, _ = self.coords(j + 2, R + 1, Dv)
        im = self.d1(j + 1, R + 1)
        row = {i: x for i, x in enumerate(c2) if x}
        nonzero = rank(im + [row], len(c2), p) > rank(im, len(c2), p)
        return v, Dv, c2, nonzero


def show(vec):
    """A chain as a string: state, resolution degrees, labels of front and back circles."""
    out = []
    for ch, v in sorted(vec.items()):
        st, r, a, b = ch
        out.append("(%s) [s=%s r=%s f=%s b=%s]" % (
            v, "".join(map(str, st)), "".join(map(str, r)),
            "".join("1X"[x] for x in a), "".join("1X"[x] for x in b)))
    return " + ".join(out)


def surface_circles(S, st):
    """The circles of the state st in the surface, as sorted lists of segments."""
    par = {s: s for s in S.face}

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for i in S.ev:
        m = len(S.ev[i])
        for k in range(m):
            if S.ev[i][k][1][0] == "edge":
                par[find((i, (k - 1) % m))] = find((i, k))
    for c, (i, t1, j, t2, sg) in enumerate(S.cr):
        ki, kj = S.crpos[(c, i)], S.crpos[(c, j)]
        o_in, o_out = S._before(i, ki), (i, ki)
        u_in, u_out = S._before(j, kj), (j, kj)
        if not S.resolve:
            pairs = ((o_in, o_out), (u_in, u_out))
        elif (sg > 0) == (st[c] == 0):
            pairs = ((u_out, o_in), (u_in, o_out))
        else:
            pairs = ((o_out, u_out), (o_in, u_in))
        for x, y in pairs:
            par[find(x)] = find(y)
    cl = {}
    for x in par:
        cl.setdefault(find(x), []).append(x)
    return sorted(sorted(v) for v in cl.values())


def dotted(S, st, seg=None):
    """The chain of resolution degree zero on the state st with every circle labelled 1,
    except for a dot at the segment seg."""
    a = [0] * len(S.comps(0, st)[0])
    b = [0] * len(S.comps(1, st)[0])
    if seg is not None:
        f = S.face[seg]
        k = next(x for x, c in enumerate(S.comps(f, st)[0]) if seg in c)
        (a if f == 0 else b)[k] = 1
    return (st, (0,) * len(S.edges), tuple(a), tuple(b))

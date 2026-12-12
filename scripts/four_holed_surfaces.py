#!/usr/bin/env python3
"""Degree zero and degree one morphisms into stacks on the four-holed sphere.

This extends `four_holed_skein.py` from the Grothendieck group to morphisms. It works in the
surface category `BN(F)` of the four-holed sphere `F`: objects are multicurves, morphisms are
dotted surfaces in `F x [0,1]` modulo the sphere, dotted sphere and neck cutting relations.
By the cut complex of Proposition X:7.2 (X 4030-4046) the part of homological degree zero of
a Hom complex of the page category between planar generators is the cokernel of the words of
bar length one in those of bar length zero, which is `BN(F)` (see the note
blueprint/spikes/X-page-first-extensions.md, Section 2).

Morphisms are represented by their images under the planar functor
`Psi : BN(F) -> Vect` induced by `F` inside the two-sphere: a circle goes to
`W = k[X]/(X^2)`, with `1` in degree -1 and `X` in degree +1, and a surface goes to the
value of the Frobenius algebra. A nonzero image proves that a morphism is nonzero. Vanishing
statements, and the dimensions of the degree one cohomology, use in addition that `Psi` is
injective on the Hom spaces involved (hypothesis (H6) of the note).

Conventions.
* Families of parallel curves are ordered: a peripheral family from its puncture outward, an
  essential family from the side of the puncture `z`.
* The simple label of highest weights `k_f` on families `f` is the subspace `Harm` of
  `W^{(x) sum k_f}` killed by all caps between adjacent parallel strands (the image of the
  Jones-Wenzl projectors of the Temperley-Lieb algebras at loop value 2).
* An arrow of degree one between simples is `e' G e` for an elementary pair of pants `G`: the
  pants with cuffs `(g; a, b)`, `g` essential and `a, b` the two punctures on one side of it,
  each cuff either at the bottom (the strand is removed, sign -1) or at the top (a strand is
  added, sign +1). The cuff strand is the outermost one of a peripheral family and the one
  nearest to `{a, b}` in the family of `g`.
* Arithmetic is modulo the prime `PRIME`.
* `analyse` and `first_face` compute with the Hom complexes truncated to homological degree
  zero. The resulting groups are the second page of the filtration of a Hom complex by its
  internal homological degree: upper bounds for Hom^{delta=0}, exact at the top height of a
  cube, and exact for the statement that a composite of morphisms is not zero.

Needs numpy: `uv run --no-project --with numpy python3 scripts/four_holed_surfaces.py`.
"""
import itertools
import os
import sys
from fractions import Fraction as Fr

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from four_holed_skein import (Line, crossings, canon, PERIPH, SLOPE_OF_KEY,  # noqa: E402
                              generic_base, PORDER)

PRIME = 32003
RNG = np.random.default_rng(20261208)

# ------------------------------------------------------------------ linear algebra mod p


def modinv(a):
    return pow(int(a) % PRIME, PRIME - 2, PRIME)


def rref(M):
    """Row reduce a copy of M modulo PRIME. Returns (R, pivots)."""
    M = np.array(M, dtype=np.int64) % PRIME
    r = 0
    piv = []
    rows, cols = M.shape
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        M[r] = (M[r] * modinv(M[r, c])) % PRIME
        others = np.nonzero(M[:, c])[0]
        others = others[others != r]
        if len(others):
            M[others] = (M[others] - np.outer(M[others, c], M[r])) % PRIME
        piv.append(c)
        r += 1
    return M[:r], piv


def rank(M):
    if M.size == 0:
        return 0
    return len(rref(M)[1])


def nullspace(M):
    """Basis (rows) of {x : M x = 0} modulo PRIME."""
    M = np.array(M, dtype=np.int64) % PRIME
    cols = M.shape[1]
    if M.shape[0] == 0:
        return np.eye(cols, dtype=np.int64)
    R, piv = rref(M)
    free = [c for c in range(cols) if c not in piv]
    out = np.zeros((len(free), cols), dtype=np.int64)
    for i, f in enumerate(free):
        out[i, f] = 1
        for r, c in enumerate(piv):
            out[i, c] = (-R[r, f]) % PRIME
    return out


def mm(A, B):
    return (A @ B) % PRIME


def compress(vecs):
    """Random projection of a list of equal-length integer vectors, keeping the rank."""
    V = np.array(vecs, dtype=np.int64) % PRIME
    n, c = V.shape
    m = n + 40
    if c <= m:
        return V
    out = np.zeros((n, m), dtype=np.int64)
    step = 4096
    for s in range(0, c, step):
        Rm = RNG.integers(0, PRIME, size=(V[:, s:s + step].shape[1], m), dtype=np.int64)
        out = (out + V[:, s:s + step] @ Rm) % PRIME
    return out


# ------------------------------------------------------------------ tensor powers of W


def bits(i, n):
    return tuple((i >> (n - 1 - k)) & 1 for k in range(n))


def index(b):
    i = 0
    for x in b:
        i = (i << 1) | x
    return i


def build(n_in, n_out, func):
    """Matrix of the map given on basis tuples by func(bits) -> {bits_out: coefficient}."""
    M = np.zeros((1 << n_out, 1 << n_in), dtype=np.int64)
    for i in range(1 << n_in):
        for b, c in func(bits(i, n_in)).items():
            M[index(b), i] = (M[index(b), i] + c) % PRIME
    return M


def copow(x, r):
    """Iterated coproduct of the basis element with bit x, as {bits: 1}."""
    if r == 0:
        return {(): 1} if x == 1 else {}
    if x == 1:
        return {(1,) * r: 1}
    return {tuple(0 if k == i else 1 for k in range(r)): 1 for i in range(r)}


_harm = {}


def harm(k):
    """(basis of Harm_k as columns, projector onto Harm_k along the images of the cups)."""
    if k not in _harm:
        n = 1 << k
        if k <= 1:
            _harm[k] = (np.eye(n, dtype=np.int64), np.eye(n, dtype=np.int64))
        else:
            caps, cups = [], []
            for i in range(k - 1):
                def capf(b, i=i):
                    return {b[:i] + b[i + 2:]: 1} if b[i] + b[i + 1] == 1 else {}

                def cupf(b, i=i):
                    return {b[:i] + (0, 1) + b[i:]: 1, b[:i] + (1, 0) + b[i:]: 1}
                caps.append(build(k, k - 2, capf))
                cups.append(build(k - 2, k, cupf))
            H = nullspace(np.vstack(caps)).T          # columns
            C, _ = rref(np.hstack(cups).T)
            C = C.T
            assert H.shape[1] == k + 1 and H.shape[1] + C.shape[1] == n
            B = np.hstack([H, C])
            # inverse of B modulo p
            R, piv = rref(np.hstack([B, np.eye(n, dtype=np.int64)]))
            Binv = R[:, n:]
            sel = np.zeros((n, n), dtype=np.int64)
            for i in range(k + 1):
                sel[i, i] = 1
            _harm[k] = (H, mm(mm(B, sel), Binv))
    return _harm[k]


def kron_all(mats):
    out = np.ones((1, 1), dtype=np.int64)
    for m in mats:
        out = np.kron(out, m) % PRIME
    return out


# ------------------------------------------------------------------ types


def tkey(t):
    return (0, PORDER.index(t[1]), 0) if t[0] == "per" else (1, t[1][0], t[1][1])


def sides(slope):
    """The two pairs of punctures separated by the essential curve of this slope."""
    a, b = slope[0] % 2, slope[1] % 2
    if (a, b) == (1, 0):
        return (("z", "y"), ("p", "q"))
    if (a, b) == (0, 1):
        return (("z", "p"), ("y", "q"))
    return (("z", "q"), ("y", "p"))


class Simple:
    """A simple label: a sorted tuple of (type, highest weight), weights positive."""

    def __init__(self, fams):
        self.fams = tuple(sorted(((t, k) for t, k in dict(fams).items() if k > 0),
                                 key=lambda x: tkey(x[0])))
        self.n = sum(k for _, k in self.fams)

    def key(self):
        return self.fams

    def weight(self, t):
        return dict(self.fams).get(t, 0)

    def essential(self):
        e = [t for t, _ in self.fams if t[0] == "ess"]
        assert len(e) <= 1
        return e[0] if e else None

    def basis(self):
        return kron_all([harm(k)[0] for _, k in self.fams])

    def projector(self):
        return kron_all([harm(k)[1] for _, k in self.fams])

    def offset(self, t):
        o = 0
        for u, k in self.fams:
            if u == t:
                return o
            o += k
        return None

    def __repr__(self):
        out = []
        for t, k in self.fams:
            nm = t[1] if t[0] == "per" else "g%s" % (t[1],)
            out.append("S%d(%s)" % (k, nm))
        return " ".join(out) or "1"


_proj = {}


def projector(nu):
    if nu.key() not in _proj:
        _proj[nu.key()] = nu.projector()
    return _proj[nu.key()]


def pants(nu, g, pair, eps):
    """The elementary pants map out of the simple `nu`: cuffs `g` (essential type) and the
    two punctures of `pair`, signs `eps` in the order (g, pair[0], pair[1]). Returns
    (target simple, matrix) or None."""
    cuffs = [g, ("per", pair[0]), ("per", pair[1])]
    w = dict(nu.fams)
    new = dict(w)
    for t, e in zip(cuffs, eps):
        new[t] = new.get(t, 0) + e
        if new[t] < 0:
            return None
    target = Simple(new)
    first = "z" in pair      # position of the cuff in the family of g

    def f(b):
        fam = {}
        o = 0
        for t, k in nu.fams:
            fam[t] = list(b[o:o + k])
            o += k
        x = 0
        for t, e in zip(cuffs, eps):
            if e < 0:
                if t[0] == "ess" and first:
                    x += fam[t].pop(0)
                else:
                    x += fam[t].pop()
        if x > 1:
            return {}
        outs = [t for t, e in zip(cuffs, eps) if e > 0]
        res = {}
        for ob, c in copow(x, len(outs)).items():
            fam2 = {t: list(v) for t, v in fam.items()}
            for t, bit in zip(outs, ob):
                fam2.setdefault(t, [])
                if t[0] == "ess" and first:
                    fam2[t].insert(0, bit)
                else:
                    fam2[t].append(bit)
            tb = tuple(itertools.chain.from_iterable(fam2[t] for t, _ in target.fams))
            res[tb] = c
        return res

    return target, build(nu.n, target.n, f)


def dot(nu, i):
    def f(b):
        return {b[:i] + (1,) + b[i + 1:]: 1} if b[i] == 0 else {}
    return build(nu.n, nu.n, f)


def reduce_span(mats):
    """An independent subfamily of a list of matrices of equal shape."""
    if not mats:
        return []
    V = compress([m.reshape(-1) for m in mats])
    _, piv = rref(V.T)
    return [mats[i] for i in piv]


def arrows(nu, dmax, slopes, nmax=7):
    """Spanning sets of Hom_d(L_nu, L_nu'') for d <= dmax, generated by pants (degree one)
    and dots (degree two) through simples. Returns {(key of nu'', d): (nu'', [matrices])};
    a matrix has columns indexed by the basis of Harm_nu."""
    hom = {(nu.key(), 0): (nu, [nu.basis()])}
    frontier = {0: [nu]}
    seen = {(nu.key(), 0)}
    for d in range(0, dmax):
        for src in frontier.get(d, []):
            _, mats = hom[(src.key(), d)]
            gens = []
            g0 = src.essential()
            glist = [g0] if g0 else [("ess", s) for s in slopes]
            for g in glist:
                for pair in sides(g[1]):
                    for eps in itertools.product((1, -1), repeat=3):
                        if g0 is None and eps[0] < 0:
                            continue
                        r = pants(src, g, pair, eps)
                        if r and r[0].n <= nmax:
                            gens.append((1, r[0], r[1]))
            for i in range(src.n):
                gens.append((2, src, dot(src, i)))
            for (dg, tgt, G) in gens:
                if d + dg > dmax:
                    continue
                e = projector(tgt)
                new = [mm(e, mm(G, M)) for M in mats]
                new = [x for x in new if x.any()]
                if not new:
                    continue
                key = (tgt.key(), d + dg)
                old = hom[key][1] if key in hom else []
                hom[key] = (tgt, reduce_span(old + new))
                if key not in seen:
                    seen.add(key)
                    frontier.setdefault(d + dg, []).append(tgt)
    return hom


# ------------------------------------------------------------------ the cube of a stack


class Circle:
    def __init__(self, typ, hes, okey):
        self.typ, self.hes, self.okey = typ, hes, okey


def fold(u):
    u = u - 2 * (u.numerator // (2 * u.denominator))
    return 2 - u if u > 1 else u


def line_events(L, t0, t1, full=False):
    """(letter, sign, edge name, position on the edge) of the events of L strictly between
    the parameters t0 and t1 (cyclically); all events if full."""
    out = []
    for (t, name, s) in L.events:
        if full or (t0 < t < t1) or (t0 >= t1 and (t > t0 or t < t1)):
            x = L.P[0] + 2 * t * L.v[0]
            y = L.P[1] + 2 * t * L.v[1]
            out.append((t, name, s, fold(x) if name[0] == "H" else fold(y)))
    if not full and t0 >= t1:
        out = [e for e in out if e[0] > t0] + [e for e in out if e[0] < t1]
    return out


def order_key(typ, events):
    if typ[0] == "per":
        edge = "H0" if typ[1] in "zy" else "H1"
        us = [u for (nm, u) in events if nm == edge]
        return min(us) if typ[1] in "zp" else min(1 - u for u in us)
    a, b = typ[1][0] % 2, typ[1][1] % 2
    edge = "V0" if (a, b) == (1, 0) else "H0"
    return min(u for (nm, u) in events if nm == edge)


def classify(word):
    kk = canon(word)
    if kk == ():
        return ("O",)
    if kk in PERIPH:
        return ("per", PERIPH[kk])
    return ("ess", SLOPE_OF_KEY[kk])


class Cube:
    """The cube of resolutions of a stack of straight curves, with spectator peripheral
    circles. `families` is a list of (direction, multiplicity), the first on top;
    `spectators` a string of puncture names."""

    def __init__(self, families, spectators=""):
        lines = []
        for lev, (v, n) in enumerate(families):
            for _ in range(n):
                lines.append(Line(v, generic_base(len(lines) + 1, v), -lev))
        self.lines = lines
        cr = []
        for i in range(len(lines)):
            for j in range(len(lines)):
                if lines[i].level > lines[j].level:
                    for (t1, t2, sg) in crossings(lines[i], lines[j]):
                        cr.append((i, t1, j, t2, sg))
        self.cr = cr
        self.n = len(cr)
        per_line = {i: [] for i in range(len(lines))}
        for c, (i, ti, j, tj, sg) in enumerate(cr):
            per_line[i].append((ti, c))
            per_line[j].append((tj, c))
        for i in per_line:
            per_line[i].sort()
        self.per_line = per_line
        self.pos = {(i, c): k for i in per_line for k, (t, c) in enumerate(per_line[i])}
        self.fixed = []
        for i in per_line:
            if not per_line[i]:
                ev = line_events(lines[i], 0, 0, full=True)
                typ = classify([(nm, s) for (_, nm, s, _) in ev])
                self.fixed.append(Circle(typ, frozenset([("line", i)]),
                                         order_key(typ, [(nm, u) for (_, nm, _, u) in ev])))
        for k, nm in enumerate(spectators):
            self.fixed.append(Circle(("per", nm), frozenset([("spec", k)]),
                                     Fr(k + 1, 10 ** 9)))
        self._states = {}
        self._edges = {}

    def _arc(self, i, k, d):
        m = len(self.per_line[i])
        if d == 1:
            k2 = (k + 1) % m
            ev = line_events(self.lines[i], self.per_line[i][k][0], self.per_line[i][k2][0])
            w = [(nm, s) for (_, nm, s, _) in ev]
        else:
            k2 = (k - 1) % m
            ev = line_events(self.lines[i], self.per_line[i][k2][0], self.per_line[i][k][0])
            w = [(nm, -s) for (_, nm, s, _) in reversed(ev)]
        return w, [(nm, u) for (_, nm, _, u) in ev], k2

    def state(self, st):
        """Circles of a state, in the standard order: families by type, each in its
        order, then the contractible circles."""
        if st in self._states:
            return self._states[st]
        cr, per_line, pos = self.cr, self.per_line, self.pos
        seen = set()
        circles = list(self.fixed)
        for c0 in range(self.n):
            for (l0, d0) in ((cr[c0][0], 1), (cr[c0][0], -1), (cr[c0][2], 1), (cr[c0][2], -1)):
                if (c0, l0, d0) in seen:
                    continue
                word, events, hes = [], [], set()
                c, l, d = c0, l0, d0
                while True:
                    seen.add((c, l, d))
                    hes.add((c, l, d))
                    w, ev, k2 = self._arc(l, pos[(l, c)], d)
                    word.extend(w)
                    events.extend(ev)
                    c = per_line[l][k2][1]
                    seen.add((c, l, -d))
                    hes.add((c, l, -d))
                    i, ti, j, tj, sg = cr[c]
                    same = (st[c] == 1) if sg > 0 else (st[c] == 0)
                    other = j if l == i else i
                    l, d = other, ((-d) if same else d)
                    if (c, l, d) == (c0, l0, d0):
                        break
                typ = classify(word)
                okey = order_key(typ, events) if typ != ("O",) else min(hes)
                circles.append(Circle(typ, frozenset(hes), okey))
        ess = sorted([c for c in circles if c.typ != ("O",)],
                     key=lambda c: (tkey(c.typ), c.okey))
        con = sorted([c for c in circles if c.typ == ("O",)], key=lambda c: c.okey)
        self._states[st] = (ess, con)
        return self._states[st]

    def height2(self, st):
        """Twice the cube height."""
        return 2 * sum(st) - self.n

    def states_at(self, h2):
        return [st for st in itertools.product((0, 1), repeat=self.n)
                if self.height2(st) == h2]

    def dim(self, st):
        ess, con = self.state(st)
        return 1 << (len(ess) + len(con))

    def edge(self, st, c):
        """Matrix of the saddle at crossing c (from st[c] = 0 to 1), with the cube sign."""
        if (st, c) in self._edges:
            return self._edges[(st, c)]
        st2 = st[:c] + (1,) + st[c + 1:]
        A = self.state(st)[0] + self.state(st)[1]
        B = self.state(st2)[0] + self.state(st2)[1]
        hb = {x.hes: k for k, x in enumerate(B)}
        ia = [k for k, x in enumerate(A) if x.hes not in hb]
        ib = [k for k, x in enumerate(B) if x.hes not in {y.hes for y in A}]
        assert (len(ia), len(ib)) in ((2, 1), (1, 2)), (len(ia), len(ib))
        sign = -1 if sum(st[:c]) % 2 else 1

        def f(b):
            out = [None] * len(B)
            for k, x in enumerate(A):
                if x.hes in hb:
                    out[hb[x.hes]] = b[k]
            if len(ia) == 2:
                x = b[ia[0]] + b[ia[1]]
                if x > 1:
                    return {}
                out[ib[0]] = x
                return {tuple(out): sign}
            res = {}
            for ob in copow(b[ia[0]], 2):
                o2 = list(out)
                o2[ib[0]], o2[ib[1]] = ob
                res[tuple(o2)] = sign
            return res

        M = build(len(A), len(B), f)
        self._edges[(st, c)] = M
        return M

    def differential(self, h2):
        """Block matrix from the states of height h2/2 to those of height h2/2 + 1."""
        src, tgt = self.states_at(h2), self.states_at(h2 + 2)
        so = np.cumsum([0] + [self.dim(s) for s in src])
        to = np.cumsum([0] + [self.dim(s) for s in tgt])
        D = np.zeros((to[-1], so[-1]), dtype=np.int64)
        ti = {s: k for k, s in enumerate(tgt)}
        for k, s in enumerate(src):
            for c in range(self.n):
                if s[c] == 0:
                    s2 = s[:c] + (1,) + s[c + 1:]
                    D[to[ti[s2]]:to[ti[s2] + 1], so[k]:so[k + 1]] = self.edge(s, c)
        return D


# ------------------------------------------------------------------ Hom into a state


def half_diagrams(n, k):
    """Cup diagrams on n ordered points with k through strands not under a cup: lists of
    ('t', position) and ('c', i, j)."""
    out = []

    def rec(p, stack, items, thr):
        if p == n:
            if not stack and thr == k:
                out.append(list(items))
            return
        if not stack and thr < k:
            rec(p + 1, stack, items + [("t", p)], thr + 1)
        rec(p + 1, stack + [p], items, thr)
        if stack:
            rec(p + 1, stack[:-1], items + [("c", stack[-1], p)], thr)

    rec(0, [], [], 0)
    return out


def family_maps(n, k):
    mats = []
    for hd in half_diagrams(n, k):
        thr = [x[1] for x in hd if x[0] == "t"]
        cups = [(x[1], x[2]) for x in hd if x[0] == "c"]

        def f(b, thr=thr, cups=cups):
            res = {}
            for choice in itertools.product((0, 1), repeat=len(cups)):
                o = [None] * n
                for pp, bit in zip(thr, b):
                    o[pp] = bit
                for (i, j), ch in zip(cups, choice):
                    o[i], o[j] = ch, 1 - ch
                res[tuple(o)] = 1
            return res
        mats.append(build(k, n, f))
    return mats


def into_state(cube, st, nu2):
    """Matrices of the degree zero maps from the planar object of the simple nu2 to the
    essential part of the state: one per tuple of cup diagrams. [] if none."""
    ess, _ = cube.state(st)
    fams = {}
    for c in ess:
        fams[c.typ] = fams.get(c.typ, 0) + 1
    w = dict(nu2.fams)
    if any(t not in fams for t in w):
        return []
    per_family = []
    for t in sorted(fams, key=tkey):
        n, k = fams[t], w.get(t, 0)
        if k > n or (n - k) % 2:
            return []
        per_family.append(family_maps(n, k))
    return [kron_all(c) for c in itertools.product(*per_family)]


def hom_into(cube, h2, d, hom):
    """Spanning set of the Psi-images of the degree d maps from L_nu to the states of
    height h2/2, as matrices (total dimension of the height) x dim Harm_nu, with labels."""
    sts = cube.states_at(h2)
    off = np.cumsum([0] + [cube.dim(s) for s in sts])
    out, labels = [], []
    hcols = None
    for (_, dd), (_, mats) in hom.items():
        if mats:
            hcols = mats[0].shape[1]
    for k, st in enumerate(sts):
        ess, con = cube.state(st)
        r = len(con)
        for assign in itertools.product((0, 1), repeat=r):
            dreq = d + (r - sum(assign)) - sum(assign)
            if dreq < 0:
                continue
            vec = np.zeros((1 << r, 1), dtype=np.int64)
            vec[index(assign), 0] = 1
            for (key, dd), (nu2, mats) in hom.items():
                if dd != dreq:
                    continue
                for H in into_state(cube, st, nu2):
                    for M in mats:
                        X = np.kron(mm(H, M), vec) % PRIME
                        full = np.zeros((off[-1], hcols), dtype=np.int64)
                        full[off[k]:off[k + 1]] = X
                        out.append(full)
                        labels.append((st, repr(nu2), dreq))
    return out, labels


def constituents(cube):
    """The simples that occur in the essential parts of the states."""
    out = {}
    for st in itertools.product((0, 1), repeat=cube.n):
        ess, _ = cube.state(st)
        fams = {}
        for c in ess:
            fams[c.typ] = fams.get(c.typ, 0) + 1
        ts = sorted(fams, key=tkey)
        for ks in itertools.product(*[range(fams[t] % 2, fams[t] + 1, 2) for t in ts]):
            nu = Simple(dict(zip(ts, ks)))
            out[nu.key()] = nu
    return list(out.values())


def all_slopes(cube, slopes):
    """`slopes` together with the slopes of all essential circles of the states."""
    out = set(slopes)
    for st in itertools.product((0, 1), repeat=cube.n):
        for c in cube.state(st)[0]:
            if c.typ[0] == "ess":
                out.add(c.typ[1])
    return sorted(out)


def max_contractible(cube):
    return max(len(cube.state(st)[1]) for st in itertools.product((0, 1), repeat=cube.n))


def analyse(cube, nu, slopes, dmax=3, verbose=True, rows=None):
    """For each height j: the dimension of Hom^{delta = 0} in bidegree (j, -j), which is
    the multiplicity of L_nu<j, -j> in the socle, and of the part of Hom^{delta = 1} in
    bidegree (j + 1, -j) carried by homological degree zero of the Hom complexes. The
    complex at total quantum degree -j is K_{-1}(j - 1) -> K_0(j) -> K_1(j + 1) -> K_2(j + 2),
    K_d(i) the maps of degree d into the states of height i (maps of negative degree exist
    into states with contractible circles). Returns {j2: (H^0, H^1)}."""
    hom = arrows(nu, dmax, all_slopes(cube, slopes))
    res = {}

    def span(h2, d):
        if abs(h2) > cube.n:
            return []
        return reduce_span(hom_into(cube, h2, d, hom)[0])

    def image(h2, K):
        if not K or h2 + 2 > cube.n:
            return []
        D = cube.differential(h2)
        return [mm(D, x) for x in K]

    def rk(vs):
        return rank(compress([x.reshape(-1) for x in vs])) if vs else 0

    for h2 in range(-cube.n, cube.n + 1, 2):
        if rows is not None and h2 not in rows:
            continue
        Km, K0, K1 = span(h2 - 2, -1), span(h2, 0), span(h2 + 2, 1)
        Bm, B0, B1 = image(h2 - 2, Km), image(h2, K0), image(h2 + 2, K1)
        assert rk(K0 + Bm) == len(K0), ("d K_{-1} not in K_0", h2)
        assert rk(K1 + B0) == len(K1), ("d K_0 not in the span of pants maps", h2)
        h0 = len(K0) - rk(B0) - rk(Bm)
        h1 = len(K1) - rk(B1) - rk(B0)
        res[h2] = (h0, h1)
        if verbose and (h0 or h1 or K0):
            print("   j = %+.1f: K_-1(j-1) %d, K_0(j) %d, K_1(j+1) %d;  Hom^0 at (j,-j): %d;  "
                  "Hom^1 at (j+1,-j), part of homological degree zero: %d"
                  % (h2 / 2, len(Km), len(K0), len(K1), h0, h1))
    return res


def solve_columns(B, M):
    """C with B C = M modulo PRIME, for B of full column rank."""
    n = B.shape[1]
    R, piv = rref(np.hstack([B, M]))
    assert piv[:n] == list(range(n)) and len(piv) == n, "columns not in the span"
    return R[:n, n:]


def first_face(cube, mu, slopes, dmax=3, verbose=True):
    """The face (f, m) -> m o f of the chains of bar length one of the trace at the simple
    mu: f an arrow of degree one from L_mu to L_nu, m a class of Hom^{delta=0}(L_nu, stack).
    Returns a list of (nu, j, number of chains, rank of the face in Hom^1(L_mu, stack))."""
    slopes = all_slopes(cube, slopes)
    hom_mu = arrows(mu, dmax, slopes)
    out = []
    joint = {}

    def span(hom, h2, d):
        if abs(h2) > cube.n:
            return []
        return reduce_span(hom_into(cube, h2, d, hom)[0])

    def rk(vs):
        return rank(compress([x.reshape(-1) for x in vs])) if vs else 0

    for (key, d), (nu, fmats) in sorted(hom_mu.items(), key=lambda x: repr(x[1][0])):
        if d != 1:
            continue
        hom_nu = arrows(nu, dmax, slopes)
        Bnu = nu.basis()
        Cs = [solve_columns(Bnu, M) for M in fmats]
        for h2 in range(-cube.n, cube.n + 1, 2):
            K0 = span(hom_nu, h2, 0)
            if not K0 or h2 + 2 > cube.n:
                cyc = K0
            else:
                D = cube.differential(h2)
                img = np.array([mm(D, x).reshape(-1) for x in K0])
                ns = nullspace(compress(list(img)).T)
                cyc = [sum(int(c) * x for c, x in zip(row, K0)) % PRIME for row in ns]
            Km = span(hom_nu, h2 - 2, -1)
            bnd = [mm(cube.differential(h2 - 2), x) for x in Km] if Km else []
            nclass = rk(cyc + bnd) - rk(bnd)
            if nclass == 0:
                continue
            faces = [mm(x, C) for x in cyc for C in Cs]
            faces_b = [mm(x, C) for x in bnd for C in Cs]
            B0 = span(hom_mu, h2 - 2, 0)
            cob = [mm(cube.differential(h2 - 2), x) for x in B0] if B0 else []
            r = rk(faces + faces_b + cob) - rk(faces_b + cob)
            out.append((nu, h2, nclass * len(Cs), r))
            jf = joint.setdefault(h2, [0, [], cob])
            jf[0] += nclass * len(Cs)
            jf[1] += faces + faces_b
            if verbose:
                print("   nu = %-30s j = %+.1f: %d chains (f, m), rank of m o f in "
                      "Hom^1(L_mu, stack) at (j, 1 - j): %d" % (nu, h2 / 2, nclass * len(Cs), r))
    for h2, (n, fs, cob) in sorted(joint.items()):
        # the faces of coboundaries m are coboundaries, so the joint rank modulo `cob` is
        # the rank of the face on the classes
        r = rk(fs + cob) - rk(cob)
        out.append((None, h2, n, r))
        if verbose:
            print("   all nu, j = %+.1f: %d chains, joint rank of the faces %d" % (h2 / 2, n, r))
    return out


if __name__ == "__main__":
    CB, CC = (1, 0), (0, 1)
    cube = Cube([(CB, 1), (CC, 1)])
    for nu in (Simple({("ess", (1, 1)): 1}), Simple({("ess", (-1, 1)): 1}),
               Simple({("per", "y"): 1, ("per", "p"): 1}),
               Simple({("per", "z"): 1, ("per", "q"): 1})):
        print(nu)
        analyse(cube, nu, [(1, 1), (-1, 1)])

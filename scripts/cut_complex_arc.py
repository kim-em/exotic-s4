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


class ArcStack:
    def __init__(self, top, bottom=(), p=32003):
        self.p = p
        curves = list(top) + list(bottom)
        self.curves = curves
        ntop = len(top)
        ev = {i: [(t, ("edge", nm)) for (t, nm) in C.edge_events()]
              for i, C in enumerate(curves)}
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
        self.ev, self.cr, self.n = ev, cr, len(cr)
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
        for i in ev:
            for k, (t, what) in enumerate(ev[i]):
                if what[0] == "edge":
                    pos = foot_position(curves[i], t, what[1])
                    feet.setdefault(what[1], []).append((0 if i < ntop else 1, pos, (i, k)))
                else:
                    self.crpos[(what[1], i)] = k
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

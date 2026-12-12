#!/usr/bin/env python3
"""Kauffman bracket state sums for stacked multicurves on the four-holed sphere.

Model. The four-punctured sphere is the pillowcase `R^2 / G`, `G = {v -> +-v + 2w, w in Z^2}`,
with punctures at the four classes of `Z^2`. A straight line of primitive direction `(a, b)`
that misses `Z^2` maps to the simple closed curve of that slope, with period `2 (a, b)`.
Punctures are named by their class mod 2:

    z = (0,0),  y = (1,0),  p = (0,1),  q = (1,1).

Direction `(1,0)` is the curve `c_B` separating `{p, q}` from `{y, z}` (the node of the half
twist at `B`), direction `(0,1)` is `c_C`, separating `{q, y}` from `{p, z}` (the node at
`C`). The half twist about `c_B` exchanging `p` and `q` is the linear map
`(a, b) -> (a + b, b)`.

A stack is a list of lines with levels. Lines on one level are parallel. At a crossing the
higher level passes over. Each state of the cube of resolutions is traced, and every state
circle is identified by its conjugacy class in the fundamental groupoid of the pillowcase cut
along the four lattice edge classes (free of rank three): trivial, one of the four
peripheral classes, or an essential class, which for a simple closed curve determines the
isotopy class.

The bracket is `<crossing> = A <A-smoothing> + A^{-1} <B-smoothing>`, a contractible circle
is `-A^2 - A^{-2}`. With `A^2 = -q^{-1}` this is the Euler characteristic of the centred
Khovanov cube: a state with `j` more B-smoothings than A-smoothings, halved, sits in cube
height `j` and contributes `A^{-2j}`.

Elements are dictionaries `{(slope, n, (nz, ny, np, nq)): {exponent of A: integer}}` in the
basis of multicurves (bangles), `slope = (a, b)` normalized with `b > 0` or `(1, 0)`,
`slope = None` when `n = 0`.
"""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import gcd
import sys

PUNCT = {"z": (0, 0), "y": (1, 0), "p": (0, 1), "q": (1, 1)}
PORDER = ["z", "y", "p", "q"]

# ---------------------------------------------------------------- Laurent polynomials


def padd(f, g, c=1):
    h = dict(f)
    for e, v in g.items():
        h[e] = h.get(e, 0) + c * v
        if h[e] == 0:
            del h[e]
    return h


def pmul(f, g):
    h = {}
    for e1, v1 in f.items():
        for e2, v2 in g.items():
            h[e1 + e2] = h.get(e1 + e2, 0) + v1 * v2
    return {e: v for e, v in h.items() if v != 0}


def pstr(f):
    if not f:
        return "0"
    out = []
    for e in sorted(f, reverse=True):
        v = f[e]
        mon = "" if e == 0 else ("A^%d" % e)
        if mon == "":
            out.append("%+d" % v)
        elif v == 1:
            out.append("+" + mon)
        elif v == -1:
            out.append("-" + mon)
        else:
            out.append("%+d%s" % (v, mon))
    return " ".join(out)


LOOP = {2: -1, -2: -1}

# ---------------------------------------------------------------- free groupoid words


def reduce_word(w):
    out = []
    for x in w:
        if x[0] == "V0":
            continue
        if out and out[-1][0] == x[0] and out[-1][1] == -x[1]:
            out.pop()
        else:
            out.append(x)
    return out


def cyc_reduce(w):
    w = reduce_word(w)
    while len(w) >= 2 and w[0][0] == w[-1][0] and w[0][1] == -w[-1][1]:
        w = w[1:-1]
    return w


def canon(w):
    w = cyc_reduce(w)
    if not w:
        return ()
    inv = [(x, -s) for (x, s) in reversed(w)]
    cands = []
    for u in (w, inv):
        for i in range(len(u)):
            cands.append(tuple(u[i:] + u[:i]))
    return min(cands)


# ---------------------------------------------------------------- lines


class Line:
    def __init__(self, direction, base, level):
        self.v = direction
        self.P = base
        self.level = level
        a, b = direction
        ev = []
        x0, y0 = base
        if a != 0:
            lo, hi = sorted([x0, x0 + 2 * a])
            i = int(lo) - 2
            while i <= hi + 2:
                t = (Fr(i) - x0) / (2 * a)
                if 0 <= t < 1:
                    ev.append((t, "V%d" % (i % 2)))
                i += 1
        if b != 0:
            lo, hi = sorted([y0, y0 + 2 * b])
            j = int(lo) - 2
            while j <= hi + 2:
                t = (Fr(j) - y0) / (2 * b)
                if 0 <= t < 1:
                    ev.append((t, "H%d" % (j % 2)))
                j += 1
        ev.sort()
        ts = [t for t, _ in ev]
        assert len(set(ts)) == len(ts), "line through a lattice point"
        self.events = []
        for k, (t, name) in enumerate(ev):
            # face parity just before the event
            tprev = ev[k - 1][0] if k > 0 else ev[-1][0] - 1
            tm = (t + tprev) / 2
            x = x0 + 2 * tm * a
            y = y0 + 2 * tm * b
            par = (floor_fr(x) + floor_fr(y)) % 2
            self.events.append((t, name, 1 if par == 0 else -1))

    def word(self, t0, t1):
        """Letters met going forward from t0 to t1 (cyclically, t0 == t1 is a full turn)."""
        if t0 < t1:
            return [(n, s) for (t, n, s) in self.events if t0 < t < t1]
        return [(n, s) for (t, n, s) in self.events if t > t0] + [
            (n, s) for (t, n, s) in self.events if t < t1
        ]


def floor_fr(x):
    return x.numerator // x.denominator


def crossings(L1, L2):
    """All crossings of the images of two lines: (t1, t2, sign of det(u, w))."""
    (a1, b1), (a2, b2) = L1.v, L2.v
    det0 = a1 * b2 - b1 * a2
    if det0 == 0:
        return []
    out = []
    R = 2 * (abs(a1) + abs(b1) + abs(a2) + abs(b2)) + 6
    for eps in (1, -1):
        for wx in range(-R, R + 1):
            for wy in range(-R, R + 1):
                # eps (P1 + 2 t1 v1) + 2 w = P2 + 2 t2 v2
                rx = L2.P[0] - eps * L1.P[0] - 2 * wx
                ry = L2.P[1] - eps * L1.P[1] - 2 * wy
                # 2 eps t1 v1 - 2 t2 v2 = r
                ua, ub = eps * a1, eps * b1
                d = ua * (-b2) - ub * (-a2)
                t1 = (rx * (-b2) - ry * (-a2)) / Fr(2 * d)
                t2 = (ua * ry - ub * rx) / Fr(2 * d)
                if 0 <= t1 < 1 and 0 <= t2 < 1:
                    out.append((t1, t2, 1 if (ua * b2 - ub * a2) > 0 else -1))
    assert len(out) == 2 * abs(det0), (len(out), det0)
    return out


def peripheral_keys():
    keys = {}
    for name, (px, py) in PUNCT.items():
        # A lattice point is a cone point of angle pi, so half a turn around it in the plane
        # is the peripheral loop: go counterclockwise from the quadrant x > px, y > py to
        # the opposite one.
        seq = []
        quad = [(1, 1), (-1, 1), (-1, -1), (1, -1)]
        for k in range(2):
            (sx, sy), (tx, ty) = quad[k], quad[(k + 1) % 4]
            par = ((px if sx > 0 else px - 1) + (py if sy > 0 else py - 1)) % 2
            if sx != tx:
                nm = "V%d" % (px % 2)
            else:
                nm = "H%d" % (py % 2)
            seq.append((nm, 1 if par == 0 else -1))
        keys[canon(seq)] = name
    assert len(keys) == 4
    return keys


PERIPH = peripheral_keys()


def norm_slope(v):
    a, b = v
    g = gcd(abs(a), abs(b))
    a, b = a // g, b // g
    if b < 0 or (b == 0 and a < 0):
        a, b = -a, -b
    return (a, b)


def generic_base(k, v):
    """A generic base point for the k-th parallel copy of direction v."""
    a, b = v
    # shift along a transverse direction by small generic amounts
    return (Fr(1, 3) + Fr(1, 1009) + Fr(k * (-b), 211) + Fr(k, 100003),
            Fr(1, 5) + Fr(1, 2003) + Fr(k * a, 211) + Fr(k, 100019))


@lru_cache(maxsize=None)
def slope_key(v):
    L = Line(v, generic_base(0, v), 0)
    return canon([(n, s) for (_, n, s) in L.events])


SLOPE_OF_KEY = {}


def register_slopes(N):
    for a in range(-N, N + 1):
        for b in range(0, N + 1):
            if gcd(abs(a), b) == 1 and (b > 0 or a == 1):
                SLOPE_OF_KEY[slope_key((a, b))] = (a, b)


register_slopes(12)


def bracket(families):
    """State sum of a stack. `families` is a list of `(direction, multiplicity)`, the first
    family on top. Returns an element in the bangle basis (no peripheral factors in the
    input; peripherals are central and are multiplied in separately)."""
    lines = []
    for lev, (v, n) in enumerate(families):
        for k in range(n):
            lines.append(Line(v, generic_base(len(lines) + 1, v), -lev))
    # crossings
    cr = []  # (i, ti, j, tj, sign) with i over j
    for i in range(len(lines)):
        for j in range(len(lines)):
            if lines[i].level > lines[j].level:
                for (t1, t2, sg) in crossings(lines[i], lines[j]):
                    cr.append((i, t1, j, t2, sg))
    n = len(cr)
    per_line = {i: [] for i in range(len(lines))}
    for c, (i, ti, j, tj, sg) in enumerate(cr):
        per_line[i].append((ti, c))
        per_line[j].append((tj, c))
    for i in per_line:
        per_line[i].sort()
        ts = [t for t, _ in per_line[i]]
        assert len(set(ts)) == len(ts), "triple point"
    pos = {}
    for i in per_line:
        for k, (t, c) in enumerate(per_line[i]):
            pos[(i, c)] = k
    result = {}
    free = [i for i in per_line if not per_line[i]]
    free_keys = [canon([(nm, s) for (_, nm, s) in lines[i].events]) for i in free]

    # half-edges: (crossing, line, dir) with dir = +1 forward, -1 backward
    def pairing(c, a):
        i, ti, j, tj, sg = cr[c]
        # A-smoothing for sg > 0: (i,+)<->(j,-), (i,-)<->(j,+); B: (i,+)<->(j,+), (i,-)<->(j,-)
        same = (a == 1) if sg > 0 else (a == 0)  # True: pair equal directions
        return i, j, same

    arcword = {}

    def arc(i, k, d):
        """Word of the arc of line i leaving its k-th crossing in direction d, and the index
        of the crossing reached."""
        key = (i, k, d)
        if key not in arcword:
            m = len(per_line[i])
            if d == 1:
                k2 = (k + 1) % m
                w = lines[i].word(per_line[i][k][0], per_line[i][k2][0])
            else:
                k2 = (k - 1) % m
                w0 = lines[i].word(per_line[i][k2][0], per_line[i][k][0])
                w = [(nm, -s) for (nm, s) in reversed(w0)]
            arcword[key] = (w, k2)
        return arcword[key]

    for state in product((0, 1), repeat=n):
        seen = set()
        comps = list(free_keys)
        for c0 in range(n):
            for (l0, d0) in ((cr[c0][0], 1), (cr[c0][0], -1), (cr[c0][2], 1), (cr[c0][2], -1)):
                if (c0, l0, d0) in seen:
                    continue
                word = []
                c, l, d = c0, l0, d0
                while True:
                    seen.add((c, l, d))
                    w, k2 = arc(l, pos[(l, c)], d)
                    word.extend(w)
                    c = per_line[l][k2][1]
                    # arrive at crossing c along line l from direction -d (half-edge (l, -d))
                    seen_in = (c, l, -d)
                    seen.add(seen_in)
                    i, j, same = pairing(c, state[c])
                    other = j if l == i else i
                    dout = (-d) if same else d
                    l, d = other, dout
                    if (c, l, d) == (c0, l0, d0):
                        break
                comps.append(canon(word))
        na = n - sum(state)
        nb = sum(state)
        coeff = {na - nb: 1}
        ess = None
        ness = 0
        per = {"z": 0, "y": 0, "p": 0, "q": 0}
        for kk in comps:
            if kk == ():
                coeff = pmul(coeff, LOOP)
            elif kk in PERIPH:
                per[PERIPH[kk]] += 1
            else:
                if kk not in SLOPE_OF_KEY:
                    raise ValueError("unregistered essential class %r" % (kk,))
                s = SLOPE_OF_KEY[kk]
                assert ess is None or ess == s
                ess = s
                ness += 1
        key = (ess, ness, tuple(per[x] for x in PORDER))
        result[key] = padd(result.get(key, {}), coeff)
    return {k: v for k, v in result.items() if v}


# ---------------------------------------------------------------- bands basis


@lru_cache(maxsize=None)
def power_in_bands(n):
    """x^n = sum_k c[k] S_k(x)."""
    if n == 0:
        return {0: 1}
    prev = power_in_bands(n - 1)
    out = {}
    for k, c in prev.items():
        out[k + 1] = out.get(k + 1, 0) + c
        if k >= 1:
            out[k - 1] = out.get(k - 1, 0) + c
    return out


@lru_cache(maxsize=None)
def band_in_powers(n):
    """S_n(x) = sum_k c[k] x^k."""
    if n == 0:
        return {0: 1}
    if n == 1:
        return {1: 1}
    a, b = band_in_powers(n - 1), band_in_powers(n - 2)
    out = {}
    for k, c in a.items():
        out[k + 1] = out.get(k + 1, 0) + c
    for k, c in b.items():
        out[k] = out.get(k, 0) - c
    return {k: c for k, c in out.items() if c}


def to_bands(elt):
    """Bangle basis -> bands basis (same key format, labels are highest weights)."""
    out = {}
    for (s, n, per), f in elt.items():
        choices = [power_in_bands(n).items()] + [power_in_bands(m).items() for m in per]
        for combo in product(*choices):
            c = 1
            for (_, v) in combo:
                c *= v
            k = combo[0][0]
            key = (s if k > 0 else None, k, tuple(x[0] for x in combo[1:]))
            out[key] = padd(out.get(key, {}), f, c)
    return {k: v for k, v in out.items() if v}


def stack_bands(top, bottom):
    """Bands expansion of the stack of two labelled curves `(direction, kind, n)`, where
    `kind` is 'power' (n parallel copies, a planar generator) or 'band' (the simple label of
    highest weight n)."""
    def expand(x):
        v, kind, n = x
        return {n: 1} if kind == "power" else band_in_powers(n)

    tot = {}
    for n1, c1 in expand(top).items():
        for n2, c2 in expand(bottom).items():
            fam = []
            if n1:
                fam.append((top[0], n1))
            if n2:
                fam.append((bottom[0], n2))
            if not fam:
                e = {(None, 0, (0, 0, 0, 0)): {0: 1}}
            elif len(fam) == 1 or norm_slope(top[0]) == norm_slope(bottom[0]):
                tot_n = sum(m for _, m in fam)
                e = {(norm_slope(fam[0][0]), tot_n, (0, 0, 0, 0)): {0: 1}}
            else:
                e = bracket_cached(tuple(fam))
            for k, f in e.items():
                tot[k] = padd(tot.get(k, {}), f, c1 * c2)
    return to_bands({k: v for k, v in tot.items() if v})


@lru_cache(maxsize=None)
def bracket_cached(fam):
    return bracket(list(fam))


def show(elt, bands=True):
    for key in sorted(elt, key=lambda k: (k[1], str(k))):
        s, n, per = key
        lab = []
        if n:
            lab.append(("S%d" % n if bands else "") + "g%s" % (s,) + ("" if bands else "^%d" % n))
        for nm, m in zip(PORDER, per):
            if m:
                lab.append(("S%d(%s)" % (m, nm)) if bands else "%s^%d" % (nm, m))
        print("   %-40s %s" % (" ".join(lab) or "1", pstr(elt[key])))


def positive(elt):
    """All coefficients in N[A^{+-2}], with exponents of one parity mod 4 per coefficient
    not required."""
    return all(v > 0 for f in elt.values() for v in f.values())


if __name__ == "__main__":
    print("c_B c_C:")
    show(bracket([((1, 0), 1), ((0, 1), 1)]), bands=False)
    print("c_C c_B:")
    show(bracket([((0, 1), 1), ((1, 0), 1)]), bands=False)

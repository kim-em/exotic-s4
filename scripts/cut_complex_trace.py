#!/usr/bin/env python3
"""Pieces of the Hochschild complex of the trace of `W_B` on the engine `cut_complex_arc.py`
(blueprint/spikes/X-page-pants-support.md).

A `System` is one configuration of curves on two levels with named saddle sites. A label
is the set of the sites of the lower level that are applied; `sig` sends a site of the
lower level to the site of the upper level that is its image under the functor
`Phi(w) = z o sigma(w)`. So `hom(a, Phi(b))` is the stack with the lower sites of `a` and
the upper sites `sig(b)` applied, precomposition with a pants arrow changes a lower site,
and `Phi` of a pants arrow changes an upper site (`site_map`; the band of an upper site may
pass under a strand of `z`).

`square` computes the four components of the differential of the corrected chain of bar
length two of a commuting square of pants arrows, and `first_page` the relations of bar
length one. Signs: the Hochschild differential is

    D(m; f_n, ..., f_1) = (d m; ...) + (-1)^{h(m)} [ (m f_n; ...) + ... + (-1)^n (Phi(f_1) m; ...) ],

all arrows `f_i` have `h = 0`.
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex_arc import (ArcStack, Curve, Peripheral, PUNCTURE, Primitives,  # noqa: E402,F401
                             add_to, apply_map, class_reps, find_site, relations, signed,
                             site_map, sparse_rank)

CB, CC, G11, GM = (1, 0), (0, 1), (1, 1), (-1, 1)


def line(v, k=0):
    return Curve(v, (Fr(1, 3) + Fr(k, 7), Fr(1, 7) + Fr(k, 11)))


def per(c, rank):
    return Peripheral(PUNCTURE[c], rank)


def surgered_is(test, curves, sites):
    """Is the multicurve `curves` with all `sites` applied isotopic to a multicurve that
    has a degree zero map to `test`? (Used to recognise the result of a band.)"""
    try:
        S = ArcStack(test, curves, sites=sites, site_state=(1,) * len(sites))
        return S.homology(0, 0) >= 1
    except AssertionError:
        return False


class System:
    def __init__(self, top, bot, sites, sig, p):
        """`sites` is a dict name -> site (in the order of insertion), `sig` a dict from
        names of lower sites to names of upper sites."""
        self.top, self.bot, self.p = top, bot, p
        self.names = list(sites)
        self.sites = [sites[n] for n in self.names]
        self.sig = dict(sig)
        self._S = {}

    def S(self, on):
        key = tuple(1 if n in on else 0 for n in self.names)
        if key not in self._S:
            self._S[key] = ArcStack(self.top, self.bot, self.p, sites=self.sites,
                                    site_state=key)
        return self._S[key]

    def hom(self, a, b, extra=()):
        """The set of sites of `hom(a, Phi(b))`, with further upper sites `extra`."""
        return frozenset(a) | {self.sig[s] for s in b} | frozenset(extra)

    def mv(self, v, a, b):
        """Transport a chain from the state `a` to the state `b`, one site at a time in
        the order of the names."""
        a, b = set(a), set(b)
        for n in self.names:
            if (n in a) != (n in b):
                a2 = a ^ {n}
                v = apply_map(site_map(self.S(a), self.S(a2)), v, self.p)
                a = a2
        return v

    def path(self, v, states):
        for a, b in zip(states[:-1], states[1:]):
            v = self.mv(v, a, b)
        return v

    def residue(self, st, v, h=0, q=1):
        return Primitives(self.S(st), h - 1, q).residue(v)

    def is_class(self, st, v, h=0, q=1):
        """Is the chain a cocycle with nonzero class?"""
        assert not apply_map(self.S(st).d, v, self.p), "not a cocycle"
        return bool(self.residue(st, v, h, q))

    def coords(self, st, v, basis, h=0, q=1):
        """Coordinates of the class of `v` in the classes of `basis`, or None."""
        pr = Primitives(self.S(st), h - 1, q)
        vs = [pr.residue(v)] + [pr.residue(b) for b in basis]
        rel = [r for r in relations(vs, self.p) if r[0]]
        if len(rel) != 1:
            return None
        r = rel[0]
        iv = pow(r[0], self.p - 2, self.p)
        return signed([(-x * iv) % self.p for x in r[1:]], self.p)

    def named(self, corner, extra, q0=-1):
        """The classes of degree `(0, q0 + number of extra sites)` in the state `corner`
        obtained from a basis of `H^{(0, q0)}` of the state `corner + extra` by undoing
        the extra sites: the unit of the contractible circles made by the extra sites,
        times the identity."""
        st = frozenset(corner) ^ frozenset(extra)
        return [self.mv(u, st, corner) for u in class_reps(self.S(st), 0, q0)]

    def commute(self, start, path1, path2, degrees):
        """Signs with which the two composites of site maps agree on the chains of
        `start`: a subset of {"+", "-", "X"} (chains killed by both are skipped)."""
        out = set()
        for (h, q) in degrees:
            for ch in self.S(start).basis(h, q):
                x = self.path({ch: 1}, [start] + list(path1))
                y = self.path({ch: 1}, [start] + list(path2))
                if not x and not y:
                    continue
                if x == y:
                    out.add("+")
                elif x == {k: (-v) % self.p for k, v in y.items()}:
                    out.add("-")
                else:
                    out.add("X")
        return out


def square(Y, w2, a, b):
    """The secondary relation of the commuting square of pants arrows

        w0 --f_1--> w1 --f_2--> w2,     w0 --f_1'--> w1' --f_2'--> w2,

    `w1 = w2 ^ {a}`, `w1' = w2 ^ {b}`, `w0 = w2 ^ {a, b}` (labels of the system `Y`), for
    each class `m` of `H^{(j,-j)} hom(w2, Phi w0)`, `j` half the number of crossings. With

        d k = m f_2,   d k' = m f_2',   d k3 = Phi(f_1) m,   d k3' = Phi(f_1') m

    the chain `c~ = (m; f_2, f_1) - (m; f_2', f_1') + (k; f_1) - (k'; f_1') + (k3; f_2)
    - (k3'; f_2')` has differential of bar length zero with the components

        w0 :  k f_1 - k' f_1'              w1 : - Phi(f_1) k + k3 f_2
        w1':  Phi(f_1') k' - k3' f_2'      w2 : - Phi(f_2) k3 + s Phi(f_2') k3'

    where `s = +1` if `Phi(f_2) Phi(f_1) = Phi(f_2') Phi(f_1')` on chains and `s = -1` if
    they are opposite (then `Phi(f_2')` is replaced by its negative; a third case is an
    error). Returns a list of dicts name -> (label, cocycle)."""
    p = Y.p
    w2 = frozenset(w2)
    w1, w1p, w0 = w2 ^ {a}, w2 ^ {b}, w2 ^ {a, b}
    H = Y.hom
    M = Y.S(H(w2, w0))
    j = M.n // 2
    degs = [(h, d - h) for h in range(j - 2, j + 1) for d in (0, 1)]
    sgn = 1
    for v in (w2, w1, w1p, w0):
        s = Y.commute(H(v, w0), [H(v, w1), H(v, w2)], [H(v, w1p), H(v, w2)], degs)
        assert s <= {"+"} or s <= {"-"}, "Phi is not a functor up to sign on the square"
        if s:
            sgn = 1 if s == {"+"} else -1
    # the arrows of the lower level commute
    s = Y.commute(H(w2, w0), [H(w1, w0), H(w0, w0)], [H(w1p, w0), H(w0, w0)], degs)
    assert s <= {"+"}, "the square of pants arrows does not commute"

    def prim(st, v):
        k = Primitives(Y.S(st), j - 1, 1 - j).solve(v)
        assert k is not None, "not a coboundary"
        return k

    def comb(*terms):
        v = {}
        for c, x in terms:
            add_to(v, x, c, p)
        return v

    out = []
    for m in class_reps(M, j, -j):
        k = prim(H(w1, w0), Y.mv(m, H(w2, w0), H(w1, w0)))
        k2 = prim(H(w1p, w0), Y.mv(m, H(w2, w0), H(w1p, w0)))
        k3 = prim(H(w2, w1), Y.mv(m, H(w2, w0), H(w2, w1)))
        k3p = prim(H(w2, w1p), Y.mv(m, H(w2, w0), H(w2, w1p)))
        comps = {
            "w0": (w0, comb((1, Y.mv(k, H(w1, w0), H(w0, w0))),
                            (-1, Y.mv(k2, H(w1p, w0), H(w0, w0))))),
            "w1": (w1, comb((-1, Y.mv(k, H(w1, w0), H(w1, w1))),
                            (1, Y.mv(k3, H(w2, w1), H(w1, w1))))),
            "w1'": (w1p, comb((1, Y.mv(k2, H(w1p, w0), H(w1p, w1p))),
                              (-1, Y.mv(k3p, H(w2, w1p), H(w1p, w1p))))),
            "w2": (w2, comb((-1, Y.mv(k3, H(w2, w1), H(w2, w2))),
                            (sgn, Y.mv(k3p, H(w2, w1p), H(w2, w2))))),
        }
        for nm, (w, c) in comps.items():
            assert not apply_map(Y.S(H(w, w)).d, c, p), "not a cocycle at " + nm
        out.append(comps)
    return out


def first_page(Y, labels, basis):
    """The relations of bar length one among the classes of bidegree (0, 1) at the given
    labels (dict name -> set of lower sites): for every pants arrow `f : a -> b` between
    two of them and every class `m` of `H^{(0,0)} hom(b, Phi a)`, the row
    `[m f] at a  -  [Phi(f) m] at b` in the coordinates of `basis[label]`. Returns the
    list of (a, b, coordinates at a, coordinates at b)."""
    out = []
    for a in labels:
        for b in labels:
            if len(set(labels[a]) ^ set(labels[b])) != 1:
                continue
            st = Y.hom(labels[b], labels[a])
            for m in class_reps(Y.S(st), 0, 0):
                sa, sb = Y.hom(labels[a], labels[a]), Y.hom(labels[b], labels[b])
                ca = Y.coords(sa, Y.mv(m, st, sa), basis[a])
                cb = Y.coords(sb, Y.mv(m, st, sb), basis[b])
                out.append((a, b, ca, cb))
    return out

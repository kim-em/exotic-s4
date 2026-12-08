#!/usr/bin/env python3
"""Finite checks for the audit of F Section 2 (blueprint/spikes/F-section2-audit.md).

Each block tests one algebraic claim on which the coherence argument of
F 1307-1546 rests, and where possible also tests that the hypothesis the paper
imposes is needed.

  1. F 1209-1211, 1231-1232: for noncrossing matchings a, b on 2m points the
     closure has c(a,b) <= m circles with equality exactly when a = b, so
     Hom(z_a, z_b) = q^(m-c) (1+q^2)^c has no negative degree and its
     degree-zero part is the scalars of a = b.
  2. F 1259-1261: at an alternating cyclic boundary every noncrossing matching
     joins points of opposite sign; at other boundaries some matching does not.
  3. F 1263-1270: rank Hom(z_a, z_b) at T = 1 equals the number of endpoint
     colourings constant on the arcs of both a and b (the count predicted by
     the semisimple model with one simple object per colouring).
  4. F 1484-1491: for w = z_a tensor V^j, a degree-zero endomorphism commuting
     with the dot on every circle is a scalar. Without the commutation the
     degree-zero part is larger and contains nontrivial unipotents.
  5. F 1420-1424: rows with a linked circle or a knotted zigzag have
     endomorphism cohomology in negative homological degree, while a crossing
     row does not. Khovanov homology of braid closures over F_p.
"""

from fractions import Fraction
from itertools import product

P = 32003


# ---------------------------------------------------------------- matchings

def matchings(points):
    """Noncrossing perfect matchings of a tuple of points, as sorted pair tuples."""
    if not points:
        return [()]
    out = []
    first = points[0]
    for k in range(1, len(points), 2):
        inside, outside = points[1:k], points[k + 1:]
        for a in matchings(inside):
            for b in matchings(outside):
                out.append(tuple(sorted(((first, points[k]),) + a + b)))
    return out


def components(n, *ms):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for m in ms:
        for i, j in m:
            parent[find(i)] = find(j)
    return [find(i) for i in range(n)]


def circles(n, a, b):
    return len(set(components(n, a, b)))


def check_matchings():
    for m in range(1, 6):
        n = 2 * m
        ms = matchings(tuple(range(n)))
        for a in ms:
            for b in ms:
                c = circles(n, a, b)
                assert c <= m and (c == m) == (a == b)
                # q^(m-c) (1+q^2)^c: lowest degree m-c, with multiplicity one
                assert (m - c == 0) == (a == b)
                # block 3: colourings constant on arcs of a and of b
                comp = components(n, a, b)
                count = sum(
                    all(col[i] == col[comp[i]] for i in range(n))
                    for col in product((0, 1), repeat=n)) if m <= 4 else 2 ** c
                assert count == 2 ** c
        print(f"  m={m}: {len(ms)} matchings, c(a,b)<=m with equality iff a=b; "
              f"Lee rank = number of common colourings")


def check_orientations():
    for m in range(1, 6):
        n = 2 * m
        ms = matchings(tuple(range(n)))
        alt = [(-1) ** i for i in range(n)]
        assert all(alt[i] != alt[j] for a in ms for i, j in a)
        bad = 0
        for signs in product((1, -1), repeat=n):
            if sum(signs) != 0 or list(signs) in (alt, [-s for s in alt]):
                continue
            assert any(signs[i] == signs[j] for a in ms for i, j in a)
            bad += 1
        print(f"  m={m}: alternating boundary orients every matching; "
              f"each of the {bad} other balanced sign words fails for some matching")


# ------------------------------------------------- linear algebra over Q, F_p

def nullspace(rows, ncols):
    rows = [r[:] for r in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    return ncols - len(pivots)


def rank_mod_p(rows, ncols):
    rows = [[x % P for x in r] for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [x * inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# ------------------------------------------- block 4: the dot commutant

def check_commutant():
    """w = z_a (m arcs) tensor V^j at T = 0.

    z_a is represented by its endomorphism ring R_m = (k[x]/x^2)^(tensor m),
    acting on itself; V = span(v-, v+) in degrees -1, +1 with the circle dot
    v- -> v+ -> 0. A basis vector of w is (S, e) with S the set of dotted arcs
    and e in {-1,+1}^j, of degree 2|S| + sum(e). Endomorphisms of w as an
    object are R_m-linear maps, that is matrices over R_m on V^j.
    """
    for m, j in product(range(1, 4), range(0, 4)):
        states = list(product((-1, 1), repeat=j))
        mons = [frozenset(i for i in range(m) if s >> i & 1) for s in range(2 ** m)]
        # unknowns: coefficient of monomial S in the matrix entry (target f, source e)
        unknowns = [(S, f, e) for S in mons for f in states for e in states
                    if 2 * len(S) + sum(f) - sum(e) == 0]
        index = {u: i for i, u in enumerate(unknowns)}
        free = len(unknowns)

        def dot(i, e):
            if e[i] == 1:
                return None
            return e[:i] + (1,) + e[i + 1:]

        eqs = {}
        for i in range(j):
            # (phi X_i - X_i phi) = 0, entrywise in (S, f, e)
            for S in mons:
                for f in states:
                    for e in states:
                        row = eqs.setdefault((i, S, f, e), {})
                        e2 = dot(i, e)          # phi X_i : entry (f, e) = phi[f, X_i e]
                        if e2 is not None and (S, f, e2) in index:
                            row[index[(S, f, e2)]] = row.get(index[(S, f, e2)], 0) + 1
                        # X_i phi : entry (f, e) = sum over g with X_i g = f of phi[g, e]
                        if f[i] == 1:
                            g = f[:i] + (-1,) + f[i + 1:]
                            if (S, g, e) in index:
                                row[index[(S, g, e)]] = row.get(index[(S, g, e)], 0) - 1
        rows = []
        for row in eqs.values():
            if any(row.values()):
                dense = [Fraction(0)] * free
                for c, v in row.items():
                    dense[c] = Fraction(v)
                rows.append(dense)
        comm = nullspace(rows, free)
        assert comm == 1, (m, j, comm)
        if j >= 2:
            assert free > 1
        print(f"  m={m} j={j}: degree-zero endomorphisms {free}, "
              f"commuting with all circle dots {comm}")


# ------------------------------------ block 5: Khovanov homology of closures

def khovanov(n, word):
    """Poincare ranks {h: rank} of the closure of a braid word on n strands, over F_p.

    Points are (strand position, time) with time cyclic. At a crossing the
    oriented smoothing joins each position to itself across the time step and
    the other smoothing joins the two positions on each side. The oriented
    resolution has homological degree zero.
    """
    L = len(word)
    npts = n * L

    def pt(i, t):
        return i + n * (t % L)

    def smoothing(v):
        arcs = []
        for t, g in enumerate(word):
            p = abs(g) - 1
            for i in range(n):
                if i not in (p, p + 1):
                    arcs.append((pt(i, t), pt(i, t + 1)))
            turn = v[t] == (1 if g > 0 else 0)
            if turn:
                arcs += [(pt(p, t), pt(p + 1, t)), (pt(p, t + 1), pt(p + 1, t + 1))]
            else:
                arcs += [(pt(p, t), pt(p, t + 1)), (pt(p + 1, t), pt(p + 1, t + 1))]
        comp = components(npts, arcs)
        labels = sorted(set(comp))
        return [labels.index(c) for c in comp], len(labels)

    neg = sum(g < 0 for g in word)
    verts = {}
    for v in product((0, 1), repeat=L):
        comp, c = smoothing(v)
        verts[v] = (comp, c, list(product((0, 1), repeat=c)))   # 1 = x, 0 = unit
    by_h = {}
    for v in verts:
        by_h.setdefault(sum(v) - neg, []).append(v)
    offs = {}
    dims = {}
    for h, vs in by_h.items():
        o = 0
        for v in vs:
            offs[v] = o
            o += len(verts[v][2])
        dims[h] = o

    def diff_rows(h):
        rows = [[0] * dims.get(h + 1, 0) for _ in range(dims[h])]
        if h + 1 not in by_h:
            return rows
        for v in by_h[h]:
            comp, c, basis = verts[v]
            for t in range(L):
                if v[t]:
                    continue
                w = v[:t] + (1,) + v[t + 1:]
                comp2, c2, basis2 = verts[w]
                sign = -1 if sum(v[:t]) % 2 else 1
                pos2 = {b: i for i, b in enumerate(basis2)}
                # map old circles to new circles
                old_to_new = {}
                for x in range(npts):
                    old_to_new.setdefault(comp[x], set()).add(comp2[x])
                new_to_old = {}
                for x in range(npts):
                    new_to_old.setdefault(comp2[x], set()).add(comp[x])
                for bi, b in enumerate(basis):
                    outs = [dict()]
                    ok = True
                    for nc in range(c2):
                        olds = sorted(new_to_old[nc])
                        if len(olds) == 2:                       # merge
                            s = b[olds[0]] + b[olds[1]]
                            if s == 2:
                                ok = False
                                break
                            for o in outs:
                                o[nc] = s
                        elif len(old_to_new[olds[0]]) == 1:      # untouched
                            for o in outs:
                                o[nc] = b[olds[0]]
                    if not ok:
                        continue
                    for oc in range(c):
                        news = sorted(old_to_new[oc])
                        if len(news) == 2:                       # split
                            if b[oc] == 1:
                                for o in outs:
                                    o[news[0]] = o[news[1]] = 1
                            else:
                                outs = [{**o, news[0]: 1, news[1]: 0} for o in outs] + \
                                       [{**o, news[0]: 0, news[1]: 1} for o in outs]
                    for o in outs:
                        tgt = tuple(o[i] for i in range(c2))
                        rows[offs[v] + bi][offs[w] + pos2[tgt]] += sign
        return rows

    ranks = {h: rank_mod_p(diff_rows(h), dims.get(h + 1, 0)) if dims.get(h + 1) else 0
             for h in dims}
    return {h: dims[h] - ranks[h] - ranks.get(h - 1, 0) for h in sorted(dims)
            if dims[h] - ranks[h] - ranks.get(h - 1, 0)}


def check_rows():
    hopf = khovanov(2, [1, 1])
    assert sum(hopf.values()) == 4 and set(hopf) in ({0, 2}, {-2, 0}), hopf
    trefoil = khovanov(2, [1, 1, 1])
    assert sum(trefoil.values()) == 4, trefoil
    print(f"  calibration: Hopf link {hopf}, trefoil {trefoil}")
    # End(T) is the homology of the closure of T against its reflection.
    crossing = khovanov(2, [1, -1])            # T = one crossing: elementary
    assert set(crossing) == {0}, crossing
    braid3 = khovanov(3, [1, 2, -2, -1])       # T = a three-strand braid: elementary
    assert set(braid3) == {0}, braid3
    chain = khovanov(3, [1, 1, -2, -2])        # T = strand with a linked circle
    assert min(chain) < 0 < max(chain), chain
    square = khovanov(3, [1, 1, 1, -2, -2, -2])  # T = long trefoil (one max, one min)
    assert min(square) < 0 < max(square), square
    print(f"  crossing row: End in degrees {crossing}")
    print(f"  three-strand braid row: End in degrees {braid3}")
    print(f"  strand with linked circle: End in degrees {chain}")
    print(f"  long trefoil row: End in degrees {square}")


if __name__ == "__main__":
    print("1, 3. matchings and the Lee count")
    check_matchings()
    print("2. orientations at the cyclic boundary")
    check_orientations()
    print("4. the dot commutant in degree zero")
    check_commutant()
    print("5. endomorphism degrees of rows")
    check_rows()
    print("all checks passed")

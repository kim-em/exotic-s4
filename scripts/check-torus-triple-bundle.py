#!/usr/bin/env python3
"""Normal-form checks in the bundle group for scripts/torus-triple-complement.g.

No dependencies. Every block prints OK or raises.

The bundle group of X (2.4)-(2.5) is F(p, q, y) x| F(b, c), with (path order)
    b^-1 q b = p,   b^-1 p b = p q p^-1,   b^-1 y b = y,
    c^-1 p c = p,   c^-1 q c = (qy) q (qy)^-1,   c^-1 y c = (qy) y (qy)^-1,
so equality of words is decided by moving base letters to the left. The corner relation
x7 = q^-2 is not imposed here; where it is used this is said.

Block 1: fibres and leg sections of the six handle-bar seams commute as they should, and
         the three sections of each seam multiply to the Euler power of the fibre
         (X Table 1). For seam 0 the identity holds after the corner filling.
Block 2: the elements comparing the two bases at the slots 0|6, 1|3, 2|3, 1|7.
"""


def inv(w):
    return [(l, -e) for (l, e) in reversed(w)]


def red(w):
    out = []
    for l, e in w:
        if out and out[-1][0] == l and out[-1][1] == -e:
            out.pop()
        else:
            out.append((l, e))
    return out


def mul(*ws):
    out = []
    for w in ws:
        out += w
    return red(out)


def pw(w, n):
    return mul(*([w] * n)) if n >= 0 else pw(inv(w), -n)


P, Q, Y, B, C = [[(l, 1)] for l in 'pqybc']
QY = mul(Q, Y)
beta = {'p': mul(P, Q, inv(P)), 'q': P, 'y': Y}            # f -> b^-1 f b
betainv = {'p': Q, 'q': mul(inv(Q), P, Q), 'y': Y}
gamma = {'p': P, 'q': mul(QY, Q, inv(QY)), 'y': mul(QY, Y, inv(QY))}   # f -> c^-1 f c
gammainv = {'p': P, 'q': mul(inv(QY), Q, QY), 'y': mul(inv(QY), Y, QY)}


def act(m, f):
    out = []
    for l, e in f:
        out += m[l] if e > 0 else inv(m[l])
    return red(out)


def nf(w):
    """(base word, fibre word) with w = base * fibre."""
    base, fib = [], []
    for l, e in w:
        if l in 'pqy':
            fib = red(fib + [(l, e)])
        else:
            fib = act((beta if e > 0 else betainv) if l == 'b' else
                      (gamma if e > 0 else gammainv), fib)
            base = red(base + [(l, e)])
    return tuple(base), tuple(fib)


def eq(u, v):
    return nf(mul(u, inv(v))) == ((), ())


def comm(u, v):
    return eq(mul(u, v), mul(v, u))


for l in 'pqy':
    assert act(beta, act(betainv, [(l, 1)])) == [(l, 1)]
    assert act(gamma, act(gammainv, [(l, 1)])) == [(l, 1)]

x7 = mul(C, Q, Y)
x6 = mul(B, B, P, Q)
z = inv(mul(P, Q, Y))
al = inv(mul(C, B))
x3 = mul(al, al, z)
s38 = mul(inv(P), al)
s39 = mul(al, z)
s18 = mul(inv(mul(B, x7)), Y)
s29 = mul(inv(mul(B, C)), z)

# Block 1
# seam 0: fibre p, sections x6, x3, c; e = 3
assert comm(P, x6) and comm(P, x3) and comm(P, C)
# c x6 (b^-1 x7 b) (x3 p^-1) = 1; the corner turns b^-1 x7 b into p^-2, so x6 x3 c = p^3
assert eq(mul(C, x6, inv(B), x7, B, x3, inv(P)), [])
# seam 3: fibre x3, sections s38, s39, p; e = 1
assert all(comm(x3, u) for u in (P, Q, Y, al))
assert eq(mul(s38, s38), mul(Y, x3)) and eq(mul(s39, s39), mul(z, x3))
assert eq(mul(s38, s39, P), x3)
# seam 1: fibre y, sections b, x7, s18; e = 1
assert comm(Y, B) and comm(Y, x7) and comm(Y, s18) and eq(mul(B, x7, s18), Y)
# seam 2: fibre z, sections b, c, s29; e = 1
assert comm(z, B) and comm(z, C) and comm(z, s29) and eq(mul(B, C, s29), z)
# seam 4: fibre b, sections x6, y, z; e = 2
assert comm(B, x6) and comm(B, Y) and comm(B, z) and eq(mul(x6, Y, z), mul(B, B))
# seam 5: fibre c, sections p, x7, z; e = 1
assert comm(C, P) and comm(C, x7) and comm(C, z) and eq(mul(P, x7, z), C)
# seams 6 and 7: fibres x6, x7 central in <p, q, b>, <q, y, c>; (b p)^2 = x6
assert comm(x6, P) and comm(x6, Q) and comm(x6, B)
assert comm(x7, Q) and comm(x7, Y) and comm(x7, C)
assert eq(pw(mul(B, P), 2), x6)
print("Block 1 OK")

# Block 2
# 0|6: b^-1 carries (q, x6) to (p, x6)
assert eq(mul(inv(B), Q, B), P) and comm(B, x6)
# 1|3: y^-1 b commutes with y and carries s38 to s18
g = mul(inv(Y), B)
assert comm(g, Y) and eq(mul(g, s38, inv(g)), s18)
# 2|3: c^-1 commutes with z and carries s39 to s29
assert eq(mul(inv(C), s39, C), s29)
# 1|7: q^-1 carries (q y q^-1, x7) to (y, x7)
assert eq(mul(inv(Q), Q, Y, inv(Q), Q), Y) and comm(Q, x7)
print("Block 2 OK")

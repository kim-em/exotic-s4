#!/usr/bin/env python3
"""Computer algebra checks for blueprint/spikes/X-product-bar.md.

Requires sympy. Every block prints OK or raises.

Block 1: the three polynomial identities behind `ExoticS4.Spikes.ProductBar.not_externalRigid`
         (also proved in Lean as `trace_identity`, `det_identity`, `variation_identity`).
Block 2: the twist family in matrices: for generic 2x2 matrices of determinant one the
         commutator is unchanged by A -> A (n + nu B), and the trace and determinant of the
         twisted generator are the polynomials used in Block 1.
Block 3: a matched point of the product-bar sphere satisfying the open conditions
         `Nondegenerate` (exact arithmetic in a quadratic extension tower).
Block 4: the special affine line {z = 2, x - y = const} on a Fricke cubic, and the
         anti-invariance of the Fricke residue form under (X, z) -> (-X, -z).
"""
from sympy import (symbols, expand, simplify, Matrix, sqrt, Rational, eye, diff, together,
                   radsimp)

m, X, y1, y2, Z1, Z2 = symbols('m X y1 y2 Z1 Z2')


def kappa(a, b, c):
    """Trace of the commutator in terms of tr A, tr B, tr AB."""
    return a**2 + b**2 + c**2 - a*b*c - 2


def polys(m, X, y1, y2, Z1, Z2):
    ns = X*(m*(2*Z1 - X*y1) - (2*Z2 - X*y2))
    nt = m*ns
    n1 = X**2*(m**2 - 1) - (m*Z1 - Z2)**2 - X*y2*(m*Z1 - Z2)
    n2 = n1 + (m*Z1 - Z2)*(m*(2*Z1 - X*y1) - (2*Z2 - X*y2))
    return ns, nt, n1, n2


# Block 1
ns, nt, n1, n2 = polys(m, X, y1, y2, Z1, Z2)
T = n1*X + nt*Z1
D = n1**2 + n1*nt*y1 + nt**2
G = n1*X*(2*Z1 - X*y1) + nt*(Z1**2 - X**2)
assert expand(T - (n2*X + ns*Z2)) == 0
assert expand(D - (n2**2 + n2*ns*y2 + ns**2)) == 0
assert expand(T**2 - X**2*D - nt*G) == 0
print('Block 1 OK: trace, determinant and variation identities')

# Block 2
a, b, c, e, f, g, n, nu = symbols('a b c e f g n nu')
A = Matrix([[a, b], [c, (1 + b*c)/a]])
B = Matrix([[e, f], [g, (1 + f*g)/e]])
M = n*eye(2) + nu*B
A2 = A*M
comm = lambda P, Q: P*Q*P.inv()*Q.inv()
assert simplify(comm(A2, B) - comm(A, B)) == Matrix.zeros(2, 2)
assert simplify(M.det() - (n**2 + n*nu*B.trace() + nu**2)) == 0
assert simplify(A2.trace() - (n*A.trace() + nu*(A*B).trace())) == 0
assert simplify(comm(A, B).trace() - kappa(A.trace(), B.trace(), (A*B).trace())) == 0
print('Block 2 OK: twisting by the commutant of B')

# Block 3: polygon traces t = (x, y, X, Y); bar 03 has (tr a, tr b, tr [a,b]) = (x, y, x),
# bar 12 has (X, Y, y), bar 45 has (X, x, Y).
x_, y_, X_, Y_ = Rational(3), Rational(5), Rational(7), Rational(11)


def third(p, q, k):
    """A root z of kappa(p, q, z) = k."""
    return (p*q + sqrt(p**2*q**2 - 4*(p**2 + q**2 - 2 - k)))/2


z1 = third(x_, y_, x_)
Z1v = third(X_, Y_, y_)
Z2v = third(X_, x_, Y_)
assert simplify(kappa(x_, y_, z1) - x_) == 0
assert simplify(kappa(X_, Y_, Z1v) - y_) == 0
assert simplify(kappa(X_, x_, Z2v) - Y_) == 0
w1 = 2*Z1v - X_*Y_
w2 = 2*Z2v - X_*x_
m0 = w2/w1
_, _, n1_0, _ = polys(0, X_, Y_, x_, Z1v, Z2v)
_, nt_m0, n1_m0, _ = polys(m0, X_, Y_, x_, Z1v, Z2v)
assert w1 != 0 and simplify(n1_0) != 0 and abs(complex(n1_m0)) > 1e-9
assert abs(complex(nt_m0)) < 1e-9
print('Block 3 OK: a matched point with Nondegenerate; n1(0) = %s, n1(m0) ~ %.6f'
      % (radsimp(simplify(n1_0)), complex(n1_m0).real))

# Block 4
xx, yy, zz, s = symbols('x y z s')
kap = symbols('k')
line = kappa(s + kap, s, 2)
assert expand(line - (kap**2 + 2)) == 0
F = kappa(xx, yy, zz)
omega = 1/diff(F, zz)            # dx dy / F_z on a level set of F
flip = omega.subs({xx: -xx, zz: -zz}, simultaneous=True)
# under (x, z) -> (-x, -z): dx dy -> -dx dy and F_z -> -F_z, so the form is invariant on
# the surface, while the 4-form dx dy dX dY / (w1 w2 w3) on the matched variety changes sign
# (one differential and two of the three partial derivatives change sign).
assert simplify(flip + omega) == 0
print('Block 4 OK: special affine line on z = 2; sign of the residue forms')

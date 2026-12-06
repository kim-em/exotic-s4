"""Verify the characteristic-three branch and quartic tests in blueprint/spikes/U04.md.

Elements of F_27 are triples of coefficients in ascending powers of z, with z^3=z+1.
The tests use only exact arithmetic and work with a squarefreeness test before any
normalization of the quartic invariants by 27.
"""
from itertools import product


class F:
    def __init__(self, value):
        if isinstance(value, F):
            self.coeffs = value.coeffs
        elif isinstance(value, int):
            self.coeffs = (value % 3, 0, 0)
        else:
            self.coeffs = value

    def __eq__(self, other):
        return self.coeffs == F(other).coeffs

    def __bool__(self):
        return self != 0

    def __neg__(self):
        return F(tuple(-coefficient % 3 for coefficient in self.coeffs))

    def __add__(self, other):
        return F(tuple((a + b) % 3 for a, b in zip(self.coeffs, F(other).coeffs)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + -F(other)

    def __rsub__(self, other):
        return F(other) + -self

    def __mul__(self, other):
        coefficients = [0] * 5
        for i, a in enumerate(self.coeffs):
            for j, b in enumerate(F(other).coeffs):
                coefficients[i + j] += a * b
        for i in (4, 3):
            coefficients[i - 3] += coefficients[i]
            coefficients[i - 2] += coefficients[i]
        return F(tuple(coefficient % 3 for coefficient in coefficients[:3]))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = F(1)
        for _ in range(exponent):
            result *= self
        return result

    def __truediv__(self, other):
        divisor = F(other)
        assert divisor
        return self * divisor**25

    def __rtruediv__(self, other):
        return F(other) / self


# The cubic has no root in F_3. Also check the inverse algorithm on all elements.
assert all((x**3 - x - 1) % 3 != 0 for x in range(3))
for coefficients in product(range(3), repeat=3):
    element = F(coefficients)
    if element:
        assert element * element**25 == 1


def mul(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in (0, 1)) for i in (0, 1) for j in (0, 1))


def inv(a):
    assert a[0] * a[3] - a[1] * a[2] == 1
    return (a[3], -a[1], -a[2], a[0])


def po(a, exponent):
    result = (F(1), F(0), F(0), F(1))
    if exponent < 0:
        a, exponent = inv(a), -exponent
    for _ in range(exponent):
        result = mul(result, a)
    return result


def tr(a):
    return a[0] + a[3]


def knot_point(n, a, expected):
    q = F((0, 0, 1))
    c = q + 1 / q
    d = c - a
    u = (q, F(0), F(0), 1 / q)
    v = (a, F(1), a*d - 1, d)
    twist = po(mul(inv(u), v), 2)
    w = mul(po(mul(v, inv(u)), 2), po(mul(inv(v), u), 2))
    assert w == mul(mul(mul(u, twist), inv(u)), inv(twist))
    m = po(w, n)
    assert mul(m, u) == mul(v, m)
    s, t = tr(w), tr(mul(u, inv(v)))
    d0, delta = (t - 2)*(t + 2 - c*c), c*c - 4
    assert t not in (0, 1, 2) and c*(s*s - 4)*d0*delta*(delta - d0)*(delta - 2*d0)

    # Compute L_n from the Chebyshev recurrence in (3.4), independently of 1/t.
    m_abs = -n
    prev, curr = F(0), F(1)
    for _ in range(m_abs):
        prev, curr = curr, s*curr - prev
    L = (1 - curr/prev) / (s - 2)
    y = 1/t
    assert y*y - (1 + 2*L)*y + L == 0
    derivative = 2*y - 1 - 2*L
    assert derivative

    longitude = mul(mul(mul(inv(twist), inv(m)), twist), m)
    h = (tr(longitude)**2 - 4)/delta
    assert h and (c, s, t, h, derivative) == tuple(F(x) for x in expected)
    return (q, c, h)

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def remainder(p,q):
    p=p.copy()
    while p and len(p)>=len(q):
        factor=p[-1]/q[-1]
        start=len(p)-len(q)
        for j, qj in enumerate(q, start):
            p[j] -= factor * qj
        trim(p)
    return p


first = knot_point(-14, F((1, 2, 1)), ((1, 1, 0), (1, 1, 0), (2, 2, 0), (1, 0, 0), (1, 1, 0)))
second = knot_point(-26, F((1, 2, 2)), ((1, 1, 0), (0, 1, 2), (0, 1, 2), (1, 2, 2), (1, 2, 2)))
q, c, h = first
Q, C, H = second
T = q
x0 = 2 / (h*(4 - c*c))
y0 = c*x0 / 2
b = (x0 - 2)/h - (x0*x0 + y0*y0 + c*c - c*x0*y0 - 4)
e, E = 1/(q*q - 1), 1/(Q*Q - 1)
x = x0 + e*(-T + q*q*b/T)
y = y0 + q*e*(-T + b/T)
A, B = x*x - 4, (y - 2)/H - C*C + 4
quartic = [Q**4*E*E*A*B*B, 4*Q*E*B, -2*Q*Q*E*E*A*B - 4*A - 8, -4*Q*E, E*E*A]
assert b == F((0, 0, 2)) and B == F((0, 2, 2))
assert quartic == [F(a) for a in [(0, 0, 2), (2, 0, 1), (0, 2, 2), (2, 0, 2), (1, 0, 2)]]
derivative = trim([i*a for i, a in enumerate(quartic) if i])
degrees = [len(quartic)-1]
while derivative:
    degrees.append(len(derivative)-1)
    quartic, derivative = derivative, remainder(quartic, derivative)
assert degrees == [4, 3, 2, 1, 0] and quartic == [F((0, 0, 1))]
assert [(p - 1)//2 for p in (7, 13)] == [3, 6]
assert all((p - 1) % 3 == 0 and (p - 1) % 9 != 0 for p in (7, 13))
print("Verified two branch points, smooth conics, and the squarefree quartic over F_27.")

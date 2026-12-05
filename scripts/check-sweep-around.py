#!/usr/bin/env python3
"""Exact empty-braid gl2 coefficient check (MWW Section 3.3, N=2).

This evaluates the degree-zero components, not a full geometric movie.
Pigments r=(1,i), dot eigenvalues=(1/2,-1/2), cup=cap=(1,-i).
The decorated cup/cap uses X+Y. Arithmetic is in Q(i), at the generic value T=1/4.
"""
from fractions import Fraction as Q
from typing import NamedTuple


class Gaussian(NamedTuple):
    re: Q
    im: Q

    def __add__(self, other):
        return Gaussian(self.re + other.re, self.im + other.im)

    def __mul__(self, other):
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.re * other.im + self.im * other.re)

    def __neg__(self):
        return Gaussian(-self.re, -self.im)


zero = Gaussian(Q(0), Q(0))
one = Gaussian(Q(1), Q(0))
cup = cap = (one, Gaussian(Q(0), Q(-1)))
dot = (Gaussian(Q(1, 2), Q(0)), Gaussian(Q(-1, 2), Q(0)))

assert sum((cup[c] * cap[c] for c in range(2)), zero) == zero
assert sum((cup[c] * dot[c] * cap[c] for c in range(2)), zero) == one
print("old pigment | cup ; decorated cap | decorated cup ; cap")
for s in range(2):
    front = sum((cup[c] * ((dot[s] + dot[c]) * cap[c]) for c in range(2)), zero)
    back = sum(((cup[c] * (dot[s] + dot[c])) * cap[c] for c in range(2)), zero)
    alternate = sum((cup[c] * ((dot[c] + -dot[s]) * cap[c])
                     for c in range(2)), zero)
    assert front == back == alternate == one
    # Old-strand-dot transport is invisible to the sphere coefficient.
    assert dot[s] + -dot[s] == zero
    assert dot[s] + dot[s] != zero
    assert -front != one  # The check detects a global sign error.
    print(f"{s:11} | {front!s:19} | {back!s}")

# MWW Lemma 3.11: an odd half-state contributes -1 at BOTH RII ends.
assert (-1) ** 1 * (-1) ** 1 == 1
# Dropping preservation of the half-state allows a genuine minus sign.
assert (-1) ** 0 * (-1) ** 1 == -1
print("RII signs: odd/odd = +1; mismatched half-states = -1")

print("Both X+Y and Y-X normalize to +1: shaded R1 dot transport remains unchecked")

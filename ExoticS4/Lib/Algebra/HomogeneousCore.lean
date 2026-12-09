/-
The largest homogeneous ideal contained in a prime ideal of a graded commutative ring is prime.
-/
module

public import Mathlib

/-!
# Homogeneous core of a prime ideal

Paper X, Section 5.1 (M 2143–2150), step 4 of the pole-exclusion argument. The proof of
Theorem 5.A replaces a prime `p` (the support of a symbol action, restricted to a graded
subring) by the largest `p`-homogeneous ideal `p_h ⊆ p`, because the equalities available at a
common point are homogeneous and the pole bounds attached to them are degree-bounded. The
paper states (M l.2144–2146) that `p_h` "is prime" and that "this homogeneous prime retains all
the homogeneous equations just established and all finite pole bounds of the original point"
(M l.2146–2147).

Mathlib provides exactly this: `Ideal.homogeneousCore` (the largest homogeneous ideal contained
in an ideal) and `Ideal.IsPrime.homogeneousCore` (that for a prime `p`, its homogeneous core is
prime), in `Mathlib/RingTheory/GradedAlgebra/Radical.lean`. Both require the grading monoid
to be `[AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]`. The gradings actually
used in the proof of Theorem 5.A are supported on

* a line in `ℤ²` (the "total" grading of the symbol ring, `(a, b) ↦ r a + s b`; pullback of the
  `ℤ` grading along the inclusion of the line), and
* a bidegree grading `ℤ ×ₗ ℤ` (the `(h, q)`-bidegree, lexicographically ordered).

Both satisfy Mathlib's hypotheses, as `ℤ` is ordered-cancellative and the lex product of two
ordered-cancellative ordered additive commutative monoids is again one (`IsOrderedAddMonoid`
and `IsOrderedCancelAddMonoid` are registered on `α ×ₗ β` in
`Mathlib/Algebra/Order/Monoid/Prod.lean`). So the statement `homogeneousCore_isPrime` below is
applicable verbatim in both cases.

The contents of this file, all proved directly from Mathlib:

* `homogeneousCore_isPrime_int` (for `ℤ`-gradings): `(p.homogeneousCore 𝒜).toIdeal.IsPrime`.
* `homogeneousCore_isPrime_lex` (for lexicographic `ℤ ×ₗ ℤ` gradings): same statement.
* `homogeneous_mem_of_mem`: the homogeneous witnesses in `p` already lie in the core
  (Mathlib: `Ideal.mem_homogeneousCore_of_homogeneous_of_mem`).
* `homogeneousCore_le` (namespace-generic over the ordered cancellative monoid): the core is
  contained in `p` (Mathlib: `Ideal.toIdeal_homogeneousCore_le`).
* `homogeneousCore_mono`: `p ↦ homogeneousCore 𝒜 p` is monotone.

The role of the core in the pole argument: given a prime `q` and a homogeneous polynomial
equation `F = 0` holding at `q`, the coefficients of `F` are homogeneous for the symbol
grading, so every homogeneous equation that vanishes at `q` also vanishes at `p_h`, and any
finite pole bound (a statement about finitely many homogeneous coefficients) is retained by
`p_h`. This is the content of M l.2146–2147; the formalization records the membership facts in
`homogeneousCore_mem_of_homogeneous_of_mem` and leaves the pole-bound bookkeeping to the
Blueprint node `C13`.
-/

@[expose] public section

open GradedRing

namespace ExoticS4

namespace HomogeneousCore

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- The homogeneous core of a prime ideal is prime, for a `ℤ`-graded ring. This is the case of
a line in bidegree space (the grading used for the total-pole-order argument). -/
theorem homogeneousCore_isPrime_int (𝒜 : ℤ → σ) [GradedRing 𝒜] {p : Ideal A} (hp : p.IsPrime) :
    (p.homogeneousCore 𝒜).toIdeal.IsPrime :=
  Ideal.IsPrime.homogeneousCore hp

/-- The homogeneous core of a prime ideal is prime, for a `ℤ ×ₗ ℤ`-graded ring. This is the
bidegree case used for the `(h, q)` grading of the page categories; Mathlib's hypotheses
(`LinearOrder`, `IsOrderedCancelAddMonoid`) hold for the lexicographic product of two linearly
ordered ordered-cancellative additive commutative monoids. -/
theorem homogeneousCore_isPrime_lex (𝒜 : (ℤ ×ₗ ℤ) → σ) [GradedRing 𝒜] {p : Ideal A}
    (hp : p.IsPrime) :
    (p.homogeneousCore 𝒜).toIdeal.IsPrime :=
  Ideal.IsPrime.homogeneousCore hp

/-- The homogeneous core is contained in the original prime. -/
theorem homogeneousCore_le (𝒜 : Type*) [AddCommMonoid 𝒜] [LinearOrder 𝒜]
    [IsOrderedCancelAddMonoid 𝒜] {𝔄 : 𝒜 → σ} [GradedRing 𝔄] (p : Ideal A) :
    (p.homogeneousCore 𝔄).toIdeal ≤ p :=
  Ideal.toIdeal_homogeneousCore_le 𝔄 p

/-- A homogeneous element of a prime ideal lies in its homogeneous core. -/
theorem homogeneous_mem_of_mem {ι : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] {𝒜 : ι → σ} [GradedRing 𝒜] {p : Ideal A} {x : A}
    (hx : SetLike.IsHomogeneousElem 𝒜 x) (hp : x ∈ p) :
    x ∈ (p.homogeneousCore 𝒜).toIdeal :=
  Ideal.mem_homogeneousCore_of_homogeneous_of_mem hx hp

/-- The core construction is monotone: `p ≤ q` implies `p_h ≤ q_h`. -/
theorem homogeneousCore_mono {ι : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] {𝒜 : ι → σ} [GradedRing 𝒜] {p q : Ideal A} (h : p ≤ q) :
    p.homogeneousCore 𝒜 ≤ q.homogeneousCore 𝒜 :=
  Ideal.homogeneousCore_mono 𝒜 h

end HomogeneousCore

end ExoticS4

/-
Square roots are integral over the base, and adjoining them preserves integrality.
-/
module

public import Mathlib

open Polynomial

/-!
# Adjoining square roots preserves integrality

Paper X, in the proof of Proposition 3.4 and again in the passage at l.2525–2530
("After adjoining square roots of the free generator determinants one may normalize those
generators to determinant one. … the ordinary determinant-one trace ring is integral over
its squared-trace subalgebra"), uses two algebraic facts:

* an element whose square lies in a subring `R ⊆ B` is integral over `R`;
* adjoining an integral element preserves integrality of the extension.

Both are standard; this file records them explicitly, in the forms used by the rest of
`ExoticS4` (existence of the witnessing monic polynomial, and integrality of `adjoin R S`
when every element of `S` is integral over `R`).
-/

@[expose] public section

namespace ExoticS4.SquareRootIntegral

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- If `x ^ n` lies in the image of `R`, then `x` is integral over `R`:
it is a root of the monic polynomial `X ^ n - C r`. -/
theorem isIntegral_of_pow_mem_algebraMap {x : B} {r : R} {n : ℕ} (hn : 0 < n)
    (h : x ^ n = algebraMap R B r) : IsIntegral R x := by
  refine ⟨X ^ n - C r, monic_X_pow_sub_C r hn.ne', ?_⟩
  simp [← h]

/-- If `x ^ 2` lies in the image of `R`, then `x` is integral over `R`. -/
theorem isIntegral_of_sq_mem_algebraMap {x : B} {r : R} (h : x ^ 2 = algebraMap R B r) :
    IsIntegral R x :=
  isIntegral_of_pow_mem_algebraMap (n := 2) two_pos h

/-- If every element of a set `S` is integral over `R`, then `R[S]` is an integral
`R`-algebra. -/
theorem isIntegral_adjoin {S : Set B} (hS : ∀ y ∈ S, IsIntegral R y) :
    _root_.Algebra.IsIntegral R (Algebra.adjoin R S) :=
  _root_.Algebra.IsIntegral.adjoin hS

/-- `R[x]` is an integral `R`-algebra when `x ^ 2` lies in the image of `R`
(the case used for generator determinants in paper X l.2526-2530). -/
theorem isIntegral_adjoin_of_sq {x : B} {r : R} (h : x ^ 2 = algebraMap R B r) :
    Algebra.IsIntegral R (Algebra.adjoin R {x}) :=
  isIntegral_adjoin (by rintro y (rfl : y = x); exact isIntegral_of_sq_mem_algebraMap h)

/-- If every member of a finite family is integral over `R`, then the subalgebra they
generate is integral over `R`. -/
theorem isIntegral_adjoin_range {ι : Type*} (f : ι → B) (h : ∀ i, IsIntegral R (f i)) :
    Algebra.IsIntegral R (Algebra.adjoin R (Set.range f)) :=
  isIntegral_adjoin (by rintro y ⟨i, rfl⟩; exact h i)

end ExoticS4.SquareRootIntegral

section LyingOver

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

/-- The lying-over theorem for an integral extension with `FaithfulSMul`: every prime `p` of
`R` has a prime of `S` lying over it. This is `Ideal.nonempty_primesOver` specialized. Used
for the “lift the point by integrality” step at paper X l.2530: a point of the squared-trace
quotient lifts to an algebraic point of the determinant-one trace ring. -/
theorem exists_prime_liesOver [Algebra.IsIntegral R S] [FaithfulSMul R S] (p : Ideal R)
    [p.IsPrime] : ∃ Q : Ideal S, Q.IsPrime ∧ Q.under R = p := by
  have hne : Nonempty (Ideal.primesOver p S) := inferInstance
  obtain ⟨Q⟩ := hne
  exact ⟨Q.1, Q.2.1, (Ideal.liesOver_iff _ _).mp Q.2.2 |>.symm⟩

end LyingOver

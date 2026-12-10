/-
Elimination identity of paper X, Lemma 4.1, over a field and over an arbitrary commutative ring.
-/
module

public import Mathlib

/-!
# Elimination identity

Paper X, Lemma 4.1 (l.1944–1949; blueprint `notes-A-sec4-5.md`, item C6). In a field, for
`L ≠ 0` and `c ≠ 0` (or, more generally, in a commutative ring for `L` and `c` units), with
`u = L + L⁻¹` and `v = c * L⁻¹ + L * c⁻¹`,

  `u² + v² − (c + c⁻¹) * u * v + (c − c⁻¹)² = 0`.

This is the step that eliminates the two free variables `L, u, v` in favor of `c` in the proof
of Lemma 4.1: the left-hand side is the "reducible-pair" polynomial whose vanishing forces
`End/J_e` to be zero at the pin.
-/

@[expose] public section

namespace ExoticS4

section Field

variable {K : Type*} [Field K] {L c : K}

/-- Paper X, Lemma 4.1 (l.1944–1949; blueprint `notes-A-sec4-5.md`, C6): with
`u = L + L⁻¹` and `v = c * L⁻¹ + L * c⁻¹` in a field, for `L ≠ 0` and `c ≠ 0`,
`u² + v² − (c + c⁻¹) * (u * v) + (c − c⁻¹)² = 0`. -/
theorem elimination_identity (hL : L ≠ 0) (hc : c ≠ 0) {u v : K} (hu : u = L + L⁻¹)
    (hv : v = c * L⁻¹ + L * c⁻¹) :
    u ^ 2 + v ^ 2 - (c + c⁻¹) * (u * v) + (c - c⁻¹) ^ 2 = 0 := by
  subst hu hv
  field_simp
  ring

end Field

section CommRing

variable {R : Type*} [CommRing R] {L c : R} [Invertible L] [Invertible c]

/-- Paper X, Lemma 4.1 (l.1944–1949; blueprint `notes-A-sec4-5.md`, C6), commutative-ring
form: for `L` and `c` units of a commutative ring, with `u = L + L⁻¹` and
`v = c * L⁻¹ + L * c⁻¹`,
`u² + v² − (c + c⁻¹) * (u * v) + (c − c⁻¹)² = 0`.

The proof is `linear_combination` with the two inverse laws; no field structure is used. -/
theorem elimination_identity_of_isUnit {u v : R} (hu : u = L + ⅟ L) (hv : v = c * ⅟ L + L * ⅟ c) :
    u ^ 2 + v ^ 2 - (c + ⅟ c) * (u * v) + (c - ⅟ c) ^ 2 = 0 := by
  subst hu hv
  have hL : L * ⅟ L = 1 := mul_invOf_self L
  have hc : c * ⅟ c = 1 := mul_invOf_self c
  linear_combination (-(c - ⅟ c) ^ 2) * hL + (-(L + ⅟ L) ^ 2) * hc

end CommRing

end ExoticS4

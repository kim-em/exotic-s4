/-
Elimination identity of paper X, Lemma 4.1, over a field.
-/
module

public import Mathlib

/-!
# Elimination identity

Paper X, Lemma 4.1 (l.1944–1949; blueprint `notes-A-sec4-5.md`, item C6). In a field, for
`L ≠ 0` and `c ≠ 0`, with `u = L + L⁻¹` and `v = c * L⁻¹ + L * c⁻¹`,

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

end ExoticS4

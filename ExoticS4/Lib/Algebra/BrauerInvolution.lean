/-
The Brauer-diagram involution `1 - SM` at loop value `2` (paper X, Section 4, M l.1770–1774).
-/
module

public import Mathlib

/-!
# The Brauer involution at loop value 2

Paper X, Section 4 (M l.1770–1774): "the braiding on `V ⊗ V` in `H^{0,0}` is `1 - SM`
(`M` the merge, `S` the split), `MS = 2`, so `(1 - SM)^2 = 1`." The algebraic content is:

* `one_sub_mul_sq`: if `M * S = 2` in a ring, then `(1 - S * M) * (1 - S * M) = 1`.
* `mul_mul_eq_two_mul`: the key computation `(S * M) * (S * M) = 2 * (S * M)`.
* `one_sub_mul_pow_two`: the same statement as `(1 - S * M) ^ 2 = 1`.

This is item C1 of `blueprint/notes-A-sec4-5.md` ("One line in any ring"), verified there in
the "Computations I checked" list (`(1 - SM)^2 = 1 - 2SM + S(MS)M = 1 with MS = 2`).
-/

@[expose] public section

namespace ExoticS4.BrauerInvolution

variable {R : Type*} [Ring R]

/-- The key computation: `(S * M) * (S * M) = 2 * (S * M)` follows from `M * S = 2`. -/
theorem mul_mul_eq_two_mul (S M : R) (h : M * S = 2) :
    S * M * (S * M) = 2 * (S * M) := by
  have h1 : S * M * (S * M) = S * (M * S) * M := by noncomm_ring
  rw [h1, h]
  noncomm_ring

/-- `1 - SM` is an involution when `MS = 2` (X l.1770–1774). -/
theorem one_sub_mul_sq (S M : R) (h : M * S = 2) :
    (1 - S * M) * (1 - S * M) = 1 := by
  have hrep := mul_mul_eq_two_mul S M h
  have expand : (1 - S * M) * (1 - S * M) = 1 - S * M - (S * M - S * M * (S * M)) := by
    noncomm_ring
  rw [expand, hrep]
  noncomm_ring

/-- `(1 - SM) ^ 2 = 1`. -/
theorem one_sub_mul_pow_two (S M : R) (h : M * S = 2) :
    (1 - S * M) ^ 2 = 1 := by
  rw [pow_two, one_sub_mul_sq S M h]

end ExoticS4.BrauerInvolution

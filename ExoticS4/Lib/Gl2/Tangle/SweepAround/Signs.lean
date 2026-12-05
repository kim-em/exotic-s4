/-
Cancellation of the paired Reidemeister II signs in MWW Lemma 3.11 and Section 3.6.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Web
public import Mathlib.Tactic.Ring

/-!
# The two RII signs must cancel

In Morrison–Walker–Wedrich, arXiv:1907.12194, Lemmas 3.10–3.11, only palindromic external
resolutions occur in the RII entrance/exit maps. If such a resolution has `2κ` thick edges,
the front/back discrepancy is `(-1)^κ`. In Section 3.6 the first half of the external state
is preserved along every nonzero RIII path, so the two discrepancies cancel.

`paired_signs_cancel` proves this finite matrix calculation, including off-diagonal middle
entries with the same `κ`. The support hypothesis is essential: arbitrary middle maps do not
permit sign cancellation. This is the scalar coefficient calculation in a common basis, not
an assertion that the as-yet-unconstructed RIII foam matrices have the required support.
No sl₂ projective sign convention is used: equality is exact over any commutative ring.
-/

@[expose] public section

namespace ExoticS4.Gl2.Tangle.SweepAround

open Web

variable {R : Type*} [CommRing R]

/-- The sign attached to a palindromic state with `2κ` thick edges (MWW Lemma 3.11). -/
def riiSign (κ : ℕ) : R := (-1) ^ κ

/-- The entrance and exit discrepancies have product +1, including odd `κ`. -/
theorem riiSign_sq (κ : ℕ) : (riiSign κ : R) * riiSign κ = 1 := by
  simp [riiSign, ← mul_pow]

/-- Entrywise cancellation when the middle component preserves the half-state count. -/
theorem paired_signs_entry (a m b : R) (κ ℓ : ℕ) (h : m ≠ 0 → κ = ℓ) :
    (a * riiSign κ) * m * (riiSign ℓ * b) = a * m * b := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [h hm]
    rw [show a * riiSign ℓ * m * (riiSign ℓ * b) =
      (a * m * b) * (riiSign ℓ * riiSign ℓ) by ring, riiSign_sq, mul_one]

/-- The RII entrance/exit signs cancel through a middle matrix preserving `κ` on its support.
This is the signed part of MWW §3.6. The matrices must be computed separately; this theorem
does not assert that arbitrary RIII representatives satisfy the support condition. -/
theorem paired_signs_cancel {I J K L : Type*} [Fintype J] [Fintype K]
    (a : Matrix I J R) (m : Matrix J K R) (b : Matrix K L R)
    (κ : J → ℕ) (ℓ : K → ℕ) (h : ∀ j k, m j k ≠ 0 → κ j = ℓ k) :
    ((fun i j => a i j * riiSign (κ j)) ⬝ m) ⬝
      (fun k l => riiSign (ℓ k) * b k l) = (a ⬝ m) ⬝ b := by
  ext i l
  change (∑ t, (∑ s, (a i s * riiSign (κ s)) * m s t) *
    (riiSign (ℓ t) * b t l)) = ∑ t, (∑ s, a i s * m s t) * b t l
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
    paired_signs_entry (a i s) (m s t) (b t l) (κ s) (ℓ t) (h s t)

end ExoticS4.Gl2.Tangle.SweepAround

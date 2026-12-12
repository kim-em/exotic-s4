/- Comparisons between matrices which keep the state. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.AlternatingState

/-!
# Comparisons between matrices which keep the state

A change of cuts keeps the state and the external degrees of a web. It can be composed with the
comparison of an RIII move (MWW Proposition 3.13), and the signs of the turnbacks at every second
crossing do not change.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory

variable {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} {n : ℕ}

/-- A matrix which keeps both external degrees, as the same front and back map. -/
def FilteredComparison.ofPreserves {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} (u : M ⟶ N)
    (hp : Preserves pM pN u) (hm : Preserves mM mN u) : FilteredComparison pM mM pN mN where
  front := u
  back := u
  front_filtered := fun i j h => (hp i j h).le
  back_filtered := fun i j h => (hm i j h).le
  agree := by
    funext i j
    by_cases h : u i j = 0
    · simp only [gradePart, h, ite_self]
    · simp only [gradePart, hp i j h, hm i j h, ite_true]

/-- The signs of the turnbacks at every second crossing cancel if a matrix keeps the state. -/
theorem alternatingSign_of_preserves {s : M.ι → Fin (2 * n + 1) → Bool}
    {t : N.ι → Fin (2 * n + 1) → Bool} {u : M ⟶ N} (h : Preserves s t u) :
    alternatingSign s t u = u := by
  funext i j
  by_cases hz : u i j = 0
  · simp only [alternatingSign, hz, smul_zero]
  · have e := riiSign_sq (R := ℤ) (alternatingCount (t j))
    simp only [alternatingSign, h i j hz]
    rw [show (riiSign (alternatingCount (t j)) : ℤ) * riiSign (alternatingCount (t j)) = 1 by
      linear_combination e, one_smul]

/-- Signs at every second crossing, between two matrices which keep the state. -/
theorem alternatingSign_conj {M' N' : Mat_ A} {s' : M'.ι → Fin (2 * n + 1) → Bool}
    {s : M.ι → Fin (2 * n + 1) → Bool} {t : N.ι → Fin (2 * n + 1) → Bool}
    {t' : N'.ι → Fin (2 * n + 1) → Bool} {u : M' ⟶ M} {v : N ⟶ N'} (hu : Preserves s' s u)
    (hv : Preserves t t' v) (g : M ⟶ N) :
    u ≫ alternatingSign s t g ≫ v = alternatingSign s' t' (u ≫ g ≫ v) := by
  conv_lhs => rw [← alternatingSign_of_preserves hu, ← alternatingSign_of_preserves hv]
  rw [alternatingSign_comp, alternatingSign_comp]

end ExoticS4.Gl2.Tangle.SweepAround

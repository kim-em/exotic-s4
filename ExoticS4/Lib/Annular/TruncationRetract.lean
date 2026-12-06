module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Descending a truncation triangle to a summand

Lift the middle idempotent to the lower truncation by orthogonality,
split it there, and complete the resulting arrow. Two triangle morphisms
exhibit its cone as a retract of the upper truncation (X 4216–4220).
-/

public section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a sorted truncation triangle, the lower component of an endomorphism
is unique. It suffices to test the one shifted endpoint. -/
private theorem cancel_truncation {L W H : C} {i : L ⟶ W} {p : W ⟶ H} {e : H ⟶ L⟦1⟧}
    (ht : Triangle.mk i p e ∈ distTriang C) (orth : ∀ f : L⟦(1 : ℤ)⟧ ⟶ H, f = 0)
    (a b : L ⟶ L) (eqn : a ≫ i = b ≫ i) : a = b := by
  have hz : (a - b) ≫ i = 0 := by simp [Preadditive.sub_comp, eqn]
  have hs := congrArg ((shiftFunctor C (1 : ℤ)).map) hz
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ ht ((a - b)⟦1⟧') (by simpa using hs)
  exact sub_eq_zero.mp ((shiftFunctor C (1 : ℤ)).map_injective (by simpa [orth g] using hg))

/-- Every retract of a sorted triangle admits a truncation triangle whose
endpoints are retracts of the corresponding original endpoints. It suffices
that idempotents split in the ambient perfect envelope (X 4219). -/
theorem retract_truncation [IsIdempotentComplete C] {L W H X : C}
    {i : L ⟶ W} {p : W ⟶ H} {e : H ⟶ L⟦1⟧} (ht : Triangle.mk i p e ∈ distTriang C)
    (r : Retract X W) (orth : ∀ f : L ⟶ H, f = 0)
    (orthNext : ∀ f : L⟦(1 : ℤ)⟧ ⟶ H, f = 0) :
    ∃ (L' H' : C) (_ : Retract L' L) (_ : Retract H' H)
      (j : L' ⟶ X) (q : X ⟶ H') (d : H' ⟶ L'⟦1⟧), Triangle.mk j q d ∈ distTriang C := by
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ ht (i ≫ r.r ≫ r.i) (orth _)
  change i ≫ r.r ≫ r.i = u ≫ i at hu
  have idem : u ≫ u = u := cancel_truncation ht orthNext _ _ (by
    rw [Category.assoc, ← hu, ← Category.assoc u i, ← hu]
    simp)
  obtain ⟨L', s, t, hst, hts⟩ := IsIdempotentComplete.idempotents_split L u idem
  let j := s ≫ i ≫ r.r
  have sj : j ≫ r.i = s ≫ i := by
    simp only [j, Category.assoc, hu, ← hts, reassoc_of% hst]
  have tj : i ≫ r.r = t ≫ j := by simp [j, ← Category.assoc t s, hts, ← reassoc_of% hu]
  obtain ⟨H', q, d, hd⟩ := distinguished_cocone_triangle j
  let a := completeDistinguishedTriangleMorphism _ _ hd ht s r.i sj
  let b := completeDistinguishedTriangleMorphism _ _ ht hd t r.r tj
  have h₁ : IsIso (a ≫ b).hom₁ := by change IsIso (s ≫ t); rw [hst]; infer_instance
  have h₂ : IsIso (a ≫ b).hom₂ := by change IsIso (r.i ≫ r.r); rw [r.retract]; infer_instance
  have h₃ := isIso₃_of_isIso₁₂ (a ≫ b) hd hd h₁ h₂
  let v := asIso (a ≫ b).hom₃
  have hv : a.hom₃ ≫ b.hom₃ = v.hom := rfl
  exact ⟨L', H', ⟨s, t, hst⟩, ⟨a.hom₃, b.hom₃ ≫ v.inv, by
    rw [← Category.assoc, hv, v.hom_inv_id]
    rfl⟩,
    j, q, d, hd⟩

end ExoticS4.Annular

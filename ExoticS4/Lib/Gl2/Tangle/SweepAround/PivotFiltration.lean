/- Filtration of the Gaussian maps used in MWW Lemma 3.12 (lines 674–683). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCancelEntries
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Filtration

/-! # Filtration and Gaussian cancellation

The two Gaussian maps respect the filtration when their correction terms
have the required grade inequalities. The same correction controls the
Schur differential after cancellation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

section Pivot

variable {A : Type*} [Category A] [Preadditive A]
  {K : Cx A} {s t : K.X.ι} {hst : s ≠ t}
  {ht : K.deg t = K.deg s + 1}
  {e : K.X.X s ≅ K.X.X t} {he : K.d s t = e.hom}

/-- The Gaussian projection is filtered when its correction terms respect the grades. -/
theorem pivotProjection_filtered (g : K.X.ι → ℤ)
    (hcorrect : ∀ j : (MatIndex.complement K.X s t).ι, K.d s j.val ≠ 0 →
      g t ≤ g j.val) :
    Filtered g (fun j : (MatIndex.complement K.X s t).ι => g j.val)
      (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f := by
  intro i j hij
  by_contra h
  apply hij
  have hn : i ≠ j.val := fun hEq => h (hEq ▸ le_rfl)
  rw [Cx.entryPivot_hom_apply, Mat_.id_apply_of_ne K.X i j.val hn]
  by_cases hi : i = t
  · have hz : K.d s j.val = 0 := by
      by_contra hne
      exact h (hi ▸ hcorrect j hne)
    rw [hz, Limits.comp_zero, Limits.comp_zero, sub_zero]
  · rw [Mat_.id_apply_of_ne K.X i t hi, Limits.zero_comp, sub_zero]

/-- The Gaussian inclusion is filtered when its diagonal and correction terms respect the grades. -/
theorem pivotInclusion_filtered (g : (MatIndex.complement K.X s t).ι → ℤ)
    (g' : K.X.ι → ℤ) (hdiag : ∀ i, g i ≤ g' i.val)
    (hcorrect : ∀ i, K.d i.val t ≠ 0 → g i ≤ g' s) :
    Filtered g g' (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f := by
  intro i j hij
  by_contra h
  apply hij
  have hn : i.val ≠ j := fun hEq => h (hEq ▸ hdiag i)
  rw [Cx.entryPivot_inv_apply, Mat_.id_apply_of_ne K.X i.val j hn]
  by_cases hj : s = j
  · have hz : K.d i.val t = 0 := by
      by_contra hne
      exact h (hj ▸ hcorrect i hne)
    simp only [hz, Limits.zero_comp, sub_zero]
  · rw [Mat_.id_apply_of_ne K.X s j hj, Limits.comp_zero, Limits.comp_zero, sub_zero]

/-- The Schur differential inherits the filtration when the pivot has equal endpoint grades.
In the correcting path, the inverse pivot then preserves the grade. -/
theorem pivotDifferential_filtered (g : K.X.ι → ℤ) (hd : Filtered g g K.d)
    (hp : g s = g t) :
    Filtered (fun i : (MatIndex.complement K.X s t).ι => g i.val)
      (fun j : (MatIndex.complement K.X s t).ι => g j.val)
      (K.entryPivot s t hst ht e he).complex.d := by
  intro i j hij
  by_contra h
  have hz : K.d i.val j.val = 0 := by
    by_contra hn
    exact h (hd _ _ hn)
  rw [Cx.entryPivot_d, hz, zero_sub] at hij
  by_cases hi : K.d i.val t = 0
  · exact hij (by simp only [hi, Limits.zero_comp, neg_zero])
  · have hj : K.d s j.val = 0 := by
      by_contra hn
      exact h ((hd _ _ hi).trans (hp ▸ hd _ _ hn))
    exact hij (by simp only [hj, Limits.comp_zero, neg_zero])

/-- An equal-grade pivot gives filtered projection and inclusion for a filtered differential. -/
theorem pivotEquiv_filtered (g : K.X.ι → ℤ) (hd : Filtered g g K.d)
    (hp : g s = g t) :
    Filtered g (fun i : (MatIndex.complement K.X s t).ι => g i.val)
        (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f ∧
      Filtered (fun i : (MatIndex.complement K.X s t).ι => g i.val) g
        (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f :=
  ⟨pivotProjection_filtered g (fun j hj => hp ▸ hd s j.val hj),
    pivotInclusion_filtered _ g (fun _ => le_rfl) (fun i hi => hp.symm ▸ hd i.val t hi)⟩

end Pivot

/-- A change of coordinates is filtered when the index equivalence does not lower grades. -/
theorem coordinateHom_filtered {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    {g : M.ι → ℤ} {g' : N.ι → ℤ} (hg : ∀ i, g i ≤ g' (e i)) :
    Filtered g g' (MatIndex.coordinateHom e c) := by
  intro i j h
  by_cases he : e i = j
  · exact he ▸ hg i
  · exact (h (by simp only [MatIndex.coordinateHom, dite_eq_right he])).elim

/-- The inverse change of coordinates is filtered under the reversed grade comparison. -/
theorem coordinateInv_filtered {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    {g : M.ι → ℤ} {g' : N.ι → ℤ} (hg : ∀ i, g' (e i) ≤ g i) :
    Filtered g' g (MatIndex.coordinateInv e c) := by
  intro j i h
  by_cases he : e i = j
  · exact he ▸ hg i
  · exact (h (by simp only [MatIndex.coordinateInv, dite_eq_right he])).elim

end ExoticS4.Gl2.Tangle.SweepAround

/- The all-negative Reidemeister III filtration in the sweep direction. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeMaps
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3NegativePivot
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3Support

/-! # A filtered all-negative sweep passage

MWW (3.4) and Lemma 3.12 (lines 649–683) pass behind a negative crossing
from `212` to `121`. Inserting the projection and inclusion of the adapted
source pivot into the Gaussian map changes its representative by a homotopy.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

/-- The all-negative sweep map, using the adapted source pivot before the
original Gaussian comparison (MWW (3.4), lines 649–667). -/
def negativeSweepInv {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    (right (P := P) (k := k) false).complex ⟶ (left false).complex :=
  (deloopIso false false).hom ≫
    negativeSweepCancellation.homotopyEquiv.hom ≫
    negativeSweepCancellation.homotopyEquiv.inv ≫
    (deloopIso false false).inv ≫ negativeInv

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The all-negative sweep map represents the original Gaussian homotopy class. -/
theorem negativeSweepInv_homotopic :
    Cx.Homotopic (negativeSweepInv (P := P) (k := k)) negativeInv := by
  simpa only [negativeSweepInv, Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc]
    using ((negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.hom_inv.comp_right
      (deloopIso false false).hom).comp_left ((deloopIso false false).inv ≫ negativeInv)

section Pivot

variable {A : Type*} [Category A] [Preadditive A]
  {K : Cx A} {s t : K.X.ι} {hst : s ≠ t}
  {ht : K.deg t = K.deg s + 1}
  {e : K.X.X s ≅ K.X.X t} {he : K.d s t = e.hom}

private theorem pivotHom_filtered (g : K.X.ι → ℤ)
    (hcorrect : ∀ j : (MatIndex.complement K.X s t).ι, K.d s j.val ≠ 0 →
      g t ≤ g j.val) :
    SweepAround.Filtered g (fun j : (MatIndex.complement K.X s t).ι => g j.val)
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

private theorem pivotInv_filtered (g : (MatIndex.complement K.X s t).ι → ℤ)
    (g' : K.X.ι → ℤ) (hdiag : ∀ i, g i ≤ g' i.val)
    (hcorrect : ∀ i, K.d i.val t ≠ 0 → g i ≤ g' s) :
    SweepAround.Filtered g g' (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f := by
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

end Pivot

private def rightInternal (i : (Bool × Bool) × Bool) : ℤ := crossingDegree false i.2

private def leftInternal (i : (Bool × Bool) × Bool) : ℤ := crossingDegree false i.1.1

local notation "K" => (deloopedComplex (P := P) (k := k) false false)
local notation "L" => (deloopedComplex (P := P) (k := k) true false)

/- These labels record the comparison of internal cochain degrees on a
degree-zero entry. Adding the common negative total degree yields MWW's
external homological degree at the two original endpoints. -/
private def rightLabel (i : (K).X.ι) : ℤ := rightInternal i.1

private def leftLabel (i : (L).X.ι) : ℤ := leftInternal i.1

open Classical in
private def adaptedRightLabel (i : (K).X.ι) : ℤ :=
  if i = negativeSweepSource ∨ i = negativeFirstTarget false then 0 else rightLabel i

private theorem right_degree (i : (K).X.ι) :
    (K).deg i = crossingDegree false i.1.1.1 + crossingDegree false i.1.1.2 +
      crossingDegree false i.1.2 := by
  obtain ⟨⟨⟨a, b⟩, c⟩, j⟩ := i
  exact resolution_deg (P := P) (k := k) false false a b c

private theorem rightLabel_nonneg (i : (K).X.ι) : 0 ≤ rightLabel i := by
  exact (show ∀ b : Bool, 0 ≤ crossingDegree false b from by decide) i.1.2

private theorem rightLabel_le (i : (K).X.ι) : rightLabel i ≤ 1 := by
  exact (show ∀ b : Bool, crossingDegree false b ≤ 1 from by decide) i.1.2

private theorem leftLabel_le (i : (L).X.ι) : leftLabel i ≤ 1 := by
  exact (show ∀ b : Bool, crossingDegree false b ≤ 1 from by decide) i.1.1.1

private theorem right_001_110_d_zero (i : (K).X.ι)
    (h : i.1 = ((true, true), false)) : (K).d negativeSweepSource i = 0 := by
  rw [delooped_d_apply]
  have hz : (right (P := P) (k := k) false).complex.d ((false, false), true)
      ((true, true), false) = 0 :=
    FoamCat.hom_ext (negativeCubeMatrix_zero_001110 (P := P) (k := k) false)
  have hz' : (word (P := P) (k := k) false false).complex.d negativeSweepSource.1 i.1 = 0 :=
    h ▸ hz
  rw [hz', Limits.zero_comp, Limits.comp_zero]

private theorem right_001_index (i : (K).X.ι)
    (h : i.1 = ((false, false), true)) : i = negativeSweepSource := by
  obtain ⟨a, b⟩ := i
  change a = vertex false false false false true at h
  subst a
  refine Sigma.ext rfl ?_
  exact heq_of_eq ((cast_inj (congrArg Mat_.ι
    (deloopedVertex_plain false false _ negativeSweepSource_ne_circle))).mp
      (PUnit.ext _ _))

private theorem adaptedProjection_filtered :
    SweepAround.Filtered (rightLabel (P := P) (k := k))
      (fun j : (negativeSweepCancellation (P := P) (k := k)).complex.X.ι => rightLabel j.val)
      (negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.hom.f := by
  apply pivotHom_filtered
  intro j hj
  have hd : (K).deg j.val = 2 := (K).d_deg _ _ hj
  have hb := (show ∀ a b c : Bool,
    crossingDegree false a + crossingDegree false b + crossingDegree false c = 2 →
    c = true ∨ ((a, b), c) = ((true, true), false) from by decide)
    j.val.1.1.1 j.val.1.1.2 j.val.1.2 ((right_degree j.val).symm.trans hd)
  rcases hb with h | h
  · change (1 : ℤ) ≤ crossingDegree false j.val.1.2
    exact h.symm ▸ le_rfl
  · exact (hj (right_001_110_d_zero j.val h)).elim

private theorem adaptedInclusion_filtered :
    SweepAround.Filtered
      (fun j : (negativeSweepCancellation (P := P) (k := k)).complex.X.ι => rightLabel j.val)
      adaptedRightLabel (negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.inv.f := by
  apply pivotInv_filtered
  · intro i
    rw [adaptedRightLabel, ite_eq_right (not_or.mpr i.property)]
  · intro i hi
    have hd := (K).d_deg i.val (negativeFirstTarget false) hi
    rw [negativeFirstTarget_deg, right_degree] at hd
    have hb := (show ∀ a b c : Bool,
      (2 : ℤ) = crossingDegree false a + crossingDegree false b + crossingDegree false c + 1 →
      c = false ∨ ((a, b), c) = ((false, false), true) from by decide)
      i.val.1.1.1 i.val.1.1.2 i.val.1.2 hd
    rcases hb with h | h
    · rw [adaptedRightLabel, ite_eq_left (Or.inl rfl)]
      change crossingDegree false i.val.1.2 ≤ 0
      exact h.symm ▸ le_rfl
    · exact (i.property.1 (right_001_index i.val h)).elim

private theorem originalFirstProjection_filtered :
    SweepAround.Filtered (adaptedRightLabel (P := P) (k := k))
      (fun j : (negativeOnceReduced (P := P) (k := k) false).X.ι => adaptedRightLabel j.val)
      (negativeFirstCancellation (P := P) (k := k) false).homotopyEquiv.hom.f := by
  apply pivotHom_filtered
  intro j _
  rw [adaptedRightLabel, ite_eq_left (Or.inr rfl)]
  unfold adaptedRightLabel
  split <;> first | exact le_rfl | exact rightLabel_nonneg _

private theorem originalSecondProjection_filtered :
    SweepAround.Filtered
      (fun j : (negativeOnceReduced (P := P) (k := k) false).X.ι => adaptedRightLabel j.val)
      (fun j : (negativeReducedComplex (P := P) (k := k) false).X.ι =>
        adaptedRightLabel j.val.val)
      (negativeSecondCancellation (P := P) (k := k) false).homotopyEquiv.hom.f := by
  apply pivotHom_filtered
  intro j hj
  have hd := (negativeOnceReduced (P := P) (k := k) false).d_deg
    (negativeReducedSource false) j.val hj
  change (negativeReducedComplex (P := P) (k := k) false).deg j =
    (negativeOnceReduced (P := P) (k := k) false).deg (negativeReducedSource false) + 1 at hd
  obtain ⟨n, rfl⟩ := (negativeNormalReducedIndex_bijective false).surjective j
  rw [negativeNormalReducedIndex_deg, negativeReducedSource_deg] at hd
  exact ((show ∀ n : Fin 5, -normalDegree n ≠ 2 + 1 from by decide) n hd).elim

private theorem originalSecondInclusion_filtered :
    SweepAround.Filtered
      (fun j : (negativeReducedComplex (P := P) (k := k) true).X.ι => leftLabel j.val.val)
      (fun j : (negativeOnceReduced (P := P) (k := k) true).X.ι => leftLabel j.val)
      (negativeSecondCancellation (P := P) (k := k) true).homotopyEquiv.inv.f := by
  apply pivotInv_filtered _ _ (fun _ => le_rfl)
  intro i _
  change leftLabel i.val.val ≤ 1
  exact leftLabel_le _

private theorem originalFirstInclusion_filtered :
    SweepAround.Filtered
      (fun j : (negativeOnceReduced (P := P) (k := k) true).X.ι => leftLabel j.val)
      leftLabel (negativeFirstCancellation (P := P) (k := k) true).homotopyEquiv.inv.f := by
  apply pivotInv_filtered _ _ (fun _ => le_rfl)
  intro i _
  change leftLabel i.val ≤ 1
  exact leftLabel_le _

private theorem coordinateHom_filtered {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    {g : M.ι → ℤ} {g' : N.ι → ℤ} (hg : ∀ i, g i ≤ g' (e i)) :
    SweepAround.Filtered g g' (MatIndex.coordinateHom e c) := by
  intro i j h
  by_cases he : e i = j
  · exact he ▸ hg i
  · exact (h (by simp only [MatIndex.coordinateHom, dite_eq_right he])).elim

private theorem coordinateInv_filtered {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    {g : M.ι → ℤ} {g' : N.ι → ℤ} (hg : ∀ i, g' (e i) ≤ g i) :
    SweepAround.Filtered g' g (MatIndex.coordinateInv e c) := by
  intro j i h
  by_cases he : e i = j
  · exact he ▸ hg i
  · exact (h (by simp only [MatIndex.coordinateInv, dite_eq_right he])).elim

private theorem retainedLabel_le (i : Fin 5) :
    adaptedRightLabel (negativeNormalExpandedIndex (P := P) (k := k) false i) ≤
      leftLabel (negativeNormalExpandedIndex (P := P) (k := k) true i) := by
  have hle : ∀ j : (K).X.ι, adaptedRightLabel j ≤ 1 := by
    intro j
    unfold adaptedRightLabel
    split
    · decide
    · exact rightLabel_le j
  have hz : ∀ j : (K).X.ι, rightLabel j = 0 → adaptedRightLabel j ≤ 0 := by
    intro j hj
    unfold adaptedRightLabel
    split
    · exact le_rfl
    · exact hj.le
  fin_cases i
  · exact hle _
  · exact hz _ rfl
  · have he := right_001_index
      (negativeNormalExpandedIndex (P := P) (k := k) false 2) rfl
    change adaptedRightLabel (negativeNormalExpandedIndex (P := P) (k := k) false 2) ≤ 0
    rw [he, adaptedRightLabel, ite_eq_left (Or.inl rfl)]
  · exact hz _ rfl
  · exact hz _ rfl

private theorem reducedCoordinates_filtered :
    SweepAround.Filtered
      (fun j : (negativeReducedComplex (P := P) (k := k) false).X.ι =>
        adaptedRightLabel j.val.val)
      (fun j : (negativeReducedComplex (P := P) (k := k) true).X.ι => leftLabel j.val.val)
      (negativeReducedIso (P := P) (k := k)).inv.f := by
  let E := negativeCoordinatesComplex (P := P) (k := k) false
  let D := negativeCoordinatesComplex (P := P) (k := k) true
  let e := negativeReducedCoordinates (P := P) (k := k) false
  let d := negativeReducedCoordinates (P := P) (k := k) true
  let g (i : Fin 5) := adaptedRightLabel (negativeNormalExpandedIndex (P := P) (k := k) false i)
  let g' (i : Fin 5) := leftLabel (negativeNormalExpandedIndex (P := P) (k := k) true i)
  let gR (j : (negativeReducedComplex (P := P) (k := k) false).X.ι) :=
    adaptedRightLabel j.val.val
  let gL (j : (negativeReducedComplex (P := P) (k := k) true).X.ι) := leftLabel j.val.val
  have h₁ : SweepAround.Filtered gR g
      (MatIndex.coordinateInv (M := E.X) e (fun _ => Iso.refl _)) :=
    coordinateInv_filtered (M := E.X) e (fun _ => Iso.refl _) (fun _ => le_rfl)
  have h₂ : SweepAround.Filtered g g'
      (MatIndex.coordinateInv (M := D.X) (N := E.X) (Equiv.refl (Fin 5))
        negativeCoordinatesCylinder) :=
    coordinateInv_filtered (M := D.X) (N := E.X) (Equiv.refl (Fin 5))
      negativeCoordinatesCylinder retainedLabel_le
  have h₃ : SweepAround.Filtered g' gL
      (MatIndex.coordinateHom (M := D.X) d (fun _ => Iso.refl _)) :=
    coordinateHom_filtered (M := D.X) d (fun _ => Iso.refl _) (fun _ => le_rfl)
  simp only [negativeReducedIso, Iso.trans_inv, Iso.symm_inv, Cx.comp_f, Category.assoc]
  exact h₁.comp (h₂.comp h₃)

private theorem sourceDeloop_filtered :
    SweepAround.Filtered rightInternal (rightLabel (P := P) (k := k))
      (deloopIso (P := P) (k := k) false false).hom.f := by
  intro i j hj
  by_cases h : i = j.1
  · exact h ▸ le_rfl
  · exact (hj (by simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
      dite_eq_right h])).elim

private theorem targetDeloop_filtered :
    SweepAround.Filtered (leftLabel (P := P) (k := k)) leftInternal
      (deloopIso (P := P) (k := k) true false).inv.f := by
  intro i j hj
  by_cases h : i.1 = j
  · exact h ▸ le_rfl
  · exact (hj (by simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
      dite_eq_right h])).elim

private theorem negativeSweepInv_internal_bound :
    SweepAround.Filtered rightInternal leftInternal (negativeSweepInv (P := P) (k := k)).f := by
  intro i j hij
  simp only [negativeSweepInv, negativeInv, negativeEquiv, Cx.HEquiv.trans,
    Cx.HEquiv.ofIso, Cx.HEquiv.symm, negativeReductionEquiv, negativeFirstEquiv,
    Cx.comp_f, Category.assoc, Iso.inv_hom_id_assoc] at hij
  exact (sourceDeloop_filtered.comp (adaptedProjection_filtered.comp
    (adaptedInclusion_filtered.comp (originalFirstProjection_filtered.comp
      (originalSecondProjection_filtered.comp (reducedCoordinates_filtered.comp
        (originalSecondInclusion_filtered.comp (originalFirstInclusion_filtered.comp
          targetDeloop_filtered)))))))) i j hij

/-- The all-negative sweep map is filtered in MWW external homological degree
(Lemma 3.12, lines 672–683). -/
theorem negativeSweepInv_filtered :
    SweepAround.Filtered (sweepExternalDegree false false false false)
      (sweepExternalDegree true false false false) (negativeSweepInv (P := P) (k := k)).f := by
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩ h
  have hd := (negativeSweepInv (P := P) (k := k)).deg _ _ h
  have hi := negativeSweepInv_internal_bound _ _ h
  change crossingDegree false d + crossingDegree false e + crossingDegree false f =
    crossingDegree false a + crossingDegree false b + crossingDegree false c + 0 at hd
  change crossingDegree false c ≤ crossingDegree false d at hi
  change -(crossingDegree false a + crossingDegree false b) ≤
    -(crossingDegree false e + crossingDegree false f)
  omega

end ExoticS4.Gl2.Tangle.ReidemeisterThree

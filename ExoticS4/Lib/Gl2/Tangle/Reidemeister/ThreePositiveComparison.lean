/-
The complete positive R3 reduced differential comparison (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveSchurCorner
/-!
# Equality of the positive R3 reduced differentials

Combine the two actual Schur corners with the four direct entries and the proved
six-entry support theorem. This compares the actual Gaussian reductions, with no
assumed chain compatibility (F l.1272–1283). Chain-map assembly is separate.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem normalReduced_03_right_plain :
    normalReducedDifferential (P := P) (k := k) false 0 3 =
      (normalVertexCylinder false 0).hom ≫
        (word false true).complex.d (normalVertex false 0) (normalVertex false 3) ≫
        (normalVertexCylinder false 3).inv := by
  have hz : (word (P := P) (k := k) false true).complex.d (normalVertex false 0)
      (vertex false true false true true) = 0 := positiveCube_zero_100011 false
  simp only [normalReducedDifferential_unfold, hz, Limits.zero_comp, sub_zero]

private theorem normalReduced_12_left_plain :
    normalReducedDifferential (P := P) (k := k) true 1 2 =
      (normalVertexCylinder true 1).hom ≫
        (word true true).complex.d (normalVertex true 1) (normalVertex true 2) ≫
        (normalVertexCylinder true 2).inv := by
  have hz : (word (P := P) (k := k) true true).complex.d (normalVertex true 1)
      (vertex true true false true true) = 0 := positiveCube_zero_100011 true
  simp only [normalReducedDifferential_unfold, hz, Limits.zero_comp, sub_zero]

private theorem normalReduced_03_left_coefficient (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) true 0 3).val σ σ =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)) := by
  rw [normalReducedDifferential_unfold]
  have hz : (word (P := P) (k := k) true true).complex.d (normalVertex true 0)
      (normalVertex true 3) = 0 := positiveCube_zero_001110 true
  simp only [hz, zero_sub, Preadditive.comp_neg, Preadditive.neg_comp,
    FoamCat.neg_val, Matrix.neg_apply]
  exact congrArg (fun x : R => -x)
    (positiveLeftSchurCorner_coefficient (P := P) (k := k) σ)

private theorem normalReduced_12_right_coefficient (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) false 1 2).val σ σ =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)) := by
  rw [normalReducedDifferential_unfold]
  have hz : (word (P := P) (k := k) false true).complex.d (normalVertex false 1)
      (normalVertex false 2) = 0 := positiveCube_zero_001110 false
  simp only [hz, zero_sub, Preadditive.comp_neg, Preadditive.neg_comp,
    FoamCat.neg_val, Matrix.neg_apply]
  exact congrArg (fun x : R => -x)
    (positiveRightSchurCorner_coefficient (P := P) (k := k) σ)

private theorem normalExpand_03_right_eq (σ : Fin 3 → Bool) :
    normalExpand false 0 σ = normalExpand false 3 σ ↔ σ 1 = σ 2 := by
  simp only [normalExpand_eq]
  decide +revert

private theorem normalExpand_12_left_eq (σ : Fin 3 → Bool) :
    normalExpand true 1 σ = normalExpand true 2 σ ↔ σ 0 = σ 2 := by
  simp only [normalExpand_eq]
  decide +revert

private theorem normalReduced_03_right_coefficient (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) false 0 3).val σ σ =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)) := by
  rw [normalReduced_03_right_plain, normalCube_transport_apply]
  norm_num [normalBits]
  rw [positiveCube_last]
  simp only [Bool.true_eq_false, ite_false, Bool.not_true, Bool.not_false,
    Matrix.neg_apply, Matrix.diagonal_apply, normalExpand_03_right_eq]
  have ha : (resolution false false true true).Adm (normalExpand false 0 σ) :=
    normalExpand_adm false 0 σ
  split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
    lastArc, Web.chi]

private theorem normalReduced_12_left_coefficient (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) true 1 2).val σ σ =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)) := by
  rw [normalReduced_12_left_plain, normalCube_transport_apply]
  norm_num [normalBits]
  rw [positiveCube_last]
  simp only [Bool.true_eq_false, ite_false, Bool.not_true, Bool.not_false,
    Matrix.neg_apply, Matrix.diagonal_apply, normalExpand_12_left_eq]
  have ha : (resolution true false true true).Adm (normalExpand true 1 σ) :=
    normalExpand_adm true 1 σ
  split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
    lastArc, Web.chi]

/-- The positive `0 → 3` Schur corner agrees with the opposite word's signed saddle. -/
theorem normalReduced_compare03 :
    normalReducedDifferential (P := P) (k := k) true 0 3 =
      normalReducedDifferential false 0 3 :=
  normalHom_ext fun σ => (normalReduced_03_left_coefficient σ).trans
    (normalReduced_03_right_coefficient σ).symm

/-- The positive `1 → 2` signed saddle agrees with the opposite word's Schur corner. -/
theorem normalReduced_compare12 :
    normalReducedDifferential (P := P) (k := k) true 1 2 =
      normalReducedDifferential false 1 2 :=
  normalHom_ext fun σ => (normalReduced_12_left_coefficient σ).trans
    (normalReduced_12_right_coefficient σ).symm

/-- The actual positive reduced differentials coincide in all common coordinates. -/
theorem normalReducedDifferential_eq (i j : Fin 5) :
    normalReducedDifferential (P := P) (k := k) true i j =
      normalReducedDifferential false i j := by
  refine normalReducedDifferential_ext ?_ i j
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [normalEdge] at h
  case «0».«2» => exact normalReduced_compare02 (P := P) (k := k)
  case «0».«3» => exact normalReduced_compare03 (P := P) (k := k)
  case «1».«2» => exact normalReduced_compare12 (P := P) (k := k)
  case «1».«3» => exact normalReduced_compare13 (P := P) (k := k)
  case «2».«4» => exact normalReduced_compare24 (P := P) (k := k)
  case «3».«4» => exact normalReduced_compare34 (P := P) (k := k)

end ExoticS4.Gl2.Tangle.ReidemeisterThree

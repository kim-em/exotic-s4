/-
Comparison of the actual negative R3 reductions (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCoefficients

/-! # Negative reduced R3 matrices
The actual Gaussian differential is transported through the subdivision cylinders.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem plainIndex_fst (w p : Bool)
    (i : (word (P := P) (k := k) w p).complex.X.ι) (h : i ≠ circleVertex w p) :
    (plainIndex w p i h).1 = i := rfl

private theorem splitCircleIndex_fst (w p b : Bool) :
    (splitCircleIndex (P := P) (k := k) w p b).1 = circleVertex w p := rfl

private theorem webEq_conjugate_val {C : Type} {S T X Y : FoamCat P k C}
    {V : Web C X.E} {W : Web C Y.E}
    (hX : X = (⟨X.E, V, X.shift⟩ : FoamCat P k C))
    (hY : Y = (⟨Y.E, W, Y.shift⟩ : FoamCat P k C))
    (e : S ≅ (⟨X.E, V, X.shift⟩ : FoamCat P k C))
    (e' : T ≅ (⟨Y.E, W, Y.shift⟩ : FoamCat P k C)) (f : X ⟶ Y) :
    (((e ≪≫ (eqToIso hX).symm).hom) ≫ f ≫
      ((e' ≪≫ (eqToIso hY).symm).inv)).val = e.hom.val ⬝ f.val ⬝ e'.inv.val := by
  cases X
  cases Y
  cases hX
  cases hY
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp, Category.comp_id,
    FoamCat.comp_val, Matrix.mul_assoc]


/-- Undo the ordinary-summand object transports in the actual Schur formula. -/
theorem negativeNormalReducedDifferential_schur (leftWord : Bool) (i j : Fin 5) :
    negativeNormalReducedDifferential (P := P) (k := k) leftWord i j =
      (negativeNormalVertexCylinder leftWord i).hom ≫
      ((word leftWord false).complex.d (negativeNormalVertex leftWord i)
        (negativeNormalVertex leftWord j) -
        (word leftWord false).complex.d (negativeNormalVertex leftWord i)
          (circleVertex leftWord false) ≫
        (circleVertexDelooping leftWord false).hom PUnit.unit true ≫
        (negativeFirstPivotIso leftWord).inv ≫
        (word leftWord false).complex.d (vertex leftWord false true false false)
          (negativeNormalVertex leftWord j)) ≫
      (negativeNormalVertexCylinder leftWord j).inv := by
  rw [negativeNormalReducedDifferential, negativeNormalReduced_d_schur]
  simp only [negativeNormalReducedCylinder, negativeNormalExpandedIndex,
    negativeFirstTarget, negativeFirstSource, delooped_d_apply, plainIndex_fst,
    splitCircleIndex_fst, plainIndex_inv,
    plainIndex_hom, splitCircleIndex_hom, negativeFirstExpandedIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    eqToIso.hom, eqToIso.inv, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The raw negative Schur matrix, retaining the actual incoming cap and inverse pivot. -/
def negativeSchurMatrix (w : Bool) (i j : Fin 5) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  let a := normalBits w i
  let b := normalBits w j
  negativeCubeMatrix (P := P) (k := k) w (!a.1.1) (!a.1.2) (!a.2) (!b.1.1) (!b.1.2) (!b.2) -
    negativeCubeMatrix (P := P) (k := k) w (!a.1.1) (!a.1.2) (!a.2) true false true ⬝
      (circleProjection (P := P) (k := k) w 2).val ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose ⬝
      negativeCubeMatrix (P := P) (k := k) w true false false (!b.1.1) (!b.1.2) (!b.2)

private theorem eqToHom_sameArcs_val {C : Type} {X : FoamCat P k C}
    {W : Web C X.E} (h : X = (⟨X.E, W, X.shift⟩ : FoamCat P k C)) :
    (eqToHom h).val = W.proj := by
  cases X
  cases h
  rfl

private theorem negative_left_cap_val :
    ((circleVertexDelooping (P := P) (k := k) true false).hom PUnit.unit true).val =
      (circleProjection (P := P) (k := k) true 2).val := by
  simp only [circleVertexDelooping_cap, FoamCat.comp_val, eqToHom_sameArcs_val]
  exact (circleProjection (P := P) (k := k) true 2).property.supported.proj_mul

private theorem negative_right_cap_val :
    ((circleVertexDelooping (P := P) (k := k) false false).hom PUnit.unit true).val =
      (circleProjection (P := P) (k := k) false 2).val := by
  simp only [circleVertexDelooping_cap, FoamCat.comp_val, eqToHom_sameArcs_val]
  exact (circleProjection (P := P) (k := k) false 2).property.supported.proj_mul

private theorem negative_left_inverse_val :
    (negativeFirstPivotIso (P := P) (k := k) true).inv.val =
      (negativeFirstMatrix (P := P) (k := k) true).transpose := rfl

private theorem negative_right_inverse_val :
    (negativeFirstPivotIso (P := P) (k := k) false).inv.val =
      (negativeFirstMatrix (P := P) (k := k) false).transpose := rfl

set_option maxHeartbeats 2000000 in
-- Normalize the twelve dependent cube presentations at the six possible entries.
/-- A common negative coefficient is the raw Schur matrix at the two encoded states. -/
theorem negativeNormalReducedDifferential_apply (w : Bool) (i j : Fin 5) (h : normalEdge j i)
    (σ τ : Fin 3 → Bool) :
    (negativeNormalReducedDifferential (P := P) (k := k) w i j).val σ τ =
      negativeSchurMatrix (P := P) (k := k) w i j
        (normalExpand w i σ) (normalExpand w j τ) := by
  rw [negativeNormalReducedDifferential_schur]
  cases w <;> fin_cases i <;> fin_cases j <;> norm_num [normalEdge] at h
  all_goals simp only [negativeNormalVertexCylinder, webEq_conjugate_val, Matrix.mul_assoc]
  all_goals erw [normalCylinder_hom_mul_apply, normalCylinder_mul_inv_apply]
  all_goals simp [negativeSchurMatrix, negativeCubeMatrix, sub_eq_add_neg,
    FoamCat.comp_val, negativeNormalVertex, normalBits, Matrix.mul_assoc,
    negative_left_cap_val, negative_right_cap_val,
    negative_left_inverse_val, negative_right_inverse_val]
  all_goals rfl

end ExoticS4.Gl2.Tangle.ReidemeisterThree

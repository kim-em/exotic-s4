/-
The right positive R3 Schur-corner coefficient (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveOrdinary
/-!
# The right positive R3 inverse-pivot zigzag

Compute the actual reflected inverse pivot and cup, then evaluate the right
Schur zigzag through the common subdivision cylinders (F l.1272–1283).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The reflected positive inverse pivot and cup have one boundary summand. -/
theorem positiveInverseCup_apply (w : Bool) (σ τ : Arcs → Bool) :
    ((positiveSecondMatrix (P := P) (k := k) w).transpose ⬝
      (circleInclusion (P := P) (k := k) w (-2)).val) σ τ =
      -(Web.chi ((resolution w true false false).Adm σ ∧
        (resolution w true false true).Adm τ ∧ boundary σ = boundary τ) *
          (((P.r (τ (.inl (.inl 2))))⁻¹ : Rˣ) : R)) := by
  rw [Matrix.mul_apply]
  erw [Finset.sum_eq_single (boundary σ)]
  all_goals simp only [Matrix.transpose_apply, positiveSecondMatrix_apply, Web.chi,
    and_true, Int.reduceNeg, circleInclusion_apply, eq_comm, Fin.isValue, ite_mul,
    one_mul, zero_mul, mul_ite, neg_mul, mul_zero, Finset.mem_univ, ne_eq,
    right_eq_ite_iff, zero_eq_neg, and_imp, forall_const, ↓forallImpEq,
    not_true_eq_false, IsEmpty.forall_iff]
  · split_ifs <;> simp_all [eq_comm]
  · exact fun h _ _ hh => (h hh).elim

private theorem positiveRight_corner_states (σ : Fin 3 → Bool) :
    (resolution false true true false).Adm (normalExpand false 1 σ) ∧
    ((resolution false true false false).Adm (normalExpand false 1 σ) ↔ σ 0 = σ 2) ∧
    (resolution false true false true).Adm (normalExpand false 2 σ) := by
  simp only [Web.Adm, normalExpand_eq, resolution_next, resolution_out, Set.mem_range]
  decide +revert

private theorem positiveRight_corner_colours (σ : Fin 3 → Bool) :
    normalExpand false 1 σ (middleArc false) = σ 0 ∧
    normalExpand false 1 σ middleTwo = σ 2 ∧
    normalExpand false 2 σ (.inl (.inl 1)) = σ 1 ∧
    normalExpand false 2 σ (.inl (.inl 2)) = σ 1 := by
  simp only [normalExpand_eq]
  decide +revert

private theorem boundary_normalExpand (w : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    boundary (normalExpand w i σ) = σ := by
  simp only [normalExpand_eq]
  decide +revert

/-- The right positive inverse-pivot zigzag has the common `0,2` coefficient. -/
theorem positiveRightSchur_raw (σ : Fin 3 → Bool) :
    ((positiveCubeMatrix (P := P) (k := k) false ((false, false), true)
        ((false, true), true) ⬝
      ((positiveSecondMatrix (P := P) (k := k) false).transpose ⬝
        (circleInclusion (P := P) (k := k) false (-2)).val)) ⬝
      positiveCubeMatrix (P := P) (k := k) false ((false, true), false)
        ((true, true), false)) (normalExpand false 1 σ) (normalExpand false 2 σ) =
      Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R) := by
  rw [positiveCube_middle, positiveCube_first]
  simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
  rw [Matrix.mul_diagonal, Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul,
    positiveInverseCup_apply]
  simp only [(positiveRight_corner_states σ).1, (positiveRight_corner_states σ).2.1,
    (positiveRight_corner_states σ).2.2, boundary_normalExpand,
    (positiveRight_corner_colours σ).1, (positiveRight_corner_colours σ).2.1,
    (positiveRight_corner_colours σ).2.2.1, (positiveRight_corner_colours σ).2.2.2]
  by_cases h : σ 0 = σ 2 <;> simp [Web.chi, h, mul_assoc]

private theorem eqToHom_sameArcs_inv_val {C : Type} {Y : FoamCat P k C}
    {W : Web C Y.E} (h : (⟨Y.E, W, Y.shift⟩ : FoamCat P k C) = Y) :
    (eqToHom h).val = W.proj := by
  cases Y
  cases h
  rfl

private theorem positiveRight_cup_val :
    ((circleVertexDelooping (P := P) (k := k) false true).inv false PUnit.unit).val =
      (circleInclusion (P := P) (k := k) false (-2)).val := by
  simp only [circleVertexDelooping_cup, FoamCat.comp_val, eqToHom_sameArcs_inv_val]
  exact (circleInclusion (P := P) (k := k) false (-2)).property.supported.mul_proj

private theorem positiveRight_inverse_val :
    (positiveSecondPivotIso (P := P) (k := k) false).inv.val =
      (positiveSecondMatrix (P := P) (k := k) false).transpose := rfl

set_option maxHeartbeats 1200000 in
-- Normalize the concrete nine-arc object transports before comparing matrix products.
/-- The actual right Schur zigzag has the common `0,2` saddle coefficient. -/
theorem positiveRightSchurCorner_coefficient (σ : Fin 3 → Bool) :
    ((normalVertexCylinder (P := P) (k := k) false 1).hom ≫
      ((word false true).complex.d (vertex false true false false true)
        (vertex false true false true true) ≫
      (positiveSecondPivotIso false).inv ≫
      (circleVertexDelooping false true).inv false PUnit.unit ≫
      (word false true).complex.d (vertex false true false true false)
        (vertex false true true true false)) ≫
      (normalVertexCylinder false 2).inv).val σ σ =
      Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R) := by
  rw [normalVertex_transport_apply (P := P) (k := k) false 1 2]
  simp only [FoamCat.comp_val, positiveRight_inverse_val, positiveRight_cup_val]
  have h := positiveRightSchur_raw (P := P) (k := k) σ
  unfold positiveCubeMatrix at h
  change (( (word (P := P) (k := k) false true).complex.d
      (vertex false true false false true) (vertex false true false true true)).val ⬝
      ((positiveSecondMatrix (P := P) (k := k) false).transpose ⬝
        (circleInclusion (P := P) (k := k) false (-2)).val) ⬝
      ((word (P := P) (k := k) false true).complex.d
        (vertex false true false true false) (vertex false true true true false)).val)
      (normalExpand false 1 σ) (normalExpand false 2 σ) = _ at h
  change (((word (P := P) (k := k) false true).complex.d
      (vertex false true false false true) (vertex false true false true true)).val ⬝
      ((positiveSecondMatrix (P := P) (k := k) false).transpose ⬝
        ((circleInclusion (P := P) (k := k) false (-2)).val ⬝
          ((word (P := P) (k := k) false true).complex.d
            (vertex false true false true false) (vertex false true true true false)).val)))
      (normalExpand false 1 σ) (normalExpand false 2 σ) = _
  simpa only [Matrix.mul_assoc] using h

end ExoticS4.Gl2.Tangle.ReidemeisterThree

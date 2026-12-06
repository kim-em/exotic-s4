/-
An actual positive R3 Schur-correction coefficient (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormalCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSecondPivot

/-!
# The left positive Schur corner

Compute the two actual signed cube edges in the cancellation zigzag, then its
coefficient after the explicit inverse pivot and common subdivision cylinders.
The complete surviving-complex comparison remains separate.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
private theorem boundary_normalExpand (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    boundary (normalExpand leftWord i σ) = σ := by
  rw [normalExpand_eq]
  decide +revert

private theorem corner_states (σ : Fin 3 → Bool) :
    (resolution true true true false).Adm (normalExpand true 0 σ) ∧
      ((resolution true true false false).Adm (normalExpand true 0 σ) ↔ σ 1 = σ 2) ∧
      (resolution true true false true).Adm (normalExpand true 3 σ) := by
  simp only [Web.Adm, normalExpand_eq, resolution_next, resolution_out, Set.mem_range]
  decide +revert

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]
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

private theorem first_true_web :
    ((first (P := P) (k := k) true).complex.X.X true).web = smoothing true false :=
  Web.ext (first_oriented_smoothing (P := P) (k := k)) rfl

private theorem second_true_web :
    ((second (P := P) (k := k) true).complex.X.X true).web = smoothing false false :=
  Web.ext (second_oriented_smoothing (P := P) (k := k)) rfl

private theorem first_false_web :
    ((first (P := P) (k := k) true).complex.X.X false).web = smoothing true true := rfl
private theorem second_false_web :
    ((second (P := P) (k := k) true).complex.X.X false).web = smoothing false true := rfl

/-- The signed `001 → 011` middle edge used by the left positive Schur correction. -/
theorem positiveLeftSchurMiddle_edge_val :
    ((word (P := P) (k := k) true true).complex.d
      (vertex true true false false true) (vertex true true false true true)).val =
      -Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution true true true false).Adm σ ∧
          σ (.inl (.inr 1)) = σ (.inl (.inr 2))) * (P.r (σ (.inl (.inr 1))) : R)) := by
  simp only [word, vertex, cond, left, stack_d_apply, tensor_d_apply]
  simp only [first_d_self, Pairing.map_zero_left,
    Pairing.map_zero_right, zero_add, add_zero, Mat_.id_apply_self,
    first_positive_sgn, Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, FoamCat.id_val]
  change -(((stack (stack (first (P := P) (k := k) true) (second true))
      (first true)).complex.X.X ((false, false), true)).web.proj ⬝
    Web.tmul (((stack (first (P := P) (k := k) true) (second true)).complex.X.X
        (false, false)).web.proj ⬝
      Web.tmul (smoothing true true).proj
        ((smoothing false true).saddleMat P (1 : Fin 3) (2 : Fin 3)))
      ((first (P := P) (k := k) true).complex.X.X true).web.proj) = _
  simp only [stack_obj, stackObject]
  simp only [first_true_web, first_false_web, second_false_web]
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  refine funext (fun (σ : Arcs → Bool) => ?_)
  by_cases h : (resolution true true true false).Adm σ
  · have hs : (stackWeb (smoothing true true) (smoothing false true)).Adm
        (σ ∘ Sum.inl) := stackWeb_adm_left h
    simp [Web.chi, h, hs,
      (show (stackWeb (stackWeb (smoothing true true) (smoothing false true))
        (smoothing true false)).Adm σ from h),
      smoothing_adm true true ((σ ∘ Sum.inl) ∘ Sum.inl),
      smoothing_adm false true ((σ ∘ Sum.inl) ∘ Sum.inr),
      smoothing_adm true false (σ ∘ Sum.inr)]
  · simp [Web.chi, h,
      (show ¬(stackWeb (stackWeb (smoothing true true) (smoothing false true))
        (smoothing true false)).Adm σ from h)]

/-- The `010 → 110` first edge used by the left positive Schur correction. -/
theorem positiveLeftSchurFirst_edge_val :
    ((word (P := P) (k := k) true true).complex.d
      (vertex true true false true false) (vertex true true true true false)).val =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution true true false true).Adm σ ∧
          σ (.inl (.inl 0)) = σ (.inl (.inl 2))) * (P.r (σ (.inl (.inl 0))) : R)) := by
  simp only [word, vertex, cond, left, stack_d_apply, tensor_d_apply]
  simp only [first_d_self, second_d_self,
    Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, FoamCat.id_val]
  change (((stack (stack (first (P := P) (k := k) true) (second true))
      (first true)).complex.X.X ((false, true), false)).web.proj ⬝
    Web.tmul (((stack (first (P := P) (k := k) true) (second true)).complex.X.X
        (false, true)).web.proj ⬝
      Web.tmul ((smoothing true true).saddleMat P (0 : Fin 3) (2 : Fin 3))
        ((second (P := P) (k := k) true).complex.X.X true).web.proj)
      (smoothing true true).proj) = _
  simp only [stack_obj, stackObject, first_false_web, second_true_web]
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  refine funext (fun (σ : Arcs → Bool) => ?_)
  by_cases h : (resolution true true false true).Adm σ
  · have hs : (stackWeb (smoothing true true) (smoothing false false)).Adm
        (σ ∘ Sum.inl) := stackWeb_adm_left h
    simp [Web.chi, h, hs,
      (show (stackWeb (stackWeb (smoothing true true) (smoothing false false))
        (smoothing true true)).Adm σ from h),
      smoothing_adm true true ((σ ∘ Sum.inl) ∘ Sum.inl),
      smoothing_adm false false ((σ ∘ Sum.inl) ∘ Sum.inr),
      smoothing_adm true true (σ ∘ Sum.inr)]
  · simp [Web.chi, h,
      (show ¬(stackWeb (stackWeb (smoothing true true) (smoothing false false))
        (smoothing true true)).Adm σ from h)]

private theorem eqToHom_sameArcs_inv_val {C : Type} {Y : FoamCat P k C}
    {W : Web C Y.E} (h : (⟨Y.E, W, Y.shift⟩ : FoamCat P k C) = Y) :
    (eqToHom h).val = W.proj := by
  cases Y
  cases h
  rfl

private theorem second_inverse_val :
    (positiveSecondPivotIso (P := P) (k := k) true).inv.val =
      (positiveSecondMatrix (P := P) (k := k) true).transpose := rfl

private theorem circle_cup_val :
    ((circleVertexDelooping (P := P) (k := k) true true).inv false PUnit.unit).val =
      (circleInclusion (P := P) (k := k) true (-2)).val := by
  simp only [circleVertexDelooping_cup, FoamCat.comp_val, eqToHom_sameArcs_inv_val]
  exact (circleInclusion (P := P) (k := k) true (-2)).property.supported.mul_proj

/-- The actual second-pivot zigzag has exactly the coefficient of the common
`1,2` saddle. Its negative is the new `001 → 110` Schur entry; the complete reduced
index comparison and the other entries are not asserted here. -/
theorem positiveLeftSchurCorner_coefficient (σ : Fin 3 → Bool) :
    ((normalVertexCylinder (P := P) (k := k) true 0).hom ≫
      ((word true true).complex.d (vertex true true false false true)
        (vertex true true false true true) ≫
      (positiveSecondPivotIso true).inv ≫
      (circleVertexDelooping true true).inv false PUnit.unit ≫
      (word true true).complex.d (vertex true true false true false)
        (vertex true true true true false)) ≫
      (normalVertexCylinder true 3).inv).val σ σ =
      Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R) := by
  simp only [normalVertexCylinder]
  rw [webEq_conjugate_val (normal_vertex_obj true 0) (normal_vertex_obj true 3)]
  rw [Matrix.mul_assoc, normalCylinder_hom_mul_apply, normalCylinder_mul_inv_apply]
  simp only [FoamCat.comp_val, positiveLeftSchurMiddle_edge_val, positiveLeftSchurFirst_edge_val]
  simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul]
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal]
  simp only [second_inverse_val, circle_cup_val, Matrix.mul_apply, Matrix.transpose_apply,
    positiveSecondMatrix_apply, circleInclusion_apply]
  simp only [boundary_normalExpand]
  rw [Finset.sum_eq_single σ]
  · simp only [(corner_states σ).1, (corner_states σ).2.1, (corner_states σ).2.2]
    by_cases h : σ 1 = σ 2
    all_goals simp [normalExpand_eq, normalColourLabels, normalArcNumber, Web.chi, h]
  · intro b _ hb
    simp [Web.chi, Ne.symm hb]
  · simp
end ExoticS4.Gl2.Tangle.ReidemeisterThree

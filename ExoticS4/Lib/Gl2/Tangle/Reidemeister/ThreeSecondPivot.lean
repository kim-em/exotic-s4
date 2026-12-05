/-
The second positive Reidemeister III Gaussian pivot (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePivots

/-!
# The second positive R3 pivot

The `false` circle summand at `010` maps isomorphically to `011` on both positive
braid words. This file proves the actual signed edge, the cup coefficient and
both inverse equations over the full equivariant foam lattice (F l.1272–1283).
The two positive pivots are now explicit; cancellation, the surviving-complex
comparison, negative pivots and the R3 chain equivalence remain separate work.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The second positive pivot uses the undotted cup at the circle and the last cube edge. -/
def positiveSecondPivot (leftWord : Bool) :
    (⟨Fin 3, smoothing leftWord true, -2⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      (word (P := P) (k := k) leftWord true).complex.X.X
        (vertex leftWord true false true true) :=
  (circleVertexDelooping leftWord true).inv false PUnit.unit ≫
    (word leftWord true).complex.d (vertex leftWord true false true false)
      (vertex leftWord true false true true)

/-- The matrix of the outgoing last-factor saddle, in the common arc presentation. -/
def positiveSecondEdgeMatrix (leftWord : Bool) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  match leftWord with
  | false => ((word (P := P) (k := k) false true).complex.d
      (vertex false true false true false) (vertex false true false true true)).val
  | true => ((word (P := P) (k := k) true true).complex.d
      (vertex true true false true false) (vertex true true false true true)).val

private theorem sgn_minus_one (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = -1) : K.sgn i i = -𝟙 (K.X.X i) := by
  simp [Cx.sgn, h, Mat_.id_apply_self, Int.negOnePow_neg, Units.smul_def]

private theorem differential_self_zero (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι) :
    K.d i i = 0 :=
  Classical.byContradiction fun h =>
    (show K.deg i ≠ K.deg i + 1 from by omega) (K.d_deg i i h)

/-- The upper two factors of the left word contribute a negative sign. -/
theorem positiveLeft_upper_sgn :
    (stack (first (P := P) (k := k) true) (second true)).complex.sgn
      (false, true) (false, true) =
        -𝟙 ((stack (first (P := P) (k := k) true) (second true)).complex.X.X
          (false, true)) := sgn_minus_one _ _ rfl

/-- The upper two factors of the right word have the same degree -1 sign. -/
theorem positiveRight_upper_sgn :
    (stack (second (P := P) (k := k) true) (first true)).complex.sgn
      (false, true) (false, true) =
        -𝟙 ((stack (second (P := P) (k := k) true) (first true)).complex.X.X
          (false, true)) := sgn_minus_one _ _ rfl

/-- The active tail of the last crossing. -/
def lastArc (leftWord : Bool) : Arcs := .inr (if leftWord then 0 else 1)

private theorem first_positive_false_web :
    ((first (P := P) (k := k) true).complex.X.X false).web = smoothing true true := rfl

private theorem second_positive_false_web :
    ((second (P := P) (k := k) true).complex.X.X false).web = smoothing false true := rfl

private theorem first_positive_true_web :
    ((first (P := P) (k := k) true).complex.X.X true).web = smoothing true false :=
  Web.ext (first_oriented_smoothing (P := P) (k := k)) rfl

private theorem second_positive_true_web :
    ((second (P := P) (k := k) true).complex.X.X true).web = smoothing false false :=
  Web.ext (second_oriented_smoothing (P := P) (k := k)) rfl

/-- The signed last-factor saddle in the positive cube. -/
theorem positive_second_edge_val (leftWord : Bool) :
    positiveSecondEdgeMatrix (P := P) (k := k) leftWord =
      -Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution leftWord true false true).Adm σ ∧
          σ (lastArc leftWord) = σ (.inr 2)) * (P.r (σ (lastArc leftWord)) : R)) := by
  cases leftWord <;>
    simp only [positiveSecondEdgeMatrix, word, vertex, cond, left, right,
      stack_d_apply, tensor_d_apply, differential_self_zero, Pairing.map_zero_left,
      zero_add, positiveLeft_upper_sgn, positiveRight_upper_sgn,
      Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, FoamCat.id_val]
  case false =>
    change -(((stack (stack (second (P := P) (k := k) true) (first true))
      (second true)).complex.X.X ((false, true), false)).web.proj ⬝
        Web.tmul ((stack (second (P := P) (k := k) true) (first true)).complex.X.X
          (false, true)).web.proj ((smoothing false true).saddleMat P (1 : Fin 3) (2 : Fin 3))) = _
    simp only [stack_obj, stackObject, first_positive_true_web, second_positive_false_web]
    change -((resolution false true false true).proj ⬝
      Web.tmul (stackWeb (smoothing false true) (smoothing true false)).proj
        ((smoothing false true).saddleMat P (1 : Fin 3) (2 : Fin 3))) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution false true false true).Adm σ
    · have hs : (stackWeb (smoothing false true) (smoothing true false)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, lastArc]
    · simp [Web.chi, h]
  case true =>
    change -(((stack (stack (first (P := P) (k := k) true) (second true))
      (first true)).complex.X.X ((false, true), false)).web.proj ⬝
        Web.tmul ((stack (first (P := P) (k := k) true) (second true)).complex.X.X
          (false, true)).web.proj ((smoothing true true).saddleMat P (0 : Fin 3) (2 : Fin 3))) = _
    simp only [stack_obj, stackObject, second_positive_true_web, first_positive_false_web]
    change -((resolution true true false true).proj ⬝
      Web.tmul (stackWeb (smoothing true true) (smoothing false false)).proj
        ((smoothing true true).saddleMat P (0 : Fin 3) (2 : Fin 3))) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution true true false true).Adm σ
    · have hs : (stackWeb (smoothing true true) (smoothing false false)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, lastArc]
    · simp [Web.chi, h]

/-- The undotted circle inclusion in the nine-arc presentation. -/
def circleInclusion (leftWord : Bool) (n : ℤ) :
    (⟨Fin 3, smoothing leftWord true, n⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      (⟨Arcs, resolution leftWord true false true, n⟩ : FoamCat P k (Fin 3)) :=
  (⟨Fin 3, smoothing leftWord true, n⟩ : FoamCat P k (Fin 3)).circleCup ≫
    (circleCylinder leftWord n).hom

/-- The undotted cup and cap are represented by transposed matrices. -/
theorem circleInclusion_val (leftWord : Bool) (n : ℤ) :
    (circleInclusion (P := P) (k := k) leftWord n).val =
      (circleProjection (P := P) (k := k) leftWord n).val.transpose := by
  simp only [circleInclusion, circleProjection, FoamCat.comp_val,
    circleCylinder_inv_val, Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

/-- The cup retains the inverse circle coefficient and the outgoing colours. -/
theorem circleInclusion_apply (leftWord : Bool) (n : ℤ)
    (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (circleInclusion (P := P) (k := k) leftWord n).val σ τ =
      Web.chi ((resolution leftWord true false true).Adm τ ∧ boundary τ = σ) *
        (((P.r (τ (.inl (.inl 2))))⁻¹ : Rˣ) : R) := by
  rw [circleInclusion_val, Matrix.transpose_apply, circleProjection_apply]

/-- The `false` inverse-delooping component is the named undotted circle inclusion. -/
theorem circleVertexDelooping_cup (leftWord positive : Bool) :
    (circleVertexDelooping (P := P) (k := k) leftWord positive).inv false PUnit.unit =
      circleInclusion leftWord (if positive then -2 else 2) ≫
        eqToHom (circle_vertex_obj leftWord positive).symm := by
  simp [circleVertexDelooping, circleDelooping, circleInclusion, Iso.trans_inv,
    Mat_.comp_apply, Mat_.embedding, FoamCat.delooping]

private theorem eqToHom_sameArcs_inv_val {C : Type} {Y : FoamCat P k C}
    {W : Web C Y.E} (h : (⟨Y.E, W, Y.shift⟩ : FoamCat P k C) = Y) :
    (eqToHom h).val = W.proj := by
  cases Y
  cases h
  rfl

/-- The second positive pivot on the common colouring types. -/
def positiveSecondMatrix (leftWord : Bool) : Matrix (Fin 3 → Bool) (Arcs → Bool) R :=
  match leftWord with
  | false => (positiveSecondPivot (P := P) (k := k) false).val
  | true => (positiveSecondPivot (P := P) (k := k) true).val

/-- In the common arc presentation the pivot is cup followed by the actual edge. -/
theorem positiveSecondMatrix_eq (leftWord : Bool) :
    positiveSecondMatrix (P := P) (k := k) leftWord =
      (circleInclusion (P := P) (k := k) leftWord (-2)).val ⬝
        positiveSecondEdgeMatrix (P := P) (k := k) leftWord := by
  cases leftWord <;> simp only [positiveSecondMatrix, positiveSecondPivot,
    circleVertexDelooping_cup, FoamCat.comp_val, positiveSecondEdgeMatrix,
    eqToHom_sameArcs_inv_val]
  case false =>
    exact congrArg (fun M => M ⬝ ((word (P := P) (k := k) false true).complex.d
      (vertex false true false true false) (vertex false true false true true)).val)
      (circleInclusion (P := P) (k := k) false (-2)).property.supported.mul_proj
  case true =>
    exact congrArg (fun M => M ⬝ ((word (P := P) (k := k) true true).complex.d
      (vertex true true false true false) (vertex true true false true true)).val)
      (circleInclusion (P := P) (k := k) true (-2)).property.supported.mul_proj

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The outgoing saddle support is exactly the circle-free target state condition. -/
theorem positiveSecond_state (leftWord : Bool) (σ : Arcs → Bool) :
    (resolution leftWord true false false).Adm σ ↔
      (resolution leftWord true false true).Adm σ ∧ σ (lastArc leftWord) = σ (.inr 2) := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, Sum.forall,
      Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing,
      Equiv.swap_apply_def, lastArc]
  all_goals grind

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The removed circle and the outgoing saddle have the same target-state colour. -/
theorem positiveSecond_colour (leftWord : Bool) (σ : Arcs → Bool)
    (h : (resolution leftWord true false false).Adm σ) :
    σ (.inl (.inl 2)) = σ (lastArc leftWord) := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, Sum.forall,
      Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing,
      Equiv.swap_apply_def, lastArc] at *
  all_goals grind

/-- The second positive pivot is the negative state cylinder, with all pigment factors cancelled. -/
theorem positiveSecondMatrix_apply (leftWord : Bool)
    (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    positiveSecondMatrix (P := P) (k := k) leftWord σ τ =
      -Web.chi ((resolution leftWord true false false).Adm τ ∧ boundary τ = σ) := by
  rw [positiveSecondMatrix_eq, positive_second_edge_val, Matrix.mul_neg,
    Matrix.neg_apply, Matrix.mul_diagonal, circleInclusion_apply]
  by_cases h : (resolution leftWord true false false).Adm τ
  · have hs := (positiveSecond_state leftWord τ).mp h
    have hc := positiveSecond_colour leftWord τ h
    by_cases hb : boundary τ = σ <;>
      simp [Web.chi, h, hs.1, hs.2, hc.trans hs.2, hb]
  · have hs : ¬((resolution leftWord true false true).Adm τ ∧
        τ (lastArc leftWord) = τ (.inr 2)) :=
      fun hs => h ((positiveSecond_state leftWord τ).mpr hs)
    simp [Web.chi, h, hs]

/-- Extend the three boundary colours across the circle-free `100` smoothing. -/
def secondExpand (leftWord : Bool) (σ : Fin 3 → Bool) : Arcs → Bool :=
  circleExpand leftWord (Web.extend (σ 2) σ)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The circle-free encoding retains the outgoing colours. -/
theorem boundary_secondExpand (leftWord : Bool) (σ : Fin 3 → Bool) :
    boundary (secondExpand leftWord σ) = σ := by
  funext c
  fin_cases c <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The target state of the second positive pivot is determined by its boundary. -/
theorem second_adm_iff (leftWord : Bool) (σ : Arcs → Bool) :
    (resolution leftWord true false false).Adm σ ↔
      σ = secondExpand leftWord (boundary σ) := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, funext_iff,
      Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, secondExpand, circleExpand, Web.extend,
      boundary, successor, smoothing, Equiv.swap_apply_def]
  all_goals grind

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every three-colour encoding is a state of the circle-free target. -/
theorem secondExpand_adm (leftWord : Bool) (σ : Fin 3 → Bool) :
    (resolution leftWord true false false).Adm (secondExpand leftWord σ) := by
  rw [second_adm_iff, boundary_secondExpand]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The state encoding is injective. -/
theorem secondExpand_injective (leftWord : Bool) : Function.Injective (secondExpand leftWord) :=
  fun σ τ h => (boundary_secondExpand leftWord σ).symm.trans
    ((congrArg boundary h).trans (boundary_secondExpand leftWord τ))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- An encoded target state is characterized by its admissibility and boundary colours. -/
theorem eq_secondExpand_iff (leftWord : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    σ = secondExpand leftWord τ ↔
      (resolution leftWord true false false).Adm σ ∧ boundary σ = τ :=
  ⟨fun h => ⟨h ▸ secondExpand_adm leftWord τ,
      (congrArg boundary h).trans (boundary_secondExpand leftWord τ)⟩,
    fun h => (second_adm_iff leftWord σ).mp h.1 |>.trans (congrArg (secondExpand leftWord) h.2)⟩

/-- The transposed second-pivot matrix is a right inverse on the turnback. -/
theorem positiveSecondMatrix_mul_transpose (leftWord : Bool) :
    positiveSecondMatrix (P := P) (k := k) leftWord ⬝
      (positiveSecondMatrix (P := P) (k := k) leftWord).transpose =
        (smoothing leftWord true).proj := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, positiveSecondMatrix_apply,
    ← eq_secondExpand_iff]
  rw [Finset.sum_eq_single (secondExpand leftWord σ)]
  · by_cases h : σ = τ <;>
      simp [Web.chi, (secondExpand_injective leftWord).eq_iff, Web.proj,
        smoothing_adm, h]
  · intro b _ hb
    simp [Web.chi, hb]
  · simp

/-- The same transposed matrix is a left inverse on every target state. -/
theorem positiveSecondMatrix_transpose_mul (leftWord : Bool) :
    (positiveSecondMatrix (P := P) (k := k) leftWord).transpose ⬝
      positiveSecondMatrix (P := P) (k := k) leftWord =
        (resolution leftWord true false false).proj := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (boundary σ)]
  · simp only [Matrix.transpose_apply, positiveSecondMatrix_apply, ← eq_secondExpand_iff]
    by_cases h : (resolution leftWord true false false).Adm σ
    · have hs := (second_adm_iff leftWord σ).mp h
      by_cases he : σ = τ
      · subst τ
        simp [Web.chi, hs.symm, Web.proj, h]
      · simp [Web.chi, hs.symm, Web.proj, h, he, Ne.symm he]
    · by_cases he : σ = τ
      · subst τ
        simp [Web.chi, Web.proj, h]
      · simp [Web.chi, Web.proj, h, he]
  · intro b _ hb
    simp [positiveSecondMatrix_apply, Web.chi, Ne.symm hb]
  · simp

/-- The actual second positive Gaussian pivot, with its explicit reflected inverse.
This cancels `010[false]` against `011`, on either positive braid word (F l.1272–1283). -/
def positiveSecondPivotIso (leftWord : Bool) :
    (⟨Fin 3, smoothing leftWord true, -2⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      (word (P := P) (k := k) leftWord true).complex.X.X
        (vertex leftWord true false true true) where
  hom := positiveSecondPivot leftWord
  inv := FoamCat.reverseCylinder (by cases leftWord <;> rfl) (positiveSecondPivot leftWord)
  hom_inv_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact positiveSecondMatrix_mul_transpose (P := P) (k := k) false
    · exact positiveSecondMatrix_mul_transpose (P := P) (k := k) true
  inv_hom_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · change (positiveSecondMatrix (P := P) (k := k) false).transpose ⬝
        positiveSecondMatrix (P := P) (k := k) false =
          (stackWeb (stackWeb ((second (P := P) (k := k) true).complex.X.X false).web
            ((first (P := P) (k := k) true).complex.X.X true).web)
            ((second (P := P) (k := k) true).complex.X.X true).web).proj
      rw [first_positive_true_web, second_positive_true_web, second_positive_false_web]
      exact positiveSecondMatrix_transpose_mul (P := P) (k := k) false
    · change (positiveSecondMatrix (P := P) (k := k) true).transpose ⬝
        positiveSecondMatrix (P := P) (k := k) true =
          (stackWeb (stackWeb ((first (P := P) (k := k) true).complex.X.X false).web
            ((second (P := P) (k := k) true).complex.X.X true).web)
            ((first (P := P) (k := k) true).complex.X.X true).web).proj
      rw [first_positive_true_web, second_positive_true_web, first_positive_false_web]
      exact positiveSecondMatrix_transpose_mul (P := P) (k := k) true

end ExoticS4.Gl2.Tangle.ReidemeisterThree

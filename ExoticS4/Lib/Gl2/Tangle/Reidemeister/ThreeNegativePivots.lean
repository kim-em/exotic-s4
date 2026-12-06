/-
Negative R3 Gaussian pivots and their coefficients (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSecondPivot

/-!
# The negative braid R3 pivots

The negative cube has its circle at `101`. Its incoming last-factor edge and
outgoing middle-factor edge cancel the two circle summands. We compute the
actual signed entries, rather than choosing maps from the R3 existence scaffold.
The cross-word comparison and movie variants remain separate obligations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The incoming negative pivot, from `100` to the undotted-cap summand of `101`. -/
def negativeFirstPivot (leftWord : Bool) :
    (word (P := P) (k := k) leftWord false).complex.X.X
      (vertex leftWord false true false false) ⟶
    (⟨Fin 3, smoothing leftWord true, 2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  (word leftWord false).complex.d (vertex leftWord false true false false)
      (vertex leftWord false true false true) ≫
    (circleVertexDelooping leftWord false).hom PUnit.unit true

/-- The outgoing negative pivot, from the undotted-cup summand of `101` to `111`. -/
def negativeSecondPivot (leftWord : Bool) :
    (⟨Fin 3, smoothing leftWord true, 2⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      (word (P := P) (k := k) leftWord false).complex.X.X
        (vertex leftWord false true true true) :=
  (circleVertexDelooping leftWord false).inv false PUnit.unit ≫
    (word leftWord false).complex.d (vertex leftWord false true false true)
      (vertex leftWord false true true true)

/-- The last-factor incoming edge, on the common nine-arc colouring type. -/
def negativeFirstEdgeMatrix (leftWord : Bool) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  match leftWord with
  | false => ((word (P := P) (k := k) false false).complex.d
      (vertex false false true false false) (vertex false false true false true)).val
  | true => ((word (P := P) (k := k) true false).complex.d
      (vertex true false true false false) (vertex true false true false true)).val

private theorem sgn_odd (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = 1) : K.sgn i i = -𝟙 (K.X.X i) := by
  simp [Cx.sgn, h, Mat_.id_apply_self, Units.smul_def]

/-- The upper pair has degree one on the left negative incoming edge. -/
theorem negativeLeft_upper_sgn :
    (stack (first (P := P) (k := k) false) (second false)).complex.sgn
      (true, false) (true, false) =
        -𝟙 ((stack (first (P := P) (k := k) false) (second false)).complex.X.X
          (true, false)) := sgn_odd _ _ rfl

/-- The upper pair has degree one on the right negative incoming edge. -/
theorem negativeRight_upper_sgn :
    (stack (second (P := P) (k := k) false) (first false)).complex.sgn
      (true, false) (true, false) =
        -𝟙 ((stack (second (P := P) (k := k) false) (first false)).complex.X.X
          (true, false)) := sgn_odd _ _ rfl

/-- The actual incoming negative edge, before composing its cap. -/
theorem negative_first_edge_val (leftWord : Bool) :
    negativeFirstEdgeMatrix (P := P) (k := k) leftWord =
      positiveSecondEdgeMatrix (P := P) (k := k) leftWord := by
  cases leftWord <;> simp only [negativeFirstEdgeMatrix, word, vertex, cond, left, right,
    stack_d_apply, tensor_d_apply, first_d_self, second_d_self]
  all_goals simp only [Pairing.map_zero_left, Pairing.map_zero_right, zero_add,
    add_zero, Functor.map_zero, negativeLeft_upper_sgn, negativeRight_upper_sgn,
    Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val, positive_second_edge_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, FoamCat.id_val]
  case false =>
    change -((resolution false true false false).proj ⬝
      Web.tmul (stackWeb (smoothing false true) (smoothing true false)).proj
        ((smoothing false false).saddleMat P (1 : Fin 3) (2 : Fin 3))) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution false true false false).Adm σ
    · have hs : (stackWeb (smoothing false true) (smoothing true false)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [Web.chi, h, hs, ((positiveSecond_state false σ).mp h).1,
        smoothing_adm, lastArc]
    · simp [← positiveSecond_state, Web.chi, h]
  case true =>
    change -((resolution true true false false).proj ⬝
      Web.tmul (stackWeb (smoothing true true) (smoothing false false)).proj
        ((smoothing true false).saddleMat P (0 : Fin 3) (2 : Fin 3))) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution true true false false).Adm σ
    · have hs : (stackWeb (smoothing true true) (smoothing false false)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [Web.chi, h, hs, ((positiveSecond_state true σ).mp h).1,
        smoothing_adm, lastArc]
    · simp [← positiveSecond_state, Web.chi, h]


/-- The first crossing contributes a minus sign on the negative middle edge. -/
theorem first_negative_sgn :
    (first (P := P) (k := k) false).complex.sgn true true =
      -𝟙 ((first (P := P) (k := k) false).complex.X.X true) := sgn_odd _ _ rfl

/-- The second crossing contributes the same minus sign. -/
theorem second_negative_sgn :
    (second (P := P) (k := k) false).complex.sgn true true =
      -𝟙 ((second (P := P) (k := k) false).complex.X.X true) := sgn_odd _ _ rfl

/-- The middle-factor outgoing edge, on the common nine-arc colouring type. -/
def negativeSecondEdgeMatrix (leftWord : Bool) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  match leftWord with
  | false => ((word (P := P) (k := k) false false).complex.d
      (vertex false false true false true) (vertex false false true true true)).val
  | true => ((word (P := P) (k := k) true false).complex.d
      (vertex true false true false true) (vertex true false true true true)).val

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The middle saddle support is exactly the circle-free `111` state condition. -/
theorem negativeSecond_state (leftWord : Bool) (σ : Arcs → Bool) :
    (resolution leftWord true true true).Adm σ ↔
      (resolution leftWord true false true).Adm σ ∧
        σ (middleArc leftWord) = σ middleTwo := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, Sum.forall,
      Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing,
      Equiv.swap_apply_def, middleArc, middleTwo]
  all_goals grind

/-- The actual outgoing negative edge equals the reflected positive incoming edge. -/
theorem negative_second_edge_val (leftWord : Bool) :
    negativeSecondEdgeMatrix (P := P) (k := k) leftWord =
      positiveFirstEdgeMatrix (P := P) (k := k) leftWord := by
  cases leftWord <;>
    simp only [negativeSecondEdgeMatrix, word, vertex, cond, left, right,
      stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
      Pairing.map_zero_left, Pairing.map_zero_right, zero_add, add_zero,
      Mat_.id_apply_self, first_negative_sgn, second_negative_sgn,
      Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val,
      positive_first_edge_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, FoamCat.id_val]
  case false =>
    change -((resolution false true false true).proj ⬝
      Web.tmul ((stackWeb (smoothing false true) (smoothing true false)).proj ⬝
        Web.tmul (smoothing false true).proj ((smoothing true false).saddleMat P 0 2))
        (smoothing false true).proj) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution false true false true).Adm σ
    · have hs : (stackWeb (smoothing false true) (smoothing true false)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [negativeSecond_state, Web.chi, h, hs, smoothing_adm, middleArc, middleTwo]
    · simp [negativeSecond_state, Web.chi, h]
  case true =>
    change -((resolution true true false true).proj ⬝
      Web.tmul ((stackWeb (smoothing true true) (smoothing false false)).proj ⬝
        Web.tmul (smoothing true true).proj ((smoothing false false).saddleMat P 1 2))
        (smoothing true true).proj) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution true true false true).Adm σ
    · have hs : (stackWeb (smoothing true true) (smoothing false false)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [negativeSecond_state, Web.chi, h, hs, smoothing_adm, middleArc, middleTwo]
    · simp [negativeSecond_state, Web.chi, h]

/-- The incoming negative pivot on the common colouring types. -/
def negativeFirstMatrix (leftWord : Bool) : Matrix (Arcs → Bool) (Fin 3 → Bool) R :=
  match leftWord with
  | false => (negativeFirstPivot (P := P) (k := k) false).val
  | true => (negativeFirstPivot (P := P) (k := k) true).val

/-- The outgoing negative pivot on the common colouring types. -/
def negativeSecondMatrix (leftWord : Bool) : Matrix (Fin 3 → Bool) (Arcs → Bool) R :=
  match leftWord with
  | false => (negativeSecondPivot (P := P) (k := k) false).val
  | true => (negativeSecondPivot (P := P) (k := k) true).val

private theorem eqToHom_sameArcs_val {C : Type} {X : FoamCat P k C}
    {W : Web C X.E} (h : X = (⟨X.E, W, X.shift⟩ : FoamCat P k C)) :
    (eqToHom h).val = W.proj := by
  cases X
  cases h
  rfl

/-- The negative incoming pivot is its actual last edge followed by the cap. -/
theorem negativeFirstMatrix_eq (leftWord : Bool) :
    negativeFirstMatrix (P := P) (k := k) leftWord =
      negativeFirstEdgeMatrix (P := P) (k := k) leftWord ⬝
        (circleProjection (P := P) (k := k) leftWord 2).val := by
  cases leftWord <;> simp only [negativeFirstMatrix, negativeFirstPivot,
    circleVertexDelooping_cap, FoamCat.comp_val, negativeFirstEdgeMatrix,
    eqToHom_sameArcs_val, ← Matrix.mul_assoc]
  case false =>
    exact congrArg (fun M => M ⬝ (circleProjection (P := P) (k := k) false 2).val)
      ((word (P := P) (k := k) false false).complex.d
        (vertex false false true false false)
        (vertex false false true false true)).property.supported.mul_proj
  case true =>
    exact congrArg (fun M => M ⬝ (circleProjection (P := P) (k := k) true 2).val)
      ((word (P := P) (k := k) true false).complex.d
        (vertex true false true false false)
        (vertex true false true false true)).property.supported.mul_proj

private theorem eqToHom_sameArcs_inv_val {C : Type} {Y : FoamCat P k C}
    {W : Web C Y.E} (h : (⟨Y.E, W, Y.shift⟩ : FoamCat P k C) = Y) :
    (eqToHom h).val = W.proj := by
  cases Y
  cases h
  rfl

/-- The negative outgoing pivot is the cup followed by its actual middle edge. -/
theorem negativeSecondMatrix_eq (leftWord : Bool) :
    negativeSecondMatrix (P := P) (k := k) leftWord =
      (circleInclusion (P := P) (k := k) leftWord 2).val ⬝
        negativeSecondEdgeMatrix (P := P) (k := k) leftWord := by
  cases leftWord <;> simp only [negativeSecondMatrix, negativeSecondPivot,
    circleVertexDelooping_cup, FoamCat.comp_val, negativeSecondEdgeMatrix,
    eqToHom_sameArcs_inv_val]
  case false =>
    exact congrArg (fun M => M ⬝ ((word (P := P) (k := k) false false).complex.d
      (vertex false false true false true) (vertex false false true true true)).val)
      (circleInclusion (P := P) (k := k) false 2).property.supported.mul_proj
  case true =>
    exact congrArg (fun M => M ⬝ ((word (P := P) (k := k) true false).complex.d
      (vertex true false true false true) (vertex true false true true true)).val)
      (circleInclusion (P := P) (k := k) true 2).property.supported.mul_proj

/-- Changing a circle projection's quantum shift leaves its colouring coefficients fixed. -/
theorem circleProjection_val_shift (leftWord : Bool) (m n : ℤ) :
    (circleProjection (P := P) (k := k) leftWord m).val =
      (circleProjection (P := P) (k := k) leftWord n).val := by
  funext σ τ
  simp only [circleProjection_apply]

/-- The actual negative incoming pivot is the transpose of the positive outgoing pivot. -/
theorem negativeFirstMatrix_transpose (leftWord : Bool) :
    negativeFirstMatrix (P := P) (k := k) leftWord =
      (positiveSecondMatrix (P := P) (k := k) leftWord).transpose := by
  simp only [negativeFirstMatrix_eq, negative_first_edge_val, positiveSecondMatrix_eq,
    Matrix.transpose_mul, circleInclusion_val, Matrix.transpose_transpose,
    positive_second_edge_val, Matrix.transpose_neg, Matrix.diagonal_transpose]
  rw [circleProjection_val_shift leftWord 2 (-2)]

/-- The actual negative outgoing pivot is the transpose of the positive incoming pivot. -/
theorem negativeSecondMatrix_transpose (leftWord : Bool) :
    negativeSecondMatrix (P := P) (k := k) leftWord =
      (positiveFirstMatrix (P := P) (k := k) leftWord).transpose := by
  simp only [negativeSecondMatrix_eq, negative_second_edge_val, positiveFirstMatrix_eq,
    Matrix.transpose_mul, circleInclusion_val,
    positive_first_edge_val, Matrix.transpose_neg, Matrix.diagonal_transpose]
  rw [circleProjection_val_shift leftWord 2 (-2)]

/-- The incoming negative pivot has coefficient minus one on its encoded states. -/
theorem negativeFirstMatrix_apply (leftWord : Bool)
    (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    negativeFirstMatrix (P := P) (k := k) leftWord σ τ =
      -Web.chi ((resolution leftWord true false false).Adm σ ∧ boundary σ = τ) := by
  rw [negativeFirstMatrix_transpose, Matrix.transpose_apply, positiveSecondMatrix_apply]

/-- The outgoing negative pivot has coefficient minus one on its encoded states. -/
theorem negativeSecondMatrix_apply (leftWord : Bool)
    (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    negativeSecondMatrix (P := P) (k := k) leftWord σ τ =
      -Web.chi ((resolution leftWord true true true).Adm τ ∧ boundary τ = σ) := by
  rw [negativeSecondMatrix_transpose, Matrix.transpose_apply, positiveFirstMatrix_apply]

/-- The transposed incoming pivot is a two-sided inverse on the turnback. -/
theorem negativeFirstMatrix_transpose_mul (leftWord : Bool) :
    (negativeFirstMatrix (P := P) (k := k) leftWord).transpose ⬝
      negativeFirstMatrix (P := P) (k := k) leftWord = (smoothing leftWord true).proj := by
  simpa only [negativeFirstMatrix_transpose, Matrix.transpose_transpose] using
    positiveSecondMatrix_mul_transpose (P := P) (k := k) leftWord

/-- The incoming pivot followed by its transpose is the actual source projector. -/
theorem negativeFirstMatrix_mul_transpose (leftWord : Bool) :
    negativeFirstMatrix (P := P) (k := k) leftWord ⬝
      (negativeFirstMatrix (P := P) (k := k) leftWord).transpose =
        (resolution leftWord true false false).proj := by
  simpa only [negativeFirstMatrix_transpose, Matrix.transpose_transpose] using
    positiveSecondMatrix_transpose_mul (P := P) (k := k) leftWord

/-- The outgoing pivot followed by its transpose is the turnback projector. -/
theorem negativeSecondMatrix_mul_transpose (leftWord : Bool) :
    negativeSecondMatrix (P := P) (k := k) leftWord ⬝
      (negativeSecondMatrix (P := P) (k := k) leftWord).transpose =
        (smoothing leftWord true).proj := by
  simpa only [negativeSecondMatrix_transpose, Matrix.transpose_transpose] using
    positiveFirstMatrix_transpose_mul (P := P) (k := k) leftWord

/-- The transposed outgoing pivot followed by the pivot is the actual target projector. -/
theorem negativeSecondMatrix_transpose_mul (leftWord : Bool) :
    (negativeSecondMatrix (P := P) (k := k) leftWord).transpose ⬝
      negativeSecondMatrix (P := P) (k := k) leftWord =
        (resolution leftWord true true true).proj := by
  simpa only [negativeSecondMatrix_transpose, Matrix.transpose_transpose] using
    positiveFirstMatrix_mul_transpose (P := P) (k := k) leftWord

/-- The incoming negative Gaussian pivot with its explicit reflected inverse.
This identifies `100` with the cap summand of `101` on both negative words (F l.1272–1283). -/
def negativeFirstPivotIso (leftWord : Bool) :
    (word (P := P) (k := k) leftWord false).complex.X.X
      (vertex leftWord false true false false) ≅
    (⟨Fin 3, smoothing leftWord true, 2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) where
  hom := negativeFirstPivot leftWord
  inv := FoamCat.reverseCylinder (by cases leftWord <;> rfl) (negativeFirstPivot leftWord)
  hom_inv_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact negativeFirstMatrix_mul_transpose (P := P) (k := k) false
    · exact negativeFirstMatrix_mul_transpose (P := P) (k := k) true
  inv_hom_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact negativeFirstMatrix_transpose_mul (P := P) (k := k) false
    · exact negativeFirstMatrix_transpose_mul (P := P) (k := k) true

/-- The outgoing negative Gaussian pivot with its explicit reflected inverse.
This identifies the cup summand of `101` with `111` on both negative words (F l.1272–1283). -/
def negativeSecondPivotIso (leftWord : Bool) :
    (⟨Fin 3, smoothing leftWord true, 2⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      (word (P := P) (k := k) leftWord false).complex.X.X
        (vertex leftWord false true true true) where
  hom := negativeSecondPivot leftWord
  inv := FoamCat.reverseCylinder (by cases leftWord <;> rfl) (negativeSecondPivot leftWord)
  hom_inv_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact negativeSecondMatrix_mul_transpose (P := P) (k := k) false
    · exact negativeSecondMatrix_mul_transpose (P := P) (k := k) true
  inv_hom_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact negativeSecondMatrix_transpose_mul (P := P) (k := k) false
    · exact negativeSecondMatrix_transpose_mul (P := P) (k := k) true

/-- The incoming pivot's encoded component is exactly minus one, for every boundary colouring. -/
theorem negativeFirstMatrix_coefficient (leftWord : Bool) (σ : Fin 3 → Bool) :
    negativeFirstMatrix (P := P) (k := k) leftWord (secondExpand leftWord σ) σ = -1 := by
  simp [negativeFirstMatrix_apply, secondExpand_adm, boundary_secondExpand, Web.chi]

/-- The outgoing pivot's encoded component is exactly minus one, for every boundary colouring. -/
theorem negativeSecondMatrix_coefficient (leftWord : Bool) (σ : Fin 3 → Bool) :
    negativeSecondMatrix (P := P) (k := k) leftWord σ (firstExpand leftWord σ) = -1 := by
  simp [negativeSecondMatrix_apply, firstExpand_adm, boundary_firstExpand, Web.chi]

/-- The incoming coefficient detects the pivot over any nontrivial equivariant ring. -/
theorem negativeFirstMatrix_coefficient_ne_zero [Nontrivial R]
    (leftWord : Bool) (σ : Fin 3 → Bool) :
    negativeFirstMatrix (P := P) (k := k) leftWord (secondExpand leftWord σ) σ ≠ 0 := by
  simp [negativeFirstMatrix_coefficient]

/-- The outgoing coefficient detects the pivot over any nontrivial equivariant ring. -/
theorem negativeSecondMatrix_coefficient_ne_zero [Nontrivial R]
    (leftWord : Bool) (σ : Fin 3 → Bool) :
    negativeSecondMatrix (P := P) (k := k) leftWord σ (firstExpand leftWord σ) ≠ 0 := by
  simp [negativeSecondMatrix_coefficient]

end ExoticS4.Gl2.Tangle.ReidemeisterThree

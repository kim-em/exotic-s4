/- Actual mixed R3 cube edge matrices (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation

/-!
# Mixed R3 cube edges

The diagonal matrices in the nine-arc presentation use the original
signed differential. Their support and pigment are read on the source web.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem stack_pair_web (D E : Diagram P k (Fin 3))
    (i : D.complex.X.ι) (j : E.complex.X.ι) :
    ((stack D E).complex.X.X (i, j)).web =
      stackWeb (D.complex.X.X i).web (E.complex.X.X j).web := rfl

private theorem positiveFirst_web_false :
    ((first (P := P) (k := k) true).complex.X.X false).web =
      smoothing true true :=
  rfl

private theorem positiveFirst_web_true :
    ((first (P := P) (k := k) true).complex.X.X true).web =
      smoothing true false :=
  Web.ext (first_oriented_smoothing (P := P) (k := k)) rfl

private theorem negativeFirst_web_false :
    ((first (P := P) (k := k) false).complex.X.X false).web =
      smoothing true false :=
  rfl

private theorem negativeFirst_web_true :
    ((first (P := P) (k := k) false).complex.X.X true).web =
      smoothing true true :=
  rfl

private theorem positiveSecond_web_false :
    ((second (P := P) (k := k) true).complex.X.X false).web =
      smoothing false true :=
  rfl

private theorem positiveSecond_web_true :
    ((second (P := P) (k := k) true).complex.X.X true).web =
      smoothing false false :=
  Web.ext (second_oriented_smoothing (P := P) (k := k)) rfl

private theorem negativeSecond_web_false :
    ((second (P := P) (k := k) false).complex.X.X false).web =
      smoothing false false :=
  rfl

private theorem negativeSecond_web_true :
    ((second (P := P) (k := k) false).complex.X.X true).web =
      smoothing false true :=
  rfl

private theorem positiveFirst_saddle :
    ((first (P := P) (k := k) true).complex.d false true).val =
      (smoothing true true).saddleMat P 0 2 := rfl

private theorem negativeFirst_saddle :
    ((first (P := P) (k := k) false).complex.d false true).val =
      (smoothing true false).saddleMat P 0 2 := rfl

private theorem positiveSecond_saddle :
    ((second (P := P) (k := k) true).complex.d false true).val =
      (smoothing false true).saddleMat P 1 2 := rfl

private theorem negativeSecond_saddle :
    ((second (P := P) (k := k) false).complex.d false true).val =
      (smoothing false false).saddleMat P 1 2 := rfl

omit [Invertible (2 : R)] in
private theorem first_edge_matrix (w a b c : Bool) :
    (resolution w a b c).proj ⬝
      Web.tmul ((stackWeb (smoothing w a) (smoothing (!w) b)).proj ⬝
        Web.tmul ((smoothing w a).saddleMat P (if w then 0 else 1) 2)
          (smoothing (!w) b).proj) (smoothing w c).proj =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w a b c).Adm σ ∧ σ (topActiveArc w) = σ (.inl (.inl 2))) *
          (P.r (σ (topActiveArc w)) : R)) := by
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal, smoothing_adm, Web.chi_pos trivial, true_and, mul_one]
  apply congrArg Matrix.diagonal
  funext σ
  by_cases h : (resolution w a b c).Adm σ
  · have hu := stackWeb_adm_left h
    simp [topActiveArc, Web.chi, h, hu]
  · simp [topActiveArc, Web.chi, h]

omit [Invertible (2 : R)] in
private theorem middle_edge_matrix (w a b c : Bool) :
    (resolution w a b c).proj ⬝
      Web.tmul ((stackWeb (smoothing w a) (smoothing (!w) b)).proj ⬝
        Web.tmul (smoothing w a).proj
          ((smoothing (!w) b).saddleMat P (if w then 1 else 0) 2))
        (smoothing w c).proj =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w a b c).Adm σ ∧ σ (middleArc w) = σ middleTwo) *
          (P.r (σ (middleArc w)) : R)) := by
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal, smoothing_adm, Web.chi_pos trivial, true_and, one_mul, mul_one]
  apply congrArg Matrix.diagonal
  funext σ
  by_cases h : (resolution w a b c).Adm σ
  · have hu := stackWeb_adm_left h
    simp [middleArc, middleTwo, Web.chi, h, hu]
  · simp [middleArc, middleTwo, Web.chi, h]

omit [Invertible (2 : R)] in
private theorem last_edge_matrix (w a b c : Bool) :
    (resolution w a b c).proj ⬝
      Web.tmul (stackWeb (smoothing w a) (smoothing (!w) b)).proj
        ((smoothing w c).saddleMat P (if w then 0 else 1) 2) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w a b c).Adm σ ∧ σ (lastArc w) = σ (.inr 2)) *
          (P.r (σ (lastArc w)) : R)) := by
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal, smoothing_adm, true_and]
  apply congrArg Matrix.diagonal
  funext σ
  by_cases h : (resolution w a b c).Adm σ
  · have hu := stackWeb_adm_left h
    simp [lastArc, Web.chi, h, hu]
  · simp [lastArc, Web.chi, h]

set_option maxHeartbeats 3800000 in
-- All eight signed types retain the same nine-arc source picture.
/-- An arbitrary first-crossing edge uses the unsigned saddle coefficient on the source web. -/
theorem mixedCube_first (w p q b c : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((false, b), c) ((true, b), c) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w p (smoothingIndex q b) (smoothingIndex (!p) c)).Adm σ ∧
          σ (topActiveArc w) = σ (.inl (.inl 2))) *
          (P.r (σ (topActiveArc w)) : R)) := by
  cases w <;> cases p <;> cases q <;> cases b <;> cases c
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id]
  all_goals simp only [stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
    Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val, Pairing.tensor, Pairing.matObj, FoamCat.tensorObj,
    positiveFirst_web_false, positiveFirst_web_true, negativeFirst_web_false,
    negativeFirst_web_true,
    positiveSecond_web_false, positiveSecond_web_true, negativeSecond_web_false,
    negativeSecond_web_true,
    positiveFirst_saddle, negativeFirst_saddle, positiveSecond_saddle, negativeSecond_saddle]
  all_goals rw [stack_pair_web]
  all_goals simp only [positiveFirst_web_false, positiveFirst_web_true, negativeFirst_web_false,
    negativeFirst_web_true, positiveSecond_web_false, positiveSecond_web_true,
    negativeSecond_web_false, negativeSecond_web_true]
  case false.false.false.false.true | false.false.true.true.true =>
    exact first_edge_matrix (P := P) false false false false
  case false.false.false.false.false | false.false.true.true.false =>
    exact first_edge_matrix (P := P) false false false true
  case false.false.false.true.true | false.false.true.false.true =>
    exact first_edge_matrix (P := P) false false true false
  case false.false.false.true.false | false.false.true.false.false =>
    exact first_edge_matrix (P := P) false false true true
  case false.true.false.false.false | false.true.true.true.false =>
    exact first_edge_matrix (P := P) false true false false
  case false.true.false.false.true | false.true.true.true.true =>
    exact first_edge_matrix (P := P) false true false true
  case false.true.false.true.false | false.true.true.false.false =>
    exact first_edge_matrix (P := P) false true true false
  case false.true.false.true.true | false.true.true.false.true =>
    exact first_edge_matrix (P := P) false true true true
  case true.false.false.false.true | true.false.true.true.true =>
    exact first_edge_matrix (P := P) true false false false
  case true.false.false.false.false | true.false.true.true.false =>
    exact first_edge_matrix (P := P) true false false true
  case true.false.false.true.true | true.false.true.false.true =>
    exact first_edge_matrix (P := P) true false true false
  case true.false.false.true.false | true.false.true.false.false =>
    exact first_edge_matrix (P := P) true false true true
  case true.true.false.false.false | true.true.true.true.false =>
    exact first_edge_matrix (P := P) true true false false
  case true.true.false.false.true | true.true.true.true.true =>
    exact first_edge_matrix (P := P) true true false true
  case true.true.false.true.false | true.true.true.false.false =>
    exact first_edge_matrix (P := P) true true true false
  case true.true.false.true.true | true.true.true.false.true =>
    exact first_edge_matrix (P := P) true true true true


private theorem d_self (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι) :
    K.d i i = 0 := by
  by_contra h
  have hd := K.d_deg i i h
  omega

private theorem sgn_even (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = 0 ∨ K.deg i = -2 ∨ K.deg i = 2) : K.sgn i i = 𝟙 (K.X.X i) := by
  rcases h with h | h | h
  all_goals norm_num [Cx.sgn, h, Mat_.id_apply_self, Int.negOnePow, Units.smul_def]

private theorem sgn_odd (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = -1 ∨ K.deg i = 1) : K.sgn i i = -𝟙 (K.X.X i) := by
  rcases h with h | h
  all_goals simp [Cx.sgn, h, Mat_.id_apply_self, Int.negOnePow_neg, Units.smul_def]

set_option maxHeartbeats 4300000 in
-- The eight signed words require reducing the actual dependent vertex types.
/-- The middle cube edge has the signed saddle coefficient of its source resolution. -/
theorem mixedCube_middle (w p q a c : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((a, false), c) ((a, true), c) =
      (bif smoothingIndex p a then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a) q (smoothingIndex (!p) c)).Adm σ ∧
            σ (middleArc w) = σ middleTwo) *
            (P.r (σ (middleArc w)) : R))) := by
  cases w <;> cases p <;> cases q <;> cases a <;> cases c
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id]
  all_goals simp only [stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
    Pairing.map_zero_left, Pairing.map_zero_right, add_zero, zero_add, Mat_.id_apply_self]
  case' false.false.false.false.false =>
    rw [sgn_even (second (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' false.false.false.false.true =>
    rw [sgn_even (second (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' false.false.false.true.false =>
    rw [sgn_odd (second (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' false.false.false.true.true =>
    rw [sgn_odd (second (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' false.false.true.false.false =>
    rw [sgn_even (second (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' false.false.true.false.true =>
    rw [sgn_even (second (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' false.false.true.true.false =>
    rw [sgn_odd (second (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' false.false.true.true.true =>
    rw [sgn_odd (second (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' false.true.false.false.false =>
    rw [sgn_odd (second (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' false.true.false.false.true =>
    rw [sgn_odd (second (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' false.true.false.true.false =>
    rw [sgn_even (second (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' false.true.false.true.true =>
    rw [sgn_even (second (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' false.true.true.false.false =>
    rw [sgn_odd (second (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' false.true.true.false.true =>
    rw [sgn_odd (second (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' false.true.true.true.false =>
    rw [sgn_even (second (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' false.true.true.true.true =>
    rw [sgn_even (second (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' true.false.false.false.false =>
    rw [sgn_even (first (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' true.false.false.false.true =>
    rw [sgn_even (first (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' true.false.false.true.false =>
    rw [sgn_odd (first (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' true.false.false.true.true =>
    rw [sgn_odd (first (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' true.false.true.false.false =>
    rw [sgn_even (first (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' true.false.true.false.true =>
    rw [sgn_even (first (P := P) (k := k) false).complex false
      (Or.inl rfl)]
  case' true.false.true.true.false =>
    rw [sgn_odd (first (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' true.false.true.true.true =>
    rw [sgn_odd (first (P := P) (k := k) false).complex true
      (Or.inr rfl)]
  case' true.true.false.false.false =>
    rw [sgn_odd (first (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' true.true.false.false.true =>
    rw [sgn_odd (first (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' true.true.false.true.false =>
    rw [sgn_even (first (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' true.true.false.true.true =>
    rw [sgn_even (first (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' true.true.true.false.false =>
    rw [sgn_odd (first (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' true.true.true.false.true =>
    rw [sgn_odd (first (P := P) (k := k) true).complex false
      (Or.inl rfl)]
  case' true.true.true.true.false =>
    rw [sgn_even (first (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  case' true.true.true.true.true =>
    rw [sgn_even (first (P := P) (k := k) true).complex true
      (Or.inl rfl)]
  all_goals try simp only [Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val,
    Pairing.tensor, Pairing.matObj, FoamCat.tensorObj, positiveFirst_web_false,
    positiveFirst_web_true, negativeFirst_web_false, negativeFirst_web_true,
    positiveSecond_web_false, positiveSecond_web_true, negativeSecond_web_false,
    negativeSecond_web_true, positiveFirst_saddle, negativeFirst_saddle,
    positiveSecond_saddle, negativeSecond_saddle]
  all_goals rw [stack_pair_web]
  all_goals simp only [positiveFirst_web_false, positiveFirst_web_true, negativeFirst_web_false,
    negativeFirst_web_true, positiveSecond_web_false, positiveSecond_web_true,
    negativeSecond_web_false, negativeSecond_web_true]
  case false.false.false.false.true | false.true.false.true.false =>
    exact middle_edge_matrix (P := P) false false false false
  case false.false.false.false.false | false.true.false.true.true =>
    exact middle_edge_matrix (P := P) false false false true
  case false.false.true.false.true | false.true.true.true.false =>
    exact middle_edge_matrix (P := P) false false true false
  case false.false.true.false.false | false.true.true.true.true =>
    exact middle_edge_matrix (P := P) false false true true
  case false.false.false.true.true | false.true.false.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) false true false false)
  case false.false.false.true.false | false.true.false.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) false true false true)
  case false.false.true.true.true | false.true.true.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) false true true false)
  case false.false.true.true.false | false.true.true.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) false true true true)
  case true.false.false.false.true | true.true.false.true.false =>
    exact middle_edge_matrix (P := P) true false false false
  case true.false.false.false.false | true.true.false.true.true =>
    exact middle_edge_matrix (P := P) true false false true
  case true.false.true.false.true | true.true.true.true.false =>
    exact middle_edge_matrix (P := P) true false true false
  case true.false.true.false.false | true.true.true.true.true =>
    exact middle_edge_matrix (P := P) true false true true
  case true.false.false.true.true | true.true.false.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) true true false false)
  case true.false.false.true.false | true.true.false.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) true true false true)
  case true.false.true.true.true | true.true.true.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) true true true false)
  case true.false.true.true.false | true.true.true.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_matrix (P := P) true true true true)

set_option maxHeartbeats 4300000 in
-- The eight signed words require reducing the actual dependent vertex types.
/-- The last cube edge has the signed saddle coefficient of its source resolution. -/
theorem mixedCube_last (w p q a b : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((a, b), false) ((a, b), true) =
      (bif smoothingIndex p a != smoothingIndex q b then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a) (smoothingIndex q b) (!p)).Adm σ ∧
            σ (lastArc w) = σ (.inr 2)) *
            (P.r (σ (lastArc w)) : R))) := by
  cases w <;> cases p <;> cases q <;> cases a <;> cases b
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id]
  all_goals rw [stack_d_apply, tensor_d_apply]
  all_goals simp only [d_self, Pairing.map_zero_left, zero_add]
  case' false.false.false.false.false =>
    rw [sgn_even (stack (second (P := P) (k := k) false) (first false)).complex (false, false)
      (Or.inl rfl)]
  case' false.false.false.false.true =>
    rw [sgn_odd (stack (second (P := P) (k := k) false) (first false)).complex (false, true)
      (Or.inr rfl)]
  case' false.false.false.true.false =>
    rw [sgn_odd (stack (second (P := P) (k := k) false) (first false)).complex (true, false)
      (Or.inr rfl)]
  case' false.false.false.true.true =>
    rw [sgn_even (stack (second (P := P) (k := k) false) (first false)).complex (true, true)
      (Or.inr (Or.inr rfl))]
  case' false.false.true.false.false =>
    rw [sgn_odd (stack (second (P := P) (k := k) false) (first true)).complex (false, false)
      (Or.inl rfl)]
  case' false.false.true.false.true =>
    rw [sgn_even (stack (second (P := P) (k := k) false) (first true)).complex (false, true)
      (Or.inl rfl)]
  case' false.false.true.true.false =>
    rw [sgn_even (stack (second (P := P) (k := k) false) (first true)).complex (true, false)
      (Or.inl rfl)]
  case' false.false.true.true.true =>
    rw [sgn_odd (stack (second (P := P) (k := k) false) (first true)).complex (true, true)
      (Or.inr rfl)]
  case' false.true.false.false.false =>
    rw [sgn_odd (stack (second (P := P) (k := k) true) (first false)).complex (false, false)
      (Or.inl rfl)]
  case' false.true.false.false.true =>
    rw [sgn_even (stack (second (P := P) (k := k) true) (first false)).complex (false, true)
      (Or.inl rfl)]
  case' false.true.false.true.false =>
    rw [sgn_even (stack (second (P := P) (k := k) true) (first false)).complex (true, false)
      (Or.inl rfl)]
  case' false.true.false.true.true =>
    rw [sgn_odd (stack (second (P := P) (k := k) true) (first false)).complex (true, true)
      (Or.inr rfl)]
  case' false.true.true.false.false =>
    rw [sgn_even (stack (second (P := P) (k := k) true) (first true)).complex (false, false)
      (Or.inr (Or.inl rfl))]
  case' false.true.true.false.true =>
    rw [sgn_odd (stack (second (P := P) (k := k) true) (first true)).complex (false, true)
      (Or.inl rfl)]
  case' false.true.true.true.false =>
    rw [sgn_odd (stack (second (P := P) (k := k) true) (first true)).complex (true, false)
      (Or.inl rfl)]
  case' false.true.true.true.true =>
    rw [sgn_even (stack (second (P := P) (k := k) true) (first true)).complex (true, true)
      (Or.inl rfl)]
  case' true.false.false.false.false =>
    rw [sgn_even (stack (first (P := P) (k := k) false) (second false)).complex (false, false)
      (Or.inl rfl)]
  case' true.false.false.false.true =>
    rw [sgn_odd (stack (first (P := P) (k := k) false) (second false)).complex (false, true)
      (Or.inr rfl)]
  case' true.false.false.true.false =>
    rw [sgn_odd (stack (first (P := P) (k := k) false) (second false)).complex (true, false)
      (Or.inr rfl)]
  case' true.false.false.true.true =>
    rw [sgn_even (stack (first (P := P) (k := k) false) (second false)).complex (true, true)
      (Or.inr (Or.inr rfl))]
  case' true.false.true.false.false =>
    rw [sgn_odd (stack (first (P := P) (k := k) false) (second true)).complex (false, false)
      (Or.inl rfl)]
  case' true.false.true.false.true =>
    rw [sgn_even (stack (first (P := P) (k := k) false) (second true)).complex (false, true)
      (Or.inl rfl)]
  case' true.false.true.true.false =>
    rw [sgn_even (stack (first (P := P) (k := k) false) (second true)).complex (true, false)
      (Or.inl rfl)]
  case' true.false.true.true.true =>
    rw [sgn_odd (stack (first (P := P) (k := k) false) (second true)).complex (true, true)
      (Or.inr rfl)]
  case' true.true.false.false.false =>
    rw [sgn_odd (stack (first (P := P) (k := k) true) (second false)).complex (false, false)
      (Or.inl rfl)]
  case' true.true.false.false.true =>
    rw [sgn_even (stack (first (P := P) (k := k) true) (second false)).complex (false, true)
      (Or.inl rfl)]
  case' true.true.false.true.false =>
    rw [sgn_even (stack (first (P := P) (k := k) true) (second false)).complex (true, false)
      (Or.inl rfl)]
  case' true.true.false.true.true =>
    rw [sgn_odd (stack (first (P := P) (k := k) true) (second false)).complex (true, true)
      (Or.inr rfl)]
  case' true.true.true.false.false =>
    rw [sgn_even (stack (first (P := P) (k := k) true) (second true)).complex (false, false)
      (Or.inr (Or.inl rfl))]
  case' true.true.true.false.true =>
    rw [sgn_odd (stack (first (P := P) (k := k) true) (second true)).complex (false, true)
      (Or.inl rfl)]
  case' true.true.true.true.false =>
    rw [sgn_odd (stack (first (P := P) (k := k) true) (second true)).complex (true, false)
      (Or.inl rfl)]
  case' true.true.true.true.true =>
    rw [sgn_even (stack (first (P := P) (k := k) true) (second true)).complex (true, true)
      (Or.inl rfl)]
  all_goals try simp only [Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val,
    Pairing.tensor, Pairing.matObj, FoamCat.tensorObj, positiveFirst_web_false,
    positiveFirst_web_true, negativeFirst_web_false, negativeFirst_web_true,
    positiveSecond_web_false, positiveSecond_web_true, negativeSecond_web_false,
    negativeSecond_web_true, positiveFirst_saddle, negativeFirst_saddle,
    positiveSecond_saddle, negativeSecond_saddle]
  all_goals rw [stack_pair_web]
  all_goals simp only [positiveFirst_web_false, positiveFirst_web_true, negativeFirst_web_false,
    negativeFirst_web_true, positiveSecond_web_false, positiveSecond_web_true,
    negativeSecond_web_false, negativeSecond_web_true]
  case false.true.false.true.false | false.true.true.true.true =>
    exact last_edge_matrix (P := P) false false false false
  case false.false.false.false.false | false.false.true.false.true =>
    exact last_edge_matrix (P := P) false false false true
  case false.true.false.true.true | false.true.true.true.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) false false true false)
  case false.false.false.false.true | false.false.true.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) false false true true)
  case false.true.false.false.false | false.true.true.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) false true false false)
  case false.false.false.true.false | false.false.true.true.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) false true false true)
  case false.true.false.false.true | false.true.true.false.false =>
    exact last_edge_matrix (P := P) false true true false
  case false.false.false.true.true | false.false.true.true.false =>
    exact last_edge_matrix (P := P) false true true true
  case true.true.false.true.false | true.true.true.true.true =>
    exact last_edge_matrix (P := P) true false false false
  case true.false.false.false.false | true.false.true.false.true =>
    exact last_edge_matrix (P := P) true false false true
  case true.true.false.true.true | true.true.true.true.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) true false true false)
  case true.false.false.false.true | true.false.true.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) true false true true)
  case true.true.false.false.false | true.true.true.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) true true false false)
  case true.false.false.true.false | true.false.true.true.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_matrix (P := P) true true false true)
  case true.true.false.false.true | true.true.true.false.false =>
    exact last_edge_matrix (P := P) true true true false
  case true.false.false.true.true | true.false.true.true.false =>
    exact last_edge_matrix (P := P) true true true true

end ExoticS4.Gl2.Tangle.ReidemeisterThree

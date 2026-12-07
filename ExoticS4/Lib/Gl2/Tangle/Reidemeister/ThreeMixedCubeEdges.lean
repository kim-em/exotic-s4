/- Actual signed R3 cube edge matrices (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation

/-!
# Signed R3 cube edges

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

set_option maxHeartbeats 7600000 in
-- All sixteen signed word types retain the same nine-arc source picture.
/-- An arbitrary first-crossing edge uses the unsigned saddle coefficient on the source web. -/
theorem signedCube_first (w p q r b c : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q r ((false, b), c) ((true, b), c) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w p (smoothingIndex q b) (smoothingIndex r c)).Adm σ ∧
          σ (topActiveArc w) = σ (.inl (.inl 2))) *
          (P.r (σ (topActiveArc w)) : R)) := by
  cases w <;> cases p <;> cases q <;> cases r <;> cases b <;> cases c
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
  all_goals exact first_edge_matrix (P := P) _ _ _ _

/-- The first-crossing differential for the complementary mixed outer signs. -/
theorem mixedCube_first (w p q b c : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((false, b), c) ((true, b), c) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w p (smoothingIndex q b) (smoothingIndex (!p) c)).Adm σ ∧
          σ (topActiveArc w) = σ (.inl (.inl 2))) *
          (P.r (σ (topActiveArc w)) : R)) :=
  signedCube_first w p q (!p) b c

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

set_option maxHeartbeats 8600000 in
-- The sixteen signed words require reducing the actual dependent vertex types.
/-- The middle cube edge has the signed saddle coefficient of its source resolution. -/
theorem signedCube_middle (w p q r a c : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q r ((a, false), c) ((a, true), c) =
      (bif smoothingIndex p a then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a) q (smoothingIndex r c)).Adm σ ∧
            σ (middleArc w) = σ middleTwo) *
            (P.r (σ (middleArc w)) : R))) := by
  cases w <;> cases p <;> cases q <;> cases r <;> cases a <;> cases c
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id]
  all_goals simp only [stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
    Pairing.map_zero_left, Pairing.map_zero_right, add_zero, zero_add, Mat_.id_apply_self]
  all_goals first
    | rw [sgn_even _ _ (Or.inl rfl)]
    | rw [sgn_odd _ _ (Or.inl rfl)]
    | rw [sgn_odd _ _ (Or.inr rfl)]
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
  all_goals first
    | exact middle_edge_matrix (P := P) _ _ _ _
    | exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
        (middle_edge_matrix (P := P) _ _ _ _)

/-- The middle-crossing differential for the complementary mixed outer signs. -/
theorem mixedCube_middle (w p q a c : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((a, false), c) ((a, true), c) =
      (bif smoothingIndex p a then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a) q (smoothingIndex (!p) c)).Adm σ ∧
            σ (middleArc w) = σ middleTwo) *
            (P.r (σ (middleArc w)) : R))) :=
  signedCube_middle w p q (!p) a c

set_option maxHeartbeats 8600000 in
-- The sixteen signed words require reducing the actual dependent vertex types.
/-- The last cube edge has the signed saddle coefficient of its source resolution. -/
theorem signedCube_last (w p q r a b : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q r ((a, b), false) ((a, b), true) =
      (bif smoothingIndex p a != smoothingIndex q b then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a) (smoothingIndex q b) r).Adm σ ∧
            σ (lastArc w) = σ (.inr 2)) *
            (P.r (σ (lastArc w)) : R))) := by
  cases w <;> cases p <;> cases q <;> cases r <;> cases a <;> cases b
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id]
  all_goals rw [stack_d_apply, tensor_d_apply]
  all_goals simp only [d_self, Pairing.map_zero_left, zero_add]
  all_goals first
    | rw [sgn_even _ _ (Or.inl rfl)]
    | rw [sgn_even _ _ (Or.inr (Or.inl rfl))]
    | rw [sgn_even _ _ (Or.inr (Or.inr rfl))]
    | rw [sgn_odd _ _ (Or.inl rfl)]
    | rw [sgn_odd _ _ (Or.inr rfl)]
  all_goals try simp only [Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val,
    Pairing.tensor, Pairing.matObj, FoamCat.tensorObj, positiveFirst_web_false,
    negativeFirst_web_false, negativeFirst_web_true,
    positiveSecond_web_false, negativeSecond_web_false,
    negativeSecond_web_true, positiveFirst_saddle, negativeFirst_saddle,
    positiveSecond_saddle, negativeSecond_saddle]
  all_goals rw [stack_pair_web]
  all_goals simp only [positiveFirst_web_false, positiveFirst_web_true, negativeFirst_web_false,
    negativeFirst_web_true, positiveSecond_web_false, positiveSecond_web_true,
    negativeSecond_web_false, negativeSecond_web_true]
  all_goals first
    | exact last_edge_matrix (P := P) _ _ _ _
    | exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
        (last_edge_matrix (P := P) _ _ _ _)

/-- The last-crossing differential for the complementary mixed outer signs. -/
theorem mixedCube_last (w p q a b : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((a, b), false) ((a, b), true) =
      (bif smoothingIndex p a != smoothingIndex q b then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a) (smoothingIndex q b) (!p)).Adm σ ∧
            σ (lastArc w) = σ (.inr 2)) *
            (P.r (σ (lastArc w)) : R))) :=
  signedCube_last w p q (!p) a b

end ExoticS4.Gl2.Tangle.ReidemeisterThree

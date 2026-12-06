/-
Actual negative R3 reduced coefficients (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeChainComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormalCoefficients

/-! # Negative cube-edge coefficients
Compute the three actual tensor saddle matrices, including every Koszul sign.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The actual negative cube entry on the common nine-arc state type. -/
def negativeCubeMatrix (leftWord a b c x y z : Bool) :
    Matrix (Arcs → Bool) (Arcs → Bool) R :=
  cast (by cases leftWord <;> cases a <;> cases b <;> cases c <;>
    cases x <;> cases y <;> cases z <;> rfl)
    ((word (P := P) (k := k) leftWord false).complex.d
      (vertex leftWord false a b c) (vertex leftWord false x y z)).val

private theorem negativeTop_raw (leftWord j l : Bool) :
    negativeCubeMatrix (P := P) (k := k) leftWord false j l true j l =
      (resolution leftWord false j l).proj ⬝
      Web.tmul ((stackWeb (smoothing leftWord false) (smoothing (!leftWord) j)).proj ⬝
        Web.tmul ((smoothing leftWord false).saddleMat P
          (if leftWord then 0 else 1) 2) (smoothing (!leftWord) j).proj)
        (smoothing leftWord l).proj := by
  cases leftWord <;> cases j <;> cases l <;>
    simp only [negativeCubeMatrix, word, vertex, cond, left, right,
      stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
      Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  all_goals rfl

/-- The first-factor negative cube edge has positive sign. -/
theorem negativeTop_edge_val (leftWord j l : Bool) :
    negativeCubeMatrix (P := P) (k := k) leftWord false j l true j l =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution leftWord false j l).Adm σ ∧
          σ (.inl (.inl (if leftWord then 0 else 1))) = σ (.inl (.inl 2))) *
            (P.r (σ (.inl (.inl (if leftWord then 0 else 1)))) : R)) := by
  simp only [negativeTop_raw, Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext σ
  by_cases h : (resolution leftWord false j l).Adm σ
  · simp [Web.chi, h, stackWeb_adm_left h, smoothing_adm]
  · simp [Web.chi, h]

private theorem first_negative_zero_sgn :
    (first (P := P) (k := k) false).complex.sgn false false =
      𝟙 ((first (P := P) (k := k) false).complex.X.X false) := by
  simp only [Cx.sgn, show (first (P := P) (k := k) false).complex.deg false = 0 from rfl,
    Mat_.id_apply_self, Int.negOnePow_zero, one_smul]

private theorem second_negative_zero_sgn :
    (second (P := P) (k := k) false).complex.sgn false false =
      𝟙 ((second (P := P) (k := k) false).complex.X.X false) := by
  simp only [Cx.sgn, show (second (P := P) (k := k) false).complex.deg false = 0 from rfl,
    Mat_.id_apply_self, Int.negOnePow_zero, one_smul]

set_option maxHeartbeats 1000000 in
-- Normalize both words and all four spectator-bit combinations.
private theorem negativeMiddle_raw (leftWord i l : Bool) :
    negativeCubeMatrix (P := P) (k := k) leftWord i false l i true l =
      (if i then -1 else 1 : R) •
      ((resolution leftWord i false l).proj ⬝
      Web.tmul ((stackWeb (smoothing leftWord i) (smoothing (!leftWord) false)).proj ⬝
        Web.tmul (smoothing leftWord i).proj ((smoothing (!leftWord) false).saddleMat P
          (if leftWord then 1 else 0) 2)) (smoothing leftWord l).proj) := by
  cases leftWord <;> cases i <;> cases l <;>
    simp only [negativeCubeMatrix, word, vertex, cond, left, right,
      stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
      Pairing.map_zero_left, Pairing.map_zero_right, zero_add, add_zero,
      Mat_.id_apply_self, first_negative_sgn, second_negative_sgn,
      first_negative_zero_sgn, second_negative_zero_sgn, Pairing.map_neg_left,
      Functor.map_neg, FoamCat.neg_val, Bool.false_eq_true, ite_true, ite_false, neg_smul, one_smul]
  all_goals simp only [cast_eq]
  all_goals rfl

/-- The middle-factor negative cube edge includes the first-factor parity. -/
theorem negativeMiddle_edge_val (leftWord i l : Bool) :
    negativeCubeMatrix (P := P) (k := k) leftWord i false l i true l =
      (if i then -1 else 1 : R) •
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution leftWord i false l).Adm σ ∧
          σ (.inl (.inr (if leftWord then 1 else 0))) = σ (.inl (.inr 2))) *
            (P.r (σ (.inl (.inr (if leftWord then 1 else 0)))) : R)) := by
  simp only [negativeMiddle_raw, Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext σ
  by_cases h : (resolution leftWord i false l).Adm σ
  · simp [Web.chi, h, stackWeb_adm_left h, smoothing_adm]
  · simp [Web.chi, h]

private theorem negativeLeft_pair_sgn (i j : Bool) :
    (stack (first (P := P) (k := k) false) (second false)).complex.sgn (i, j) (i, j) =
      if i = j then 𝟙 _ else -𝟙 _ := by
  cases i <;> cases j <;> simp [Cx.sgn, Mat_.id_apply_self,
    show (stack (first (P := P) (k := k) false) (second false)).complex.deg
      (false, false) = 0 from rfl,
    show (stack (first (P := P) (k := k) false) (second false)).complex.deg
      (true, false) = 1 from rfl,
    show (stack (first (P := P) (k := k) false) (second false)).complex.deg
      (false, true) = 1 from rfl,
    show (stack (first (P := P) (k := k) false) (second false)).complex.deg
      (true, true) = 2 from rfl, Units.smul_def]
  norm_num [Int.negOnePow]

private theorem negativeRight_pair_sgn (i j : Bool) :
    (stack (second (P := P) (k := k) false) (first false)).complex.sgn (i, j) (i, j) =
      if i = j then 𝟙 _ else -𝟙 _ := by
  cases i <;> cases j <;> simp [Cx.sgn, Mat_.id_apply_self,
    show (stack (second (P := P) (k := k) false) (first false)).complex.deg
      (false, false) = 0 from rfl,
    show (stack (second (P := P) (k := k) false) (first false)).complex.deg
      (true, false) = 1 from rfl,
    show (stack (second (P := P) (k := k) false) (first false)).complex.deg
      (false, true) = 1 from rfl,
    show (stack (second (P := P) (k := k) false) (first false)).complex.deg
      (true, true) = 2 from rfl, Units.smul_def]
  norm_num [Int.negOnePow]

set_option maxHeartbeats 1000000 in
-- Normalize both upper parities on each word.
private theorem negativeBottom_raw (leftWord i j : Bool) :
    negativeCubeMatrix (P := P) (k := k) leftWord i j false i j true =
      (if i = j then 1 else -1 : R) •
      ((resolution leftWord i j false).proj ⬝
      Web.tmul (stackWeb (smoothing leftWord i) (smoothing (!leftWord) j)).proj
        ((smoothing leftWord false).saddleMat P (if leftWord then 0 else 1) 2)) := by
  cases leftWord <;> cases i <;> cases j <;>
    simp only [negativeCubeMatrix, word, vertex, cond, left, right,
      stack_d_apply, tensor_d_apply, first_d_self, second_d_self,
      Pairing.map_zero_left, Pairing.map_zero_right, zero_add, add_zero,
      Functor.map_zero, Mat_.id_apply_self, negativeLeft_pair_sgn, negativeRight_pair_sgn,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val, neg_smul, one_smul]
  all_goals simp only [cast_eq]
  all_goals rfl

/-- The last-factor negative cube edge includes both upper parities. -/
theorem negativeBottom_edge_val (leftWord i j : Bool) :
    negativeCubeMatrix (P := P) (k := k) leftWord i j false i j true =
      (if i = j then 1 else -1 : R) •
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution leftWord i j false).Adm σ ∧
          σ (.inr (if leftWord then 0 else 1)) = σ (.inr 2)) *
            (P.r (σ (.inr (if leftWord then 0 else 1))) : R)) := by
  simp only [negativeBottom_raw, Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext σ
  by_cases h : (resolution leftWord i j false).Adm σ
  · simp [Web.chi, h, stackWeb_adm_left h, smoothing_adm]
  · simp [Web.chi, h]

end ExoticS4.Gl2.Tangle.ReidemeisterThree

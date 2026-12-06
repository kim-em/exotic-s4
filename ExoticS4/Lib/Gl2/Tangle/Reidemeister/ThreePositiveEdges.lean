/-
All signed positive R3 cube edges (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSecondPivot

/-!
# Signed positive R3 cube edges

Compute all three kinds of positive cube edge on both braid words, including the
spectator projections and tensor signs (F l.1272–1283). These are inputs to the
reduced coefficient comparison; no R3 chain compatibility is assumed.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The signed positive cube matrix, on the fixed nine-arc type. -/
def positiveCubeMatrix (leftWord : Bool) (p q : (Bool × Bool) × Bool) :
    Matrix (Arcs → Bool) (Arcs → Bool) R :=
  fun σ τ => ((word (P := P) (k := k) leftWord true).complex.d
    (vertex leftWord true p.1.1 p.1.2 p.2) (vertex leftWord true q.1.1 q.1.2 q.2)).val
      (σ ∘ cast (congrArg FoamCat.E (resolution_obj leftWord true p.1.1 p.1.2 p.2)))
      (τ ∘ cast (congrArg FoamCat.E (resolution_obj leftWord true q.1.1 q.1.2 q.2)))

private theorem positiveCube_first_raw (leftWord b c : Bool) :
    positiveCubeMatrix (P := P) (k := k) leftWord ((false, b), c) ((true, b), c) =
      (match leftWord, b, c with
      | false, false, false => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false false false) (vertex false true true false false)).val
      | false, false, true => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false false true) (vertex false true true false true)).val
      | false, true, false => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false true false) (vertex false true true true false)).val
      | false, true, true => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false true true) (vertex false true true true true)).val
      | true, false, false => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false false false) (vertex true true true false false)).val
      | true, false, true => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false false true) (vertex true true true false true)).val
      | true, true, false => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false true false) (vertex true true true true false)).val
      | true, true, true => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false true true) (vertex true true true true true)).val
) := by
  cases leftWord <;> cases b <;> cases c <;> rfl

private theorem first_false_web :
    ((first (P := P) (k := k) true).complex.X.X false).web = smoothing true true := rfl
private theorem first_true_web :
    ((first (P := P) (k := k) true).complex.X.X true).web = smoothing true false :=
  Web.ext (first_oriented_smoothing (P := P) (k := k)) rfl
private theorem second_false_web :
    ((second (P := P) (k := k) true).complex.X.X false).web = smoothing false true := rfl
private theorem second_true_web :
    ((second (P := P) (k := k) true).complex.X.X true).web = smoothing false false :=
  Web.ext (second_oriented_smoothing (P := P) (k := k)) rfl

private theorem stack_map_val {X X' Y Y' : FoamCat P k (Fin 3)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ((FoamCat.reindex stackingBoundary).map
      ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map (FoamCat.tensor.map f g))).val =
      (stackWeb X.web Y.web).proj ⬝ Web.tmul f.val g.val := rfl

private theorem first_positive_edge :
    ((first (P := P) (k := k) true).complex.d false true).val =
      (smoothing true true).saddleMat P (0 : Fin 3) 2 := rfl

private theorem second_positive_edge :
    ((second (P := P) (k := k) true).complex.d false true).val =
      (smoothing false true).saddleMat P (1 : Fin 3) 2 := rfl

omit [Invertible (2 : R)] in
open Classical in
private theorem stack_chi_absorb {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (σ : E ⊕ F → Bool) (x : R) :
    Web.chi ((stackWeb W V).Adm σ) * (Web.chi (W.Adm (σ ∘ Sum.inl)) * x) =
      Web.chi ((stackWeb W V).Adm σ) * x :=
  if h : (stackWeb W V).Adm σ then by simp [Web.chi, h, stackWeb_adm_left h]
  else by simp [Web.chi, h]

omit [Invertible (2 : R)] in
private theorem stack_chi_saddle {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (σ : E ⊕ F → Bool) (q : Prop) (x : R) :
    Web.chi ((stackWeb W V).Adm σ) *
        (Web.chi (W.Adm (σ ∘ Sum.inl)) * (Web.chi q * x)) =
      Web.chi ((stackWeb W V).Adm σ ∧ q) * x := by
  rw [stack_chi_absorb, ← mul_assoc, Web.chi_mul_chi]

omit [Invertible (2 : R)] in
private theorem first_edge_algebra (w b c : Bool) :
    (resolution w true (!b) (!c)).proj ⬝
      Web.tmul ((stackWeb (smoothing w true) (smoothing (!w) (!b))).proj ⬝
        Web.tmul ((smoothing w true).saddleMat P (if w then 0 else 1) 2)
          (smoothing (!w) (!b)).proj) (smoothing w (!c)).proj =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w true (!b) (!c)).Adm σ ∧
          σ (.inl (.inl (if w then 0 else 1))) = σ (.inl (.inl 2))) *
          (P.r (σ (.inl (.inl (if w then 0 else 1)))) : R)) := by
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal, smoothing_adm, Web.chi_pos trivial,
    true_and, mul_one]
  apply congrArg Matrix.diagonal
  funext σ
  unfold resolution
  rw [stack_chi_absorb]
  simp only [← mul_assoc, Web.chi_mul_chi, Function.comp_apply]

omit [Invertible (2 : R)] in
private theorem middle_edge_algebra (w b c : Bool) :
    (resolution w (!b) true (!c)).proj ⬝
      Web.tmul ((stackWeb (smoothing w (!b)) (smoothing (!w) true)).proj ⬝
        Web.tmul (smoothing w (!b)).proj
          ((smoothing (!w) true).saddleMat P (if w then 1 else 0) 2))
        (smoothing w (!c)).proj =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w (!b) true (!c)).Adm σ ∧
          σ (middleArc w) = σ middleTwo) * (P.r (σ (middleArc w)) : R)) := by
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal, smoothing_adm, Web.chi_pos trivial,
    true_and, one_mul, mul_one]
  exact congrArg Matrix.diagonal (funext fun σ => stack_chi_saddle
    (stackWeb (smoothing w (!b)) (smoothing (!w) true)) (smoothing w (!c)) σ _ _)

omit [Invertible (2 : R)] in
private theorem last_edge_algebra (w b c : Bool) :
    (resolution w (!b) (!c) true).proj ⬝
      Web.tmul (stackWeb (smoothing w (!b)) (smoothing (!w) (!c))).proj
        ((smoothing w true).saddleMat P (if w then 0 else 1) 2) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w (!b) (!c) true).Adm σ ∧
          σ (lastArc w) = σ (.inr 2)) * (P.r (σ (lastArc w)) : R)) := by
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal, smoothing_adm, true_and]
  exact congrArg Matrix.diagonal (funext fun σ => stack_chi_saddle
    (stackWeb (smoothing w (!b)) (smoothing (!w) (!c))) (smoothing w true) σ _ _)

set_option maxHeartbeats 1200000 in
-- Check eight dependent cases while retaining the original signed tensor presentations.
/-- The first-factor edge carries no preceding tensor sign. -/
theorem positiveCube_first (leftWord b c : Bool) :
    positiveCubeMatrix (P := P) (k := k) leftWord ((false, b), c) ((true, b), c) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution leftWord true (!b) (!c)).Adm σ ∧
          σ (.inl (.inl (if leftWord then 0 else 1))) = σ (.inl (.inl 2))) *
          (P.r (σ (.inl (.inl (if leftWord then 0 else 1)))) : R)) := by
  rw [positiveCube_first_raw]
  cases leftWord <;> cases b <;> cases c <;>
    simp only [word, vertex, cond, left, right, stack_d_apply, tensor_d_apply,
      first_d_self, second_d_self, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  all_goals simp only [stack_map_val, FoamCat.id_val, first_positive_edge,
    second_positive_edge, stack_obj, stackObject, first_false_web, first_true_web,
    second_false_web, second_true_web]
  case false.false.false => exact first_edge_algebra (P := P) false false false
  case false.false.true => exact first_edge_algebra (P := P) false false true
  case false.true.false => exact first_edge_algebra (P := P) false true false
  case false.true.true => exact first_edge_algebra (P := P) false true true
  case true.false.false => exact first_edge_algebra (P := P) true false false
  case true.false.true => exact first_edge_algebra (P := P) true false true
  case true.true.false => exact first_edge_algebra (P := P) true true false
  case true.true.true => exact first_edge_algebra (P := P) true true true

private theorem sgn_zero (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = 0) : K.sgn i i = 𝟙 (K.X.X i) := by
  simp [Cx.sgn, h, Mat_.id_apply_self]

private theorem sgn_minusOne (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = -1) : K.sgn i i = -𝟙 (K.X.X i) := by
  simp [Cx.sgn, h, Mat_.id_apply_self, Int.negOnePow_neg, Units.smul_def]

private theorem sgn_minusTwo (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = -2) : K.sgn i i = 𝟙 (K.X.X i) := by
  norm_num [Cx.sgn, h, Mat_.id_apply_self, Int.negOnePow, Units.smul_def]

private theorem first_true_sgn :
    (first (P := P) (k := k) true).complex.sgn true true =
      𝟙 ((first (P := P) (k := k) true).complex.X.X true) := sgn_zero _ _ rfl

private theorem second_true_sgn :
    (second (P := P) (k := k) true).complex.sgn true true =
      𝟙 ((second (P := P) (k := k) true).complex.X.X true) := sgn_zero _ _ rfl

private theorem left_sgn (b c : Bool) :
    (stack (first (P := P) (k := k) true) (second true)).complex.sgn (b, c) (b, c) =
      if b = c then 𝟙 ((stack (first (P := P) (k := k) true) (second true)).complex.X.X (b, c))
      else -𝟙 ((stack (first (P := P) (k := k) true) (second true)).complex.X.X (b, c)) := by
  cases b <;> cases c <;> first
    | exact sgn_zero _ _ rfl
    | exact sgn_minusOne _ _ rfl
    | exact sgn_minusTwo _ _ rfl

private theorem right_sgn (b c : Bool) :
    (stack (second (P := P) (k := k) true) (first true)).complex.sgn (b, c) (b, c) =
      if b = c then 𝟙 ((stack (second (P := P) (k := k) true) (first true)).complex.X.X (b, c))
      else -𝟙 ((stack (second (P := P) (k := k) true) (first true)).complex.X.X (b, c)) := by
  cases b <;> cases c <;> first
    | exact sgn_zero _ _ rfl
    | exact sgn_minusOne _ _ rfl
    | exact sgn_minusTwo _ _ rfl

private theorem positiveCube_middle_raw (w b c : Bool) :
    positiveCubeMatrix (P := P) (k := k) w ((b, false), c) ((b, true), c) =
      (match w, b, c with
      | false, false, false => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false false false) (vertex false true false true false)).val
      | false, false, true => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false false true) (vertex false true false true true)).val
      | false, true, false => ((word (P := P) (k := k) false true).complex.d
          (vertex false true true false false) (vertex false true true true false)).val
      | false, true, true => ((word (P := P) (k := k) false true).complex.d
          (vertex false true true false true) (vertex false true true true true)).val
      | true, false, false => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false false false) (vertex true true false true false)).val
      | true, false, true => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false false true) (vertex true true false true true)).val
      | true, true, false => ((word (P := P) (k := k) true true).complex.d
          (vertex true true true false false) (vertex true true true true false)).val
      | true, true, true => ((word (P := P) (k := k) true true).complex.d
          (vertex true true true false true) (vertex true true true true true)).val
      ) := by
  cases w <;> cases b <;> cases c <;> rfl

private theorem positiveCube_last_raw (w b c : Bool) :
    positiveCubeMatrix (P := P) (k := k) w ((b, c), false) ((b, c), true) =
      (match w, b, c with
      | false, false, false => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false false false) (vertex false true false false true)).val
      | false, false, true => ((word (P := P) (k := k) false true).complex.d
          (vertex false true false true false) (vertex false true false true true)).val
      | false, true, false => ((word (P := P) (k := k) false true).complex.d
          (vertex false true true false false) (vertex false true true false true)).val
      | false, true, true => ((word (P := P) (k := k) false true).complex.d
          (vertex false true true true false) (vertex false true true true true)).val
      | true, false, false => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false false false) (vertex true true false false true)).val
      | true, false, true => ((word (P := P) (k := k) true true).complex.d
          (vertex true true false true false) (vertex true true false true true)).val
      | true, true, false => ((word (P := P) (k := k) true true).complex.d
          (vertex true true true false false) (vertex true true true false true)).val
      | true, true, true => ((word (P := P) (k := k) true true).complex.d
          (vertex true true true true false) (vertex true true true true true)).val
      ) := by
  cases w <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 1200000 in
-- Check eight dependent cases while retaining the original signed tensor presentations.
/-- The middle-factor edge has the sign of the preceding crossing. -/
theorem positiveCube_middle (w b c : Bool) :
    positiveCubeMatrix (P := P) (k := k) w ((b, false), c) ((b, true), c) =
      (if b then id else Neg.neg)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (!b) true (!c)).Adm σ ∧
            σ (middleArc w) = σ middleTwo) * (P.r (σ (middleArc w)) : R))) := by
  rw [positiveCube_middle_raw]
  cases w <;> cases b <;> cases c <;>
    simp only [word, vertex, cond, left, right, stack_d_apply, tensor_d_apply,
      first_d_self, second_d_self, Pairing.map_zero_left, Pairing.map_zero_right,
      zero_add, add_zero, Mat_.id_apply_self, first_positive_sgn, second_positive_sgn,
      first_true_sgn, second_true_sgn, Pairing.map_neg_left,
      Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [stack_map_val, FoamCat.id_val, first_positive_edge,
    second_positive_edge, stack_obj, stackObject, first_false_web, first_true_web,
    second_false_web, second_true_web]
  case false.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_algebra (P := P) false false false)
  case false.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_algebra (P := P) false false true)
  case false.true.false => exact middle_edge_algebra (P := P) false true false
  case false.true.true => exact middle_edge_algebra (P := P) false true true
  case true.false.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_algebra (P := P) true false false)
  case true.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (middle_edge_algebra (P := P) true false true)
  case true.true.false => exact middle_edge_algebra (P := P) true true false
  case true.true.true => exact middle_edge_algebra (P := P) true true true

set_option maxHeartbeats 1200000 in
-- Check eight dependent cases while retaining the original signed tensor presentations.
/-- The last-factor edge has the sign of the upper two crossing degrees. -/
theorem positiveCube_last (w b c : Bool) :
    positiveCubeMatrix (P := P) (k := k) w ((b, c), false) ((b, c), true) =
      (if b = c then id else Neg.neg)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (!b) (!c) true).Adm σ ∧
            σ (lastArc w) = σ (.inr 2)) * (P.r (σ (lastArc w)) : R))) := by
  rw [positiveCube_last_raw]
  cases w <;> cases b <;> cases c <;>
    simp only [word, vertex, cond, left, right, stack_d_apply, tensor_d_apply,
      first_d_self, second_d_self, Pairing.map_zero_left, Pairing.map_zero_right,
      add_zero, Mat_.id_apply_self, left_sgn, right_sgn]
  all_goals simp only [Functor.map_zero, Pairing.map_zero_left, zero_add,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [stack_map_val, FoamCat.id_val, first_positive_edge,
    second_positive_edge, stack_obj, stackObject, first_false_web, first_true_web,
    second_false_web, second_true_web]
  case false.false.false => exact last_edge_algebra (P := P) false false false
  case false.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_algebra (P := P) false false true)
  case false.true.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_algebra (P := P) false true false)
  case false.true.true => exact last_edge_algebra (P := P) false true true
  case true.false.false => exact last_edge_algebra (P := P) true false false
  case true.false.true =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_algebra (P := P) true false true)
  case true.true.false =>
    exact congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R => -M)
      (last_edge_algebra (P := P) true true false)
  case true.true.true => exact last_edge_algebra (P := P) true true true

end ExoticS4.Gl2.Tangle.ReidemeisterThree

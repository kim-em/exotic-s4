module

public import ExoticS4.Paper.Characters.Trace
public import ExoticS4.Paper.Handles.BoundaryLayer
public import ExoticS4.Paper.Handles.TraceCharts
import Mathlib.Tactic.NoncommRing

/-!
# The constant adjoint stage on the localized pants chart

On the traceless-matrix coefficient, the two constant oriented cuff holonomies
give a split simultaneous difference over the pants chart (X 5514–5519,
5620–5644). The formula only uses the two determinant-one lifts and the
inverted pants divisor. It works before and after arbitrary module tests.
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles

open Matrix Characters
open scoped TensorProduct

variable {R : Type} [CommRing R]

local notation "Mat" => Matrix (Fin 2) (Fin 2) R
local notation "SL" => SpecialLinearGroup (Fin 2) R

/-- The traceless coefficient of the constant adjoint action. Over a field it
is the matrix space used in the radial weight-one comparison (X 4721–4742). -/
abbrev AdjointCuffStage (R : Type) [CommRing R] := (traceLinearMap (Fin 2) R R).ker

/-- Conjugation by an oriented cuff lift on its constant adjoint stage. -/
def adjointCuffTransport (a : SL) : AdjointCuffStage R →ₗ[R] AdjointCuffStage R :=
  ((LinearMap.mulRight R (↑(a⁻¹) : Mat)).comp (LinearMap.mulLeft R a.val)).restrict
    (by
      intro x hx
      change ((a.val * x) * (↑(a⁻¹) : Mat)).trace = 0
      have hinv : (↑(a⁻¹) : Mat) * a.val = 1 :=
        congrArg (fun g : SL => g.val) (inv_mul_cancel a)
      rw [trace_mul_comm, ← mul_assoc, hinv, one_mul]
      exact hx)

/-- Bracket with a fixed cuff matrix. -/
def cuffBracketMap (a : Mat) : Mat →ₗ[R] Mat :=
  LinearMap.mulLeft R a - LinearMap.mulRight R a

private theorem trace_pair (d x : Mat) (hd : d.trace = 0) (hx : x.trace = 0) :
    d * x + x * d = (d * x).trace • (1 : Mat) := by
  rw [trace_fin_two] at hd hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      trace_fin_two, Fin.sum_univ_two, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero] <;>
    rw [show d 1 1 = -d 0 0 by linear_combination hd,
      show x 1 1 = -x 0 0 by linear_combination hx] <;> ring

private theorem decode_brackets (a b x : Mat) (hx : x.trace = 0) :
    let d := a * b - b * a
    let y := a * x - x * a
    let z := b * x - x * b
    a * z - z * a - (b * y - y * b) + (a * z).trace • (1 : Mat) = (2 : R) • (d * x) := by
  dsimp only
  let d := a * b - b * a
  have hd : d.trace = 0 := by simp [d, trace_mul_comm a b]
  have htrace : (a * (b * x - x * b)).trace = (d * x).trace := by
    simp only [d, mul_sub, sub_mul, trace_sub, mul_assoc]
    rw [trace_mul_comm a (x * b), mul_assoc, trace_mul_comm x (b * a), mul_assoc]
  rw [htrace, ← trace_pair d x hd hx, two_smul]
  dsimp [d]
  noncomm_ring

/-- The localized squared-trace divisor makes the additive matrix commutator
of the two chosen lifts invertible. -/
theorem isUnit_det_cuffBracket (a b : SL)
    (h : IsUnit ((SL2.tr a ^ 2 + SL2.tr b ^ 2 + SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      SL2.tr a ^ 2 * SL2.tr b ^ 2 * SL2.tr (a * b) ^ 2)) :
    IsUnit (a.val * b.val - b.val * a.val).det := by
  rw [pants_reducibility] at h
  have eqn : (a.val * b.val - b.val * a.val).det =
      -(SL2.tr a ^ 2 + SL2.tr b ^ 2 + SL2.tr (a * b) ^ 2 -
        SL2.tr a * SL2.tr b * SL2.tr (a * b) - 4) := by
    have hc := SL2.trace_commutator_sub_two a b
    rw [SL2.trace_commutator] at hc
    linear_combination hc
  rw [eqn]
  exact (isUnit_of_mul_isUnit_left h).neg

variable [Invertible (2 : R)]

/-- Remove the scalar part to project to the constant adjoint stage. -/
def adjointTraceProjection : Mat →ₗ[R] AdjointCuffStage R :=
  (LinearMap.id - (⅟ (2 : R)) • (traceLinearMap (Fin 2) R R).smulRight (1 : Mat)).codRestrict _
    (by
      intro x
      change (x - ⅟ (2 : R) • x.trace • (1 : Mat)).trace = 0
      simp [smul_eq_mul, ← mul_assoc, mul_comm])

/-- An explicit linear decoder for the two adjoint differences. Multiplication
on the right by each cuff turns a conjugation difference into a bracket. -/
def adjointCuffRetraction (a b : SL) :
    AdjointCuffStage R × AdjointCuffStage R →ₗ[R] AdjointCuffStage R :=
  let d := a.val * b.val - b.val * a.val
  let y := (LinearMap.mulRight R a.val).comp ((AdjointCuffStage R).subtype.comp
    (LinearMap.fst R (AdjointCuffStage R) (AdjointCuffStage R)))
  let z := (LinearMap.mulRight R b.val).comp ((AdjointCuffStage R).subtype.comp
    (LinearMap.snd R (AdjointCuffStage R) (AdjointCuffStage R)))
  let t := (traceLinearMap (Fin 2) R R).comp ((LinearMap.mulLeft R a.val).comp z)
  (adjointTraceProjection (R := R)).comp ((⅟ (2 : R)) • (LinearMap.mulLeft R d⁻¹).comp
    ((cuffBracketMap a.val).comp z - (cuffBracketMap b.val).comp y + t.smulRight (1 : Mat)))

omit [Invertible (2 : R)] in
private theorem conjugation_difference_mul (a : SL) (x : AdjointCuffStage R) :
    ((adjointCuffTransport a x - x : AdjointCuffStage R) : Mat) * a.val =
      a.val * x.val - x.val * a.val := by
  change (a.val * x.val * (↑(a⁻¹) : Mat) - x.val) * a.val = _
  have hinv : (↑(a⁻¹) : Mat) * a.val = 1 :=
    congrArg (fun g : SL => g.val) (inv_mul_cancel a)
  rw [sub_mul, mul_assoc, hinv, mul_one]

/-- Over the pants chart the two adjoint cuff differences admit a simultaneous
left inverse already over the coefficient ring (X 5638–5644). -/
theorem adjointCuffRetraction_leftInverse (a b : SL)
    (h : IsUnit ((SL2.tr a ^ 2 + SL2.tr b ^ 2 + SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      SL2.tr a ^ 2 * SL2.tr b ^ 2 * SL2.tr (a * b) ^ 2)) (x : AdjointCuffStage R) :
    adjointCuffRetraction a b (adjointCuffTransport a x - x, adjointCuffTransport b x - x) = x := by
  let d := a.val * b.val - b.val * a.val
  let y := ((adjointCuffTransport a x - x : AdjointCuffStage R) : Mat) * a.val
  let z := ((adjointCuffTransport b x - x : AdjointCuffStage R) : Mat) * b.val
  change adjointTraceProjection (⅟ (2 : R) • (d⁻¹ *
    (a.val * z - z * a.val - (b.val * y - y * b.val) + (a.val * z).trace • (1 : Mat)))) = x
  dsimp only [y, z]
  rw [conjugation_difference_mul, conjugation_difference_mul, decode_brackets _ _ _ x.property,
    Matrix.mul_smul, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_cuffBracket a b h),
    invOf_smul_smul]
  apply Subtype.ext
  change x.val - ⅟ (2 : R) • x.val.trace • (1 : Mat) = x.val
  rw [show x.val.trace = 0 from x.property, zero_smul, smul_zero, sub_zero]

/-- The constant adjoint-stage splitting survives every module test on the
localized chart, including nonflat tests (X 5638–5644). -/
theorem adjointCuff_split_tested (a b : SL)
    (h : IsUnit ((SL2.tr a ^ 2 + SL2.tr b ^ 2 + SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      SL2.tr a ^ 2 * SL2.tr b ^ 2 * SL2.tr (a * b) ^ 2))
    (T : Type) [AddCommGroup T] [Module R T] :
    ∃ s : (T ⊗[R] AdjointCuffStage R) × (T ⊗[R] AdjointCuffStage R) →ₗ[R]
      (T ⊗[R] AdjointCuffStage R), ∀ x, s ((adjointCuffTransport a).lTensor T x - x,
        (adjointCuffTransport b).lTensor T x - x) = x :=
  cuff_split_after_tensor _ _ (adjointCuffRetraction a b)
    (adjointCuffRetraction_leftInverse a b h) T

end ExoticS4.Handles

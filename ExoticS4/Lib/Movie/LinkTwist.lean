/-
Integer powers in an actual radial normal germ (F l.582–586, 596–598).
-/
module

public import ExoticS4.Lib.Movie.NormalGauge
public import TauCeti.Analysis.Complex.Euclidean.Four
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Analysis.Calculus.ContDiffZPow
public import TauCeti.Analysis.Complex.Determinant
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integer normal-twist models

This file constructs actual radial normal-germ changes. The general classification
of relative framings, and extending arbitrary prescribed component twists while
fixing endpoint collars, are separate obligations. No twist is declared a framed
isotopy event.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function
open scoped ContDiff Topology

/-- Nonzero normal-coordinate multipliers preserve the orientation of the normal
plane: their real determinant is the squared complex norm. -/
theorem det_normalMul (a : ℂ) : (normalMul a).det = ‖a‖ ^ 2 := by
  rw [show (normalMul a).det = (ContinuousLinearMap.mul ℝ ℂ a).det from
    LinearMap.det_conj (ContinuousLinearMap.mul ℝ ℂ a).toLinearMap
      normalComplex.symm.toLinearEquiv]
  convert ContinuousLinearMap.det_restrictScalars_smulRight_one a using 1
  congr 1
  ext z
  simp [mul_comm]

/-- The ordered normal-coordinate change has positive real determinant for a
nonzero gauge. This is the linear certificate for retaining normal orientation. -/
theorem det_normalMul_pos {a : ℂ} (ha : a ≠ 0) : 0 < (normalMul a).det := by
  simpa only [det_normalMul] using pow_pos (norm_pos_iff.mpr ha) 2

/-- Normal vectors transform by the inverse of the normal-coordinate rotation. -/
theorem normalMul_inv_cancel {a : ℂ} (ha : a ≠ 0) (v : E2) :
    normalMul a⁻¹ (normalMul a v) = v := by
  exact normalComplex.injective (by simp [ha])

namespace NormalGauge

variable {L : FramedLink} (g : NormalGauge L)

/-- Every integer power is realized by an actual smooth radial defining germ,
including negative powers. Nonvanishing is needed only near the original cone. -/
def zpow (n : ℤ) : NormalGauge L where
  value y := g.value y ^ n
  radial t ht y := by rw [g.radial t ht y]
  smooth := by
    filter_upwards [g.smooth, g.nonzero] with y hs hn using hs.zpow (Or.inl hn)
  nonzero := g.nonzero.mono (fun _ hy => zpow_ne_zero _ hy)

/-- The integer power stores the actual ambient multiplier. -/
@[simp] theorem value_zpow (n : ℤ) (y : E4) : (g.zpow n).value y = g.value y ^ n := rfl

/-- Apply the inverse `n`-th gauge power to the normal coordinates. If the phase
of the gauge has degree one on a component, its dual normal-vector frame gains
`n` turns there. Arbitrary gauges need not have degree one. -/
def twist (n : ℤ) : FramedLink := (g.zpow (-n)).reframe

/-- Powering the gauge retains the original carrier. -/
@[simp] theorem cone_twist (n : ℤ) : (g.twist n).cone = L.cone := rfl

/-- The inverse exponent occurs in the full normal-coordinate differential.
This is an exact formula on the actual carrier, for every supplied gauge. -/
theorem fderiv_twist (n : ℤ) {y : E4} (hy : y ∈ L.cone) :
    fderiv ℝ (g.twist n).f y =
      (normalMul (g.value y ^ (-n))).comp (fderiv ℝ L.f y) := by
  exact (g.zpow (-n)).fderiv_equation hy

/-- Any already supplied protected collar on which the gauge is one keeps the
full original germ under every integer twist. Existence of a gauge with prescribed
component degrees and such collars is not asserted here. -/
theorem eqOn_twist_f (n : ℤ) {U : Set E4} (hU : ∀ y ∈ U, g.value y = 1) :
    EqOn (g.twist n).f L.f U := by
  exact (g.zpow (-n)).eqOn_equation (fun y hy => by simp only [value_zpow, hU y hy, one_zpow])

end NormalGauge

/-- TauCeti's ordered complex coordinates on the actual ambient four-space. -/
def linkComplexCoordinates : E4 ≃L[ℝ] ℂ × ℂ :=
  TauCeti.complexProdToEuclideanFour.symm.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ)

/-- First complex coordinate, with the standard first-plane orientation. -/
def linkAxis : E4 →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp linkComplexCoordinates.toContinuousLinearMap

/-- The phase of the first coordinate, extended by zero on its missing axis.
Only its germ near a cone avoiding that axis will be used. -/
def linkAxisPhase (y : E4) : ℂ := linkAxis y / (‖linkAxis y‖ : ℂ)

/-- Positive radial continuation preserves the phase, including at the missing
axis. This is the actual collar condition required by `FramedLink`. -/
theorem linkAxisPhase_smul (t : ℝ) (ht : 0 < t) (y : E4) :
    linkAxisPhase (t • y) = linkAxisPhase y := by
  simp only [linkAxisPhase, map_smul, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht.ne')

/-- The actual phase multiplier is smooth away from the missing axis. -/
theorem contDiffAt_linkAxisPhase {y : E4} (hy : linkAxis y ≠ 0) :
    ContDiffAt ℝ ∞ linkAxisPhase y := by
  convert!
    (show ContDiffAt ℝ ∞ linkAxis y from linkAxis.contDiff.contDiffAt).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp y
        (linkAxis.contDiff.contDiffAt.norm ℂ hy)).inv
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))) using 1

/-- The phase multiplier never vanishes on the allowed coordinate region. -/
theorem linkAxisPhase_ne_zero {y : E4} (hy : linkAxis y ≠ 0) : linkAxisPhase y ≠ 0 := by
  exact div_ne_zero hy (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))

/-- The constructed ambient phase is a pure rotation wherever it is used. -/
theorem norm_linkAxisPhase {y : E4} (hy : linkAxis y ≠ 0) : ‖linkAxisPhase y‖ = 1 := by
  simp only [linkAxisPhase, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr hy)]

/-- Axis avoidance holds on a genuine open neighbourhood of the entire cone. -/
theorem eventually_linkAxis_ne_zero (L : FramedLink)
    (h : ∀ y ∈ L.cone, linkAxis y ≠ 0) : ∀ᶠ y in 𝓝ˢ L.cone, linkAxis y ≠ 0 := by
  exact (isOpen_compl_singleton.preimage linkAxis.continuous).mem_nhdsSet.mpr h

/-- An explicit ambient radial rotation of any supplied link avoiding the missing
axis. No extension of arbitrary componentwise rotation data is assumed. -/
def axisNormalGauge (L : FramedLink) (h : ∀ y ∈ L.cone, linkAxis y ≠ 0) :
    NormalGauge L where
  value := linkAxisPhase
  radial := linkAxisPhase_smul
  smooth := (eventually_linkAxis_ne_zero L h).mono (fun _ hy => contDiffAt_linkAxisPhase hy)
  nonzero := (eventually_linkAxis_ne_zero L h).mono (fun _ hy => linkAxisPhase_ne_zero hy)

/-- The axis gauge uses the displayed ambient phase, including outside the carrier. -/
@[simp] theorem value_axisNormalGauge (L : FramedLink)
    (h : ∀ y ∈ L.cone, linkAxis y ≠ 0) : (axisNormalGauge L h).value = linkAxisPhase := rfl

/-- The standard first-plane circle in the actual ambient four-space. -/
def axisCircle (z : Circle) : E4 :=
  TauCeti.complexProdToEuclideanFour (WithLp.toLp 2 ((z : ℂ), (0 : ℂ)))

/-- The explicit circle has its original complex coordinate, without an
orientation-reversing identification. -/
@[simp] theorem linkAxis_axisCircle (z : Circle) : linkAxis (axisCircle z) = z := by
  simp [linkAxis, axisCircle, linkComplexCoordinates]

/-- The ambient phase restricts to the degree-one rotation on this actual circle. -/
@[simp] theorem linkAxisPhase_axisCircle (z : Circle) : linkAxisPhase (axisCircle z) = z := by
  simp [linkAxisPhase]

/-- An actual loop of normal-plane rotations with any prescribed integer degree.
The displayed basepoint is one, written as `1 ^ n` to avoid endpoint casts. -/
def normalRotationLoop (n : ℤ) : Path ((1 : Circle) ^ n) ((1 : Circle) ^ n) :=
  Circle.expLoop.map (continuous_zpow n)

/-- The rotation loop is exactly the restriction of the ambient multiplier to
one circuit of the actual standard circle. -/
theorem coe_normalRotationLoop (n : ℤ) (t : unitInterval) :
    (normalRotationLoop n t : ℂ) = linkAxisPhase (axisCircle (Circle.expLoop t)) ^ n := by
  simp [normalRotationLoop]

/-- The constructed loop turns through exactly `n` full counterclockwise turns,
including for zero and negative integers. TauCeti supplies the degree calculation. -/
theorem degree_normalRotationLoop (n : ℤ) : Circle.degree (normalRotationLoop n) = n := by
  simp [normalRotationLoop]

/-- Homotopies through loops in the fixed normal-coordinate circle preserve the
constructed integer. This does not classify ambient framed-link isotopies. -/
theorem normalRotationLoop_index_eq_of_homotopy (m n : ℤ)
    (F : C(unitInterval × unitInterval, Circle))
    (h₀ : ∀ t, F (0, t) = normalRotationLoop m t)
    (h₁ : ∀ t, F (1, t) = normalRotationLoop n t)
    (hF : ∀ s, F (s, 0) = F (s, 1)) : m = n := by
  simpa only [degree_normalRotationLoop] using
    Circle.degree_eq_of_homotopy (normalRotationLoop m) (normalRotationLoop n) F h₀ h₁ hF

end ExoticS4.Movie

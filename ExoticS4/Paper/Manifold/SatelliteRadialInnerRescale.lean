import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval

/-!
# A smooth rescaling of the satellite radial parameter

The inverse radial rescaling changes the depth `-t / 8` of the smoothed
end-pants parametrization to the native signed depth `-t` near the inner edge.
It is the identity near the outer edge. This rescaling is used in the model of
the two inner cuffs of the pants product in the knot bar (X, lines 856–866).
-/

open Filter Set
open scoped ContDiff Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli
namespace InnerRadialRescale

private noncomputable def factor (t : ℝ) : ℝ :=
  1 / 8 + (7 / 8) * Real.smoothTransition (8 * t - 1 / 3)

private theorem factor_smooth : ContDiff ℝ ∞ factor :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

private theorem factor_mono : Monotone factor := by
  intro x y h
  have hxy : 8 * x - 1 / 3 ≤ 8 * y - 1 / 3 := by linarith
  have hscale : (0 : ℝ) ≤ 7 / 8 := by norm_num
  unfold factor
  linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hxy) hscale]

/-- Compress the radial parameter near zero and keep it fixed near one in the collar model
for the satellite pants decomposition (X, lines 648–655 and 856–866). -/
noncomputable def rescale (t : ℝ) : ℝ := t * factor t

/-- The radial rescaling used in the satellite collar model is smooth (X, lines 856–866). -/
theorem rescale_contDiff : ContDiff ℝ ∞ rescale := contDiff_id.mul factor_smooth

/-- In the inner part of the satellite collar model, the rescaling divides the radial parameter
by eight (X, lines 856–866). -/
theorem rescale_eq_div (t : ℝ) (ht : t ≤ 1 / 24) : rescale t = t / 8 := by
  rw [rescale, factor, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- In the outer part of the satellite collar model, the rescaling fixes the radial parameter
(X, lines 856–866). -/
theorem rescale_eq_self (t : ℝ) (ht : 1 / 6 ≤ t) : rescale t = t := by
  rw [rescale, factor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The derivative of the rescaling used in the satellite collar model is bounded below by
one eighth (X, lines 856–866). -/
theorem le_deriv_rescale (t : ℝ) : 1 / 8 ≤ deriv rescale t := by
  by_cases ht : 0 ≤ t
  · have hf := (factor_smooth.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt rescale (1 * factor t + t * deriv factor t) t :=
      (hasDerivAt_id t).mul hf
    have hfactor : 1 / 8 ≤ factor t := by
      unfold factor
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (Real.smoothTransition.nonneg (8 * t - 1 / 3))]
    rw [hd.deriv]
    linarith [mul_nonneg ht (factor_mono.deriv_nonneg (x := t))]
  · have he : rescale =ᶠ[𝓝 t] fun x : ℝ ↦ x / 8 := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 24 by linarith)] with x hx
      exact rescale_eq_div x hx.le
    have hd : HasDerivAt (fun x : ℝ ↦ x / 8) (1 / 8) t :=
      (hasDerivAt_id t).div_const 8
    rw [he.deriv_eq, hd.deriv]

/-- The radial rescaling used in the satellite collar model is strictly increasing
(X, lines 856–866). -/
theorem rescale_strictMono : StrictMono rescale :=
  strictMono_of_deriv_pos fun t ↦ lt_of_lt_of_le (by norm_num) (le_deriv_rescale t)

private theorem rescale_surjective : Function.Surjective rescale := by
  intro y
  by_cases hy : y ≤ 1 / 192
  · exact ⟨8 * y, by rw [rescale_eq_div _ (by linarith)]; ring⟩
  by_cases hy' : 1 / 6 ≤ y
  · exact ⟨y, rescale_eq_self _ hy'⟩
  have hr := intermediate_value_Icc (a := (1 / 24 : ℝ)) (b := 1 / 6)
    (by norm_num) rescale_contDiff.continuous.continuousOn
  have hmem : y ∈ Icc (rescale (1 / 24)) (rescale (1 / 6)) := by
    rw [rescale_eq_div _ le_rfl, rescale_eq_self _ le_rfl]
    constructor <;> linarith
  obtain ⟨x, _, hxy⟩ := hr hmem
  exact ⟨x, hxy⟩

/-- The real homeomorphism induced by the rescaling used in the satellite collar model
(X, lines 856–866). -/
noncomputable def realHomeomorph : ℝ ≃ₜ ℝ :=
  (OrderIso.ofSurjective (OrderEmbedding.ofStrictMono rescale rescale_strictMono)
    rescale_surjective).toHomeomorph

/-- The real homeomorphism acts by the rescaling used in the satellite collar model
(X, lines 856–866). -/
@[simp]
theorem realHomeomorph_apply (t : ℝ) : realHomeomorph t = rescale t := rfl

/-- The inverse radial rescaling of the satellite collar model is smooth on the real line
(X, lines 856–866). -/
theorem realHomeomorph_symm_contDiff : ContDiff ℝ ∞ realHomeomorph.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let t := realHomeomorph.symm y
  have hty : rescale t = y := realHomeomorph.apply_symm_apply y
  have hf : ContDiffAt ℝ ∞ rescale t := rescale_contDiff.contDiffAt
  let d := deriv rescale t
  have hd : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (le_deriv_rescale t))
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd)
  have hf' : HasFDerivAt rescale (f' : ℝ →L[ℝ] ℝ) t := by
    convert ((rescale_contDiff.differentiable (by simp) t).hasDerivAt).hasFDerivAt using 1
    ext
    simp [f', d]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [← hty]
  apply (hf.to_localInverse hf' hn).congr_of_eventuallyEq
  exact (hf.hasStrictFDerivAt hf' hn).localInverse_unique
    (Eventually.of_forall realHomeomorph.symm_apply_apply)

/-- In the inner part of the satellite collar model, the inverse rescaling multiplies the radial
parameter by eight (X, lines 856–866). -/
theorem realHomeomorph_symm_eq_mul (t : ℝ) (ht : t ≤ 1 / 192) :
    realHomeomorph.symm t = 8 * t := by
  apply realHomeomorph.injective
  rw [realHomeomorph.apply_symm_apply, realHomeomorph_apply, rescale_eq_div _ (by linarith)]
  ring

/-- In the outer part of the satellite collar model, the inverse rescaling fixes the radial
parameter (X, lines 856–866). -/
theorem realHomeomorph_symm_eq_self (t : ℝ) (ht : 1 / 6 ≤ t) :
    realHomeomorph.symm t = t := by
  apply realHomeomorph.injective
  rw [realHomeomorph.apply_symm_apply, realHomeomorph_apply, rescale_eq_self _ ht]

private theorem mapsTo_interval : MapsTo realHomeomorph (Icc 0 1) (Icc 0 1) := by
  intro x hx
  change rescale x ∈ Icc 0 1
  have h₀ := rescale_strictMono.monotone hx.1
  have h₁ := rescale_strictMono.monotone hx.2
  rw [rescale_eq_div 0 (by norm_num), zero_div] at h₀
  rw [rescale_eq_self 1 (by norm_num)] at h₁
  exact ⟨h₀, h₁⟩

private theorem symm_mapsTo_interval : MapsTo realHomeomorph.symm (Icc 0 1) (Icc 0 1) := by
  intro x hx
  constructor
  · by_contra! h
    have h' := rescale_strictMono h
    change rescale (realHomeomorph.symm x) < rescale 0 at h'
    rw [← realHomeomorph_apply, realHomeomorph.apply_symm_apply,
      rescale_eq_div 0 (by norm_num), zero_div] at h'
    exact h'.not_ge hx.1
  · by_contra! h
    have h' := rescale_strictMono h
    change rescale 1 < rescale (realHomeomorph.symm x) at h'
    rw [← realHomeomorph_apply (realHomeomorph.symm x), realHomeomorph.apply_symm_apply,
      rescale_eq_self 1 (by norm_num)] at h'
    exact h'.not_ge hx.2

/-- The unit-interval restriction of the radial rescaling used in the satellite collar model
(X, lines 856–866). -/
noncomputable def intervalHomeomorph : I ≃ₜ I where
  toFun x := ⟨realHomeomorph x, mapsTo_interval x.property⟩
  invFun x := ⟨realHomeomorph.symm x, symm_mapsTo_interval x.property⟩
  left_inv x := Subtype.ext (realHomeomorph.symm_apply_apply x)
  right_inv x := Subtype.ext (realHomeomorph.apply_symm_apply x)
  continuous_toFun := (realHomeomorph.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (realHomeomorph.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The inverse interval rescaling in the satellite collar model restricts the inverse real
rescaling (X, lines 856–866). -/
@[simp]
theorem intervalHomeomorph_symm_coe (t : I) :
    (intervalHomeomorph.symm t : ℝ) = realHomeomorph.symm t := rfl

/-- Near zero in the satellite collar model, the inverse interval rescaling multiplies the radial
parameter by eight (X, lines 856–866). -/
theorem intervalHomeomorph_symm_eq_mul (t : I) (ht : (t : ℝ) ≤ 1 / 192) :
    (intervalHomeomorph.symm t : ℝ) = 8 * (t : ℝ) :=
  realHomeomorph_symm_eq_mul t ht

/-- Near one in the satellite collar model, the inverse interval rescaling fixes the radial
parameter (X, lines 856–866). -/
theorem intervalHomeomorph_symm_eq_self (t : I) (ht : 1 / 6 ≤ (t : ℝ)) :
    intervalHomeomorph.symm t = t := Subtype.ext (realHomeomorph_symm_eq_self t ht)

end InnerRadialRescale
end ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli

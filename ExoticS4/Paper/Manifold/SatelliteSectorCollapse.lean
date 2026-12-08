import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The external satellite sector in logarithmic coordinates

In logarithmic angle and height the excised satellite sector is the closed
unit square. A smooth radial map collapses this square to the origin and
fixes the complement of the square of radius six fifths. Its direction is
constant on each exterior ray (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.SectorCollapse

private abbrev Plane := ℝ × ℝ

private def gate (t : ℝ) := Real.smoothTransition (3*(t^2-1))

private theorem gate_nonneg (t : ℝ) : 0 ≤ gate t := Real.smoothTransition.nonneg _

private theorem gate_zero {t : ℝ} : gate t = 0 ↔ |t| ≤ 1 := by
  rw [gate, Real.smoothTransition.zero_iff_nonpos]
  constructor
  · intro h
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t+1)], by nlinarith [sq_nonneg (t-1)]⟩
  · intro h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    nlinarith [mul_nonneg (by linarith : 0 ≤ t+1) (by linarith : 0 ≤ 1-t)]

private theorem gate_one {t : ℝ} (h : 6/5 ≤ |t|) : gate t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_abs t, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 6/5) h]

/-- The nonnegative multiplier of every ray in the logarithmic square. -/
def weight (x : ℝ × ℝ) : ℝ := Real.smoothTransition (gate x.1 + gate x.2)

/-- The compactly supported change in logarithmic coordinates collapses the closed unit square. -/
def collapse (x : ℝ × ℝ) : ℝ × ℝ := weight x • x

theorem weight_smooth : ContDiff ℝ ∞ weight := by unfold weight gate; fun_prop

theorem collapse_smooth : ContDiff ℝ ∞ collapse := weight_smooth.smul contDiff_id

theorem weight_nonneg (x : Plane) : 0 ≤ weight x := Real.smoothTransition.nonneg _

private theorem weight_zero (x : Plane) : weight x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [weight, Real.smoothTransition.zero_iff_nonpos, Prod.norm_def, max_le_iff]
  change gate x.1 + gate x.2 ≤ 0 ↔ |x.1| ≤ 1 ∧ |x.2| ≤ 1
  rw [← gate_zero, ← gate_zero]
  constructor
  · intro h
    constructor <;> linarith [gate_nonneg x.1, gate_nonneg x.2]
  · rintro ⟨h,h'⟩
    simp [h,h']

theorem weight_pos_iff (x : Plane) : 0 < weight x ↔ 1 < ‖x‖ := by
  exact ((weight_nonneg x).lt_iff_ne.trans ne_comm).trans ((weight_zero x).not.trans not_le)

theorem collapse_eq_zero (x : Plane) : collapse x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [collapse, smul_eq_zero, weight_zero]
  exact or_iff_left_of_imp (fun hx ↦ by simp [hx])

theorem collapse_fixed (x : Plane) (hx : 6/5 ≤ ‖x‖) : collapse x = x := by
  have H : 1 ≤ gate x.1 + gate x.2 := by
    rcases le_max_iff.mp (show 6/5 ≤ max |x.1| |x.2| from hx) with h|h
    · rw [gate_one h]; linarith [gate_nonneg x.2]
    · rw [gate_one h]; linarith [gate_nonneg x.1]
  rw [collapse, weight, Real.smoothTransition.one_of_one_le H, one_smul]

private theorem weight_mono_ray (x : Plane) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    weight (a • x) ≤ weight (b • x) := by
  have hg (t : ℝ) : gate (a*t) ≤ gate (b*t) := by
    apply Real.smoothTransition.monotone
    nlinarith [mul_le_mul_of_nonneg_right (mul_self_le_mul_self ha hab) (sq_nonneg t)]
  exact Real.smoothTransition.monotone (add_le_add (hg x.1) (hg x.2))

/-- The positive exterior rays retain their full direction and strict radial order. -/
theorem ray_strict (x : Plane) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : 1 < ‖a • x‖) :
    a * weight (a • x) < b * weight (b • x) :=
  (mul_lt_mul_of_pos_right hab ((weight_pos_iff _).mpr hx)).trans_le
    (mul_le_mul_of_nonneg_left (weight_mono_ray x ha hab.le) (ha.trans hab.le))

private theorem ray_deriv (x : Plane) : 0 ≤ (fderiv ℝ weight x) x := by
  let f := fun t : ℝ ↦ weight (max t 0 • x)
  have hm : Monotone f := fun a b h ↦ weight_mono_ray x (le_max_right _ _) (max_le_max_right _ h)
  have he : f =ᶠ[𝓝 (1:ℝ)] fun t ↦ weight (t • x) :=
    (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).mono (fun t ht ↦ by simp [f, max_eq_left ht.le])
  have hd := (weight_smooth.differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have h := (show HasFDerivAt weight (fderiv ℝ weight x) ((1:ℝ) • x) by simpa using hd).comp_hasDerivAt 1 hl
  have h' := hm.deriv_nonneg (x:=1)
  rwa [he.deriv_eq, show deriv (fun t : ℝ ↦ weight (t • x)) 1 = _ from h.deriv] at h'

private theorem derivative_apply (x y : Plane) :
    fderiv ℝ collapse x y = weight x • y + fderiv ℝ weight x y • x := by
  have h := ((weight_smooth.differentiable (by simp) x).hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  exact congrArg (fun L : Plane →L[ℝ] Plane ↦ L y) h

/-- At every exterior point the derivative is invertible, including directions running
through the four diagonals of the original logarithmic square. -/
theorem collapse_local {x : Plane} (hx : 1 < ‖x‖) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ collapse x := by
  let L := fderiv ℝ weight x
  have hp := (weight_pos_iff x).mpr hx
  have hk : (fderiv ℝ collapse x).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    change fderiv ℝ collapse x y = 0 at hy
    rw [derivative_apply] at hy
    have ha := congrArg (fun v ↦ L v) hy
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at ha
    have hd : 0 < weight x + L x := add_pos_of_pos_of_nonneg hp (ray_deriv x)
    have hLy : L y = 0 := by
      exact (mul_eq_zero.mp (show (weight x + L x) * L y = 0 by nlinarith only [ha])).resolve_left hd.ne'
    change weight x • y + L y • x = 0 at hy
    simpa [hLy, hp.ne'] using hy
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ collapse x) hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
  exact TauCeti.isLocalDiffeomorphAt_of_fderiv_eq (t:=univ) collapse_smooth.contDiffOn isOpen_univ
    (mem_univ x) (by simp) (e:=e) (ContinuousLinearEquiv.coe_ofBijective _ _ _)

private theorem weight_one (x : Plane) (hx : 6/5 ≤ ‖x‖) : weight x = 1 := by
  have h := collapse_fixed x hx
  have hn := congrArg norm h
  rw [collapse, norm_smul, Real.norm_of_nonneg (weight_nonneg x)] at hn
  exact (mul_eq_right₀ (by linarith : ‖x‖ ≠ 0)).mp hn

theorem collapse_surjective : Function.Surjective collapse := by
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp [collapse]⟩
  have hn := norm_pos_iff.mpr hy
  let b := max 1 ((6/5)/‖y‖)
  have hb : 1 ≤ b := le_max_left _ _
  have ht : 6/5 ≤ ‖b • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (div_le_iff₀ hn).mp (le_max_right _ _)
  let f := fun t : ℝ ↦ t * weight (t • y)
  have hcon : Continuous f := continuous_id.mul (weight_smooth.continuous.comp (continuous_id.smul continuous_const))
  have h0 : f 0 ≤ 1 := by simp [f]
  have h1 : 1 ≤ f b := by simpa [f, weight_one _ ht] using hb
  obtain ⟨t,_,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ b by linarith) hcon.continuousOn ⟨h0,h1⟩
  exact ⟨t • y, by simp [collapse, smul_smul, mul_comm (weight (t • y)) t, show t*weight (t • y)=1 from he]⟩

theorem collapse_injOn : InjOn collapse {x : Plane | 1 < ‖x‖} := by
  intro x hx y hy he
  have hp := (weight_pos_iff x).mpr hx
  have hq := (weight_pos_iff y).mpr hy
  let k := weight y / weight x
  have hk := div_pos hq hp
  have H : x = k • y := by
    have h := congrArg (fun z : Plane ↦ (weight x)⁻¹ • z) he
    simpa [collapse, smul_smul, hp.ne', k, div_eq_inv_mul] using h
  have hs : k * weight (k • y) = weight y := by
    rw [← H]
    exact div_mul_cancel₀ _ hp.ne'
  have hk1 : k = 1 := by
    apply le_antisymm <;> apply le_of_not_gt
    · intro hg
      have hh := ray_strict y zero_le_one hg (by simpa using hy)
      simp only [one_smul, one_mul] at hh
      exact lt_irrefl _ (hs ▸ hh)
    · intro hg
      have hh := ray_strict y (a:=k) (b:=1) hk.le hg (H ▸ hx)
      simp only [one_smul, one_mul] at hh
      exact lt_irrefl _ (hs ▸ hh)
  simpa [hk1] using H

end ExoticS4.KnotBar.Satellite.MarkedSatellite.SectorCollapse

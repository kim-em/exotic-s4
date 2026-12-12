import ExoticS4.Paper.Manifold.SatelliteFiniteLegNormalization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rescaling the fixed circles at the two finite pants legs

A smooth increasing change of radius is linear up to radius one quarter
and the identity from radius one third. The two disjoint supports let the
prescribed leg circles be shortened to independently chosen radii while
retaining their parametrizations (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.PantsShear
namespace FiniteLegRadius

private def weight (k x : ℝ) : ℝ := k+(1-k)*Real.smoothTransition (12*x-3)
private def radius (k x : ℝ) : ℝ := weight k x * x

private theorem inner_weight (k : ℝ) {x : ℝ} (hx : x ≤ 1/4) : weight k x = k := by
  simp [weight, Real.smoothTransition.zero_of_nonpos (show 12*x-3 ≤ 0 by linarith)]

private theorem outer_weight (k : ℝ) {x : ℝ} (hx : 1/3 ≤ x) : weight k x = 1 := by
  simp [weight, Real.smoothTransition.one_of_one_le (show 1 ≤ 12*x-3 by linarith)]

private theorem weight_pos {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (x : ℝ) : 0 < weight k x :=
  add_pos_of_pos_of_nonneg hk.1 (mul_nonneg (sub_nonneg.mpr hk.2) (Real.smoothTransition.nonneg _))

private theorem weight_mono {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) : Monotone (weight k) :=
  fun _ _ hxy ↦ add_le_add_right (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (sub_nonneg.mpr hk.2)) _

private theorem weight_smooth (k : ℝ) : ContDiff ℝ ∞ (weight k) := by unfold weight; fun_prop

private theorem radius_smooth (k : ℝ) : ContDiff ℝ ∞ (radius k) := (weight_smooth k).mul contDiff_id

private theorem weight_germ (k : ℝ) {x : ℝ} (hx : x < 1/4) : weight k =ᶠ[𝓝 x] fun _ ↦ k :=
  (eventually_lt_nhds hx).mono (fun _ h ↦ inner_weight k h.le)

private theorem deriv_pos {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (x : ℝ) : 0 < deriv (radius k) x := by
  have he : deriv (radius k) x = deriv (weight k) x*x+weight k x := by
    change deriv (weight k * id) x = _
    simpa using (((weight_smooth k).differentiable (by simp) x).hasDerivAt.mul (hasDerivAt_id x)).deriv
  rw [he]
  by_cases hx : 0 ≤ x
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (weight_mono hk).deriv_nonneg hx) (weight_pos hk x)
  · rw [(weight_germ k (by linarith : x < 1/4)).deriv_eq, deriv_const]
    simpa using weight_pos hk x

private theorem radius_surjective {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) : Function.Surjective (radius k) := by
  intro y
  let a := min (y/k) 0
  let b := max y (1/3)
  have ha : a ≤ 0 := min_le_right _ _
  have hb : 1/3 ≤ b := le_max_right _ _
  have h₀ : radius k a ≤ y := by
    change weight k a*a ≤ y
    rw [inner_weight k (by linarith), mul_comm]
    exact (le_div_iff₀ hk.1).mp (min_le_left _ _)
  have h₁ : y ≤ radius k b := by
    change y ≤ weight k b*b
    rw [outer_weight k hb, one_mul]
    exact le_max_left _ _
  obtain ⟨x, _, he⟩ := intermediate_value_Icc (show a ≤ b by linarith) (radius_smooth k).continuous.continuousOn ⟨h₀,h₁⟩
  exact ⟨x,he⟩

private def radiusHomeo (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) : ℝ ≃ₜ ℝ :=
  ((strictMono_of_deriv_pos (deriv_pos hk)).orderIsoOfSurjective (radius k) (radius_surjective hk)).toHomeomorph

private theorem inverse_smooth (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) :
    ContDiff ℝ ∞ (radiusHomeo k hk).symm :=
  (radiusHomeo k hk).contDiff_symm_deriv (fun x ↦ (deriv_pos hk x).ne')
    (fun x ↦ ((radius_smooth k).differentiable (by simp) x).hasDerivAt) (radius_smooth k)

private theorem norm_weight_smooth (c : ℂ) {g : ℝ → ℝ} {a : ℝ} (hg : ContDiff ℝ ∞ g)
    (hconst : g =ᶠ[𝓝 0] fun _ ↦ a) : ContDiff ℝ ∞ (fun z : ℂ ↦ g ‖z-c‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = c
  · subst z
    have H : Tendsto (fun w : ℂ ↦ ‖w-c‖) (𝓝 c) (𝓝 0) := by
      have hh : ContinuousAt (fun w : ℂ ↦ ‖w-c‖) c := (continuous_id.sub continuous_const).norm.continuousAt
      simpa only [sub_self, norm_zero] using hh.tendsto
    exact contDiffAt_const.congr_of_eventuallyEq (H.eventually hconst)
  · exact hg.contDiffAt.comp z ((contDiffAt_norm ℝ (sub_ne_zero.mpr hz)).comp z (contDiffAt_id.sub contDiffAt_const))

private def forward (c : ℂ) (k : ℝ) (z : ℂ) := c + (weight k ‖z-c‖ : ℂ)*(z-c)
private def backward (c : ℂ) (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) (z : ℂ) :=
  c + ((weight k ((radiusHomeo k hk).symm ‖z-c‖))⁻¹ : ℝ) * (z-c)

private theorem forward_norm (c : ℂ) {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (z : ℂ) :
    ‖forward c k z-c‖ = radiusHomeo k hk ‖z-c‖ := by
  rw [forward, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos hk _).le]
  rfl

private theorem backward_norm (c : ℂ) {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (z : ℂ) :
    ‖backward c k hk z-c‖ = (radiusHomeo k hk).symm ‖z-c‖ := by
  let x := (radiusHomeo k hk).symm ‖z-c‖
  have hx : weight k x*x = ‖z-c‖ := (radiusHomeo k hk).apply_symm_apply _
  rw [backward, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos hk _).le)]
  change (weight k x)⁻¹*‖z-c‖ = x
  rw [← hx, inv_mul_cancel_left₀ (weight_pos hk x).ne']

/-- The smooth radial plane diffeomorphism fixing the disk center and supported inside radius one third. -/
def shrinkDisk (c : ℂ) (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ where
  toFun := forward c k
  invFun := backward c k hk
  left_inv z := by
    rw [backward, forward_norm c hk, Homeomorph.symm_apply_apply, forward, add_sub_cancel_left, Complex.ofReal_inv]
    have hn : (weight k ‖z-c‖ : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hk _).ne'
    rw [inv_mul_cancel_left₀ hn, add_sub_cancel]
  right_inv z := by
    rw [forward, backward_norm c hk, backward, add_sub_cancel_left, Complex.ofReal_inv]
    have hn : (weight k ((radiusHomeo k hk).symm ‖z-c‖) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hk _).ne'
    rw [mul_inv_cancel_left₀ hn, add_sub_cancel]
  contMDiff_toFun := by
    have hs := norm_weight_smooth c (weight_smooth k) (weight_germ k (by norm_num))
    exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hs).mul (contDiff_id.sub contDiff_const))).contMDiff
  contMDiff_invFun := by
    have he : (radiusHomeo k hk).symm 0 = 0 := (radiusHomeo k hk).symm_apply_eq.mpr (by change 0 = weight k 0 * 0; simp)
    have H : Tendsto (radiusHomeo k hk).symm (𝓝 0) (𝓝 0) := by
      simpa only [he] using ((radiusHomeo k hk).symm.continuous.continuousAt : ContinuousAt (radiusHomeo k hk).symm (0:ℝ)).tendsto
    have hs := norm_weight_smooth c ((weight_smooth k).comp (inverse_smooth k hk)) (H.eventually (weight_germ k (by norm_num)))
    have hd := hs.inv (fun z ↦ (weight_pos hk _).ne')
    exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hd).mul (contDiff_id.sub contDiff_const))).contMDiff

/-- On the full closed quarter disk the coordinate change is exactly dilation by the selected factor. -/
theorem shrinkDisk_inner (c : ℂ) (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) {z : ℂ} (hz : ‖z-c‖ ≤ 1/4) :
    shrinkDisk c k hk z = c+(k:ℂ)*(z-c) := by change c+(_ : ℂ)*(z-c) = _; rw [inner_weight k hz]

/-- Every point on or outside the circle of radius one third is fixed. -/
theorem shrinkDisk_outer (c : ℂ) (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) {z : ℂ} (hz : 1/3 ≤ ‖z-c‖) :
    shrinkDisk c k hk z = z := by change c+(weight k ‖z-c‖ : ℂ)*(z-c) = _; rw [outer_weight k hz]; simp

private def cutoff (x : ℝ) : ℝ := 1-Real.smoothTransition (12*x-3)

private theorem inner_cutoff {x : ℝ} (hx : x ≤ 1/4) : cutoff x = 1 := by
  simp [cutoff, Real.smoothTransition.zero_of_nonpos (show 12*x-3 ≤ 0 by linarith)]

private theorem outer_cutoff {x : ℝ} (hx : 1/3 ≤ x) : cutoff x = 0 := by
  simp [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ 12*x-3 by linarith)]

private def twist (c : ℂ) (angle : ℝ) (z : ℂ) :=
  c + (Circle.exp (angle*cutoff ‖z-c‖) : ℂ)*(z-c)

private theorem twist_norm (c : ℂ) (angle : ℝ) (z : ℂ) : ‖twist c angle z-c‖ = ‖z-c‖ := by
  rw [twist, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]

private theorem twist_cancel (c : ℂ) (angle : ℝ) (z : ℂ) : twist c (-angle) (twist c angle z) = z := by
  rw [twist, twist_norm, twist, add_sub_cancel_left, neg_mul, Circle.exp_neg, Circle.coe_inv]
  rw [inv_mul_cancel_left₀ (Circle.coe_ne_zero _), add_sub_cancel]

private theorem twist_smooth (c : ℂ) (angle : ℝ) : ContDiff ℝ ∞ (twist c angle) := by
  have hh : ContDiff ℝ ∞ (fun z : ℂ ↦ cutoff ‖z-c‖) := norm_weight_smooth c
    (by unfold cutoff; fun_prop) ((eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num)).mono (fun _ hx ↦ inner_cutoff hx.le))
  unfold twist
  simp only [Circle.coe_exp]
  exact contDiff_const.add ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul hh)).mul contDiff_const)).mul (contDiff_id.sub contDiff_const))

private def rotateDisk (c : ℂ) (u : Circle) : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ where
  toFun := twist c (Complex.arg u)
  invFun := twist c (-(Complex.arg u))
  left_inv := twist_cancel c _
  right_inv z := by simpa using twist_cancel c (-(Complex.arg u)) z
  contMDiff_toFun := (twist_smooth c _).contMDiff
  contMDiff_invFun := (twist_smooth c _).contMDiff

private def diskSimilarity (c : ℂ) (u : Circle) (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) :=
  (rotateDisk c u).trans (shrinkDisk c k hk)

private theorem similarity_inner (c : ℂ) (u : Circle) {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1)
    {z : ℂ} (hz : ‖z-c‖ ≤ 1/4) : diskSimilarity c u k hk z = c+(k:ℂ)*(u:ℂ)*(z-c) := by
  change shrinkDisk c k hk (twist c (Complex.arg u) z) = _
  rw [shrinkDisk_inner _ _ _ ((twist_norm _ _ _).trans_le hz), twist, add_sub_cancel_left, inner_cutoff hz,
    mul_one, Circle.exp_arg, mul_assoc]

private theorem similarity_outer (c : ℂ) (u : Circle) {k : ℝ} (hk : k ∈ Ioc (0:ℝ) 1)
    {z : ℂ} (hz : 1/3 ≤ ‖z-c‖) : diskSimilarity c u k hk z = z := by
  change shrinkDisk c k hk (twist c (Complex.arg u) z) = _
  rw [shrinkDisk_outer _ _ _ (hz.trans_eq (twist_norm _ _ _).symm), twist, outer_cutoff hz]
  simp

/-- Independent orientation-preserving similarities on the full two standard finite leg disks. -/
def finiteLegChange (u₀ u₁ : Circle) (k₀ k₁ : ℝ) (h₀ : k₀ ∈ Ioc (0:ℝ) 1) (h₁ : k₁ ∈ Ioc (0:ℝ) 1) :
    ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ := (diskSimilarity 0 u₀ k₀ h₀).trans (diskSimilarity 1 u₁ k₁ h₁)

private theorem far_from_one {z : ℂ} (hz : ‖z‖ ≤ 1/4) : 1/3 ≤ ‖z-1‖ := by
  have hh : 1 ≤ ‖z‖+‖z-1‖ := by simpa using norm_sub_le z (z-1)
  linarith

variable (u₀ u₁ : Circle) (k₀ k₁ : ℝ) (h₀ : k₀ ∈ Ioc (0:ℝ) 1) (h₁ : k₁ ∈ Ioc (0:ℝ) 1)

/-- The zero leg disk retains its exact prescribed angular phase and radius throughout. -/
theorem finiteLegChange_zero {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    finiteLegChange u₀ u₁ k₀ k₁ h₀ h₁ z = (k₀:ℂ)*(u₀:ℂ)*z := by
  change diskSimilarity 1 u₁ k₁ h₁ (diskSimilarity 0 u₀ k₀ h₀ z) = _
  rw [similarity_inner 0 u₀ h₀ (by simpa using hz)]
  simp only [sub_zero, zero_add]
  apply similarity_outer 1 u₁ h₁ (far_from_one ?_)
  rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h₀.1.le, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₀.2).trans hz

/-- The other finite leg is scaled and rotated independently about its own marked puncture. -/
theorem finiteLegChange_one {z : ℂ} (hz : ‖z-1‖ ≤ 1/4) :
    finiteLegChange u₀ u₁ k₀ k₁ h₀ h₁ z = 1+(k₁:ℂ)*(u₁:ℂ)*(z-1) := by
  change diskSimilarity 1 u₁ k₁ h₁ (diskSimilarity 0 u₀ k₀ h₀ z) = _
  have hh : 1 ≤ ‖z‖+‖z-1‖ := by simpa using norm_sub_le z (z-1)
  rw [similarity_outer 0 u₀ h₀ (by rw [sub_zero]; linarith)]
  exact similarity_inner 1 u₁ h₁ hz

/-- Both supported changes jointly fix the external region pointwise. -/
theorem finiteLegChange_outside {z : ℂ} (h : 1/3 ≤ ‖z‖) (h' : 1/3 ≤ ‖z-1‖) :
    finiteLegChange u₀ u₁ k₀ k₁ h₀ h₁ z = z := by
  change diskSimilarity 1 u₁ k₁ h₁ (diskSimilarity 0 u₀ k₀ h₀ z) = _
  rw [similarity_outer 0 u₀ h₀ (by simpa using h), similarity_outer 1 u₁ h₁ h']

end FiniteLegRadius
end ExoticS4.KnotBar.PantsShear

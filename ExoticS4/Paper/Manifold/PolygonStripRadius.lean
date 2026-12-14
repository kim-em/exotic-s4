import ExoticS4.Paper.Manifold.MarkedPantsSelfCuspEscape
import ExoticS4.Paper.Manifold.StripTwoExitCusp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial interpolation across a marked self cuff

On the native half-annuli of the bar, interpolate between the puncture
modulus and the exponential of minus the normal height. The interpolation
is constant in the puncture modulus near the central cuff, which gives
smoothness there even for pants parametrizations that are only specified
away from the cuff (X l.658–669, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PolygonThree

/-- The positive parameter used in the cap radius `(1 + r) / 2`.
The inputs are the native height and the puncture modulus in a bar strip
(X l.658–669, 692–711). -/
def stripRadius (h r : ℝ) : ℝ :=
  Real.exp (-h) +
    Real.smoothTransition (2 * r / Real.exp (-h) - 1) * (r - Real.exp (-h))

theorem stripRadius_of_puncture_le_half_native {h r : ℝ} (hr : r ≤ Real.exp (-h) / 2) :
    stripRadius h r = Real.exp (-h) := by
  have ht : 2 * r / Real.exp (-h) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (Real.exp_pos _)]
    linarith
  simp [stripRadius, Real.smoothTransition.zero_of_nonpos ht]

theorem stripRadius_of_native_le_puncture {h r : ℝ} (hr : Real.exp (-h) ≤ r) :
    stripRadius h r = r := by
  have ht : 1 ≤ 2 * r / Real.exp (-h) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (Real.exp_pos _)]
    linarith
  simp [stripRadius, Real.smoothTransition.one_of_one_le ht]

/-- Both the puncture modulus and half the native exponential bound the
interpolated parameter from below (X l.692–711). -/
theorem stripRadius_lower_bounds (h r : ℝ) :
    r ≤ stripRadius h r ∧ Real.exp (-h) / 2 ≤ stripRadius h r := by
  let e := Real.exp (-h)
  rcases le_total e r with he | he
  · rw [stripRadius_of_native_le_puncture he]
    exact ⟨le_rfl, (by linarith [Real.exp_pos (-h)] : e / 2 ≤ e).trans he⟩
  have hl : r ≤ stripRadius h r := by
    have hn := Real.smoothTransition.le_one (2 * r / e - 1)
    unfold stripRadius
    change r ≤ e + Real.smoothTransition (2 * r / e - 1) * (r - e)
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr he)]
  refine ⟨hl, ?_⟩
  rcases le_total r (e / 2) with hr | hr
  · rw [stripRadius_of_puncture_le_half_native hr]
    linarith [Real.exp_pos (-h)]
  · exact hr.trans hl

theorem stripRadius_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ stripRadius q.1 q.2) := by
  have he : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.exp (-q.1)) :=
    Real.contDiff_exp.comp contDiff_fst.neg
  exact he.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_snd).div he (fun _ ↦ (Real.exp_pos _).ne')).sub
      contDiff_const)).mul (contDiff_snd.sub he))

/-- In the part of a native strip where the puncture modulus is strictly
smaller than the native exponential, the interpolated parameter is
transverse to the normal height direction (X l.658–669, 692–711). -/
theorem stripRadius_height_deriv_neg {h r : ℝ} (hr : 0 ≤ r) (hlt : r < Real.exp (-h)) :
    deriv (fun t ↦ stripRadius t r) h < 0 := by
  let e (t : ℝ) := Real.exp (-t)
  let w (t : ℝ) := 2 * r * Real.exp t - 1
  have he : HasDerivAt e (-e h) h := by
    simpa only [e, Pi.neg_apply, id_eq, mul_neg, mul_one] using (hasDerivAt_id h).neg.exp
  have hw : HasDerivAt w (2 * r * Real.exp h) h :=
    ((Real.hasDerivAt_exp h).const_mul (2 * r)).sub_const 1
  have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (w h)) (w h) :=
    ((Real.smoothTransition.contDiffAt (n := 1) (x := w h)).differentiableAt
      (by norm_num)).hasDerivAt
  have hd := ((ht.comp h hw).const_sub 1).mul (he.sub_const r)
  have hform (t : ℝ) :
      stripRadius t r = (1 - Real.smoothTransition (w t)) * (e t - r) + r := by
    rw [stripRadius, show 2 * r / Real.exp (-t) - 1 = w t by
      simp only [w, Real.exp_neg, div_inv_eq_mul]]
    change e t + Real.smoothTransition (w t) * (r - e t) = _
    ring
  have hwlt : w h < 1 := by
    have hh := mul_lt_mul_of_pos_right hlt (Real.exp_pos h)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    change 2 * r * Real.exp h - 1 < 1
    linarith
  have hθ : 0 < 1 - Real.smoothTransition (w h) :=
    sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hwlt)
  have hw₀ : 0 ≤ 2 * r * Real.exp h := by positivity
  have h' := (hd.add_const r).congr_of_eventuallyEq (Eventually.of_forall hform)
  rw [h'.deriv]
  simpa only [add_zero, zero_sub, Function.comp_apply] using
    add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg hw₀))
        (sub_nonneg.mpr hlt.le))
      (mul_neg_of_pos_of_neg hθ (neg_neg_of_pos (Real.exp_pos _)))

/-- Approaching the inner cap radius in a native strip forces the normal
height to tend to infinity (X l.692–711). -/
theorem tendsto_atTop_of_stripRadius_tendsto_zero {ι : Type*} {l : Filter ι}
    (h r : ι → ℝ) (hr : Tendsto (fun n ↦ stripRadius (h n) (r n)) l (𝓝 0)) :
    Tendsto h l atTop := by
  refine tendsto_atTop.mpr fun R ↦ ?_
  filter_upwards [hr.eventually_lt_const (show 0 < Real.exp (-R) / 2 by positivity)] with n hn
  have hb := (stripRadius_lower_bounds (h n) (r n)).2
  have he : Real.exp (-h n) ≤ Real.exp (-R) := by linarith
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp he)

/-- A strip approaching the inner cap radius also approaches its selected
boundary puncture on the attaching overlap (X l.692–711). -/
theorem tendsto_puncture_of_stripRadius_tendsto_zero {ι : Type*} {l : Filter ι}
    (h r : ι → ℝ) (hr₀ : ∀ n, 0 ≤ r n)
    (hr : Tendsto (fun n ↦ stripRadius (h n) (r n)) l (𝓝 0)) :
    Tendsto r l (𝓝 0) :=
  squeeze_zero hr₀ (fun n ↦ (stripRadius_lower_bounds (h n) (r n)).1) hr

end ExoticS4.KnotBar.PolygonThree

namespace ExoticS4.KnotBar.GenusTwoMarking

open PolygonThree

variable (M : GenusTwoMarking) (i : Fin 2)

local notation "C" => M.cuffCollar i.castSucc
local notation "P" => M.pantsChart i

/-- The two puncture moduli on the marked self-cuff collar of the same
pants, extended by zero on the cuff (X l.658–669). -/
def selfCuffPunctureModulus (q : Circle × ℝ) : ℝ :=
  if q.2 < 0 then ‖P (C q)‖ else if 0 < q.2 then ‖P (C q) - 1‖ else 0

private theorem selfCuff_pants_zero {q : Circle × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 0) :
    ‖P (C q)‖ < 1 / 4 := by
  have hm : C q ∈ C '' (univ ×ˢ Ioo (-1 : ℝ) 0) := ⟨q, ⟨trivial, hq⟩, rfl⟩
  rw [← M.pants_zero_end_eq_self_half i] at hm
  obtain ⟨z, hz, he⟩ := hm
  rw [← he, (P).right_inv (M.pants_target i ▸ hz.1)]
  exact hz.2

private theorem selfCuff_pants_one {q : Circle × ℝ} (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    ‖P (C q) - 1‖ < 1 / 4 := by
  have hm : C q ∈ C '' (univ ×ˢ Ioo (0 : ℝ) 1) := ⟨q, ⟨trivial, hq⟩, rfl⟩
  rw [← M.pants_one_end_eq_self_half i] at hm
  obtain ⟨z, hz, he⟩ := hm
  rw [← he, (P).right_inv (M.pants_target i ▸ hz.1)]
  exact hz.2

/-- On either open half of the native self strip the selected modulus is
the distance to the nearer finite pants puncture (X l.658–669). -/
theorem selfCuffPunctureModulus_eq_min {q : Circle × ℝ}
    (hq : q.2 ∈ Ioo (-1 : ℝ) 1) (hne : q.2 ≠ 0) :
    M.selfCuffPunctureModulus i q = min ‖P (C q)‖ ‖P (C q) - 1‖ := by
  rcases lt_or_gt_of_ne hne with hn | hn
  · rw [selfCuffPunctureModulus, ite_eq_left hn, min_eq_left]
    have hb := norm_sub_norm_le (1 : ℂ) (P (C q))
    rw [norm_one, norm_sub_rev] at hb
    linarith [M.selfCuff_pants_zero i ⟨hq.1, hn⟩]
  · rw [selfCuffPunctureModulus, ite_eq_right hn.not_gt, ite_eq_left hn, min_eq_right]
    have hb := norm_add_le (P (C q)) (-(P (C q) - 1))
    rw [show P (C q) + -(P (C q) - 1) = 1 by ring, norm_one, norm_neg] at hb
    linarith [M.selfCuff_pants_one i ⟨hn, hq.2⟩]

/-- The modulus on the native self strip is nonnegative (X Figure 3). -/
theorem selfCuffPunctureModulus_nonneg (q : Circle × ℝ) :
    0 ≤ M.selfCuffPunctureModulus i q := by
  unfold selfCuffPunctureModulus
  split_ifs <;> positivity

private theorem selfCuff_continuousAt_modulus_zero (u : Circle) :
    ContinuousAt (M.selfCuffPunctureModulus i) (u, 0) := by
  let S := {q : Circle × ℝ | q.2 ≠ 0}
  let L := 𝓝[S] (u, 0)
  have hs : Tendsto (Prod.snd : Circle × ℝ → ℝ) L (𝓝 0) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ho : ∀ᶠ q in L, q.2 ∈ Ioo (-1 : ℝ) 1 := hs (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hz' : ∀ᶠ q in L, q.2 ≠ 0 := self_mem_nhdsWithin (s := S)
  have hq := ho.and hz'
  have hp : ∀ᶠ q in L, P (C q) ∈ PantsShear.pants ∧ ‖P (C q)‖ ≤ 2 ∧
      q.2 ∈ Icc (-1 : ℝ) 1 ∧ C q = (P).symm (P (C q)) := by
    filter_upwards [hq] with q hq'
    have hs := M.selfCollar_mem_pants i q.1 q.2 hq'.2
    have hz := M.pants_target i ▸ (P).map_source hs
    have he := ((P).left_inv hs).symm
    exact ⟨hz, M.selfCuff_native_norm_le_two i hq'.1 hz he, Ioo_subset_Icc_self hq'.1, he⟩
  have hm := M.selfCuff_puncture_distance_tendsto i (fun q : Circle × ℝ ↦ P (C q))
    Prod.fst Prod.snd 2 hp (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have heq : Tendsto (M.selfCuffPunctureModulus i) L (𝓝 0) := by
    apply hm.congr'
    filter_upwards [hq] with q hq'
    exact (M.selfCuffPunctureModulus_eq_min i hq'.1 hq'.2).symm
  have hempty : Tendsto (M.selfCuffPunctureModulus i) (𝓝[Sᶜ] (u, 0)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Sᶜ) (a := (u, (0 : ℝ)))] with q hq'
    have hz : q.2 = 0 := not_not.mp hq'
    simp [selfCuffPunctureModulus, hz]
  have h := heq.sup hempty
  change Tendsto (M.selfCuffPunctureModulus i) (𝓝[S] (u, 0) ⊔ 𝓝[Sᶜ] (u, 0)) (𝓝 0) at h
  rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at h
  simpa [ContinuousAt, selfCuffPunctureModulus] using h

private theorem selfCuff_smoothAt_modulus {q : Circle × ℝ} (hq : q.2 ≠ 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (M.selfCuffPunctureModulus i) q := by
  have hP : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (fun x ↦ P (C x)) q := by
    refine ((M.pants_smooth i).contMDiffAt
      ((P).open_source.mem_nhds (M.selfCollar_mem_pants i q.1 q.2 hq))).comp q ?_
    exact (M.cuffCollar_smooth _).contMDiffAt
      (by rw [M.cuffCollar_source]; exact univ_mem)
  have hp := M.pants_target i ▸ (P).map_source (M.selfCollar_mem_pants i q.1 q.2 hq)
  rcases lt_or_gt_of_ne hq with hn | hn
  · refine (((contDiffAt_norm ℝ hp.1).contMDiffAt).comp q hP).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const hn] with x hx
    simp only [selfCuffPunctureModulus, ite_eq_left hx, Function.comp_apply]
  · refine (((contDiffAt_norm ℝ (sub_ne_zero.mpr hp.2)).contMDiffAt).comp q
      (hP.sub contMDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hn] with x hx
    simp only [selfCuffPunctureModulus, ite_eq_right hx.not_gt, ite_eq_left hx, Function.comp_apply]

local notation "I₀" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

private theorem stripRadius_comp_smooth (ρ : Circle × ℝ → ℝ)
    (hc : ∀ u : Circle, ContinuousAt ρ (u, 0))
    (hzero : ∀ u : Circle, ρ (u, 0) = 0)
    (hd : ∀ q : Circle × ℝ, q.2 ≠ 0 → ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ ρ q) :
    ContMDiff ((I₀).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × ℝ) × ℝ ↦ stripRadius q.2 (ρ q.1)) := by
  intro q
  by_cases ht : q.1.2 = 0
  · obtain ⟨⟨u, t⟩, h⟩ := q
    change t = 0 at ht
    subst t
    have hfst : ContinuousAt (Prod.fst : (Circle × ℝ) × ℝ → Circle × ℝ) ((u, 0), h) :=
      continuous_fst.continuousAt
    have hp : ContinuousAt (fun q : (Circle × ℝ) × ℝ ↦ ρ q.1) ((u, 0), h) :=
      (hc u).tendsto.comp hfst.tendsto
    have he : Continuous (fun q : (Circle × ℝ) × ℝ ↦ Real.exp (-q.2) / 2) :=
      (Real.continuous_exp.comp continuous_snd.neg).div_const _
    have hl : ∀ᶠ q : (Circle × ℝ) × ℝ in 𝓝 ((u, 0), h), ρ q.1 ≤ Real.exp (-q.2) / 2 :=
      (hp.eventually_lt he.continuousAt
        (show ρ (u, 0) < Real.exp (-h) / 2 by rw [hzero]; positivity)).mono fun _ hq ↦ hq.le
    have hs : ContMDiffAt ((I₀).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : (Circle × ℝ) × ℝ ↦ Real.exp (-q.2)) ((u, 0), h) :=
      (Real.contDiff_exp.contMDiff.contMDiffAt).comp _ (contMDiffAt_snd.neg)
    exact hs.congr_of_eventuallyEq (hl.mono fun _ hq ↦ stripRadius_of_puncture_le_half_native hq)
  · have hpair : ContMDiffAt ((I₀).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : (Circle × ℝ) × ℝ ↦ (q.2, ρ q.1)) q := by
      exact (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_snd,
        (hd q.1 ht).comp q contMDiffAt_fst⟩
    have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × ℝ ↦ stripRadius q.1 q.2) (q.2, ρ q.1) :=
      stripRadius_smooth.contDiffAt.contMDiffAt
    have hcomp := hs.comp (f := fun q : (Circle × ℝ) × ℝ ↦ (q.2, ρ q.1)) q hpair
    exact hcomp

/-- The interpolated parameter of the actual native self strip, in the marked
cuff coordinates and at arbitrary normal height (X l.658–669, 692–711). -/
def selfStripRadius (q : (Circle × ℝ) × ℝ) : ℝ :=
  PolygonThree.stripRadius q.2 (M.selfCuffPunctureModulus i q.1)

theorem selfStripRadius_smooth :
    ContMDiff ((I₀).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (M.selfStripRadius i) :=
  stripRadius_comp_smooth (M.selfCuffPunctureModulus i) (M.selfCuff_continuousAt_modulus_zero i)
    (fun u ↦ by simp [selfCuffPunctureModulus]) (fun _ ↦ M.selfCuff_smoothAt_modulus i)

/-- On the first leg of the self cuff, the strip parameter agrees with
the puncture modulus once the native height reaches its logarithmic depth
(X l.658–669, 692–711). -/
theorem selfStripRadius_of_pants_zero {z : ℂ} (hz : z ∈ PantsShear.pants)
    (hsmall : ‖z‖ < 1 / 4) (h : ℝ) (hh : Real.exp (-h) ≤ ‖z‖) :
    ∃ q : Circle × ℝ, C q = (P).symm z ∧ q.2 ∈ Ioo (-1 : ℝ) 0 ∧
      M.selfStripRadius i (q, h) = ‖z‖ := by
  have hm : (P).symm z ∈ C '' (univ ×ˢ Ioo (-1 : ℝ) 0) := by
    rw [← M.pants_zero_end_eq_self_half i]
    exact ⟨z, ⟨hz, hsmall⟩, rfl⟩
  obtain ⟨q, hq, he⟩ := hm
  exact ⟨q, he, hq.2, by
    rw [selfStripRadius, selfCuffPunctureModulus, ite_eq_left hq.2.2, he,
      (P).right_inv (M.pants_target i ▸ hz), stripRadius_of_native_le_puncture hh]⟩

/-- The second leg uses the same interpolated parameter, with puncture
at 1 (X l.658–669, 692–711). -/
theorem selfStripRadius_of_pants_one {z : ℂ} (hz : z ∈ PantsShear.pants)
    (hsmall : ‖z - 1‖ < 1 / 4) (h : ℝ) (hh : Real.exp (-h) ≤ ‖z - 1‖) :
    ∃ q : Circle × ℝ, C q = (P).symm z ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
      M.selfStripRadius i (q, h) = ‖z - 1‖ := by
  have hm : (P).symm z ∈ C '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
    rw [← M.pants_one_end_eq_self_half i]
    exact ⟨z, ⟨hz, hsmall⟩, rfl⟩
  obtain ⟨q, hq, he⟩ := hm
  exact ⟨q, he, hq.2, by
    rw [selfStripRadius, selfCuffPunctureModulus, ite_eq_right hq.2.1.not_gt,
      ite_eq_left hq.2.1, he, (P).right_inv (M.pants_target i ▸ hz),
      stripRadius_of_native_le_puncture hh]⟩

local notation "E" => M.cuffCollar 2

private def externalFiberModulus (j : Fin 2) (z : ℂ) : ℝ :=
  if j = 0 then ‖z‖ + 2 else ‖seamFiveFiberMap z‖

private theorem le_externalFiberModulus (j : Fin 2) {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ≤ externalFiberModulus j z := by
  fin_cases j
  · simp [externalFiberModulus]
  · have h := norm_sub_norm_le (outerFiberMap z) (2 : ℂ)
    rw [norm_outerFiberMap hz, norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    simpa [externalFiberModulus, seamFiveFiberMap] using h

private theorem externalFiberModulus_smoothAt (j : Fin 2) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (externalFiberModulus j) z := by
  fin_cases j
  · change ContDiffAt ℝ ∞ (externalFiberModulus 0) z
    have he : externalFiberModulus 0 = (fun x : ℂ ↦ ‖x‖ + 2) := by
      funext x
      simp [externalFiberModulus]
    rw [he]
    exact (contDiffAt_norm ℝ hz).add contDiffAt_const
  · have hd : ContDiffAt ℝ ∞ seamFiveFiberMap z :=
      contDiffAt_const.sub
        (contDiffOn_outerFiberMap.contDiffAt (isOpen_ne.mem_nhds hz))
    have hn : seamFiveFiberMap z ≠ 0 := by
      intro he
      have h : ‖z‖ ≤ 0 := by
        simpa only [externalFiberModulus, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
          he, norm_zero] using le_externalFiberModulus (1 : Fin 2) hz
      exact hz (norm_le_zero_iff.mp h)
    change ContDiffAt ℝ ∞ (externalFiberModulus 1) z
    have he : externalFiberModulus 1 = norm ∘ seamFiveFiberMap := by
      funext x
      simp [externalFiberModulus]
    rw [he]
    exact (contDiffAt_norm ℝ hn).comp z hd

private def externalSide (j : Fin 2) : Set (Circle × ℝ) :=
  if j = 0 then {q | q.2 < 0} else {q | 0 < q.2}

private theorem external_pants_source (j : Fin 2) {q : Circle × ℝ} (hq : q ∈ externalSide j) :
    E q ∈ (M.pantsChart j).source := by
  fin_cases j
  · exact (M.externalCollar_mem_pants q.1).1 (by simpa [externalSide] using hq)
  · exact (M.externalCollar_mem_pants q.1).2 (by simpa [externalSide] using hq)

private theorem externalFiberModulus_tendsto_atTop (j : Fin 2) (u : Circle) :
    Tendsto (fun q : Circle × ℝ ↦ externalFiberModulus j (M.pantsChart j (E q)))
      (𝓝[externalSide j] (u, 0)) atTop := by
  classical
  let L := 𝓝[externalSide j] (u, 0)
  let Pj := M.pantsChart j
  let z (q : Circle × ℝ) : ℂ := if q ∈ externalSide j then Pj (E q) else 2
  have hz (q : Circle × ℝ) : z q ∈ PantsShear.pants := by
    by_cases hq : q ∈ externalSide j
    · simpa only [z, ite_eq_left hq] using M.pants_target j ▸ Pj.map_source
        (M.external_pants_source j hq)
    · simp only [z, ite_eq_right hq]
      norm_num [PantsShear.pants]
  have hE : Continuous E := ((E).isOpenEmbedding (M.cuffCollar_source 2)).continuous
  have ht : Tendsto (fun q ↦ ‖z q‖) L atTop := by
    apply M.pants_norm_atTop_of_near_external j z hz
    intro U hU hcu
    have hu : (E) (u, 0) ∈ U := by
      rw [M.cuffCollar_zero]
      exact hcu (mem_range_self u)
    have hlim : Tendsto E L (𝓝 ((E) (u, 0))) :=
      hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hU' : ∀ᶠ q in L, (E) q ∈ U := hlim (hU.mem_nhds hu)
    filter_upwards [self_mem_nhdsWithin (s := externalSide j) (a := (u, (0 : ℝ))),
      hU'] with q hq hq'
    simp only [z, ite_eq_left hq]
    change Pj.symm (Pj (E q)) ∈ U
    rwa [Pj.left_inv (M.external_pants_source j hq)]
  apply tendsto_atTop_mono' L _ ht
  filter_upwards [self_mem_nhdsWithin (s := externalSide j) (a := (u, (0 : ℝ)))] with q hq
  have hp := M.pants_target j ▸ Pj.map_source (M.external_pants_source j hq)
  simp only [z, ite_eq_left hq]
  exact le_externalFiberModulus j hp.1

/-- The reciprocal stationary fiber modulus on the two legs of the marked
external cuff in bar 45, extended by zero on the cuff
(X l.633–648, 658–669). -/
def externalCuffPunctureModulus (q : Circle × ℝ) : ℝ :=
  if q.2 < 0 then (externalFiberModulus 0 (M.pantsChart 0 (E q)))⁻¹
  else if 0 < q.2 then (externalFiberModulus 1 (M.pantsChart 1 (E q)))⁻¹ else 0

private theorem externalCuff_modulus_continuousAt (u : Circle) :
    ContinuousAt (M.externalCuffPunctureModulus) (u, 0) := by
  have h (j : Fin 2) :
      Tendsto M.externalCuffPunctureModulus (𝓝[externalSide j] (u, 0)) (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp (M.externalFiberModulus_tendsto_atTop j u)).congr'
    filter_upwards [self_mem_nhdsWithin (s := externalSide j) (a := (u, (0 : ℝ)))] with q hq
    fin_cases j
    · have hn : q.2 < 0 := by simpa [externalSide] using hq
      simp [externalCuffPunctureModulus, hn, Function.comp_apply]
    · have hn : 0 < q.2 := by simpa [externalSide] using hq
      simp [externalCuffPunctureModulus, hn, hn.not_gt, Function.comp_apply]
  let S := externalSide 0 ∪ externalSide 1
  have he : Tendsto (M.externalCuffPunctureModulus) (𝓝[Sᶜ] (u, 0)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Sᶜ) (a := (u, (0 : ℝ)))] with q hq
    have hz : q.2 = 0 := by
      by_contra hn
      apply hq
      rcases lt_or_gt_of_ne hn with hh | hh
      · exact Or.inl (by simpa [externalSide] using hh)
      · exact Or.inr (by simpa [externalSide] using hh)
    simp [externalCuffPunctureModulus, hz]
  have hh : Tendsto (M.externalCuffPunctureModulus) (𝓝[S] (u, 0)) (𝓝 0) := by
    change Tendsto (M.externalCuffPunctureModulus)
      (𝓝[externalSide 0 ∪ externalSide 1] (u, 0)) (𝓝 0)
    rw [nhdsWithin_union]
    exact (h 0).sup (h 1)
  have htotal := hh.sup he
  rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at htotal
  simpa [ContinuousAt, externalCuffPunctureModulus] using htotal

private theorem externalCuff_modulus_smoothAt {q : Circle × ℝ} (hq : q.2 ≠ 0) :
    ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (M.externalCuffPunctureModulus) q := by
  have hside (j : Fin 2) (hj : q ∈ externalSide j) :
      ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞
        (fun x ↦ (externalFiberModulus j (M.pantsChart j (E x)))⁻¹) q := by
    let Pj := M.pantsChart j
    have hs := M.external_pants_source j hj
    have hp : Pj (E q) ∈ PantsShear.pants := M.pants_target j ▸ Pj.map_source hs
    have hP : ContMDiffAt I₀ 𝓘(ℝ, ℂ) ∞ (fun x ↦ Pj (E x)) q :=
      ((M.pants_smooth j).contMDiffAt (Pj.open_source.mem_nhds hs)).comp q
        ((M.cuffCollar_smooth 2).contMDiffAt (by rw [M.cuffCollar_source]; exact univ_mem))
    have hg := ((externalFiberModulus_smoothAt j hp.1).contMDiffAt).comp q hP
    have hn : externalFiberModulus j (Pj (E q)) ≠ 0 :=
      ((norm_pos_iff.mpr hp.1).trans_le (le_externalFiberModulus j hp.1)).ne'
    exact ((contDiffAt_inv ℝ hn).contMDiffAt).comp q hg
  rcases lt_or_gt_of_ne hq with hn | hn
  · refine (hside 0 (by simpa [externalSide] using hn)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const hn] with x hx
    simp [externalCuffPunctureModulus, hx]
  · refine (hside 1 (by simpa [externalSide] using hn)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hn] with x hx
    simp [externalCuffPunctureModulus, hx, hx.not_gt]

/-- The interpolated parameter for bar 45's external strip, in its marked
cuff coordinates and at arbitrary normal height (X l.658–669, 692–711). -/
def externalStripRadius (q : (Circle × ℝ) × ℝ) : ℝ :=
  PolygonThree.stripRadius q.2 (M.externalCuffPunctureModulus q.1)

theorem externalStripRadius_smooth :
    ContMDiff ((I₀).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (M.externalStripRadius) :=
  stripRadius_comp_smooth M.externalCuffPunctureModulus M.externalCuff_modulus_continuousAt
    (fun u ↦ by simp [externalCuffPunctureModulus]) (fun _ ↦ M.externalCuff_modulus_smoothAt)

/-- Sufficiently large native pants modulus puts the point in the marked
external collar on either side, uniformly in phase (X l.640–669). -/
theorem exists_externalCollar_norm_bound (j : Fin 2) :
    ∃ R : ℝ, ∀ {z : ℂ}, z ∈ PantsShear.pants → R ≤ ‖z‖ →
      (M.pantsChart j).symm z ∈ (E).target := by
  let f (z : PantsShear.pants) := ‖(z : ℂ)‖
  have hc : range (M.cuff 2) ⊆ (E).target := by
    rintro _ ⟨u, rfl⟩
    rw [← M.cuffCollar_zero]
    exact (E).map_source (M.cuffCollar_source 2 ▸ mem_univ _)
  have h := M.pants_infty_eventually_near_external j
    (l := comap f atTop) Subtype.val (fun z ↦ z.property) tendsto_comap
    (E).target (E).open_target hc
  obtain ⟨U, hU, hsubset⟩ := mem_comap.mp h
  obtain ⟨R, hR⟩ := eventually_atTop.mp hU
  exact ⟨R, fun {z} hz hge ↦ hsubset (a := ⟨z, hz⟩) (hR ‖z‖ hge)⟩

private theorem external_side_of_pants (j : Fin 2) {q : Circle × ℝ}
    (hq : (E) q ∈ (M.pantsChart j).source) : q ∈ externalSide j := by
  fin_cases j
  · simpa [externalSide] using M.externalCollar_neg_of_first hq
  · have hp : 0 < q.2 := by
      rcases lt_trichotomy q.2 0 with hn | hn | hn
      · have hl := (M.externalCollar_mem_pants q.1).1 hn
        have h₀ : (E) q ∈ (M.torusRegion 0 : Set M.carrier) := by
          rw [M.torusRegion_eq]
          exact Or.inl hl
        have h₁ : (E) q ∈ (M.torusRegion 1 : Set M.carrier) := by
          rw [M.torusRegion_eq]
          exact Or.inl hq
        exact (disjoint_left.mp M.disjoint_torusRegions h₀ h₁).elim
      · have hm : (E) q ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source := Or.inr hq
        rw [M.pants_complement] at hm
        exact (hm (mem_iUnion.mpr ⟨2, q.1, by
          rw [← M.cuffCollar_zero]
          exact congrArg (E) (Prod.ext rfl hn.symm)⟩)).elim
      · exact hn
    simpa [externalSide] using hp

private theorem externalStripRadius_of_pants (j : Fin 2) {z : ℂ} (hz : z ∈ PantsShear.pants)
    (hc : (M.pantsChart j).symm z ∈ (E).target)
    (h : ℝ) (hh : Real.exp (-h) ≤ (externalFiberModulus j z)⁻¹) :
    ∃ q : Circle × ℝ, (E) q = (M.pantsChart j).symm z ∧
      M.externalStripRadius (q, h) = (externalFiberModulus j z)⁻¹ := by
  let q := (E).symm ((M.pantsChart j).symm z)
  have he : (E) q = (M.pantsChart j).symm z := (E).right_inv hc
  have hp : (E) q ∈ (M.pantsChart j).source := he.symm ▸
    (M.pantsChart j).map_target (M.pants_target j ▸ hz)
  have hq := M.external_side_of_pants j hp
  have ht : M.pantsChart j ((E) q) = z := by
    rw [he, (M.pantsChart j).right_inv (M.pants_target j ▸ hz)]
  refine ⟨q, he, ?_⟩
  fin_cases j
  · have hn : q.2 < 0 := by simpa [externalSide] using hq
    simp only [externalStripRadius, externalCuffPunctureModulus, ite_eq_left hn]
    rw [show M.pantsChart 0 (E q) = z from ht]
    exact stripRadius_of_native_le_puncture hh
  · have hn : 0 < q.2 := by simpa [externalSide] using hq
    simp only [externalStripRadius, externalCuffPunctureModulus,
      ite_eq_right hn.not_gt, ite_eq_left hn]
    rw [show M.pantsChart 1 (E q) = z from ht]
    exact stripRadius_of_native_le_puncture hh

/-- On the seam-four leg, the external-strip parameter agrees with the
reciprocal stationary fiber modulus in the high part of the overlap
(X l.633–648 and Figure 3). -/
theorem externalStripRadius_of_pants_zero {z : ℂ} (hz : z ∈ PantsShear.pants)
    (hc : (M.pantsChart 0).symm z ∈ (E).target)
    (h : ℝ) (hh : Real.exp (-h) ≤ (‖z‖ + 2)⁻¹) :
    ∃ q : Circle × ℝ, (E) q = (M.pantsChart 0).symm z ∧
      M.externalStripRadius (q, h) = (‖z‖ + 2)⁻¹ := by
  simpa [externalFiberModulus] using M.externalStripRadius_of_pants 0 hz hc h
    (by simpa [externalFiberModulus] using hh)

/-- On the seam-five leg, the same strip parameter uses the actual stationary
fiber after translation at the C end (X l.633–648 and Figure 3). -/
theorem externalStripRadius_of_pants_one {z : ℂ} (hz : z ∈ PantsShear.pants)
    (hc : (M.pantsChart 1).symm z ∈ (E).target)
    (h : ℝ) (hh : Real.exp (-h) ≤ ‖seamFiveFiberMap z‖⁻¹) :
    ∃ q : Circle × ℝ, (E) q = (M.pantsChart 1).symm z ∧
      M.externalStripRadius (q, h) = ‖seamFiveFiberMap z‖⁻¹ := by
  simpa [externalFiberModulus] using M.externalStripRadius_of_pants 1 hz hc h
    (by simpa [externalFiberModulus] using hh)

/-- The external-cuff modulus is nonnegative on both sides and at the
central circle (X Figure 3). -/
theorem externalCuffPunctureModulus_nonneg (q : Circle × ℝ) :
    0 ≤ M.externalCuffPunctureModulus q := by
  unfold externalCuffPunctureModulus
  split_ifs
  · apply inv_nonneg.mpr
    change 0 ≤ ‖M.pantsChart 0 (E q)‖ + 2
    positivity
  · exact inv_nonneg.mpr (by simp [externalFiberModulus])
  · exact le_rfl

/-- At the seam-four leg the native modulus is the reciprocal stationary
fiber modulus (X Figure 3). -/
theorem externalCuffPunctureModulus_of_first {q : Circle × ℝ} {z : ℂ}
    (hz : z ∈ PantsShear.pants) (he : (E) q = (M.pantsChart 0).symm z) :
    M.externalCuffPunctureModulus q = (‖z‖ + 2)⁻¹ := by
  have hp : (E) q ∈ (M.pantsChart 0).source := he.symm ▸
    (M.pantsChart 0).map_target (M.pants_target 0 ▸ hz)
  have hn := M.externalCollar_neg_of_first hp
  rw [externalCuffPunctureModulus, ite_eq_left hn, he,
    (M.pantsChart 0).right_inv (M.pants_target 0 ▸ hz)]
  simp [externalFiberModulus]

/-- At the seam-five leg the modulus uses the translated stationary
fiber (X Figure 3). -/
theorem externalCuffPunctureModulus_of_second {q : Circle × ℝ} {z : ℂ}
    (hz : z ∈ PantsShear.pants) (he : (E) q = (M.pantsChart 1).symm z) :
    M.externalCuffPunctureModulus q = ‖seamFiveFiberMap z‖⁻¹ := by
  have hp : (E) q ∈ (M.pantsChart 1).source := he.symm ▸
    (M.pantsChart 1).map_target (M.pants_target 1 ▸ hz)
  have hn : 0 < q.2 := by simpa [externalSide] using M.external_side_of_pants 1 hp
  rw [externalCuffPunctureModulus, ite_eq_right hn.not_gt, ite_eq_left hn, he,
    (M.pantsChart 1).right_inv (M.pants_target 1 ▸ hz)]
  simp [externalFiberModulus]

end ExoticS4.KnotBar.GenusTwoMarking

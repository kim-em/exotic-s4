import ExoticS4.Paper.Manifold.SatelliteRadialAngle

/-!
# A radial profile with an exact affine outer germ

Paper X §2.2, lines 649–656, specifies the marking by two pairs of pants and
three annuli. The knot-bar construction in §2.4 gives the punctured end
surfaces and the separating exterior circle (lines 857–875). The radial
interpolation here uses a smoothed maximum that agrees with the maximum
when the smoothing width is at most the absolute slope gap. It preserves
the inner affine band and gives an affine normal coordinate at an outer
endpoint where the rim and chord slopes are unequal.

Given slopes `A` and `B` with `0 < A`, `A ≤ 13 / 6` and `B ≤ 13 / 6`,
the radial interpolation is strictly increasing on `[0, 1]` and has
derivative at least `1 / 8` on `(0, 1)`. Joint smoothness at the outer
endpoint uses `0 < A` and `A ≠ B`. The physical angular profile obtains
the positivity and upper bounds from its rim and chord slope estimates.
-/

open Filter Set Topology

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SmoothRadialModel

private def transitionTerm (δ d : ℝ) : ℝ :=
  δ ^ 2 * Real.smoothTransition (1 - d ^ 2 / δ ^ 2)

/-- A smoothed maximum that is exact when the slope gap is at least the smoothing width
(X §2.2, 649–656 and §2.4, 857–875). -/
def cutoffMax (δ A B : ℝ) : ℝ := (A + B + √((A - B) ^ 2 + transitionTerm δ (A - B))) / 2

private theorem transitionTerm_nonneg (δ d : ℝ) : 0 ≤ transitionTerm δ d :=
  mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)

/-- The smoothed maximum lies between the ordinary and quadratic smoothed maxima
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem cutoffMax_bounds (δ A B : ℝ) :
    max A B ≤ cutoffMax δ A B ∧ cutoffMax δ A B ≤ softmax δ A B := by
  have hl := Real.sqrt_le_sqrt (le_add_of_nonneg_right (transitionTerm_nonneg δ (A - B)) :
    (A - B) ^ 2 ≤ _)
  rw [Real.sqrt_sq_eq_abs] at hl
  have hu : transitionTerm δ (A - B) ≤ δ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (Real.smoothTransition.le_one _)
  have hh := Real.sqrt_le_sqrt (add_le_add (le_refl ((A - B) ^ 2)) hu)
  constructor
  · rw [max_le_iff]
    unfold cutoffMax
    exact ⟨by linarith [(abs_le.mp hl).2], by linarith [(abs_le.mp hl).1]⟩
  · unfold cutoffMax softmax
    linarith

/-- Given a nonnegative smoothing width no greater than the absolute slope gap, the smoothed
maximum equals the ordinary maximum (X §2.2, 649–656 and §2.4, 857–875). -/
theorem cutoffMax_eq_max {δ A B : ℝ} (hδ : 0 ≤ δ) (hgap : δ ≤ |A - B|) :
    cutoffMax δ A B = max A B := by
  have hz : transitionTerm δ (A - B) = 0 := by
    rcases hδ.eq_or_lt with rfl | hp
    · simp [transitionTerm]
    · have hsq : δ ^ 2 ≤ (A - B) ^ 2 := by
        rw [← sq_abs (A - B)]
        exact pow_le_pow_left₀ hδ hgap 2
      have ht : 1 - (A - B) ^ 2 / δ ^ 2 ≤ 0 := by
        linarith [(le_div_iff₀ (pow_pos hp 2)).mpr (by simpa using hsq : 1 * δ ^ 2 ≤ _)]
      simp [transitionTerm, Real.smoothTransition.zero_of_nonpos ht]
  unfold cutoffMax
  rw [hz, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total A B with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Given nonnegative widths `δ ≤ δ'`, the smoothed maximum is nondecreasing in the smoothing
width (X §2.2, 649–656 and §2.4, 857–875). -/
theorem cutoffMax_mono {δ δ' : ℝ} (A B : ℝ) (hδ : 0 ≤ δ) (hle : δ ≤ δ') :
    cutoffMax δ A B ≤ cutoffMax δ' A B := by
  rcases hδ.eq_or_lt with rfl | hp
  · rw [cutoffMax_eq_max le_rfl (abs_nonneg _)]
    exact (cutoffMax_bounds _ _ _).1
  have hsq : δ ^ 2 ≤ δ' ^ 2 := pow_le_pow_left₀ hδ hle 2
  have hi := div_le_div_of_nonneg_left (sq_nonneg (A - B)) (pow_pos hp 2) hsq
  have hT : transitionTerm δ (A - B) ≤ transitionTerm δ' (A - B) := by
    unfold transitionTerm
    exact mul_le_mul hsq (Real.smoothTransition.monotone (sub_le_sub_left hi 1))
      (Real.smoothTransition.nonneg _) (sq_nonneg _)
  unfold cutoffMax
  linarith [Real.sqrt_le_sqrt (add_le_add (le_refl ((A - B) ^ 2)) hT)]

/-- Given a nonzero smoothing width, the smoothed maximum is jointly smooth in the width and
slopes (X §2.2, 649–656 and §2.4, 857–875). -/
theorem contDiffAt_cutoffMax {n : ℕ∞} {p : ℝ × ℝ × ℝ} (hδ : p.1 ≠ 0) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ cutoffMax q.1 q.2.1 q.2.2) p := by
  have h₁ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.1) p := contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h₃ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hd := (h₂.sub h₃).pow 2
  have hT := (h₁.pow 2).mul (Real.smoothTransition.contDiffAt.comp p
    ((contDiffAt_const (c := (1 : ℝ))).sub (hd.div (h₁.pow 2) (pow_ne_zero _ hδ))))
  have hpos : 0 < (p.2.1 - p.2.2) ^ 2 + transitionTerm p.1 (p.2.1 - p.2.2) := by
    by_cases h : p.2.1 = p.2.2
    · simp [h, transitionTerm, Real.smoothTransition.one, sq_pos_of_ne_zero hδ]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
        (transitionTerm_nonneg _ _)
  exact ((h₂.add h₃).add ((hd.add hT).sqrt hpos.ne')).div_const 2

/-- The compactly supported smoothing varies continuously including at zero width
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem continuous_cutoffMax :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ cutoffMax q.1 q.2.1 q.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hn : p.1 = 0
  · have hm : cutoffMax p.1 p.2.1 p.2.2 = max p.2.1 p.2.2 := by
      rw [hn, cutoffMax_eq_max le_rfl (abs_nonneg _)]
    have hs : softmax p.1 p.2.1 p.2.2 = max p.2.1 p.2.2 := by rw [hn, softmax_zero]
    have h₁ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ max q.2.1 q.2.2) p := by fun_prop
    have h₂ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ softmax q.1 q.2.1 q.2.2) p := by
      unfold softmax
      fun_prop
    change Tendsto _ (𝓝 p) (𝓝 (cutoffMax p.1 p.2.1 p.2.2))
    rw [hm]
    exact h₁.tendsto.squeeze (hs ▸ h₂.tendsto)
      (fun q ↦ (cutoffMax_bounds q.1 q.2.1 q.2.2).1)
      (fun q ↦ (cutoffMax_bounds q.1 q.2.1 q.2.2).2)
  · exact (contDiffAt_cutoffMax (n := 0) hn).continuousAt

/-- The alternative radial profile. Its smoothing width vanishes quadratically at the outer
parameter, and the original cutoff retains the inner band (X §2.2, 649–656 and §2.4, 857–875). -/
def affineOuterRadial (A B t : ℝ) : ℝ :=
  1 / 4 + t / 8 + cutoff t * (1 / cutoffMax ((1 - t) ^ 2) A B - 3 / 8)

private theorem cutoffMax_pos {A : ℝ} (hA : 0 < A) (δ B : ℝ) :
    0 < cutoffMax δ A B :=
  hA.trans_le ((le_max_left A B).trans (cutoffMax_bounds δ A B).1)

/-- Given a positive rim slope, the radial profile is jointly continuous, including at the
outer endpoint when the slopes tie (X §2.2, 649–656 and §2.4, 857–875). -/
theorem continuousAt_affineOuterRadial {p : ℝ × ℝ × ℝ} (hA : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ affineOuterRadial q.1 q.2.1 q.2.2) p := by
  have ht : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p := by fun_prop
  let g (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := ((1 - q.2.2) ^ 2, q.1, q.2.1)
  have hg : Continuous g := by unfold g; fun_prop
  have hM : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ cutoffMax ((1 - q.2.2) ^ 2) q.1 q.2.1) p :=
    (continuous_cutoffMax.comp hg).continuousAt
  have hcut : Continuous cutoff := (contDiff_cutoff (n := 0)).continuous
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ cutoff q.2.2) p :=
    hcut.continuousAt.comp ht
  have hp := (cutoffMax_pos hA ((1 - p.2.2) ^ 2) p.2.1).ne'
  unfold affineOuterRadial
  exact (continuousAt_const.add (ht.div_const 8)).add
    (hc.mul ((continuousAt_const.div hM hp).sub continuousAt_const))

private theorem three_eighths_le_cutoffMax_inv {A B t : ℝ}
    (hA : 0 < A) (hA' : A ≤ 13 / 6) (hB : B ≤ 13 / 6) (ht : t ∈ Icc 0 1) :
    3 / 8 ≤ 1 / cutoffMax ((1 - t) ^ 2) A B := by
  rw [le_div_iff₀ (cutoffMax_pos hA _ _)]
  have he := (cutoffMax_bounds ((1 - t) ^ 2) A B).2.trans
    (softmax_le (sq_nonneg (1 - t)) hA' hB)
  have hs : (1 - t) ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]) 2
      _ = 1 := by norm_num
  linarith

private theorem affineOuterCorrection_mono {A B : ℝ}
    (hA : 0 < A) (hA' : A ≤ 13 / 6) (hB : B ≤ 13 / 6) :
    MonotoneOn (fun t ↦ cutoff t * (1 / cutoffMax ((1 - t) ^ 2) A B - 3 / 8)) (Icc 0 1) := by
  intro s hs t ht hst
  have hm := cutoffMax_mono A B (sq_nonneg (1 - t))
    (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left hst 1) 2)
  have hi := one_div_le_one_div_of_le (cutoffMax_pos hA _ _) hm
  exact mul_le_mul (monotone_cutoff hst) (sub_le_sub_right hi _)
    (sub_nonneg.mpr (three_eighths_le_cutoffMax_inv hA hA' hB hs)) (cutoff_nonneg _)

/-- Given `0 < A`, `A ≤ 13 / 6` and `B ≤ 13 / 6`, the radial profile is strictly increasing
on the closed interval (X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadial_strictMonoOn {A B : ℝ}
    (hA : 0 < A) (hA' : A ≤ 13 / 6) (hB : B ≤ 13 / 6) :
    StrictMonoOn (affineOuterRadial A B) (Icc 0 1) := by
  intro s hs t ht hst
  have h := affineOuterCorrection_mono hA hA' hB hs ht hst.le
  unfold affineOuterRadial
  linarith

/-- Given `t ≤ 1 / 3`, the profile on the fixed inner band is the original affine function
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadial_inner {A B t : ℝ} (ht : t ≤ 1 / 3) :
    affineOuterRadial A B t = 1 / 4 + t / 8 := by
  simp [affineOuterRadial, cutoff_eq_zero ht]

/-- The new profile has the original outer radius, including at a tied direction
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadial_one (A B : ℝ) : affineOuterRadial A B 1 = 1 / max A B := by
  unfold affineOuterRadial
  rw [cutoff_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    cutoffMax_eq_max le_rfl (abs_nonneg _)]
  ring

/-- Given a positive rim slope and a parameter below the outer endpoint, the radial profile
is jointly smooth in the two slopes and the parameter (X §2.2, 649–656 and §2.4, 857–875). -/
theorem contDiffAt_affineOuterRadial {n : ℕ∞} {p : ℝ × ℝ × ℝ}
    (hA : 0 < p.1) (ht : p.2.2 < 1) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ affineOuterRadial q.1 q.2.1 q.2.2) p := by
  have h₁ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.1) p := contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h₃ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hδ := ((contDiffAt_const (c := (1 : ℝ))).sub h₃).pow 2
  have hM := (contDiffAt_cutoffMax
    (p := ((1 - p.2.2) ^ 2, p.1, p.2.1)) (pow_pos (sub_pos.mpr ht) 2).ne').comp p
    (hδ.prodMk (h₁.prodMk h₂))
  have hC := contDiff_cutoff.contDiffAt.comp p h₃
  exact (contDiffAt_const.add (h₃.div_const 8)).add
    (hC.mul ((contDiffAt_const.div hM (cutoffMax_pos hA _ _).ne').sub contDiffAt_const))

/-- Given `0 < A`, `A ≤ 13 / 6`, `B ≤ 13 / 6` and `0 < t < 1`, the radial derivative at `t`
is at least one eighth (X §2.2, 649–656 and §2.4, 857–875). -/
theorem one_eighth_le_deriv_affineOuterRadial {A B t : ℝ}
    (hA : 0 < A) (hA' : A ≤ 13 / 6) (hB : B ≤ 13 / 6) (ht : t ∈ Ioo 0 1) :
    1 / 8 ≤ deriv (affineOuterRadial A B) t := by
  let c (u : ℝ) := cutoff u * (1 / cutoffMax ((1 - u) ^ 2) A B - 3 / 8)
  have hc : 0 ≤ deriv c t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (affineOuterCorrection_mono hA hA' hB).derivWithin_nonneg
  have hrad : DifferentiableAt ℝ (affineOuterRadial A B) t :=
    ((contDiffAt_affineOuterRadial (n := 1) (p := (A, B, t)) hA ht.2).comp t
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
      one_ne_zero
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 / 4 + u / 8) (1 / 8) t := by
    simpa using ((hasDerivAt_id t).div_const 8).const_add (1 / 4)
  have hd : DifferentiableAt ℝ c t := by
    have H : c = fun u ↦ affineOuterRadial A B u - (1 / 4 + u / 8) := by
      funext u
      unfold c affineOuterRadial
      ring
    rw [H]
    exact hrad.sub hlin.differentiableAt
  have H := hlin.add hd.hasDerivAt
  change HasDerivAt (affineOuterRadial A B) (1 / 8 + deriv c t) t at H
  rw [H.deriv]
  linarith

/-- Given unequal rim and chord slopes, the smoothed profile near their outer endpoint
is the outer radius plus the affine normal term, jointly in the two slopes and the
parameter (X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadial_eventuallyEq {A B : ℝ} (hne : A ≠ B) :
    (fun q : ℝ × ℝ × ℝ ↦ affineOuterRadial q.1 q.2.1 q.2.2)
      =ᶠ[𝓝 (A, B, 1)] fun q ↦ 1 / max q.1 q.2.1 + (q.2.2 - 1) / 8 := by
  have hgap : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (A, B, 1),
      (1 - q.2.2) ^ 2 < |q.1 - q.2.1| := by
    apply ContinuousAt.eventually_lt (f := fun q : ℝ × ℝ × ℝ ↦ (1 - q.2.2) ^ 2)
      (g := fun q ↦ |q.1 - q.2.1|) (by fun_prop) (by fun_prop)
    dsimp
    simpa using abs_pos.mpr (sub_ne_zero.mpr hne)
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (A, B, 1) := by fun_prop
  have ht : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (A, B, 1), 2 / 3 < q.2.2 :=
    hc (Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1))
  filter_upwards [hgap, ht] with q hq hqt
  rw [affineOuterRadial, cutoff_eq_one hqt.le, cutoffMax_eq_max (sq_nonneg _) hq.le]
  ring

/-- Given a positive rim slope and unequal rim and chord slopes, the radial profile is
jointly smooth at the outer endpoint (X §2.2, 649–656 and §2.4, 857–875). -/
theorem contDiffAt_affineOuterRadial_one {n : ℕ∞} {A B : ℝ} (hA : 0 < A) (hne : A ≠ B) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ affineOuterRadial q.1 q.2.1 q.2.2) (A, B, 1) := by
  let p : ℝ × ℝ × ℝ := (A, B, 1)
  have h₁ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.1) p := contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h₃ : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hM : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ max q.1 q.2.1) p := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt h] with q hq
      exact max_eq_right hq.le
    · refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [h₂.continuousAt.eventually_lt h₁.continuousAt h] with q hq
      exact max_eq_left hq.le
  have hM0 : max A B ≠ 0 := (hA.trans_le (le_max_left A B)).ne'
  have hg : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ ↦ 1 / max q.1 q.2.1 + (q.2.2 - 1) / 8) p :=
    (contDiffAt_const.div hM hM0).add ((h₃.sub contDiffAt_const).div_const 8)
  exact hg.congr_of_eventuallyEq (affineOuterRadial_eventuallyEq hne)

/-- Given unequal rim and chord slopes, the regular outer normal derivative is one eighth
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem hasDerivAt_affineOuterRadial_one {A B : ℝ} (hne : A ≠ B) :
    HasDerivAt (affineOuterRadial A B) (1 / 8) 1 := by
  have ht : Tendsto (fun t : ℝ ↦ (A, B, t)) (𝓝 1) (𝓝 (A, B, 1)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hd : HasDerivAt (fun t : ℝ ↦ 1 / max A B + (t - 1) / 8) (1 / 8) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).div_const 8).const_add (1 / max A B)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually (affineOuterRadial_eventuallyEq hne)] with t h
  exact h

end SmoothRadialModel

namespace EndPantsAnnuli.RadialAngle

open SmoothRadialModel

/-- The alternative profile for the exact physical rim and chord slopes
(X §2.2, 649–656 and §2.4, 857–875). -/
def affineOuterRadius (b : Bool) (θ t : ℝ) : ℝ :=
  affineOuterRadial (slopeA b θ) (slopeB b θ) t

/-- The angular profile is continuous also on the entire outer circle
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem continuous_affineOuterRadius (b : Bool) :
    Continuous (fun q : ℝ × ℝ ↦ affineOuterRadius b q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g (q : ℝ × ℝ) : ℝ × ℝ × ℝ := (slopeA b q.1, slopeB b q.1, q.2)
  have hg : Continuous g := (contDiff_slopes (n := 0) b).continuous
  have hf := continuousAt_affineOuterRadial (p := g p) (slopeA_pos b p.1)
  exact hf.comp (hg.continuousAt (x := p))

/-- Given `t ≤ 1 / 3`, the physical profile retains the fixed inner affine band
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadius_inner (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ≤ 1 / 3) :
    affineOuterRadius b θ t = 1 / 4 + t / 8 :=
  affineOuterRadial_inner ht

/-- The outer radius is the original physical rim or chord radius
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadius_one (b : Bool) (θ : ℝ) :
    affineOuterRadius b θ 1 = outerRadius b (Circle.exp θ) := by
  rw [affineOuterRadius, affineOuterRadial_one, outerRadius_exp]
  rfl

/-- Given `0 < t < 1`, the actual angular profile has derivative at least one eighth
(X §2.2, 649–656 and §2.4, 857–875). -/
theorem one_eighth_le_deriv_affineOuterRadius (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    1 / 8 ≤ deriv (affineOuterRadius b θ) t :=
  one_eighth_le_deriv_affineOuterRadial (slopeA_pos b θ)
    (by linarith [slopeA_le_two b θ]) (by linarith [slopeB_le_two b θ]) ht

/-- Given an angle where the rim and chord slopes are unequal, the angular profile is jointly
affine in the normal parameter near that outer point (X §2.2, 649–656 and §2.4, 857–875). -/
theorem affineOuterRadius_eventuallyEq (b : Bool) {θ : ℝ} (hne : slopeA b θ ≠ slopeB b θ) :
    (fun q : ℝ × ℝ ↦ affineOuterRadius b q.1 q.2)
      =ᶠ[𝓝 (θ, 1)] fun q ↦ outerRadius b (Circle.exp q.1) + (q.2 - 1) / 8 := by
  have h := (affineOuterRadial_eventuallyEq hne).comp_tendsto
    ((contDiff_slopes (n := 0) b).continuous.continuousAt (x := (θ, 1)))
  simp only [Function.comp_def, affineOuterRadius, outerRadius_exp, outerSlopeRadius] at h ⊢
  exact h

end EndPantsAnnuli.RadialAngle
end ExoticS4.KnotBar.Satellite.MarkedSatellite

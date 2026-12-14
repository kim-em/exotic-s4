import ExoticS4.Paper.Manifold.SatelliteStandardSelfBands
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Deriv

/-!
# Regularity of the native standard self-band height

Paper X §2.2, lines 649–656, specifies the self annuli of the genus-two
marking. Its knot-bar construction in §2.4 chooses the strand meridians
as the self circles (lines 868–875). In the standard self band, the wall
height is a rational function of the signed parameter and its absolute
value. Given a positive radius `R`, this function has a continuous, strictly
negative derivative. At zero that derivative has unequal one-sided
derivatives, so the height fails to be `C²` there.
-/

open TauCeti Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

/-- The real-valued native height of the standard self band, extended by its
same formula to all real parameters (X §2.2, 649–656 and §2.4, 868–875). -/
def standardSelfHeightReal (R v : ℝ) : ℝ :=
  1 / 2 - 16 * R * v / (1 + (3 + 4 * R) * |v|)

/-- Given `0 < R < 1 / 15`, the standard self-band height has the stated real formula
(X §2.2, 649–656 and §2.4, 868–875). -/
theorem standardSelfHeight_coe {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (v : UnitBandHeight) :
    (standardSelfHeight hR v).val = standardSelfHeightReal R v.val := rfl

private def heightBranch (R k v : ℝ) : ℝ := 1 / 2 - 16 * R * v / (1 + k * v)

private theorem hasDerivAt_heightBranch {R k v : ℝ} (h : 1 + k * v ≠ 0) :
    HasDerivAt (heightBranch R k) (-16 * R / (1 + k * v) ^ 2) v := by
  have hn := (hasDerivAt_id v).const_mul (16 * R)
  have hd := ((hasDerivAt_id v).const_mul k).const_add 1
  have hh := (hasDerivAt_const v (1 / 2 : ℝ)).sub (hn.div hd (by simpa [id] using h))
  convert hh using 1
  · rfl
  · simp only [id_eq, zero_sub]
    ring

private theorem heightBranch_nonneg (R : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    standardSelfHeightReal R v = heightBranch R (3 + 4 * R) v := by
  rw [standardSelfHeightReal, heightBranch, abs_of_nonneg hv]

private theorem heightBranch_nonpos (R : ℝ) {v : ℝ} (hv : v ≤ 0) :
    standardSelfHeightReal R v = heightBranch R (-(3 + 4 * R)) v := by
  rw [standardSelfHeightReal, heightBranch, abs_of_nonpos hv, neg_mul, mul_neg]

/-- Given a positive radius, the signed native height has the same strictly negative
derivative formula through the middle of the band (X §2.2, 649–656 and §2.4, 868–875). -/
theorem standardSelfHeightReal_hasDerivAt {R : ℝ} (hR : 0 < R) (v : ℝ) :
    HasDerivAt (standardSelfHeightReal R) (-16 * R / (1 + (3 + 4 * R) * |v|) ^ 2) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hk : 0 < 3 + 4 * R := by positivity
    have hh : 1 + -(3 + 4 * R) * v ≠ 0 :=
      ne_of_gt (by linarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hv])
    rw [abs_of_neg hv, mul_neg, ← neg_mul]
    exact (hasDerivAt_heightBranch hh).congr_of_eventuallyEq
      ((gt_mem_nhds hv).mono fun x hx ↦ heightBranch_nonpos R hx.le)
  · have hl : HasDerivWithinAt (standardSelfHeightReal R) (-16 * R) (Iic 0) 0 :=
      (show HasDerivWithinAt (heightBranch R (-(3 + 4 * R))) (-16 * R) (Iic 0) 0 by
        simpa using (hasDerivAt_heightBranch (R := R) (k := -(3 + 4 * R)) (v := 0)
          (by norm_num)).hasDerivWithinAt).congr_of_mem (fun _ hx ↦ heightBranch_nonpos R hx)
            (by norm_num)
    have hr : HasDerivWithinAt (standardSelfHeightReal R) (-16 * R) (Ici 0) 0 :=
      (show HasDerivWithinAt (heightBranch R (3 + 4 * R)) (-16 * R) (Ici 0) 0 by
        simpa using (hasDerivAt_heightBranch (R := R) (k := 3 + 4 * R) (v := 0)
          (by norm_num)).hasDerivWithinAt).congr_of_mem (fun _ hx ↦ heightBranch_nonneg R hx)
            (by norm_num)
    simpa [Iic_union_Ici] using hl.union hr
  · rw [abs_of_pos hv]
    exact (hasDerivAt_heightBranch (R := R) (k := 3 + 4 * R) (v := v)
      (by positivity)).congr_of_eventuallyEq
        ((lt_mem_nhds hv).mono fun x hx ↦ heightBranch_nonneg R hx.le)

/-- Given a positive radius, the native self-band height defines a `C¹` local
diffeomorphism of the real line (X §2.2, 649–656 and §2.4, 868–875). -/
theorem standardSelfHeightReal_local {R : ℝ} (hR : 0 < R) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) 1 (standardSelfHeightReal R) := by
  have hd (v : ℝ) := (standardSelfHeightReal_hasDerivAt hR v).deriv
  refine isLocalDiffeomorph_of_deriv_ne_zero (contDiff_one_iff_deriv.mpr ⟨
    fun v ↦ (standardSelfHeightReal_hasDerivAt hR v).differentiableAt, ?_⟩) le_rfl ?_
  · convert (show Continuous (fun v : ℝ ↦ -16 * R / (1 + (3 + 4 * R) * |v|) ^ 2) by
      have h : Continuous (fun v : ℝ ↦ 1 + (3 + 4 * R) * |v|) :=
        continuous_const.add (continuous_const.mul continuous_abs)
      exact continuous_const.div (h.pow 2) fun v ↦ by
        exact pow_ne_zero 2 (ne_of_gt (show 0 < 1 + (3 + 4 * R) * |v| by positivity))) using 1
    exact funext hd
  · intro v
    rw [hd]
    have hv : 0 ≤ |v| := abs_nonneg v
    exact div_ne_zero (ne_of_lt (by linarith)) (by positivity)

private theorem slopeBranch_hasDerivAt_zero (R k : ℝ) :
    HasDerivAt (fun v : ℝ ↦ -16 * R / (1 + k * v) ^ 2) (32 * R * k) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add 1
  have hd := (hasDerivAt_const (0 : ℝ) (-16 * R)).div (h.pow 2) (by norm_num [id])
  convert hd using 1
  · rfl
  · norm_num
    ring

/-- Given a positive radius, the derivative of the native height has unequal
one-sided derivatives at zero (X §2.2, 649–656 and §2.4, 868–875). -/
theorem standardSelfHeightReal_deriv_oneSided {R : ℝ} (hR : 0 < R) :
    HasDerivWithinAt (deriv (standardSelfHeightReal R)) (32 * R * (-(3 + 4 * R))) (Iic 0) 0 ∧
    HasDerivWithinAt (deriv (standardSelfHeightReal R)) (32 * R * (3 + 4 * R)) (Ici 0) 0 := by
  constructor
  · apply (slopeBranch_hasDerivAt_zero R (-(3 + 4 * R))).hasDerivWithinAt.congr_of_mem
    · intro v hv
      rw [(standardSelfHeightReal_hasDerivAt hR v).deriv, abs_of_nonpos hv, mul_neg, ← neg_mul]
    · simp
  · apply (slopeBranch_hasDerivAt_zero R (3 + 4 * R)).hasDerivWithinAt.congr_of_mem
    · intro v hv
      rw [(standardSelfHeightReal_hasDerivAt hR v).deriv, abs_of_nonneg hv]
    · simp

/-- Given a positive radius, the native self-band height fails to be `C²` at zero
(X §2.2, 649–656 and §2.4, 868–875). -/
theorem standardSelfHeightReal_not_contDiffAt_two {R : ℝ} (hR : 0 < R) :
    ¬ ContDiffAt ℝ 2 (standardSelfHeightReal R) 0 := by
  intro hc
  have hd := (hc.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
    (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num) (mem_univ _)
  rw [derivWithin_univ] at hd
  have h := (hd.contDiffAt univ_mem).differentiableAt one_ne_zero
  have hs := standardSelfHeightReal_deriv_oneSided hR
  have hl := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hs.1
  have hr := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hs.2
  have hp : 0 < R * (3 + 4 * R) := by positivity
  linarith

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

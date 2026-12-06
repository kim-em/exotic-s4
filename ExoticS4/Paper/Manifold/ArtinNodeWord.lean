/-
The node enclosing-word Artin comparison for paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.ArtinBraidP

/-!
# The node enclosing-word comparison `σ₂²(τ) τ⁻¹ ≃ q y`

Paper X l.734–743, the first relation of (2.5). In `TransportLoops.lean`, `nodeLoop_homotopic`
shows that `loopX7` is homotopic to `loopC` followed by `(fullTwist 1 ∘ τ) · τ⁻¹`, where
`τ = meridianTail 3` is the straight upper-half-plane tail from `3i` to `3 + i/8`.

Along `τ`, `|τ(s) - 2| ≥ 2` on `[0, 2/5]`, `1 < |τ(s) - 2| < 3` on `[2/5, 3/5]`, and
`|τ(s) - 2| ≤ 3/2` on `[3/5, 1]`. Linearly interpolating the twist profile to a piecewise-linear
ramp on `[2/5, 3/5]` preserves distance to `2`, hence avoids all punctures `{-1, 1, 3}`.
Splitting the ramped path at `s = 1/2` (where it passes through `5/2 - (25/16)i` in the lower
half-plane) and applying `fibA_homotopic_of_starConvex` on the three slit regions
`ℂ ∖ ((-∞, -1] ∪ [1, ∞))`, `ℂ ∖ ((-∞, 1] ∪ [3, ∞))`, and `ℂ ∖ (-∞, 3]` identifies
`(fullTwist 1 ∘ τ) · τ⁻¹` with `q · y`, proving `loopX7 ≃ x₅ · (q · y)` in `BundleSpace` and
`OSpace`.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-! ### Quantitative radius bounds along `meridianTail 3` -/

theorem meridianTailY_sub_two_re (t : I) :
    (meridianTail 3 t - 2).re = 3 * (t : ℝ) - 2 := by
  rw [Complex.sub_re, meridianTail, segment_re]
  norm_num [fiberBase, meridianTop]
  ring

theorem meridianTailY_sub_two_im (t : I) :
    (meridianTail 3 t - 2).im = 3 - 23 / 8 * (t : ℝ) := by
  rw [Complex.sub_im, meridianTail, segment_im]
  norm_num [fiberBase, meridianTop]
  ring

/-- On `[0, 2/5]`, `meridianTail 3` stays outside the outer radius `2` of `fullTwist`. -/
theorem meridianTailY_outerC_of_le {t : I} (ht : (t : ℝ) ≤ 2 / 5) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (meridianTail 3 t - 2) := by
  rw [Complex.normSq_apply, meridianTailY_sub_two_re, meridianTailY_sub_two_im]
  have h1 : 4 / 5 ≤ 2 - 3 * (t : ℝ) := by linarith
  have h2 : 37 / 20 ≤ 3 - 23 / 8 * (t : ℝ) := by linarith
  nlinarith

/-- On `[3/5, 1]`, `meridianTail 3` stays inside the inner radius `3/2` of `fullTwist`. -/
theorem meridianTailY_innerC_of_ge {t : I} (ht : 3 / 5 ≤ (t : ℝ)) :
    Complex.normSq (meridianTail 3 t - 2) ≤ (3 / 2 : ℝ) ^ 2 := by
  rw [Complex.normSq_apply, meridianTailY_sub_two_re, meridianTailY_sub_two_im]
  have hprod : 0 ≤ ((t : ℝ) - 3 / 5) * (1 - (t : ℝ)) :=
    mul_nonneg (by linarith) (by linarith [t.property.2])
  nlinarith

/-- On `[2/5, 3/5]`, `meridianTail 3` stays strictly between radii `1` and `3` around `2`. -/
theorem meridianTailY_annulusC {t : I} (hlo : 2 / 5 ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ 3 / 5) :
    (51 / 40 : ℝ) ^ 2 ≤ Complex.normSq (meridianTail 3 t - 2) ∧
      Complex.normSq (meridianTail 3 t - 2) ≤ 65 / 16 := by
  rw [Complex.normSq_apply, meridianTailY_sub_two_re, meridianTailY_sub_two_im]
  have hre1 : -4 / 5 ≤ 3 * (t : ℝ) - 2 := by linarith
  have hre2 : 3 * (t : ℝ) - 2 ≤ -1 / 5 := by linarith
  have him1 : 51 / 40 ≤ 3 - 23 / 8 * (t : ℝ) := by linarith
  have him2 : 3 - 23 / 8 * (t : ℝ) ≤ 37 / 20 := by linarith
  refine ⟨by nlinarith, by nlinarith⟩

/-! ### Linear interpolation of the twist profile to a piecewise-linear ramp -/

/-- Piecewise-linear ramp from `0` on `(-∞, 2/5]` to `1` on `[3/5, ∞)`. -/
def nodeRamp (x : ℝ) : ℝ := max 0 (min 1 (5 * x - 2))

theorem continuous_nodeRamp : Continuous nodeRamp := by
  unfold nodeRamp
  fun_prop

theorem nodeRamp_of_le {x : ℝ} (hx : x ≤ 2 / 5) : nodeRamp x = 0 := by
  unfold nodeRamp
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem nodeRamp_of_ge {x : ℝ} (hx : 3 / 5 ≤ x) : nodeRamp x = 1 := by
  unfold nodeRamp
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem nodeRamp_of_mem {x : ℝ} (hlo : 2 / 5 ≤ x) (hhi : x ≤ 3 / 5) :
    nodeRamp x = 5 * x - 2 := by
  unfold nodeRamp
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Interpolated angle factor between `twistProfile` at `r = 0` and `nodeRamp` at `r = 1`. -/
noncomputable def nodeAngleFactor (r s : I) : ℝ :=
  (1 - (r : ℝ)) * twistProfile (Complex.normSq (meridianTail 3 s - 2)) +
    (r : ℝ) * nodeRamp (s : ℝ)

theorem continuous_nodeAngleFactor :
    Continuous (fun p : I × I ↦ nodeAngleFactor p.1 p.2) :=
  ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    ((contDiff_profile (3 / 2) 2).continuous.comp
      (Complex.continuous_normSq.comp
        (((meridianTail 3).continuous.comp continuous_snd).sub continuous_const)))).add
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_nodeRamp.comp (continuous_subtypeVal.comp continuous_snd)))

theorem nodeAngleFactor_of_le (r : I) {s : I} (hs : (s : ℝ) ≤ 2 / 5) :
    nodeAngleFactor r s = 0 := by
  rw [nodeAngleFactor, twistProfile, profile_of_ge twistProfile_lt (meridianTailY_outerC_of_le hs),
    nodeRamp_of_le hs]
  ring

theorem nodeAngleFactor_of_ge (r : I) {s : I} (hs : 3 / 5 ≤ (s : ℝ)) :
    nodeAngleFactor r s = 1 := by
  rw [nodeAngleFactor, twistProfile, profile_of_le twistProfile_lt (meridianTailY_innerC_of_ge hs),
    nodeRamp_of_ge hs]
  ring

/-- The family of fiber paths interpolating `fullTwist 1 ∘ meridianTail 3` to the ramped twist. -/
noncomputable def nodeTailMotion (r : I) : Path fiberBase (meridianTop 3) where
  toFun s := 2 + (meridianTail 3 s - 2) *
    Complex.exp (((2 * Real.pi * nodeAngleFactor r s : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by
    have h : Continuous (fun s : I ↦ nodeAngleFactor r s) :=
      continuous_nodeAngleFactor.comp ((continuous_const : Continuous fun _ : I ↦ r).prodMk
        continuous_id)
    have ht : Continuous (meridianTail 3) := (meridianTail 3).continuous
    fun_prop
  source' := by
    have h0 : nodeAngleFactor r 0 = 0 := nodeAngleFactor_of_le r (by norm_num)
    simp [h0]
  target' := by
    have h1 : nodeAngleFactor r 1 = 1 := nodeAngleFactor_of_ge r (by norm_num)
    simp [h1, Complex.exp_two_pi_mul_I]

theorem nodeTailMotion_of_le (r : I) {s : I} (hs : (s : ℝ) ≤ 2 / 5) :
    nodeTailMotion r s = meridianTail 3 s := by
  simp [nodeTailMotion, nodeAngleFactor_of_le r hs]

theorem nodeTailMotion_of_ge (r : I) {s : I} (hs : 3 / 5 ≤ (s : ℝ)) :
    nodeTailMotion r s = meridianTail 3 s := by
  simp [nodeTailMotion, nodeAngleFactor_of_ge r hs, Complex.exp_two_pi_mul_I]

theorem normSq_nodeTailMotion_sub_two (r s : I) :
    Complex.normSq (nodeTailMotion r s - 2) = Complex.normSq (meridianTail 3 s - 2) := by
  have hsub : nodeTailMotion r s - 2 = (meridianTail 3 s - 2) *
      Complex.exp (((2 * Real.pi * nodeAngleFactor r s : ℝ) : ℂ) * Complex.I) := by
    simp [nodeTailMotion]
  rw [hsub, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  simp

/-- Every path in the interpolated family avoids all three punctures `{-1, 1, 3}`. -/
theorem nodeTailMotion_notMem (r s : I) : nodeTailMotion r s ∉ punctures := by
  by_cases hlo : (s : ℝ) ≤ 2 / 5
  · rw [nodeTailMotion_of_le r hlo]
    exact meridianTail_notMem 3 s
  · by_cases hhi : 3 / 5 ≤ (s : ℝ)
    · rw [nodeTailMotion_of_ge r hhi]
      exact meridianTail_notMem 3 s
    · obtain ⟨h1, h2⟩ := meridianTailY_annulusC (le_of_not_ge hlo) (le_of_not_ge hhi)
      rw [← normSq_nodeTailMotion_sub_two r s] at h1 h2
      rintro (h0 | h0 | h0) <;> try simp only [mem_singleton_iff] at h0
      · norm_num [h0] at h2
      · norm_num [h0] at h1
      · norm_num [h0] at h1

theorem continuous_nodeTailMotion :
    Continuous (fun p : I × I ↦ nodeTailMotion p.1 p.2) := by
  change Continuous (fun p : I × I ↦ (2 : ℂ) + (meridianTail 3 p.2 - 2) *
    Complex.exp (((2 * Real.pi * nodeAngleFactor p.1 p.2 : ℝ) : ℂ) * Complex.I))
  have h := continuous_nodeAngleFactor
  have ht : Continuous (fun p : I × I ↦ meridianTail 3 p.2) :=
    (meridianTail 3).continuous.comp continuous_snd
  fun_prop

theorem nodeTailMotion_zero : nodeTailMotion 0 =
    mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) fullTwist_meridianTopY
      (meridianTail 3) := by
  ext s
  simp only [nodeTailMotion, Path.coe_mk_mk, mapPath_apply, fullTwist, twist]
  congr 5
  change 2 * Real.pi * ((1 - 0) * twistProfile (Complex.normSq (meridianTail 3 s - 2)) +
    0 * nodeRamp (s : ℝ)) = _
  ring

/-- General endpoint-fixed family homotopy for fiber paths in `BundleSpace`. -/
theorem fibA_homotopic_of_family {a b : ℂ} (P : I → Path a b)
    (hP : Continuous (fun ts : I × I ↦ P ts.1 ts.2))
    (hmiss : ∀ t s, P t s ∉ punctures) {w : ℂ} (hw : w ∈ baseA) :
    (fibA (P 0) (hmiss 0) hw).Homotopic (fibA (P 1) (hmiss 1) hw) := by
  refine ⟨{
    toFun := fun ts ↦ ptA (P ts.1 ts.2, w)
    continuous_toFun := continuousOn_ptA.comp_continuous (hP.prodMk continuous_const)
      (fun ts ↦ ⟨hmiss ts.1 ts.2, hw⟩)
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl
    prop' := ?_ }⟩
  rintro t x (rfl | rfl)
  all_goals simp [fibA, pathOn]

/-- `fullTwist 1 ∘ meridianTail 3` is homotopic in the fiber to `nodeTailMotion 1`. -/
theorem fullTwist_meridianTailY_homotopic_ramp :
    (fibA (mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) fullTwist_meridianTopY
      (meridianTail 3))
      (fun s ↦ fullTwist_notMem (.inl rfl) (meridianTail_notMem 3 s)) wUL_mem).Homotopic
    (fibA (nodeTailMotion 1) (nodeTailMotion_notMem 1) wUL_mem) := by
  simpa only [nodeTailMotion_zero] using
    fibA_homotopic_of_family nodeTailMotion continuous_nodeTailMotion nodeTailMotion_notMem wUL_mem

/-! ### Splitting the ramped path at `s = 1/2` into star-convex slit regions -/

/-- The midpoint `nodeTailMotion 1 (1/2) = 5/2 - (25/16)i`, strictly in the lower half-plane. -/
noncomputable def nodeMidPoint : ℂ := 5 / 2 - 25 / 16 * Complex.I

theorem nodeTailMotion_one_half :
    nodeTailMotion 1 ⟨1 / 2, by norm_num⟩ = nodeMidPoint := by
  let halfI : I := ⟨1 / 2, by norm_num⟩
  change nodeTailMotion 1 halfI = nodeMidPoint
  have hramp : nodeAngleFactor 1 halfI = 1 / 2 := by
    change (1 - 1) * _ + 1 * nodeRamp (1 / 2) = 1 / 2
    rw [nodeRamp_of_mem (by norm_num) (by norm_num)]
    norm_num
  simp only [nodeTailMotion, Path.coe_mk_mk, hramp]
  have hexp : Complex.exp (((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring]
    exact Complex.exp_pi_mul_I
  rw [hexp]
  have hre := meridianTailY_sub_two_re halfI
  have him := meridianTailY_sub_two_im halfI
  have hval : (halfI : ℝ) = 1 / 2 := rfl
  rw [hval] at hre him
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, hre, nodeMidPoint,
      Complex.sub_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
    norm_num
  · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, him, nodeMidPoint,
      Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
    norm_num

/-- First half of `nodeTailMotion 1`, from `fiberBase` to `nodeMidPoint`. -/
noncomputable def nodeRampLeft : Path fiberBase nodeMidPoint where
  toFun s := nodeTailMotion 1 ⟨(s : ℝ) / 2,
    ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
  continuous_toFun := (nodeTailMotion 1).continuous.comp
    ((continuous_subtypeVal.div_const 2).subtype_mk _)
  source' := by
    have h0 : (⟨((0 : I) : ℝ) / 2, by norm_num⟩ : I) = 0 := Subtype.ext (by norm_num)
    exact (congrArg (nodeTailMotion 1) h0).trans (nodeTailMotion 1).source
  target' := by
    have h1 : (⟨((1 : I) : ℝ) / 2, by norm_num⟩ : I) = ⟨1 / 2, by norm_num⟩ :=
      Subtype.ext (by norm_num)
    exact (congrArg (nodeTailMotion 1) h1).trans nodeTailMotion_one_half

/-- Second half of `nodeTailMotion 1`, from `nodeMidPoint` to `meridianTop 3`. -/
noncomputable def nodeRampRight : Path nodeMidPoint (meridianTop 3) where
  toFun s := nodeTailMotion 1 ⟨((s : ℝ) + 1) / 2,
    ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
  continuous_toFun := (nodeTailMotion 1).continuous.comp
    (((continuous_subtypeVal.add continuous_const).div_const 2).subtype_mk _)
  source' := by
    have h0 : (⟨(((0 : I) : ℝ) + 1) / 2, by norm_num⟩ : I) = ⟨1 / 2, by norm_num⟩ :=
      Subtype.ext (by norm_num)
    exact (congrArg (nodeTailMotion 1) h0).trans nodeTailMotion_one_half
  target' := by
    have h1 : (⟨(((1 : I) : ℝ) + 1) / 2, by norm_num⟩ : I) = 1 := Subtype.ext (by norm_num)
    exact (congrArg (nodeTailMotion 1) h1).trans (nodeTailMotion 1).target

theorem nodeRampLeft_notMem (s : I) : nodeRampLeft s ∉ punctures :=
  nodeTailMotion_notMem 1 _

theorem nodeRampRight_notMem (s : I) : nodeRampRight s ∉ punctures :=
  nodeTailMotion_notMem 1 _

/-- `nodeTailMotion 1` is the exact concatenation `nodeRampLeft.trans nodeRampRight`. -/
theorem nodeTailMotion_one_eq_trans :
    nodeTailMotion 1 = nodeRampLeft.trans nodeRampRight := by
  ext t
  simp only [Path.trans_apply, nodeRampLeft, nodeRampRight, Path.coe_mk_mk]
  split_ifs with ht
  · congr 1
    exact Subtype.ext (by simp)
  · congr 1
    exact Subtype.ext (by simp)

/-- The first half `nodeRampLeft` lies in `ℂ ∖ ((-∞, -1] ∪ [1, ∞))`. -/
theorem nodeRampLeft_mem_doubleSlit (s : I) :
    nodeRampLeft s ∈ fiberDoubleSlit (-1) 1 := by
  set t : I := ⟨(s : ℝ) / 2, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
  change nodeTailMotion 1 t ∈ fiberDoubleSlit (-1) 1
  by_cases hlo : (t : ℝ) ≤ 2 / 5
  · rw [nodeTailMotion_of_le 1 hlo]
    exact .inl (meridianTail_im_pos 3 t).ne'
  · have ht_lo : 2 / 5 ≤ (t : ℝ) := le_of_not_ge hlo
    have ht_hi : (t : ℝ) ≤ 1 / 2 := by
      change (s : ℝ) / 2 ≤ 1 / 2
      linarith [s.property.2]
    have ht_35 : (t : ℝ) ≤ 3 / 5 := by linarith
    set u := meridianTail 3 t - 2
    set w := nodeTailMotion 1 t
    by_cases him : w.im = 0
    · right
      have hu_re : u.re ≤ -1 / 2 := by
        dsimp only [u]
        rw [meridianTailY_sub_two_re]
        linarith
      have hu_im : 51 / 40 ≤ u.im := by
        dsimp only [u]
        rw [meridianTailY_sub_two_im]
        linarith
      obtain ⟨hn1, hn2⟩ := meridianTailY_annulusC ht_lo ht_35
      have hnorm : Complex.normSq (w - 2) = Complex.normSq u :=
        normSq_nodeTailMotion_sub_two 1 t
      have hw2_im : (w - 2).im = 0 := by
        rw [Complex.sub_im, him]
        norm_num
      rw [Complex.normSq_apply, hw2_im, mul_zero, add_zero] at hnorm
      set ϕ : ℝ := 2 * Real.pi * nodeAngleFactor 1 t
      have hfac : nodeAngleFactor 1 t = 5 * (t : ℝ) - 2 := by
        change (1 - 1) * _ + 1 * nodeRamp (t : ℝ) = 5 * (t : ℝ) - 2
        rw [nodeRamp_of_mem ht_lo ht_35]
        ring
      have hϕ0 : 0 ≤ ϕ := by
        dsimp only [ϕ]
        rw [hfac]
        nlinarith [Real.pi_pos]
      have hϕpi : ϕ ≤ Real.pi := by
        dsimp only [ϕ]
        rw [hfac]
        nlinarith [Real.pi_pos]
      have hsin : 0 ≤ Real.sin ϕ := Real.sin_nonneg_of_nonneg_of_le_pi hϕ0 hϕpi
      have hw_sub : w - 2 = u * Complex.exp ((ϕ : ℂ) * Complex.I) := by
        simp [w, nodeTailMotion, u, ϕ]
      have him_eq : u.re * Real.sin ϕ + u.im * Real.cos ϕ = 0 := by
        have := congrArg Complex.im hw_sub
        rw [hw2_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] at this
        linarith
      have hcos : 0 ≤ Real.cos ϕ := by
        have : 0 ≤ u.im * Real.cos ϕ := by nlinarith
        exact nonneg_of_mul_nonneg_right this (by linarith)
      have hre_nonpos : (w - 2).re ≤ 0 := by
        have := congrArg Complex.re hw_sub
        rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
        nlinarith
      have hre_gt : -3 < (w - 2).re := by nlinarith
      have hre_lt : (w - 2).re < -1 := by nlinarith
      have hw_re_eq : (w - 2).re = w.re - 2 := by simp
      exact ⟨by linarith, by linarith⟩
    · exact .inl him

/-- The second half `nodeRampRight` lies in `ℂ ∖ (-∞, 3]`. -/
theorem nodeRampRight_mem_rightSlit (s : I) :
    nodeRampRight s ∈ fiberRightSlit 3 := by
  set t : I := ⟨((s : ℝ) + 1) / 2, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
  change nodeTailMotion 1 t ∈ fiberRightSlit 3
  by_cases hhi : 3 / 5 ≤ (t : ℝ)
  · rw [nodeTailMotion_of_ge 1 hhi]
    exact .inl (meridianTail_im_pos 3 t).ne'
  · have ht_hi : (t : ℝ) ≤ 3 / 5 := le_of_not_ge hhi
    have ht_lo : 1 / 2 ≤ (t : ℝ) := by
      change 1 / 2 ≤ ((s : ℝ) + 1) / 2
      linarith [s.property.1]
    have ht_25 : 2 / 5 ≤ (t : ℝ) := by linarith
    set u := meridianTail 3 t - 2
    set w := nodeTailMotion 1 t
    by_cases him : w.im = 0
    · right
      have hu_re : u.re ≤ -1 / 5 := by
        dsimp only [u]
        rw [meridianTailY_sub_two_re]
        linarith
      have hu_im : 51 / 40 ≤ u.im := by
        dsimp only [u]
        rw [meridianTailY_sub_two_im]
        linarith
      obtain ⟨hn1, _⟩ := meridianTailY_annulusC ht_25 ht_hi
      have hnorm : Complex.normSq (w - 2) = Complex.normSq u :=
        normSq_nodeTailMotion_sub_two 1 t
      have hw2_im : (w - 2).im = 0 := by
        rw [Complex.sub_im, him]
        norm_num
      rw [Complex.normSq_apply, hw2_im, mul_zero, add_zero] at hnorm
      have hfac : nodeAngleFactor 1 t = 5 * (t : ℝ) - 2 := by
        change (1 - 1) * _ + 1 * nodeRamp (t : ℝ) = 5 * (t : ℝ) - 2
        rw [nodeRamp_of_mem ht_25 ht_hi]
        ring
      set ψ : ℝ := Real.pi * (10 * (t : ℝ) - 5)
      have hψ0 : 0 ≤ ψ := by
        dsimp only [ψ]
        nlinarith [Real.pi_pos]
      have hψpi : ψ ≤ Real.pi := by
        dsimp only [ψ]
        nlinarith [Real.pi_pos]
      have hsin : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ0 hψpi
      have hexp : Complex.exp (((2 * Real.pi * nodeAngleFactor 1 t : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
        have hangle : (((2 * Real.pi * nodeAngleFactor 1 t : ℝ) : ℂ) * Complex.I) =
            (((ψ : ℝ) : ℂ) * Complex.I) + Real.pi * Complex.I := by
          rw [hfac]
          dsimp only [ψ]
          push_cast
          ring
        rw [hangle, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      have hw_sub : w - 2 = (-u) * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
        simp only [w, nodeTailMotion, Path.coe_mk_mk, u]
        rw [hexp]
        ring
      have him_eq : (-u.re) * Real.sin ψ - u.im * Real.cos ψ = 0 := by
        have := congrArg Complex.im hw_sub
        rw [hw2_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
        linarith
      have hcos : 0 ≤ Real.cos ψ := by
        have : 0 ≤ u.im * Real.cos ψ := by nlinarith
        exact nonneg_of_mul_nonneg_right this (by linarith)
      have hre_nonneg : 0 ≤ (w - 2).re := by
        have := congrArg Complex.re hw_sub
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
        nlinarith
      have hre_gt : 1 < (w - 2).re := by nlinarith
      have hw_re_eq : (w - 2).re = w.re - 2 := by simp
      linarith
    · exact .inl him

/-! ### Lower-half-plane bridges and star-convex assembly for `(fullTwist 1 ∘ τ) · τ⁻¹ ≃ q y` -/

/-- Lower-half-plane segment from `1 - i/8` to `nodeMidPoint`. -/
noncomputable def bridgeQMid : Path (meridianBottom 1) nodeMidPoint :=
  Path.segment (meridianBottom 1) nodeMidPoint

/-- Lower-half-plane segment from `3 - i/8` to `nodeMidPoint`. -/
noncomputable def bridgeYMid : Path (meridianBottom 3) nodeMidPoint :=
  Path.segment (meridianBottom 3) nodeMidPoint

theorem bridgeQMid_im_neg (t : I) : (bridgeQMid t).im < 0 := by
  rw [bridgeQMid, segment_im]
  norm_num [meridianBottom, nodeMidPoint]
  linarith [t.property.1]

theorem bridgeYMid_im_neg (t : I) : (bridgeYMid t).im < 0 := by
  rw [bridgeYMid, segment_im]
  norm_num [meridianBottom, nodeMidPoint]
  linarith [t.property.1]

theorem bridgeQMid_notMem (t : I) : bridgeQMid t ∉ punctures := by
  have h := bridgeQMid_im_neg t
  rintro (h0 | h0 | h0) <;> try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0] at h

theorem bridgeYMid_notMem (t : I) : bridgeYMid t ∉ punctures := by
  have h := bridgeYMid_im_neg t
  rintro (h0 | h0 | h0) <;> try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0] at h

theorem meridianRightQ_mem_doubleSlit13 (t : I) :
    meridianRight 1 t ∈ fiberDoubleSlit 1 3 := by
  by_cases him : (meridianRight 1 t).im = 0
  · have hre := re_eq_add_of_right_radius (meridianRight_radius 1 t)
      (meridianRight_re_ge 1 t) him
    exact .inr ⟨by linarith, by linarith⟩
  · exact .inl him

theorem meridianLeftY_mem_doubleSlit13 (t : I) :
    meridianLeft 3 t ∈ fiberDoubleSlit 1 3 := by
  by_cases him : (meridianLeft 3 t).im = 0
  · have hre := re_eq_sub_of_left_radius (meridianLeft_radius 3 t)
      (meridianLeft_re_le 3 t) him
    exact .inr ⟨by linarith, by linarith⟩
  · exact .inl him

theorem meridianRightY_mem_rightSlit3 (t : I) :
    meridianRight 3 t ∈ fiberRightSlit 3 := by
  by_cases him : (meridianRight 3 t).im = 0
  · have hre := re_eq_add_of_right_radius (meridianRight_radius 3 t)
      (meridianRight_re_ge 3 t) him
    exact .inr (by linarith)
  · exact .inl him

/-- First star-convex piece, in `ℂ ∖ ((-∞, -1] ∪ [1, ∞))`. -/
theorem nodeRampLeft_homotopic_piece :
    (fibA nodeRampLeft nodeRampLeft_notMem wUL_mem).Homotopic
      (((fibA (meridianTail 1) (meridianTail_notMem 1) wUL_mem).trans
        (fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem)).trans
        (fibA bridgeQMid bridgeQMid_notMem wUL_mem)) := by
  rw [← fibA_trans, ← fibA_trans]
  refine fibA_homotopic_in (starConvex_fiberDoubleSlit (a := -1) (b := 1) (by norm_num))
    fiberDoubleSlit_neg_one_one_notMem _ _ _ _ nodeRampLeft_mem_doubleSlit ?_ wUL_mem
  exact path_trans_mem _ _
    (path_trans_mem _ _ (fun s ↦ .inl (meridianTail_im_pos 1 s).ne') meridianLeftQ_mem_doubleSlit)
    (fun s ↦ .inl (bridgeQMid_im_neg s).ne)

/-- Second star-convex piece, in `ℂ ∖ ((-∞, 1] ∪ [3, ∞))`. -/
theorem bridgeQMid_homotopic_piece :
    (fibA bridgeQMid bridgeQMid_notMem wUL_mem).Homotopic
      (((((fibA (meridianRight 1) (meridianRight_notMem (.inr (.inl rfl))) wUL_mem).trans
        (fibA (meridianTail 1) (meridianTail_notMem 1) wUL_mem).symm).trans
        (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem)).trans
        (fibA (meridianLeft 3) (meridianLeft_notMem (.inr (.inr rfl))) wUL_mem)).trans
        (fibA bridgeYMid bridgeYMid_notMem wUL_mem)) := by
  erw [← fibA_symm, ← fibA_trans, ← fibA_trans, ← fibA_trans, ← fibA_trans]
  refine fibA_homotopic_in (starConvex_fiberDoubleSlit (a := 1) (b := 3) (by norm_num))
    fiberDoubleSlit_one_three_notMem _ _ _ _ (fun s ↦ .inl (bridgeQMid_im_neg s).ne) ?_ wUL_mem
  refine path_trans_mem _ _ (path_trans_mem _ _ (path_trans_mem _ _ (path_trans_mem _ _
    meridianRightQ_mem_doubleSlit13 ?_) ?_) meridianLeftY_mem_doubleSlit13)
    (fun s ↦ .inl (bridgeYMid_im_neg s).ne)
  · exact fun s ↦ .inl (meridianTail_im_pos 1 (unitInterval.symm s)).ne'
  · exact fun s ↦ .inl (meridianTail_im_pos 3 s).ne'

/-- Third star-convex piece, in `ℂ ∖ (-∞, 3]`. -/
theorem bridgeYMid_nodeRampRight_homotopic_piece :
    ((fibA bridgeYMid bridgeYMid_notMem wUL_mem).trans
      (fibA nodeRampRight nodeRampRight_notMem wUL_mem)).Homotopic
    (fibA (meridianRight 3) (meridianRight_notMem (.inr (.inr rfl))) wUL_mem) := by
  rw [← fibA_trans]
  refine fibA_homotopic_in (starConvex_fiberRightSlit 3) fiberRightSlit_three_notMem
    _ _ _ _ ?_ meridianRightY_mem_rightSlit3 wUL_mem
  exact path_trans_mem _ _ (fun s ↦ .inl (bridgeYMid_im_neg s).ne) nodeRampRight_mem_rightSlit

/-- **The node enclosing-word Artin comparison `σ₂²(τ) τ⁻¹ ≃ q y`** in `BundleSpace`
(paper X l.734–743). -/
theorem fullTwist_meridianTailY_return_homotopic :
    ((fibA (mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) fullTwist_meridianTopY
        (meridianTail 3))
      (fun s ↦ fullTwist_notMem (.inl rfl) (meridianTail_notMem 3 s)) wUL_mem).trans
      (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem).symm).Homotopic
    (bundleQ.trans bundleY) := by
  let Q₀ : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, wUL)) :=
    basedLoop (fibA (meridianTail 1) (meridianTail_notMem 1) wUL_mem)
      ((fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem).trans
        (fibA (meridianRight 1) (meridianRight_notMem (.inr (.inl rfl))) wUL_mem))
  let Y₀ : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, wUL)) :=
    basedLoop (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem)
      ((fibA (meridianLeft 3) (meridianLeft_notMem (.inr (.inr rfl))) wUL_mem).trans
        (fibA (meridianRight 3) (meridianRight_notMem (.inr (.inr rfl))) wUL_mem))
  have hQ : bundleQ = Q₀ := bundleMeridian_eq_semicircles 1 (.inr (.inl rfl))
  have hY : bundleY = Y₀ := bundleMeridian_eq_semicircles 3 (.inr (.inr rfl))
  have hSplit : fibA (nodeTailMotion 1) (nodeTailMotion_notMem 1) wUL_mem =
      (fibA nodeRampLeft nodeRampLeft_notMem wUL_mem).trans
        (fibA nodeRampRight nodeRampRight_notMem wUL_mem) := by
    simp_rw [nodeTailMotion_one_eq_trans]
    exact fibA_trans nodeRampLeft nodeRampRight nodeRampLeft_notMem nodeRampRight_notMem wUL_mem
  have hMain : ((fibA (nodeTailMotion 1) (nodeTailMotion_notMem 1) wUL_mem).trans
      (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem).symm).Homotopic
      (Q₀.trans Y₀) := by
    rw [hSplit, ← Path.Homotopic.Quotient.eq]
    have h1 := Path.Homotopic.Quotient.eq.2 nodeRampLeft_homotopic_piece
    have h2 := Path.Homotopic.Quotient.eq.2 bridgeQMid_homotopic_piece
    have h3 := Path.Homotopic.Quotient.eq.2 bridgeYMid_nodeRampRight_homotopic_piece
    simp only [Q₀, Y₀, basedLoop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at h1 h2 h3 ⊢
    rw [h1]
    simp only [Path.Homotopic.Quotient.trans_assoc] at h2 h3 ⊢
    rw [h2]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (fibA bridgeYMid bridgeYMid_notMem wUL_mem))
      (Path.Homotopic.Quotient.mk (fibA nodeRampRight nodeRampRight_notMem wUL_mem)) _,
      h3]
  have hStep1 := fullTwist_meridianTailY_homotopic_ramp.hcomp
    (Path.Homotopic.refl (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem).symm)
  change ((fibA _ _ wUL_mem).trans (fibA _ _ wUL_mem).symm).Homotopic (bundleQ.trans bundleY)
  rw [hQ, hY]
  exact hStep1.trans hMain

/-- **The node relation `x₇ ≃ x₅ · (q · y)`** in `BundleSpace` (paper X l.740–743). -/
theorem loopX7_homotopic_loopC_QY :
    loopX7.Homotopic (loopC.trans (bundleQ.trans bundleY)) := by
  exact (nodeLoop_homotopic (meridianTail 3) (meridianTail_notMem 3) meridianTopY_notMem
    fullTwist_meridianTopY).trans
    ((Path.Homotopic.refl loopC).hcomp fullTwist_meridianTailY_return_homotopic)

/-- The node relation `x₇ ≃ x₅ · (q · y)` persists after the corner filling (paper X l.740–743). -/
theorem loopX7_homotopic_loopC_QY_inO :
    (loopX7.map bundleInclusion.continuous).Homotopic
      ((loopC.map bundleInclusion.continuous).trans
        ((bundleQ.map bundleInclusion.continuous).trans
          (bundleY.map bundleInclusion.continuous))) := by
  simpa only [Path.map_trans] using loopX7_homotopic_loopC_QY.map bundleInclusion

end ExoticS4.KnotBar

/-
The node base-circle comparison of paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.CornerMeridian

/-!
# Comparing the node base loop with the corner circle

Paper X l.513–516, 740–743: the triangular representative of the node fiber and the
small circle in the corner chart must use the same basing tail. The two slit charts in the
base are star-convex, so comparisons within either chart require no winding hypothesis.
The semicircles agree pointwise with the filling coordinates, where the disc coordinate
contracts and the annular coordinate makes two negative turns. This proves the global
relation `x₇ = q⁻²` with the same approach tail as the marked q-meridian. The two remaining
planar Artin enclosing-word comparisons are not used.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-- The first base chart contracts to the midpoint of the two omitted rays. -/
theorem starConvex_baseA : StarConvex ℝ (1 / 2 : ℂ) baseA := by
  rintro z hz a b ha hb hab
  simp only [baseA, mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.smul_im,
    Complex.smul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im, zero_div, smul_eq_mul, mul_zero, zero_add] at hz ⊢
  by_cases hb0 : b = 0
  all_goals aesop (add simp [mul_eq_zero]) (add unsafe (by nlinarith))

/-- Paths in the first slit chart with the same endpoints give the same bundle path class. -/
theorem basA_homotopic {f : ℂ} (hf : f ∉ punctures) {a b : ℂ}
    (u v : Path a b) (hu : ∀ t, u t ∈ baseA) (hv : ∀ t, v t ∈ baseA) :
    (basA hf u hu).Homotopic (basA hf v hv) := by
  exact pathOn_homotopic_of_starConvex starConvex_baseA
    (continuousOn_ptA.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw ↦ ⟨hf, hw⟩)) u v hu hv

/-- The right-hand component of the second base chart. -/
def nodeBaseB : Set ℂ := {w | 1 / 2 < w.re ∧ (w.im ≠ 0 ∨ 1 < w.re)}

/-- The second chart on the C end contracts to a point to the right of its slit. -/
theorem starConvex_nodeBaseB : StarConvex ℝ (5 / 4 : ℂ) nodeBaseB := by
  rintro z hz a b ha hb hab
  simp only [nodeBaseB, mem_ofPred_eq, Complex.add_im, Complex.add_re,
    Complex.smul_im, Complex.smul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_div, smul_eq_mul, mul_zero, zero_add] at hz ⊢
  by_cases hb0 : b = 0
  all_goals
    aesop (config := { warnOnNonterminal := false })
      (add simp [mul_eq_zero]) (add unsafe (by nlinarith))
  all_goals first
    | simpa only [smul_eq_mul, mem_Ioi] using
        (convex_Ioi (𝕜 := ℝ) (2⁻¹ : ℝ)) (x := 5 / 4) (y := z.re)
          (by norm_num) left ha hb hab
    | apply Or.inr; simpa only [smul_eq_mul, mem_Ioi] using
        (convex_Ioi (𝕜 := ℝ) (1 : ℝ)) (x := 5 / 4) (y := z.re)
          (by norm_num) h_1 ha hb hab

/-- The right-hand component is contained in the second base chart. -/
theorem nodeBaseB_subset : nodeBaseB ⊆ baseB :=
  fun _ h ↦ ⟨ne_of_gt h.1, h.2.imp id (fun h ↦ .inr h)⟩

/-- Paths in the right-hand slit chart give homotopic bundle paths, with the endpoint
transition checks retained explicitly. -/
theorem basB_homotopic {f : ℂ} (hf : f ∉ punctures) {a b : ℂ}
    (u v : Path a b) (hu : ∀ t, u t ∈ nodeBaseB) (hv : ∀ t, v t ∈ nodeBaseB)
    (ha : a.re ≠ 1 / 2 ∧ a.im ≠ 0) (hb : b.re ≠ 1 / 2 ∧ b.im ≠ 0)
    (hfa : pw (-1) a f = f) (hfb : pw (-1) b f = f) :
    (basB hf u (fun t ↦ nodeBaseB_subset (hu t)) ha hb hfa hfb).Homotopic
      (basB hf v (fun t ↦ nodeBaseB_subset (hv t)) ha hb hfa hfb) := by
  exact (pathOn_homotopic_of_starConvex starConvex_nodeBaseB
    (continuousOn_ptB.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw ↦ ⟨hf, nodeBaseB_subset hw⟩)) u v hu hv).pathCast
        (ptA_eq_ptB_of_fixed hf ha hfa) (ptA_eq_ptB_of_fixed hf hb hfb)

/-- Base paths in the first chart preserve concatenation exactly. -/
theorem basA_trans {f : ℂ} (hf : f ∉ punctures) {a b c : ℂ}
    (u : Path a b) (v : Path b c) (hu : ∀ t, u t ∈ baseA)
    (hv : ∀ t, v t ∈ baseA) :
    basA hf (u.trans v) (path_trans_mem u v hu hv) =
      (basA hf u hu).trans (basA hf v hv) := by
  ext t
  change ptA (f, u.trans v t) = ((basA hf u hu).trans (basA hf v hv)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- On an overlap where the transition fixes the fiber point, both chart paths agree. -/
theorem basA_eq_basB {f : ℂ} (hf : f ∉ punctures) {a b : ℂ} (u : Path a b)
    (huA : ∀ t, u t ∈ baseA) (huB : ∀ t, u t ∈ baseB)
    (ha : a.re ≠ 1 / 2 ∧ a.im ≠ 0) (hb : b.re ≠ 1 / 2 ∧ b.im ≠ 0)
    (hfa : pw (-1) a f = f) (hfb : pw (-1) b f = f)
    (hov : ∀ t, (u t).re ≠ 1 / 2 ∧ (u t).im ≠ 0)
    (hfix : ∀ t, pw (-1) (u t) f = f) :
    basA hf u huA = basB hf u huB ha hb hfa hfb := by
  exact Path.ext (funext (fun t ↦ ptA_eq_ptB_of_fixed hf (hov t) (hfix t)))

/-- The right slit chart also preserves concatenation, with first-chart endpoints. -/
theorem basB_trans {f : ℂ} (hf : f ∉ punctures) {a b c : ℂ}
    (u : Path a b) (v : Path b c) (hu : ∀ t, u t ∈ baseB)
    (hv : ∀ t, v t ∈ baseB)
    (ha : a.re ≠ 1 / 2 ∧ a.im ≠ 0) (hb : b.re ≠ 1 / 2 ∧ b.im ≠ 0)
    (hc : c.re ≠ 1 / 2 ∧ c.im ≠ 0)
    (hfa : pw (-1) a f = f) (hfb : pw (-1) b f = f) (hfc : pw (-1) c f = f) :
    basB hf (u.trans v) (path_trans_mem u v hu hv) ha hc hfa hfc =
      (basB hf u hu ha hb hfa hfb).trans (basB hf v hv hb hc hfb hfc) := by
  ext t
  change ptB (f, u.trans v t) =
    ((basB hf u hu ha hb hfa hfb).trans (basB hf v hv hb hc hfb hfc)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- The lower point of the small base circle about the C end. -/
noncomputable def cornerBaseBottom : ℂ := 1 - Complex.I / 8

/-- The left semicircle, from the upper reference point to the lower one. -/
noncomputable def cornerBaseLeft : Path (meridianTop 1) cornerBaseBottom where
  toFun t := 1 + (Complex.I / 8) *
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [meridianTop]
  target' := by simp [cornerBaseBottom, sub_eq_add_neg]

/-- The right semicircle, returning to the upper reference point. -/
noncomputable def cornerBaseRight : Path cornerBaseBottom (meridianTop 1) where
  toFun t := 1 - (Complex.I / 8) *
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [cornerBaseBottom]
  target' := by simp [meridianTop]

/-- Both halves have the radius prescribed by the corner attaching chart. -/
theorem cornerBaseLeft_radius (t : I) : ‖cornerBaseLeft t - 1‖ = 1 / 8 := by
  simp [cornerBaseLeft, Complex.norm_exp]

/-- Both halves have the radius prescribed by the corner attaching chart. -/
theorem cornerBaseRight_radius (t : I) : ‖cornerBaseRight t - 1‖ = 1 / 8 := by
  simp [cornerBaseRight, Complex.norm_exp]

/-- The left semicircle lies on the left of the omitted C-end ray. -/
theorem cornerBaseLeft_re_le (t : I) : (cornerBaseLeft t).re ≤ 1 := by
  simp only [cornerBaseLeft, Path.coe_mk_mk, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.I_re, Complex.I_im, zero_div, zero_mul, zero_sub,
    Complex.exp_ofReal_mul_I_im]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2))))

/-- A radius-`1/8` point left of the C end is in the first slit chart. -/
theorem baseA_of_left_radius {w : ℂ} (hr : ‖w - 1‖ = 1 / 8) (hw : w.re ≤ 1) :
    w ∈ baseA := by
  by_cases hi : w.im = 0
  · have hnorm := (Complex.abs_re_eq_norm (z := w - 1)).2 (by simpa using hi)
    simp only [Complex.sub_re, Complex.one_re, hr,
      abs_of_nonpos (sub_nonpos.mpr hw)] at hnorm
    exact .inr ⟨by linarith, by linarith⟩
  · exact .inl hi

/-- The left half of the local C circle is contained in the first bundle chart. -/
theorem cornerBaseLeft_mem (t : I) : cornerBaseLeft t ∈ baseA :=
  baseA_of_left_radius (cornerBaseLeft_radius t) (cornerBaseLeft_re_le t)

/-- The right semicircle is the reflection of the left one across the C end. -/
theorem cornerBaseRight_eq (t : I) : cornerBaseRight t = 2 - cornerBaseLeft t := by
  dsimp [cornerBaseRight, cornerBaseLeft]
  ring

/-- A radius-`1/8` point right of the C end is in the second slit chart. -/
theorem nodeBaseB_of_right_radius {w : ℂ} (hr : ‖w - 1‖ = 1 / 8) (hw : 1 ≤ w.re) :
    w ∈ nodeBaseB := by
  refine ⟨lt_of_lt_of_le (by norm_num) hw, ?_⟩
  by_cases hi : w.im = 0
  · have hnorm := (Complex.abs_re_eq_norm (z := w - 1)).2 (by simpa using hi)
    simp only [Complex.sub_re, Complex.one_re, hr,
      abs_of_nonneg (sub_nonneg.mpr hw)] at hnorm
    exact .inr (by linarith)
  · exact .inl hi

/-- The right half of the local C circle is in the right-hand second chart. -/
theorem cornerBaseRight_mem (t : I) : cornerBaseRight t ∈ nodeBaseB := by
  apply nodeBaseB_of_right_radius (cornerBaseRight_radius t)
  rw [cornerBaseRight_eq, Complex.sub_re, Complex.re_ofNat]
  linarith [cornerBaseLeft_re_le t]

/-- The lower connector from the triangular loop to the local circle. -/
noncomputable def cornerBaseLowerTail : Path wLR cornerBaseBottom :=
  Path.segment wLR cornerBaseBottom

/-- The upper connector from the triangular loop to the local circle. -/
noncomputable def cornerBaseUpperTail : Path wUR (meridianTop 1) :=
  Path.segment wUR (meridianTop 1)

/-- The lower connector stays strictly in the lower-right overlap quadrant. -/
theorem cornerBaseLowerTail_quadrant (t : I) :
    1 / 2 < (cornerBaseLowerTail t).re ∧ (cornerBaseLowerTail t).im < 0 := by
  exact ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_lt 0)).lineMap_mem
    (by norm_num [wLR]) (by norm_num [cornerBaseBottom]) t.property

/-- The upper connector stays strictly in the upper-right overlap quadrant. -/
theorem cornerBaseUpperTail_quadrant (t : I) :
    1 / 2 < (cornerBaseUpperTail t).re ∧ 0 < (cornerBaseUpperTail t).im := by
  exact ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_gt 0)).lineMap_mem
    (by norm_num [wUR]) (by norm_num [meridianTop]) t.property

/-- The lower connector is also a path in the first slit chart. -/
theorem cornerBaseLowerTail_memA (t : I) : cornerBaseLowerTail t ∈ baseA :=
  .inl (ne_of_lt (cornerBaseLowerTail_quadrant t).2)

/-- The upper connector is also a path in the first slit chart. -/
theorem cornerBaseUpperTail_memA (t : I) : cornerBaseUpperTail t ∈ baseA :=
  .inl (ne_of_gt (cornerBaseUpperTail_quadrant t).2)

/-- The lower connector stays in the right-hand second chart. -/
theorem cornerBaseLowerTail_memB (t : I) : cornerBaseLowerTail t ∈ nodeBaseB :=
  ⟨(cornerBaseLowerTail_quadrant t).1, .inl (ne_of_lt (cornerBaseLowerTail_quadrant t).2)⟩

/-- The upper connector stays in the right-hand second chart. -/
theorem cornerBaseUpperTail_memB (t : I) : cornerBaseUpperTail t ∈ nodeBaseB :=
  ⟨(cornerBaseUpperTail_quadrant t).1, .inl (ne_of_gt (cornerBaseUpperTail_quadrant t).2)⟩

/-- The straight C-crossing edge of the node triangle stays in the right-hand chart. -/
theorem segC₂_mem_nodeBaseB (t : I) : Path.segment wLR wUR t ∈ nodeBaseB := by
  norm_num [nodeBaseB, segment_re, wLR, wUR, AffineMap.lineMap_apply]

/-- The lower transition fixes every chosen inner fiber point. -/
theorem cornerBaseLowerTail_fixed {f : ℂ} (hf : fullTwist 1 f = f) (t : I) :
    pw (-1) (cornerBaseLowerTail t) f = f := by
  rw [pw_of_lowerRight (-1) (cornerBaseLowerTail_quadrant t).2
    (cornerBaseLowerTail_quadrant t).1 f, neg_neg]
  exact hf

/-- The upper transition is the identity throughout the connector. -/
theorem cornerBaseUpperTail_fixed (f : ℂ) (t : I) :
    pw (-1) (cornerBaseUpperTail t) f = f :=
  pw_of_im_pos _ (cornerBaseUpperTail_quadrant t).2 f

/-- The right half-circle transported through the second bundle chart. -/
noncomputable def cornerBaseRightPath {f : ℂ} (hf : f ∉ punctures)
    (hfix : fullTwist 1 f = f) :
    Path (ptA (f, cornerBaseBottom)) (ptA (f, meridianTop 1)) :=
  basB hf cornerBaseRight (fun t ↦ nodeBaseB_subset (cornerBaseRight_mem t))
    (by norm_num [cornerBaseBottom]) (by norm_num [meridianTop])
    ((pw_of_lowerRight _ (by norm_num [cornerBaseBottom])
      (by norm_num [cornerBaseBottom]) f).trans (by simpa only [neg_neg] using hfix))
    (pw_of_im_pos _ (by norm_num [meridianTop]) f)

/-- The small C circle at a fiber point fixed by the full twist, written in the two charts. -/
noncomputable def cornerBaseLoop {f : ℂ} (hf : f ∉ punctures)
    (hfix : fullTwist 1 f = f) :
    Path (ptA (f, meridianTop 1)) (ptA (f, meridianTop 1)) :=
  (basA hf cornerBaseLeft cornerBaseLeft_mem).trans (cornerBaseRightPath hf hfix)

/-- The lower connecting path has identical coordinates in both bundle charts. -/
theorem cornerBaseLowerTail_charts {f : ℂ} (hf : f ∉ punctures)
    (hfix : fullTwist 1 f = f) :
    basA hf cornerBaseLowerTail cornerBaseLowerTail_memA =
      basB hf cornerBaseLowerTail
        (fun t ↦ nodeBaseB_subset (cornerBaseLowerTail_memB t))
        (by norm_num [wLR]) (by norm_num [cornerBaseBottom])
        (by simpa using cornerBaseLowerTail_fixed hfix 0)
        (by simpa using cornerBaseLowerTail_fixed hfix 1) := by
  exact basA_eq_basB hf _ _ _ _ _ _ _
    (fun t ↦ ⟨ne_of_gt (cornerBaseLowerTail_quadrant t).1,
      ne_of_lt (cornerBaseLowerTail_quadrant t).2⟩) (cornerBaseLowerTail_fixed hfix)

/-- The upper connecting path has identical coordinates in both bundle charts. -/
theorem cornerBaseUpperTail_charts {f : ℂ} (hf : f ∉ punctures) :
    basA hf cornerBaseUpperTail cornerBaseUpperTail_memA =
      basB hf cornerBaseUpperTail
        (fun t ↦ nodeBaseB_subset (cornerBaseUpperTail_memB t))
        (by norm_num [wUR]) (by norm_num [meridianTop])
        (by simpa using cornerBaseUpperTail_fixed f 0)
        (by simpa using cornerBaseUpperTail_fixed f 1) := by
  exact basA_eq_basB hf _ _ _ _ _ _ _
    (fun t ↦ ⟨ne_of_gt (cornerBaseUpperTail_quadrant t).1,
      ne_of_gt (cornerBaseUpperTail_quadrant t).2⟩) (cornerBaseUpperTail_fixed f)

/-- The first chart compares the outgoing triangle edge with the left semicircle. -/
theorem cornerBase_squareA₁ {f : ℂ} (hf : f ∉ punctures) :
    ((basA hf cornerBaseTail cornerBaseTail_mem).trans
      (basA hf cornerBaseLeft cornerBaseLeft_mem)).Homotopic
    ((basA hf (Path.segment wUL wLR) segC₁_mem).trans
      (basA hf cornerBaseLowerTail cornerBaseLowerTail_memA)) := by
  rw [← basA_trans, ← basA_trans]
  exact basA_homotopic hf _ _ _ _

/-- The upper circle reference point belongs to the first chart. -/
theorem cornerBaseTop_mem : meridianTop 1 ∈ baseA := .inl (by norm_num [meridianTop])

/-- The first chart compares the returning triangle edge with the upper connector. -/
theorem cornerBase_squareA₃ {f : ℂ} (hf : f ∉ punctures) :
    (basA hf cornerBaseUpperTail cornerBaseUpperTail_memA).Homotopic
    ((basA hf (Path.segment wUR wUL) segC₃_mem).trans
      (basA hf cornerBaseTail cornerBaseTail_mem)) := by
  rw [← basA_trans]
  exact basA_homotopic hf _ _ _ _

/-- The right chart compares the crossing triangle edge with the right semicircle. -/
theorem cornerBase_squareB₂ {f : ℂ} (hf : f ∉ punctures)
    (hfix : fullTwist 1 f = f) :
    ((basA hf cornerBaseLowerTail cornerBaseLowerTail_memA).trans
      (cornerBaseRightPath hf hfix)).Homotopic
    ((basB hf (Path.segment wLR wUR) segC₂_mem (by norm_num [wLR]) (by norm_num [wUR])
      ((pw_of_lowerRight _ (by norm_num [wLR]) (by norm_num [wLR]) f).trans
        (by simpa only [neg_neg] using hfix))
      (pw_of_im_pos _ (by norm_num [wUR]) f)).trans
      (basA hf cornerBaseUpperTail cornerBaseUpperTail_memA)) := by
  rw [cornerBaseLowerTail_charts hf hfix, cornerBaseUpperTail_charts hf]
  simp only [cornerBaseRightPath]
  rw [← basB_trans, ← basB_trans]
  exact basB_homotopic hf _ _
    (path_trans_mem _ _ cornerBaseLowerTail_memB cornerBaseRight_mem)
    (path_trans_mem _ _ segC₂_mem_nodeBaseB cornerBaseUpperTail_memB) _ _ _ _

/-- The node triangle intertwines with the local C circle along the explicit upper tail.
This is a geometric base-loop comparison, with no Artin enclosing-word identity assumed
(paper X l.513–516, 740–743). -/
theorem loopCAt_cornerBaseLoop {f : ℂ} (hf : f ∉ punctures)
    (hfix : fullTwist 1 f = f) :
    ((basA hf cornerBaseTail cornerBaseTail_mem).trans
      (cornerBaseLoop hf hfix)).Homotopic
    ((loopCAt hf hfix).trans (basA hf cornerBaseTail cornerBaseTail_mem)) := by
  have h := conj_of_three_squares (cornerBase_squareA₁ hf)
    (cornerBase_squareB₂ hf hfix)
    ((Path.Homotopic.trans_refl _).trans (cornerBase_squareA₃ hf))
  exact ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_refl _).symm).trans h

/-- The globally based node loop is the locally based C circle, with exactly the same
approach as the marked q-meridian (paper X l.513–516, 740–743). -/
theorem cornerNodeLoop_homotopic_cornerBaseLoop : cornerNodeLoop.Homotopic
    (basedLoop cornerApproach
      (cornerBaseLoop cornerFiberPoint_notMem fullTwist_cornerFiberPoint)) := by
  exact (basedLoop_of_transport
    (fibA cornerFiberTail cornerFiberTail_notMem wUL_mem) cornerApproach
    (basA cornerFiberPoint_notMem cornerBaseTail cornerBaseTail_mem)
    (loopCAt cornerFiberPoint_notMem fullTwist_cornerFiberPoint)
    (cornerBaseLoop cornerFiberPoint_notMem fullTwist_cornerFiberPoint)
    (.refl _) (loopCAt_cornerBaseLoop _ _)).symm

/-- The lower disc point used to split the local regular fiber. -/
noncomputable def cornerDiscBottom : Metric.ball (0 : ℂ) (1 / 4) :=
  ⟨-(Complex.I / 8), by norm_num [Metric.mem_ball, dist_zero_right, norm_div]⟩

/-- The disc coordinate on the left half of the regular fiber. -/
noncomputable def cornerDiscLeft : Path cornerDiscPoint cornerDiscBottom where
  toFun t := ⟨(Complex.I / 8) *
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I),
    by norm_num [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp, norm_div]⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [cornerDiscPoint])
  target' := Subtype.ext (by simp [cornerDiscBottom])

/-- The disc coordinate on the right half of the regular fiber. -/
noncomputable def cornerDiscRight : Path cornerDiscBottom cornerDiscPoint where
  toFun t := ⟨-(Complex.I / 8) *
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I),
    by norm_num [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp, norm_div]⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [cornerDiscBottom])
  target' := Subtype.ext (by simp [cornerDiscPoint])

/-- The regular fiber written completely in the filling coordinates. Its annular
coordinate makes two negative turns (paper X l.513–516, 740–743). -/
noncomputable def cornerLocalNode :
    Path (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint))
      (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint)) :=
  fillProductLoop (cornerDiscLeft.trans cornerDiscRight)
    (cornerAnnulusCircle.trans cornerAnnulusCircle).symm

/-- The corner disc coordinate is nonzero on the left semicircle. -/
theorem cornerDiscLeft_ne (t : I) : (cornerDiscLeft t : ℂ) ≠ 0 := by
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

/-- The corner disc coordinate is nonzero on the right semicircle. -/
theorem cornerDiscRight_ne (t : I) : (cornerDiscRight t : ℂ) ≠ 0 := by
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

/-- The constant-fiber identity on a semicircle is an exponential identity with total
angle `2π`, including the inverse annular parametrization. -/
theorem corner_semicircle_exp (t : I) :
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2 *
      Complex.exp (((2 * Real.pi * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [pow_two, ← Complex.exp_add, ← Complex.exp_add]
  convert Complex.exp_two_pi_mul_I using 1
  congr 1
  push_cast
  ring

/-- On the second attaching chart, the bundle and filling inclusions agree exactly. -/
theorem bundleInclusion_ptB_fill {p : ℂ × ℂ} (hp : p ∈ blockB)
    (h1 : p.2 ≠ 1) (hfill : fillMap p ∈ fillSet) :
    bundleInclusion (ptB p) = OpenGlue.inr fillGlue ⟨fillMap p, hfill⟩ := by
  rw [ptB_of_mem hp]
  apply OpenGlue.inl_eq_inr_iff.2
  refine ⟨?_, ?_⟩
  · rw [fillGlue, OpenGlue.partialHomeomorph_source]
    exact .inr ⟨⟨p, hp⟩, ⟨hp.2, h1, hfill⟩, rfl⟩
  · exact (OpenGlue.partialHomeomorph_inr (e := bundleGlue) fillA fillB fill_hagree fill_hinj
      (show (⟨p, hp⟩ : blockB) ∈ fillB.source from ⟨hp.2, h1, hfill⟩)).trans
        (Subtype.ext (fillB_apply ⟨hp.2, h1, hfill⟩))

/-- Inverse attaching coordinates on the left semicircle keep the fiber coordinate fixed. -/
theorem fillInv_cornerDiscLeft (t : I) :
    fillInv ((cornerDiscLeft t : ℂ), (cornerAnnulusCircle.symm t : ℂ)) =
      (cornerFiberPoint, cornerBaseLeft t) := by
  ext
  all_goals simp only [fillInv, cornerDiscLeft, cornerAnnulusCircle,
    cornerBaseLeft, cornerFiberPoint, Path.coe_mk_mk,
    Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq,
    sub_eq_add_neg, neg_mul]
  norm_num only [mul_pow, div_pow, Complex.I_sq]
  simp only [← sub_eq_add_neg]
  linear_combination (Complex.I / 64) * corner_semicircle_exp t

/-- Inverse attaching coordinates on the right semicircle keep the fiber coordinate fixed. -/
theorem fillInv_cornerDiscRight (t : I) :
    fillInv ((cornerDiscRight t : ℂ), (cornerAnnulusCircle.symm t : ℂ)) =
      (cornerFiberPoint, cornerBaseRight t) := by
  ext
  all_goals simp only [fillInv, cornerDiscRight, cornerAnnulusCircle,
    cornerBaseRight, cornerFiberPoint, Path.coe_mk_mk,
    Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq,
    sub_eq_add_neg, neg_mul, neg_sq]
  norm_num only [mul_pow, div_pow, Complex.I_sq]
  simp only [← sub_eq_add_neg]
  linear_combination (Complex.I / 64) * corner_semicircle_exp t

/-- The inverse corner chart agrees with inclusion through the second bundle block. -/
theorem bundleInclusion_ptB_fillInv {q : ℂ × ℂ} (hq : q ∈ fillSet) (hα : q.1 ≠ 0)
    (hw : 1 + q.1 ∈ baseB) :
    bundleInclusion (ptB (fillInv q)) = OpenGlue.inr fillGlue ⟨q, hq⟩ := by
  exact (bundleInclusion_ptB_fill
    (fillAmbient_source_subset_blockB
      ((fillAmbient baseB isOpen_baseB).map_target ⟨hq, hα, hw⟩))
    ((fillAmbient baseB isOpen_baseB).map_target ⟨hq, hα, hw⟩).2.1
    ((fillAmbient baseB isOpen_baseB).map_target ⟨hq, hα, hw⟩).2.2).trans
      (congrArg (OpenGlue.inr fillGlue) (Subtype.ext (fillMap_fillInv hα)))

/-- The right disc semicircle gives the right base semicircle under `w = 1 + α`. -/
theorem cornerBaseRight_eq_disc (t : I) :
    1 + (cornerDiscRight t : ℂ) = cornerBaseRight t := by
  simp [cornerDiscRight, cornerBaseRight, sub_eq_add_neg]

/-- The left half of the node circle agrees pointwise with the filling coordinates. -/
theorem cornerBaseLeft_inO (t : I) :
    bundleInclusion (ptA (cornerFiberPoint, cornerBaseLeft t)) =
      ((cornerDiscLeft.prod cornerAnnulusCircle.symm).map fillCoordinates.continuous) t := by
  change bundleInclusion (ptA (cornerFiberPoint, cornerBaseLeft t)) =
    OpenGlue.inr fillGlue ⟨((cornerDiscLeft t : ℂ), (cornerAnnulusCircle.symm t : ℂ)),
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using (cornerDiscLeft t).property,
        (cornerAnnulusCircle.symm t).property⟩⟩
  simpa only [fillInv_cornerDiscLeft] using
    (bundleInclusion_ptA_fillInv
      (q := ((cornerDiscLeft t : ℂ), (cornerAnnulusCircle.symm t : ℂ)))
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using (cornerDiscLeft t).property,
        (cornerAnnulusCircle.symm t).property⟩
      (cornerDiscLeft_ne t) (cornerBaseLeft_mem t))

/-- The right half of the node circle agrees pointwise with the filling coordinates. -/
theorem cornerBaseRight_inO (t : I) :
    bundleInclusion (ptB (cornerFiberPoint, cornerBaseRight t)) =
      ((cornerDiscRight.prod cornerAnnulusCircle.symm).map fillCoordinates.continuous) t := by
  change bundleInclusion (ptB (cornerFiberPoint, cornerBaseRight t)) =
    OpenGlue.inr fillGlue ⟨((cornerDiscRight t : ℂ), (cornerAnnulusCircle.symm t : ℂ)),
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using (cornerDiscRight t).property,
        (cornerAnnulusCircle.symm t).property⟩⟩
  simpa only [fillInv_cornerDiscRight] using
    (bundleInclusion_ptB_fillInv
      (q := ((cornerDiscRight t : ℂ), (cornerAnnulusCircle.symm t : ℂ)))
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using (cornerDiscRight t).property,
        (cornerAnnulusCircle.symm t).property⟩
      (cornerDiscRight_ne t)
      (by rw [cornerBaseRight_eq_disc]; exact nodeBaseB_subset (cornerBaseRight_mem t)))

/-- Splitting the filling loop gives the two semicircle coordinate paths exactly. -/
theorem cornerLocalNode_eq : cornerLocalNode =
    (((cornerDiscLeft.prod cornerAnnulusCircle.symm).map fillCoordinates.continuous).trans
      ((cornerDiscRight.prod cornerAnnulusCircle.symm).map fillCoordinates.continuous)) := by
  simp only [cornerLocalNode, fillProductLoop, Path.trans_symm,
    ← Path.trans_prod_eq_prod_trans, Path.map_trans]

/-- Pointwise comparison of the bundle's local C circle with the filling regular fiber. -/
theorem cornerBaseLoop_inO (t : I) :
    bundleInclusion (cornerBaseLoop cornerFiberPoint_notMem fullTwist_cornerFiberPoint t) =
      cornerLocalNode t := by
  simp only [cornerBaseLoop, cornerLocalNode_eq, Path.trans_apply]
  split_ifs
  · exact cornerBaseLeft_inO _
  · exact cornerBaseRight_inO _

/-- The local regular fiber based by the already fixed global corner approach. -/
noncomputable def cornerBasedLocalNode :
    Path (bundleInclusion bundleBase) (bundleInclusion bundleBase) :=
  basedLoop cornerApproachInO cornerLocalNode

/-- The globally based local node loop is the transported bundle C circle. -/
theorem cornerBasedLocalNode_eq : cornerBasedLocalNode =
    (basedLoop cornerApproach
      (cornerBaseLoop cornerFiberPoint_notMem fullTwist_cornerFiberPoint)).map
        bundleInclusion.continuous := by
  ext t
  simp only [cornerBasedLocalNode, basedLoop, cornerApproachInO, Path.trans_apply,
    Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs <;> try rfl
  exact (cornerBaseLoop_inO _).symm

/-- The local regular fiber equals two inverse annular generators up to based homotopy. -/
theorem cornerLocalNode_homotopic :
    cornerLocalNode.Homotopic (cornerLocalQ.trans cornerLocalQ).symm := by
  simpa only [cornerLocalNode, cornerLocalQ, fillProductLoop_refl_symm,
    fillProductLoop_refl_trans] using
      fillProductLoop_homotopic (cornerDiscLeft.trans cornerDiscRight)
        (cornerAnnulusCircle.trans cornerAnnulusCircle).symm

/-- The original marked regular fiber is the local corner regular fiber, with the
same global basing as q (paper X l.513–516, 740–743). -/
theorem loopX7_homotopic_cornerLocalNode :
    (loopX7.map bundleInclusion.continuous).Homotopic cornerBasedLocalNode := by
  simpa only [cornerBasedLocalNode_eq] using
    (loopX7_homotopic_cornerNode.trans cornerNodeLoop_homotopic_cornerBaseLoop).map
      bundleInclusion

/-- A common basing tail preserves homotopies of loops. -/
theorem basedLoop_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (τ : Path a b) {u v : Path b b} (h : u.Homotopic v) :
    (basedLoop τ u).Homotopic (basedLoop τ v) :=
  ((Path.Homotopic.refl τ).hcomp h).hcomp (Path.Homotopic.refl τ.symm)

/-- Basing and inversion commute up to endpoint-fixed homotopy. -/
theorem basedLoop_symm {X : Type*} [TopologicalSpace X] {a b : X}
    (τ : Path a b) (u : Path b b) :
    (basedLoop τ u.symm).Homotopic (basedLoop τ u).symm := by
  simpa only [basedLoop, Path.trans_symm, Path.symm_symm] using
    Path.Homotopic.trans_assoc τ u.symm τ.symm

/-- The local corner relation after transporting to the original global basepoint. -/
theorem cornerBasedLocalNode_homotopic :
    cornerBasedLocalNode.Homotopic (cornerBasedLocalQ.trans cornerBasedLocalQ).symm := by
  exact (basedLoop_homotopic cornerApproachInO cornerLocalNode_homotopic).trans
    ((basedLoop_symm cornerApproachInO (cornerLocalQ.trans cornerLocalQ)).trans
      (basedLoop_trans cornerApproachInO cornerLocalQ cornerLocalQ).symm.symm₂)

/-- The global corner relation as an endpoint-fixed homotopy of the marked paths.
This is the corner input needed by `bundleRel_of_homotopies` (paper X l.740–743). -/
theorem loopX7_homotopic_bundleQ_invSquare_inO :
    (loopX7.map bundleInclusion.continuous).Homotopic
      (((bundleQ.map bundleInclusion.continuous).trans
        (bundleQ.map bundleInclusion.continuous)).symm) := by
  exact (loopX7_homotopic_cornerLocalNode.trans cornerBasedLocalNode_homotopic).trans
    (bundleQ_homotopic_cornerLocalQ.hcomp bundleQ_homotopic_cornerLocalQ).symm.symm₂

/-- The global corner relation for the explicit marked loops, in path order
(paper X l.513–516, 740–743). No planar enclosing-loop comparison is assumed. -/
theorem ospace_corner :
    pathClass (loopX7.map bundleInclusion.continuous) =
      (pathClass (bundleQ.map bundleInclusion.continuous) ^ 2)⁻¹ := by
  have h := loopX7_homotopic_cornerLocalNode.trans cornerBasedLocalNode_homotopic
  simpa only [pathClass_symm, pathClass_trans, ← bundleQ_cornerLocalQ_class, pow_two] using
    pathClass_eq h

end ExoticS4.KnotBar

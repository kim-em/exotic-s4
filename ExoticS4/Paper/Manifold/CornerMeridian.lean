/-
The marked meridian in the corner chart of paper X, Section 2.
-/
module

public import ExoticS4.Paper.Manifold.ArtinComparison
public import ExoticS4.Paper.Manifold.NodeBasing
public import ExoticS4.Paper.Manifold.CornerLoops

/-!
# Shrinking the marked q meridian

The corner reference point has fiber coordinate `1 + i/64`, whereas the Artin meridians
use radius `1/8`. We compare their based loops through positive radii, with straight tails
in the upper half-plane (paper X l.513–516, 734–743). This comparison does not assume the
remaining enclosing-word or base-circle comparisons.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-- A counterclockwise circle about `q = 1`, with positive radius supplied separately. -/
noncomputable def radiusQCircle (r : ℝ) :
    Path (1 + Complex.I * (r : ℂ)) (1 + Complex.I * (r : ℂ)) where
  toFun t := 1 + Complex.I * (r : ℂ) *
    Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- A circle of variable radius, based by a straight tail from the marked basepoint. -/
noncomputable def radiusQMeridian (r : ℝ) : Path fiberBase fiberBase :=
  basedLoop (Path.segment fiberBase (1 + Complex.I * (r : ℂ))) (radiusQCircle r)

/-- The distance to the puncture is the chosen radius. -/
theorem radiusQCircle_radius (r : ℝ) (t : I) :
    ‖radiusQCircle r t - 1‖ = |r| := by
  simp [radiusQCircle, Complex.norm_exp]

/-- Every positive circle of radius at most `1/8` misses all three punctures. -/
theorem radiusQCircle_notMem {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) (t : I) :
    radiusQCircle r t ∉ punctures := by
  have h := radiusQCircle_radius r t
  rintro (h0 | h0 | h0)
  all_goals try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0, abs_of_pos hr] at h
  all_goals linarith

/-- Straight tails remain above the punctures for every positive radius. -/
theorem radiusQTail_im_pos {r : ℝ} (hr : 0 < r) (t : I) :
    0 < (Path.segment fiberBase (1 + Complex.I * (r : ℂ)) t).im := by
  exact (convex_halfSpace_im_gt 0).lineMap_mem (by norm_num [fiberBase])
    (by simpa using hr) t.property

/-- All loops in the radius comparison avoid every puncture, including their tails. -/
theorem radiusQMeridian_notMem {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) (t : I) :
    radiusQMeridian r t ∉ punctures :=
  basedLoop_mem (S := puncturesᶜ) _ _
    (fun s ↦ notMem_punctures_of_im_pos (radiusQTail_im_pos hr s))
    (radiusQCircle_notMem hr hr') t

/-- Joint continuity of the variable-radius circles. -/
theorem continuous_radiusQCircle :
    Continuous (fun p : ℝ × I ↦ radiusQCircle p.1 p.2) := by
  change Continuous (fun p : ℝ × I ↦ 1 + Complex.I * (p.1 : ℂ) *
    Complex.exp (((2 * Real.pi * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I))
  fun_prop

/-- Joint continuity of the straight tails. -/
theorem continuous_radiusQTail : Continuous (fun p : ℝ × I ↦
    Path.segment fiberBase (1 + Complex.I * (p.1 : ℂ)) p.2) := by
  change Continuous (fun p : ℝ × I ↦ AffineMap.lineMap fiberBase
    (1 + Complex.I * (p.1 : ℂ)) (p.2 : ℝ))
  fun_prop [AffineMap.lineMap_apply]

/-- Joint continuity is preserved when the moving tails and circles are concatenated. -/
theorem continuous_radiusQMeridian :
    Continuous (fun p : ℝ × I ↦ radiusQMeridian p.1 p.2) := by
  exact Path.trans_continuous_family
    (fun r : ℝ ↦ (Path.segment fiberBase (1 + Complex.I * (r : ℂ))).trans (radiusQCircle r))
    (Path.trans_continuous_family _ continuous_radiusQTail _ continuous_radiusQCircle)
    (fun r : ℝ ↦ (Path.segment fiberBase (1 + Complex.I * (r : ℂ))).symm)
    (Path.symm_continuous_family _ continuous_radiusQTail)

/-- The positive-radius interval is convex, so straight interpolation is valid. -/
theorem cornerRadius_mem (t : I) :
    Path.segment (1 / 8 : ℝ) (1 / 64) t ∈ Ioc (0 : ℝ) (1 / 8) := by
  exact (convex_Ioc (0 : ℝ) (1 / 8)).lineMap_mem (by norm_num) (by norm_num) t.property

/-- The initial radius gives exactly the marked Artin meridian. -/
theorem radiusQMeridian_eighth : radiusQMeridian (1 / 8) = artinQ := by
  ext t
  simp [radiusQMeridian, artinQ, artinMeridian, basedLoop, Path.trans_apply,
    radiusQCircle, meridianCircle, meridianTail, meridianTop, div_eq_mul_inv]


/-- The radius interpolation, retaining the fixed global basepoint. -/
noncomputable def qRadiusMotion (t : I) : Path fiberBase fiberBase :=
  radiusQMeridian (Path.segment (1 / 8 : ℝ) (1 / 64) t)

/-- The radius interpolation is jointly continuous. -/
theorem continuous_qRadiusMotion : Continuous (fun p : I × I ↦ qRadiusMotion p.1 p.2) := by
  apply Continuous.comp (f := fun p : I × I ↦
    (Path.segment (1 / 8 : ℝ) (1 / 64) p.1, p.2)) continuous_radiusQMeridian
  exact ((Path.segment (1 / 8 : ℝ) (1 / 64)).continuous.comp continuous_fst).prodMk continuous_snd

/-- Shrinking the radius gives a based homotopy in the punctured bundle fiber
(paper X l.734–743). No corner relation is used. -/
theorem bundleQ_homotopic_smallMeridian :
    bundleQ.Homotopic (fiberLoop (radiusQMeridian (1 / 64))
      (radiusQMeridian_notMem (by norm_num) (by norm_num))) := by
  simpa only [qRadiusMotion, Path.source, Path.target, radiusQMeridian_eighth,
    bundleQ, bundleMeridian, artinQ] using
      fiberLoop_homotopic_of_family qRadiusMotion continuous_qRadiusMotion
        (fun t ↦ radiusQMeridian_notMem (cornerRadius_mem t).1 (cornerRadius_mem t).2)

/-- The small `q` circle through the chosen corner reference point. -/
noncomputable def cornerQCircle : Path cornerFiberPoint cornerFiberPoint where
  toFun t := 1 + (Complex.I / 64) *
    Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [cornerFiberPoint]
  target' := by simp [cornerFiberPoint, Complex.exp_two_pi_mul_I]

/-- The circle in corner coordinates avoids all three marked punctures. -/
theorem cornerQCircle_notMem (t : I) : cornerQCircle t ∉ punctures := by
  simpa [radiusQCircle, cornerQCircle, div_eq_mul_inv] using
      radiusQCircle_notMem (r := 1 / 64) (by norm_num) (by norm_num) t

/-- The final interpolated loop has the corner tail and corner circle exactly. -/
theorem radiusQMeridian_sixtyFourth :
    radiusQMeridian (1 / 64) = basedLoop cornerFiberTail cornerQCircle := by
  ext t
  simp [radiusQMeridian, cornerFiberTail, cornerFiberPoint, basedLoop, Path.trans_apply,
    radiusQCircle, cornerQCircle, div_eq_mul_inv]

/-- Fiber inclusion preserves a tail, loop and returning tail. -/
theorem fibA_basedLoop {f g : ℂ} (τ : Path f g) (δ : Path g g)
    (hτ : ∀ t, τ t ∉ punctures) (hδ : ∀ t, δ t ∉ punctures)
    {w : ℂ} (hw : w ∈ baseA) :
    fibA (basedLoop τ δ) (basedLoop_mem (S := puncturesᶜ) τ δ hτ hδ) hw =
      basedLoop (fibA τ hτ hw) (fibA δ hδ hw) := by
  ext t
  simp only [fibA, pathOn, basedLoop, Path.trans_apply, Path.symm_apply, Path.prod_coe,
    Path.refl_apply, Path.coe_mk_mk]
  split_ifs <;> rfl

/-- The marked meridian has the small corner circle with its explicit global tail. -/
theorem bundleQ_homotopic_cornerQ : bundleQ.Homotopic
    (basedLoop (fibA cornerFiberTail cornerFiberTail_notMem wUL_mem)
      (fibA cornerQCircle cornerQCircle_notMem wUL_mem)) := by
  simpa only [bundleBase, radiusQMeridian_sixtyFourth, fiberLoop, fibA_basedLoop _ _ cornerFiberTail_notMem cornerQCircle_notMem] using
    bundleQ_homotopic_smallMeridian

/-- Upper-half-plane base path to the corner reference value `w = 1 + i/8`. -/
noncomputable def cornerBaseTail : Path wUL (meridianTop 1) :=
  Path.segment wUL (meridianTop 1)

/-- The base tail remains in the first bundle chart. -/
theorem cornerBaseTail_mem (t : I) : cornerBaseTail t ∈ baseA := by
  exact .inl (ne_of_gt ((convex_halfSpace_im_gt 0).lineMap_mem
    (by norm_num [wUL]) (by norm_num [meridianTop]) t.property))

/-- A global basing tail to the corner reference point, first in fiber then in base. -/
noncomputable def cornerApproach :
    Path bundleBase (ptA (cornerFiberPoint, meridianTop 1)) :=
  (fibA cornerFiberTail cornerFiberTail_notMem wUL_mem).trans
    (basA cornerFiberPoint_notMem cornerBaseTail cornerBaseTail_mem)

/-- The small meridian may be transported to the corner reference base value along the
explicit upper-half-plane base tail (paper X l.513–516, 734–743). -/
theorem bundleQ_homotopic_cornerApproach : bundleQ.Homotopic
    (basedLoop cornerApproach
      (fibA cornerQCircle cornerQCircle_notMem (.inl (by norm_num [meridianTop])))) := by
  exact bundleQ_homotopic_cornerQ.trans
    (basedLoop_of_transport
      (fibA cornerFiberTail cornerFiberTail_notMem wUL_mem) cornerApproach
      (basA cornerFiberPoint_notMem cornerBaseTail cornerBaseTail_mem)
      (fibA cornerQCircle cornerQCircle_notMem wUL_mem)
      (fibA cornerQCircle cornerQCircle_notMem (.inl (by norm_num [meridianTop])))
      (.refl _) (square_A cornerQCircle cornerQCircle_notMem cornerFiberPoint_notMem
        cornerFiberPoint_notMem cornerBaseTail cornerBaseTail_mem).symm).symm

/-- On the first attaching chart, the bundle and filling inclusions agree exactly. -/
theorem bundleInclusion_ptA_fill {p : ℂ × ℂ} (hp : p ∈ blockA)
    (h1 : p.2 ≠ 1) (hfill : fillMap p ∈ fillSet) :
    bundleInclusion (ptA p) = OpenGlue.inr fillGlue ⟨fillMap p, hfill⟩ := by
  rw [ptA_of_mem hp]
  apply OpenGlue.inl_eq_inr_iff.2
  refine ⟨?_, ?_⟩
  · rw [fillGlue, OpenGlue.partialHomeomorph_source]
    exact .inl ⟨⟨p, hp⟩, ⟨hp.2, h1, hfill⟩, rfl⟩
  · exact (OpenGlue.partialHomeomorph_inl (e := bundleGlue) fillA fillB fill_hagree fill_hinj
      (show (⟨p, hp⟩ : blockA) ∈ fillA.source from ⟨hp.2, h1, hfill⟩)).trans
        (Subtype.ext (fillA_apply ⟨hp.2, h1, hfill⟩))

/-- The inverse corner chart agrees with inclusion through the first bundle block. -/
theorem bundleInclusion_ptA_fillInv {q : ℂ × ℂ} (hq : q ∈ fillSet) (hα : q.1 ≠ 0)
    (hw : 1 + q.1 ∈ baseA) :
    bundleInclusion (ptA (fillInv q)) = OpenGlue.inr fillGlue ⟨q, hq⟩ := by
  exact (bundleInclusion_ptA_fill
    (fillAmbient_source_subset_blockA
      ((fillAmbient baseA isOpen_baseA).map_target ⟨hq, hα, hw⟩))
    ((fillAmbient baseA isOpen_baseA).map_target ⟨hq, hα, hw⟩).2.1
    ((fillAmbient baseA isOpen_baseA).map_target ⟨hq, hα, hw⟩).2.2).trans
      (congrArg (OpenGlue.inr fillGlue) (Subtype.ext (fillMap_fillInv hα)))

/-- The disc coordinate of the corner reference point. -/
noncomputable def cornerDiscPoint : Metric.ball (0 : ℂ) (1 / 4) :=
  ⟨Complex.I / 8, by norm_num [Metric.mem_ball, dist_zero_right, norm_div]⟩

/-- The annular coordinate of the corner reference point. -/
noncomputable def cornerAnnulusPoint : FillAnnulus := ⟨-Complex.I, by norm_num⟩

/-- A positive annular generator at the corner reference point. -/
noncomputable def cornerAnnulusCircle : Path cornerAnnulusPoint cornerAnnulusPoint where
  toFun t := ⟨-Complex.I * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I),
    by norm_num [norm_mul, Complex.norm_exp]⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [cornerAnnulusPoint])
  target' := Subtype.ext (by simp [cornerAnnulusPoint, Complex.exp_two_pi_mul_I])

/-- The `q` generator written entirely in the filling coordinates. -/
noncomputable def cornerLocalQ :
    Path (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint))
      (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint)) :=
  fillProductLoop (Path.refl cornerDiscPoint) cornerAnnulusCircle

/-- The inverse attaching map sends the annular generator to the radius-`1/64` fiber circle. -/
theorem fillInv_cornerAnnulus (t : I) :
    fillInv ((cornerDiscPoint : ℂ), (cornerAnnulusCircle t : ℂ)) =
      (cornerQCircle t, meridianTop 1) := by
  ext <;> simp [fillInv, cornerDiscPoint, cornerAnnulusCircle, cornerQCircle, meridianTop,
    pow_two, div_eq_mul_inv, mul_assoc]
  ring_nf
  simp only [Complex.I_pow_three]
  ring

/-- Pointwise comparison of the small fiber meridian with the local annular loop. -/
theorem cornerQCircle_inO (t : I) :
    bundleInclusion (ptA (cornerQCircle t, meridianTop 1)) = cornerLocalQ t := by
  change bundleInclusion (ptA (cornerQCircle t, meridianTop 1)) =
    OpenGlue.inr fillGlue ⟨((cornerDiscPoint : ℂ), (cornerAnnulusCircle t : ℂ)),
      ⟨by norm_num [cornerDiscPoint, norm_div], (cornerAnnulusCircle t).property⟩⟩
  simpa only [fillInv_cornerAnnulus] using
    (bundleInclusion_ptA_fillInv
      (q := ((cornerDiscPoint : ℂ), (cornerAnnulusCircle t : ℂ)))
      ⟨by norm_num [cornerDiscPoint, norm_div], (cornerAnnulusCircle t).property⟩
      (by norm_num [cornerDiscPoint])
      (.inl (by norm_num [cornerDiscPoint])))

/-- The corner reference basepoint agrees in the bundle and filling charts. -/
theorem cornerReference_eq :
    bundleInclusion (ptA (cornerFiberPoint, meridianTop 1)) =
      fillCoordinates (cornerDiscPoint, cornerAnnulusPoint) := by
  simpa only [Path.source] using cornerQCircle_inO 0

/-- The global corner tail, with its endpoint in the filling chart. -/
noncomputable def cornerApproachInO :
    Path (bundleInclusion bundleBase) (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint)) :=
  (cornerApproach.map bundleInclusion.continuous).cast rfl cornerReference_eq.symm

/-- The local annular generator, based at the original global basepoint. -/
noncomputable def cornerBasedLocalQ : Path (bundleInclusion bundleBase) (bundleInclusion bundleBase) :=
  basedLoop cornerApproachInO cornerLocalQ

/-- The local coordinate loop with its global tail is the transported small meridian. -/
theorem cornerBasedLocalQ_eq : cornerBasedLocalQ =
    (basedLoop cornerApproach
      (fibA cornerQCircle cornerQCircle_notMem (.inl (by norm_num [meridianTop])))).map
        bundleInclusion.continuous := by
  ext t
  simp only [cornerBasedLocalQ, basedLoop, cornerApproachInO, Path.trans_apply,
    Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs <;> try rfl
  exact (cornerQCircle_inO _).symm

/-- The globally based annular generator of the filling is the marked `q` meridian
(paper X l.513–516, 734–743). This discharges the radius and meridian-basing comparison;
the base-circle comparison for `x₇` remains separate. -/
theorem bundleQ_homotopic_cornerLocalQ :
    (bundleQ.map bundleInclusion.continuous).Homotopic cornerBasedLocalQ := by
  simpa only [cornerBasedLocalQ_eq] using bundleQ_homotopic_cornerApproach.map bundleInclusion

/-- Equality in the paper's path-order fundamental group, with both tails explicit. -/
theorem bundleQ_cornerLocalQ_class :
    pathClass (bundleQ.map bundleInclusion.continuous) = pathClass cornerBasedLocalQ :=
  pathClass_eq bundleQ_homotopic_cornerLocalQ

end ExoticS4.KnotBar

/-
The based outer meridian of the four-punctured fiber.
-/
module

public import ExoticS4.Paper.Manifold.ArtinNodeWord
public import ExoticS4.Paper.Manifold.PathGroup
public import TauCeti.Topology.Circle.Degree

/-!
# The enclosing word in the actual bundle fiber

The Artin meridians `p`, `q`, `y` of X l.734–735, in path order, compose to a
counterclockwise loop around all three holes. The proof compares the top-to-bottom
paths through the four gaps of the real axis. The resulting outer-hole meridian is
the inverse word, since the positive coordinate at that hole is `1 / f`.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace ExoticS4.KnotBar

/-- The top point of the circle of radius six in the stationary outer collar. -/
noncomputable def outerMeridianTop : ℂ := 48 * meridianTop 0

/-- The bottom point of the same outer circle. -/
noncomputable def outerMeridianBottom : ℂ := 48 * meridianBottom 0

/-- The left semicircle from the top of the enclosing circle to the bottom. -/
noncomputable def outerMeridianLeft : Path outerMeridianTop outerMeridianBottom :=
  (meridianLeft 0).map (continuous_const.mul continuous_id)

/-- The right semicircle from the bottom of the enclosing circle to the top. -/
noncomputable def outerMeridianRight : Path outerMeridianBottom outerMeridianTop :=
  (meridianRight 0).map (continuous_const.mul continuous_id)

/-- A counterclockwise circle around all three finite holes. -/
noncomputable def enclosingCircle : Path outerMeridianTop outerMeridianTop :=
  outerMeridianLeft.trans outerMeridianRight

private theorem scaledMeridian_im (z : ℂ) : (48 * z).im = 48 * z.im := by
  simp [Complex.mul_im]

private theorem scaledMeridian_re (z : ℂ) : (48 * z).re = 48 * z.re := by
  simp [Complex.mul_re]

private theorem outerLeft_mem (t : I) : outerMeridianLeft t ∈ fiberLeftSlit (-1) := by
  change 48 * meridianLeft 0 t ∈ fiberLeftSlit (-1)
  by_cases h : (meridianLeft 0 t).im = 0
  · right
    rw [scaledMeridian_re, re_eq_sub_of_left_radius (meridianLeft_radius 0 t)
      (meridianLeft_re_le 0 t) h]
    norm_num
  · exact .inl (by rw [scaledMeridian_im]; exact mul_ne_zero (by norm_num) h)

private theorem outerRight_mem (t : I) : outerMeridianRight t ∈ fiberRightSlit 3 := by
  change 48 * meridianRight 0 t ∈ fiberRightSlit 3
  by_cases h : (meridianRight 0 t).im = 0
  · right
    rw [scaledMeridian_re, re_eq_add_of_right_radius (meridianRight_radius 0 t)
      (meridianRight_re_ge 0 t) h]
    norm_num
  · exact .inl (by rw [scaledMeridian_im]; exact mul_ne_zero (by norm_num) h)

/-- The enclosing circle lies entirely at radius six in the stationary outer collar. -/
theorem norm_enclosingCircle (t : I) : ‖enclosingCircle t‖ = 6 := by
  have hL (s : I) : ‖outerMeridianLeft s‖ = 6 := by
    change ‖48 * meridianLeft 0 s‖ = 6
    norm_num [norm_mul, show ‖meridianLeft 0 s‖ = 1 / 8 by
      simpa only [Complex.ofReal_zero, sub_zero] using meridianLeft_radius 0 s]
  have hR (s : I) : ‖outerMeridianRight s‖ = 6 := by
    change ‖48 * meridianRight 0 s‖ = 6
    norm_num [norm_mul, show ‖meridianRight 0 s‖ = 1 / 8 by
      simpa only [Complex.ofReal_zero, sub_zero] using meridianRight_radius 0 s]
  exact path_trans_mem (S := {f | ‖f‖ = 6}) _ _ hL hR t

/-- The outer meridian circle misses the three finite holes. -/
theorem enclosingCircle_notMem (t : I) : enclosingCircle t ∉ punctures :=
  path_trans_mem (S := puncturesᶜ) _ _
    (fun s ↦ fiberLeftSlit_neg_one_notMem _ (outerLeft_mem s))
    (fun s ↦ fiberRightSlit_three_notMem _ (outerRight_mem s)) t

/-- The tail from the bundle basepoint to the chosen outer circle stays above the holes. -/
noncomputable def outerMeridianTail : Path fiberBase outerMeridianTop :=
  Path.segment fiberBase outerMeridianTop

private theorem outerMeridianTail_im (t : I) : 0 < (outerMeridianTail t).im := by
  exact (convex_halfSpace_im_gt 0).lineMap_mem (by norm_num [fiberBase])
    (by norm_num [outerMeridianTop, meridianTop, scaledMeridian_im]) t.property

/-- The tail to the outer circle misses the three holes. -/
theorem outerMeridianTail_notMem (t : I) : outerMeridianTail t ∉ punctures :=
  notMem_punctures_of_im_pos (outerMeridianTail_im t)

/-- The enclosing circle with its straight basing tail. -/
noncomputable def bundleEnclosingCircle : Path bundleBase bundleBase :=
  basedLoop (fibA outerMeridianTail outerMeridianTail_notMem wUL_mem)
    (fibA enclosingCircle enclosingCircle_notMem wUL_mem)

private noncomputable def bottomBase : ℂ := -fiberBase

private theorem segment_im_neg {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) (t : I) :
    (Path.segment a b t).im < 0 :=
  (convex_halfSpace_im_lt 0).lineMap_mem ha hb t.property

private theorem fiber_notMem_of_im_neg {z : ℂ} (h : z.im < 0) : z ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num at h

private noncomputable def across {a b : ℂ} (top : Path fiberBase a) (side : Path a b) :
    Path fiberBase bottomBase :=
  (top.trans side).trans (Path.segment b bottomBase)

private theorem across_mem {S : Set ℂ} (hS : ∀ z : ℂ, z.im ≠ 0 → z ∈ S)
    {a b : ℂ} (top : Path fiberBase a) (side : Path a b) (htop : ∀ t, 0 < (top t).im)
    (hside : ∀ t, side t ∈ S) (hb : b.im < 0) (t : I) : across top side t ∈ S :=
  path_trans_mem _ _ (path_trans_mem _ _ (fun s ↦ hS _ (htop s).ne') hside)
    (fun s ↦ hS _ (segment_im_neg hb (by norm_num [bottomBase, fiberBase]) s).ne) t

private theorem across_avoids {a b : ℂ} (top : Path fiberBase a) (side : Path a b)
    (htop : ∀ t, 0 < (top t).im) (hside : ∀ t, side t ∉ punctures) (hb : b.im < 0)
    (t : I) : across top side t ∉ punctures :=
  across_mem (S := puncturesᶜ)
    (fun _ h ↦ (lt_or_gt_of_ne h).elim fiber_notMem_of_im_neg notMem_punctures_of_im_pos)
    top side htop hside hb t

private noncomputable def fiberAcross {a b : ℂ} (top : Path fiberBase a) (side : Path a b)
    (htop : ∀ t, 0 < (top t).im) (hside : ∀ t, side t ∉ punctures) (hb : b.im < 0) :
    Path bundleBase (ptA (bottomBase, wUL)) :=
  fibA (across top side) (across_avoids top side htop hside hb) wUL_mem

private theorem fiberAcross_homotopic {a b a' b' : ℂ} {S : Set ℂ} {z : ℂ}
    (hS : StarConvex ℝ z S) (hSlit : ∀ w : ℂ, w.im ≠ 0 → w ∈ S)
    (hfree : ∀ w ∈ S, w ∉ punctures) (top : Path fiberBase a) (side : Path a b)
    (top' : Path fiberBase a') (side' : Path a' b')
    (ht : ∀ t, 0 < (top t).im) (hs : ∀ t, side t ∈ S) (hb : b.im < 0)
    (ht' : ∀ t, 0 < (top' t).im) (hs' : ∀ t, side' t ∈ S) (hb' : b'.im < 0) :
    (fiberAcross top side ht (fun t ↦ hfree _ (hs t)) hb).Homotopic
      (fiberAcross top' side' ht' (fun t ↦ hfree _ (hs' t)) hb') :=
  fibA_homotopic_in hS hfree _ _ _ _
    (across_mem hSlit top side ht hs hb) (across_mem hSlit top' side' ht' hs' hb') wUL_mem

private theorem cancelBottomTail {X : Type*} [TopologicalSpace X] {x a b z : X}
    (top : Path x a) (left : Path a b) (right : Path b a) (bottom : Path b z) :
    (((top.trans left).trans bottom).trans ((top.trans right.symm).trans bottom).symm).Homotopic
      ((top.trans (left.trans right)).trans top.symm) := by
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm, ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk bottom), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem fiberAcross_cancel {a b : ℂ} (top : Path fiberBase a)
    (left : Path a b) (right : Path b a) (ht : ∀ t, 0 < (top t).im)
    (hl : ∀ t, left t ∉ punctures) (hr : ∀ t, right t ∉ punctures) (hb : b.im < 0) :
    ((fiberAcross top left ht hl hb).trans
      (fiberAcross top right.symm ht (fun t ↦ hr (unitInterval.symm t)) hb).symm).Homotopic
      (basedLoop (fibA top (fun t ↦ notMem_punctures_of_im_pos (ht t)) wUL_mem)
        (fibA (left.trans right) (path_trans_mem (S := puncturesᶜ) _ _ hl hr) wUL_mem)) := by
  let ht' := fun t ↦ notMem_punctures_of_im_pos (ht t)
  let hr' := fun t ↦ hr (unitInterval.symm t)
  let hb' (t : I) : Path.segment b bottomBase t ∉ punctures := fiber_notMem_of_im_neg
    (segment_im_neg hb (by norm_num [bottomBase, fiberBase]) t)
  simp only [fiberAcross, across, basedLoop]
  rw [fibA_trans _ _ (path_trans_mem (S := puncturesᶜ) _ _ ht' hl) hb',
    fibA_trans _ _ (path_trans_mem (S := puncturesᶜ) _ _ ht' hr') hb',
    fibA_trans _ _ ht' hl, fibA_trans _ _ ht' hr', fibA_symm right hr, fibA_trans _ _ hl hr]
  exact cancelBottomTail _ _ _ _

private theorem meridianBottom_im (c : ℝ) : (meridianBottom c).im < 0 := by
  norm_num [meridianBottom]

private theorem outerMeridianBottom_im : outerMeridianBottom.im < 0 := by
  norm_num [outerMeridianBottom, scaledMeridian_im, meridianBottom]

private noncomputable def acrossLeft (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :=
  fiberAcross (meridianTail c) (meridianLeft c) (meridianTail_im_pos c)
    (meridianLeft_notMem hc) (meridianBottom_im c)

private noncomputable def acrossRight (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :=
  fiberAcross (meridianTail c) (meridianRight c).symm (meridianTail_im_pos c)
    (fun t ↦ meridianRight_notMem hc (unitInterval.symm t)) (meridianBottom_im c)

private noncomputable def acrossOuterLeft :=
  fiberAcross outerMeridianTail outerMeridianLeft outerMeridianTail_im
    (fun t ↦ fiberLeftSlit_neg_one_notMem _ (outerLeft_mem t)) outerMeridianBottom_im

private noncomputable def acrossOuterRight :=
  fiberAcross outerMeridianTail outerMeridianRight.symm outerMeridianTail_im
    (fun t ↦ fiberRightSlit_three_notMem _ (outerRight_mem (unitInterval.symm t)))
    outerMeridianBottom_im

private theorem acrossOuterLeft_homotopic :
    acrossOuterLeft.Homotopic (acrossLeft (-1) (.inl rfl)) :=
  fiberAcross_homotopic (starConvex_fiberLeftSlit (-1)) (fun _ h ↦ .inl h)
    fiberLeftSlit_neg_one_notMem _ _ _ _ outerMeridianTail_im outerLeft_mem outerMeridianBottom_im
    (meridianTail_im_pos (-1)) meridianLeftP_mem_leftSlit (meridianBottom_im (-1))

private theorem acrossPQ_homotopic :
    (acrossRight (-1) (.inl rfl)).Homotopic (acrossLeft 1 (.inr (.inl rfl))) :=
  fiberAcross_homotopic (starConvex_fiberDoubleSlit (a := -1) (b := 1) (by norm_num))
    (fun _ h ↦ .inl h) fiberDoubleSlit_neg_one_one_notMem _ _ _ _ (meridianTail_im_pos (-1))
    (fun t ↦ meridianRightP_mem_doubleSlit (unitInterval.symm t)) (meridianBottom_im (-1))
    (meridianTail_im_pos 1) meridianLeftQ_mem_doubleSlit (meridianBottom_im 1)

private theorem acrossQY_homotopic :
    (acrossRight 1 (.inr (.inl rfl))).Homotopic (acrossLeft 3 (.inr (.inr rfl))) :=
  fiberAcross_homotopic (starConvex_fiberDoubleSlit (a := 1) (b := 3) (by norm_num))
    (fun _ h ↦ .inl h) fiberDoubleSlit_one_three_notMem _ _ _ _ (meridianTail_im_pos 1)
    (fun t ↦ meridianRightQ_mem_doubleSlit13 (unitInterval.symm t)) (meridianBottom_im 1)
    (meridianTail_im_pos 3) meridianLeftY_mem_doubleSlit13 (meridianBottom_im 3)

private theorem acrossOuterRight_homotopic :
    acrossOuterRight.Homotopic (acrossRight 3 (.inr (.inr rfl))) :=
  fiberAcross_homotopic (starConvex_fiberRightSlit 3) (fun _ h ↦ .inl h)
    fiberRightSlit_three_notMem _ _ _ _ outerMeridianTail_im
    (fun t ↦ outerRight_mem (unitInterval.symm t)) outerMeridianBottom_im (meridianTail_im_pos 3)
    (fun t ↦ meridianRightY_mem_rightSlit3 (unitInterval.symm t)) (meridianBottom_im 3)

private theorem bundleAcross_meridian (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    ((acrossLeft c hc).trans (acrossRight c hc).symm).Homotopic (bundleMeridian c hc) := by
  rw [bundleMeridian_eq_semicircles, ← fibA_trans]
  exact fiberAcross_cancel _ _ _ (meridianTail_im_pos c) (meridianLeft_notMem hc)
    (meridianRight_notMem hc) (meridianBottom_im c)

private theorem bundleAcross_outer :
    (acrossOuterLeft.trans acrossOuterRight.symm).Homotopic bundleEnclosingCircle :=
  fiberAcross_cancel _ _ _ outerMeridianTail_im
    (fun t ↦ fiberLeftSlit_neg_one_notMem _ (outerLeft_mem t))
    (fun t ↦ fiberRightSlit_three_notMem _ (outerRight_mem t)) outerMeridianBottom_im

/-- The counterclockwise outer circle reads `p q y` with the actual Artin basing
(X l.734–735). -/
theorem bundleEnclosingCircle_homotopic :
    bundleEnclosingCircle.Homotopic ((bundleP.trans bundleQ).trans bundleY) := by
  refine bundleAcross_outer.symm.trans (?_ :
    (acrossOuterLeft.trans acrossOuterRight.symm).Homotopic ((bundleP.trans bundleQ).trans bundleY))
  have hp := bundleAcross_meridian (-1) (.inl rfl)
  have hq := bundleAcross_meridian 1 (.inr (.inl rfl))
  have hy := bundleAcross_meridian 3 (.inr (.inr rfl))
  refine Path.Homotopic.trans ?_ ((hp.hcomp hq).hcomp hy)
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.eq.mpr acrossOuterLeft_homotopic,
    Path.Homotopic.Quotient.eq.mpr acrossPQ_homotopic,
    Path.Homotopic.Quotient.eq.mpr acrossQY_homotopic,
    Path.Homotopic.Quotient.eq.mpr acrossOuterRight_homotopic,
    quotient_symm_trans_cancel]

/-- The positive outer meridian is clockwise in `f` and agrees with the inverse Artin
word in the path-order fundamental group. -/
theorem pathClass_outerMeridian :
    pathClass bundleEnclosingCircle.symm = (pathClass bundleP * pathClass bundleQ *
      pathClass bundleY)⁻¹ := by
  rw [pathClass_symm, pathClass_eq bundleEnclosingCircle_homotopic,
    pathClass_trans, pathClass_trans]


/-! ### The enclosing word of the C node -/

/-- The affine change taking the radius-`1/8` circle to the C node circle
(X l.507–509). -/
noncomputable def nodeCircleRescale (f : ℂ) : ℂ := 2 + 18 * f

/-- The affine change for the stationary C circle is continuous (X l.507–509). -/
theorem continuous_nodeCircleRescale : Continuous nodeCircleRescale := by
  unfold nodeCircleRescale
  fun_prop

/-- The upper point on the stationary side of the C node (X l.505–509, 735–736). -/
noncomputable def cNodeCircleTop : ℂ := nodeCircleRescale (meridianTop 0)

/-- The lower reference point of the C node circle (X l.507–509). -/
noncomputable def cNodeCircleBottom : ℂ := nodeCircleRescale (meridianBottom 0)

/-- The left half of the stationary C node circle (X l.507–509). -/
noncomputable def cNodeCircleLeft : Path cNodeCircleTop cNodeCircleBottom :=
  (meridianLeft 0).map continuous_nodeCircleRescale

/-- The right half of the stationary C node circle (X l.507–509). -/
noncomputable def cNodeCircleRight : Path cNodeCircleBottom cNodeCircleTop :=
  (meridianRight 0).map continuous_nodeCircleRescale

/-- A positive circle about the two rotating holes on the stationary side of C
(X l.507–509, 734–736). -/
noncomputable def cNodeCircle : Path cNodeCircleTop cNodeCircleTop :=
  cNodeCircleLeft.trans cNodeCircleRight

/-- The positive circle around the C disk has its standard angular parametrization
(X l.507–509). -/
theorem cNodeCircle_apply (t : I) :
    cNodeCircle t = 2 + (9 / 4 : ℂ) * (Complex.I * (Circle.expLoop t : ℂ)) := by
  have h₁ : cNodeCircle t = nodeCircleRescale (meridianCircle 0 t) := calc
    cNodeCircle t = (((meridianLeft 0).trans (meridianRight 0)).map
          continuous_nodeCircleRescale) t :=
      congrArg (fun γ : Path cNodeCircleTop cNodeCircleTop ↦ γ t)
        (Path.map_trans (meridianLeft 0) (meridianRight 0) continuous_nodeCircleRescale).symm
    _ = nodeCircleRescale (meridianCircle 0 t) :=
      congrArg (fun γ : Path (meridianTop 0) (meridianTop 0) ↦ nodeCircleRescale (γ t))
        (meridianCircle_eq_trans 0).symm
  rw [h₁, Circle.expLoop_apply, Circle.coe_exp]
  change 2 + 18 * (↑(0 : ℝ) + Complex.I / 8 *
      Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I)) = _
  push_cast
  ring

private theorem nodeCircle_left_mem (t : I) : cNodeCircleLeft t ∈ fiberDoubleSlit (-1) 1 := by
  change nodeCircleRescale (meridianLeft 0 t) ∈ fiberDoubleSlit (-1) 1
  by_cases h : (meridianLeft 0 t).im = 0
  · right
    have h' := re_eq_sub_of_left_radius (meridianLeft_radius 0 t) (meridianLeft_re_le 0 t) h
    norm_num [nodeCircleRescale, Complex.add_re, Complex.mul_re, h']
  · exact .inl (by norm_num [nodeCircleRescale, Complex.add_im, Complex.mul_im, h])

private theorem nodeCircle_right_mem (t : I) : cNodeCircleRight t ∈ fiberRightSlit 3 := by
  change nodeCircleRescale (meridianRight 0 t) ∈ fiberRightSlit 3
  by_cases h : (meridianRight 0 t).im = 0
  · right
    have h' := re_eq_add_of_right_radius (meridianRight_radius 0 t) (meridianRight_re_ge 0 t) h
    norm_num [nodeCircleRescale, Complex.add_re, Complex.mul_re, h']
  · exact .inl (by norm_num [nodeCircleRescale, Complex.add_im, Complex.mul_im, h])

/-- The C node circle misses the punctures in the bundle fiber (X l.507–509, 735–736). -/
theorem cNodeCircle_notMem (t : I) : cNodeCircle t ∉ punctures :=
  path_trans_mem (S := puncturesᶜ) _ _
    (fun s ↦ fiberDoubleSlit_neg_one_one_notMem _ (nodeCircle_left_mem s))
    (fun s ↦ fiberRightSlit_three_notMem _ (nodeCircle_right_mem s)) t

/-- The upper approach from the Artin basepoint to the stationary C node
(X l.734–736). -/
noncomputable def cNodeCircleTail : Path fiberBase cNodeCircleTop :=
  Path.segment fiberBase cNodeCircleTop

/-- The approach to the C node stays above the rotating disk (X l.734–736). -/
theorem cNodeCircleTail_im (t : I) : 9 / 4 ≤ (cNodeCircleTail t).im := by
  change 9 / 4 ≤ (Path.segment fiberBase cNodeCircleTop t).im
  rw [segment_im]
  norm_num [fiberBase, cNodeCircleTop, nodeCircleRescale, meridianTop, Complex.mul_im]
  linarith [t.property.2]

private theorem cNodeCircleTail_im_pos (t : I) : 0 < (cNodeCircleTail t).im :=
  (by norm_num : (0 : ℝ) < 9 / 4).trans_le (cNodeCircleTail_im t)

/-- The upper approach to the C node misses all punctures (X l.734–736). -/
theorem cNodeCircleTail_notMem (t : I) : cNodeCircleTail t ∉ punctures :=
  notMem_punctures_of_im_pos (cNodeCircleTail_im_pos t)

private theorem cNodeCircleBottom_im : cNodeCircleBottom.im < 0 := by
  norm_num [cNodeCircleBottom, nodeCircleRescale, meridianBottom, Complex.mul_im]

private noncomputable def cNodeAcrossLeft :=
  fiberAcross cNodeCircleTail cNodeCircleLeft cNodeCircleTail_im_pos
    (fun t ↦ fiberDoubleSlit_neg_one_one_notMem _ (nodeCircle_left_mem t)) cNodeCircleBottom_im

private noncomputable def cNodeAcrossRight :=
  fiberAcross cNodeCircleTail cNodeCircleRight.symm cNodeCircleTail_im_pos
    (fun t ↦ fiberRightSlit_three_notMem _ (nodeCircle_right_mem (unitInterval.symm t)))
    cNodeCircleBottom_im

private theorem cNodeAcrossLeft_homotopic :
    cNodeAcrossLeft.Homotopic (acrossLeft 1 (.inr (.inl rfl))) :=
  fiberAcross_homotopic (starConvex_fiberDoubleSlit (a := -1) (b := 1) (by norm_num))
    (fun _ h ↦ .inl h) fiberDoubleSlit_neg_one_one_notMem _ _ _ _ cNodeCircleTail_im_pos
    nodeCircle_left_mem cNodeCircleBottom_im (meridianTail_im_pos 1)
    meridianLeftQ_mem_doubleSlit (meridianBottom_im 1)

private theorem cNodeAcrossRight_homotopic :
    cNodeAcrossRight.Homotopic (acrossRight 3 (.inr (.inr rfl))) :=
  fiberAcross_homotopic (starConvex_fiberRightSlit 3) (fun _ h ↦ .inl h)
    fiberRightSlit_three_notMem _ _ _ _ cNodeCircleTail_im_pos
    (fun t ↦ nodeCircle_right_mem (unitInterval.symm t)) cNodeCircleBottom_im
    (meridianTail_im_pos 3)
    (fun t ↦ meridianRightY_mem_rightSlit3 (unitInterval.symm t)) (meridianBottom_im 3)

/-- The positively oriented stationary node circle gives the marked word `q y`
with its upper Artin basing (X l.734–743). -/
theorem cNodeCircle_basing :
    (basedLoop (fibA cNodeCircleTail cNodeCircleTail_notMem wUL_mem)
      (fibA cNodeCircle cNodeCircle_notMem wUL_mem)).Homotopic (bundleQ.trans bundleY) := by
  have h := fiberAcross_cancel cNodeCircleTail cNodeCircleLeft cNodeCircleRight
    cNodeCircleTail_im_pos (fun t ↦ fiberDoubleSlit_neg_one_one_notMem _ (nodeCircle_left_mem t))
    (fun t ↦ fiberRightSlit_three_notMem _ (nodeCircle_right_mem t)) cNodeCircleBottom_im
  refine h.symm.trans (?_ : (cNodeAcrossLeft.trans cNodeAcrossRight.symm).Homotopic _)
  refine Path.Homotopic.trans ?_ ((bundleAcross_meridian 1 (.inr (.inl rfl))).hcomp
    (bundleAcross_meridian 3 (.inr (.inr rfl))))
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.eq.mpr cNodeAcrossLeft_homotopic,
    Path.Homotopic.Quotient.eq.mpr acrossQY_homotopic,
    Path.Homotopic.Quotient.eq.mpr cNodeAcrossRight_homotopic, quotient_symm_trans_cancel]

end ExoticS4.KnotBar

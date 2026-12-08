import ExoticS4.Paper.Manifold.FourPlatCrossingLocalMeridians

/-!
# Original access paths to the positive strand meridians

These first-quadrant radial paths remain outside the actual crossing
circle. When the two radii are on one fixed side of the supporting
annulus the whole path is fixed pointwise by the angular untwisting.
-/

open TauCeti Set Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def accessR (r x : ℝ) (t : I) := (1-t.val)*r+t.val*x

private def accessAngle (t : I) := Real.pi/2*(1-t.val)

/-- A positive first-quadrant path with interpolating radius, from the imaginary ray to the real ray. -/
def outsideAccessCoord (r x : ℝ) (t : I) : ℂ :=
  (accessR r x t : ℂ) * (Circle.exp (accessAngle t) : ℂ)

theorem outsideAccessCoord_zero (r x : ℝ) : outsideAccessCoord r x 0 = (r : ℂ) * Complex.I := by
  have he : (Circle.exp (Real.pi/2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp
  simp [outsideAccessCoord,accessR,accessAngle,he]

theorem outsideAccessCoord_one (r x : ℝ) : outsideAccessCoord r x 1 = (x : ℂ) := by
  simp [outsideAccessCoord,accessR,accessAngle]

private theorem accessR_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (t : I) :
    0 < accessR r x t := by
  rcases t.property.1.eq_or_lt with he | hp
  · simp [accessR,he.symm,hr]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hr.le) (mul_pos hp hx)

private theorem accessR_le {r x R : ℝ} (hr : r ≤ R) (hx : x ≤ R) (t : I) :
    accessR r x t ≤ R := by
  have ha := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr t.property.2)
  have hc := mul_le_mul_of_nonneg_left hx t.property.1
  unfold accessR
  linarith

private theorem le_accessR {r x R : ℝ} (hr : R ≤ r) (hx : R ≤ x) (t : I) :
    R ≤ accessR r x t := by
  have ha := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr t.property.2)
  have hc := mul_le_mul_of_nonneg_left hx t.property.1
  unfold accessR
  linarith

private theorem accessAngle_mem (t : I) : accessAngle t ∈ Icc 0 (Real.pi/2) := by
  have hpi := Real.pi_pos
  unfold accessAngle
  constructor <;> nlinarith [t.property.1,t.property.2]

private theorem outsideAccessCoord_normSq (r x : ℝ) (t : I) :
    normSq (outsideAccessCoord r x t) = accessR r x t ^ 2 := by
  rw [outsideAccessCoord,Complex.normSq_mul,Circle.normSq_coe,mul_one,Complex.normSq_ofReal,pow_two]

private theorem outsideAccessCoord_re (r x : ℝ) (t : I) :
    (outsideAccessCoord r x t).re = accessR r x t * Real.cos (accessAngle t) := by
  rw [outsideAccessCoord,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,zero_mul,mul_zero,add_zero,sub_zero]

private theorem outsideAccessCoord_im (r x : ℝ) (t : I) :
    (outsideAccessCoord r x t).im = accessR r x t * Real.sin (accessAngle t) := by
  rw [outsideAccessCoord,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero]

/-- The path is entirely in the original outside component, with positive imaginary coordinate
except at its real endpoint. -/
theorem outsideAccessCoord_outside {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (t : I) :
    1 < ‖outsideAccessCoord r x t + 1‖ := by
  have hp := accessR_pos hr hx t
  have hc : 0 ≤ Real.cos (accessAngle t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(accessAngle_mem t).1,Real.pi_pos],(accessAngle_mem t).2⟩
  have hre : 0 ≤ (outsideAccessCoord r x t).re := by
    rw [outsideAccessCoord_re]
    exact mul_nonneg hp.le hc
  apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hw : (outsideAccessCoord r x t).re ^ 2 + (outsideAccessCoord r x t).im ^ 2 =
      accessR r x t ^ 2 := by
    rw [← outsideAccessCoord_normSq,Complex.normSq_apply]
    ring
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero]
  nlinarith [sq_pos_of_pos hp]

theorem outsideAccessCoord_im_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) {t : I}
    (ht : t ≠ 1) : 0 < (outsideAccessCoord r x t).im := by
  rw [outsideAccessCoord_im]
  have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ ht (Subtype.ext he))
  have hs : accessAngle t ∈ Ioo 0 Real.pi :=
    ⟨mul_pos (half_pos Real.pi_pos) (sub_pos.mpr ht'),
      (accessAngle_mem t).2.trans_lt (by linarith [Real.pi_pos])⟩
  exact mul_pos (accessR_pos hr hx t) (Real.sin_pos_of_mem_Ioo hs)

/-- If both radii lie within the fixed inner disk, the path is fixed by untwisting. -/
theorem outsideAccessCoord_fixed_inner (h : Height) {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hr' : r^2 ≤ h.val/2+3/8)
    (hx' : x^2 ≤ h.val/2+3/8) (t : I) :
    planarize (outsideAccessCoord r x t,h.val) = (outsideAccessCoord r x t,h.val) := by
  apply planarize_slice_fixed _ _ (Or.inl ?_)
  rw [outsideAccessCoord_normSq]
  have hR : 0 ≤ h.val/2+3/8 := (sq_nonneg r).trans hr'
  have he := Real.sq_sqrt hR
  have hrR : r ≤ Real.sqrt (h.val/2+3/8) :=
    (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).1 (by simpa only [he] using hr')
  have hxR : x ≤ Real.sqrt (h.val/2+3/8) :=
    (sq_le_sq₀ hx.le (Real.sqrt_nonneg _)).1 (by simpa only [he] using hx')
  rw [← he]
  exact (sq_le_sq₀ (accessR_pos hr hx t).le (Real.sqrt_nonneg _)).2 (accessR_le hrR hxR t)

/-- If both radii lie beyond the fixed outer edge, the path is fixed by untwisting. -/
theorem outsideAccessCoord_fixed_outer (h : Height) {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hr' : h.val/2+7/16 ≤ r^2)
    (hx' : h.val/2+7/16 ≤ x^2) (t : I) :
    planarize (outsideAccessCoord r x t,h.val) = (outsideAccessCoord r x t,h.val) := by
  apply planarize_slice_fixed _ _ (Or.inr ?_)
  rw [outsideAccessCoord_normSq]
  have hR : 0 ≤ h.val/2+7/16 := by linarith [h.property.1]
  have he := Real.sq_sqrt hR
  have hrR : Real.sqrt (h.val/2+7/16) ≤ r :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).1 (by simpa only [he] using hr')
  have hxR : Real.sqrt (h.val/2+7/16) ≤ x :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hx.le).1 (by simpa only [he] using hx')
  rw [← he]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (accessR_pos hr hx t).le).2 (le_accessR hrR hxR t)

private theorem outsideAccess_mem_slice (h : Height) {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hp : (x : ℂ) ∉ strandSlice h.val) (t : I) :
    outsideAccessCoord r x t ∈ (strandSlice h.val)ᶜ := by
  by_cases ht : t = 1
  · subst t
    rwa [outsideAccessCoord_one]
  · intro hm
    have him : (outsideAccessCoord r x t).im = 0 := by
      rw [strandSlice_eq h] at hm
      rcases hm with he | he | he | he <;> rw [he] <;> simp
    exact (outsideAccessCoord_im_pos hr hx ht).ne' him

/-- The explicit first-quadrant access path in the actual punctured horizontal slice. -/
def outsideAccess (h : Height) {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hp : (x : ℂ) ∉ strandSlice h.val) :
    Path ⟨(r : ℂ)*Complex.I,outsideAccessCoord_zero r x ▸ outsideAccess_mem_slice h hr hx hp 0⟩
      (⟨(x : ℂ),hp⟩ : Slice h) where
  toFun t := ⟨outsideAccessCoord r x t,outsideAccess_mem_slice h hr hx hp t⟩
  continuous_toFun := by
    have he : Continuous (fun t : I ↦ (Circle.exp (accessAngle t) : ℂ)) :=
      continuous_subtypeVal.comp ((by fun_prop : Continuous Circle.exp).comp
        (by unfold accessAngle; fun_prop))
    have hc : Continuous (fun t : I ↦ (accessR r x t : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold accessR; fun_prop)
    exact (hc.mul he).subtype_mk _
  source' := Subtype.ext (outsideAccessCoord_zero r x)
  target' := Subtype.ext (outsideAccessCoord_one r x)

/-- The placed point on the positive imaginary ray at a specified positive radius. -/
def outsideRayBase (h : Height) (r : ℝ) (hr : 0 < r) : Slice h :=
  ⟨(r : ℂ)*Complex.I,by
    intro hs
    have him : ((r : ℂ)*Complex.I).im = 0 := by
      rw [strandSlice_eq h] at hs
      rcases hs with he | he | he | he <;> rw [he] <;> simp
    have he : r = 0 := by simpa using him
    exact hr.ne' he⟩

/-- An original outside meridian and its access from the imaginary ray, fixed by untwisting. -/
structure OutsideMeridianAccess (h : Height) (i : Fin 4) (r : ℝ) (hr : 0 < r) where
  /-- The actual small disk of the selected meridian. -/
  meridianBall : StrandMeridianBall h i
  small : meridianBall.radius < min (inner h) (outer h - inner h)
  /-- The meridian whisker in the original punctured plane. -/
  whisker : Path (outsideRayBase h r hr) (meridianBall.meridian 1)
  outside : ∀ t, 1 < ‖(whisker t).val + 1‖
  fixed : ∀ t, planarize ((whisker t).val,h.val) = ((whisker t).val,h.val)
  upper : ∀ t, 0 ≤ (whisker t).val.im

private def outsideMeridianAccess_of_radius (h : Height) {i : Fin 4} (r : ℝ) (hr : 0 < r)
    (B : StrandMeridianBall h i) (hsmall : B.radius < min (inner h) (outer h - inner h))
    (x : ℝ) (hx : 0 < x)
    (he : (x : ℂ) = (B.meridian 1).val)
    (hfix : ∀ t, planarize (outsideAccessCoord r x t,h.val) = (outsideAccessCoord r x t,h.val)) :
    OutsideMeridianAccess h i r hr := by
  have hp : (x : ℂ) ∉ strandSlice h.val := he.symm ▸ (B.meridian 1).property
  let p := (outsideAccess h hr hx hp).cast rfl (Subtype.ext he.symm)
  refine ⟨B,hsmall,p,fun t ↦ outsideAccessCoord_outside hr hx t,hfix,?_⟩
  intro t
  change 0 ≤ (outsideAccessCoord r x t).im
  by_cases ht : t = 1
  · subst t
    rw [outsideAccessCoord_one,Complex.ofReal_im]
  · exact (outsideAccessCoord_im_pos hr hx ht).le

/-- From the imaginary point on the inner annular edge, access a sufficiently small
physical meridian of the positive inner puncture through the fixed disk. -/
theorem exists_outsideInnerMeridianAccess (h : Height) :
    Nonempty (OutsideMeridianAccess h 2 (Real.sqrt (h.val/2+3/8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1]))) := by
  let R := Real.sqrt (h.val/2+3/8)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith [h.property.1])
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have hsq : R^2 = h.val/2+3/8 := Real.sq_sqrt (by linarith [h.property.1])
  have hir : inner h < R := (sq_lt_sq₀ hi.le hR.le).1 (by rw [hsq]; exact inner_sq_lt_fixedDisk h)
  have hw : 0 < min (inner h) (outer h-inner h) := lt_min hi (sub_pos.mpr hio)
  obtain ⟨B,hB⟩ := exists_strandMeridianBall h 2
    (min (R-inner h) (min (inner h) (outer h-inner h))) (lt_min (sub_pos.mpr hir) hw)
  have hB' := hB.trans_le (min_le_left (R-inner h) (min (inner h) (outer h-inner h)))
  have hsmall := hB.trans_le (min_le_right (R-inner h) (min (inner h) (outer h-inner h)))
  let x := inner h + B.radius/2
  have hx : 0 < x := by dsimp [x]; linarith [B.radius_pos]
  have hxr : x ≤ R := by dsimp [x]; linarith [B.radius_pos,hB']
  have he : (x : ℂ) = (B.meridian 1).val := by
    change (↑(inner h+B.radius/2) : ℂ) = slicePuncture h 2 + (B.radius/2 : ℝ) * (1 : ℂ)
    simp [slicePuncture]
  exact ⟨outsideMeridianAccess_of_radius h R hR B hsmall x hx he fun t ↦
    outsideAccessCoord_fixed_inner h hR hx hsq.le
      (hsq ▸ (sq_le_sq₀ hx.le hR.le).2 hxr) t⟩

/-- From the imaginary point on the outer annular edge, access a small
physical meridian of the positive outer puncture through the fixed exterior. -/
theorem exists_outsideOuterMeridianAccess (h : Height) :
    Nonempty (OutsideMeridianAccess h 3 (Real.sqrt (h.val/2+7/16))
      (Real.sqrt_pos.mpr (by linarith [h.property.1]))) := by
  let R := Real.sqrt (h.val/2+7/16)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith [h.property.1])
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have ho := hi.trans hio
  have hsq : R^2 = h.val/2+7/16 := Real.sq_sqrt (by linarith [h.property.1])
  have hor : R < outer h := (sq_lt_sq₀ hR.le ho.le).1 (by rw [hsq]; exact fixedAnnulus_lt_outer_sq h)
  obtain ⟨B,hsmall⟩ := exists_strandMeridianBall h 3 (min (inner h) (outer h-inner h))
    (lt_min hi (sub_pos.mpr hio))
  let x := outer h + B.radius/2
  have hx : 0 < x := by dsimp [x]; linarith [B.radius_pos]
  have hxr : R ≤ x := by dsimp [x]; linarith [B.radius_pos]
  have he : (x : ℂ) = (B.meridian 1).val := by
    change (↑(outer h+B.radius/2) : ℂ) = slicePuncture h 3 + (B.radius/2 : ℝ) * (1 : ℂ)
    simp [slicePuncture]
  exact ⟨outsideMeridianAccess_of_radius h R hR B hsmall x hx he fun t ↦
    outsideAccessCoord_fixed_outer h hR hx hsq.ge
      (hsq ▸ (sq_le_sq₀ hR.le hx.le).2 hxr) t⟩

namespace OutsideMeridianAccess

variable {h : Height} {i : Fin 4} {r : ℝ} {hr : 0 < r}

/-- The whole access belongs to the positive transverse piece in the round half. -/
theorem roundWhisker_mem (A : OutsideMeridianAccess h i r hr) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    roundSliceLevel b h hh (A.whisker t) ∈ roundCover b true := by
  let q := roundSliceLevel b h hh (A.whisker t)
  have he : q.val.1 = (A.whisker t).val.im := rfl
  change 0 < q.val.1 + roundGap q.val.2
  have hp : 0 ≤ q.val.1 := he ▸ A.upper t
  by_cases hz : q.val.1 = 0
  · have hn := q.property.2.resolve_left (by simp [hz])
    exact add_pos_of_nonneg_of_pos hp (abs_pos.mpr (sub_ne_zero.mpr hn))
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp (fun hn ↦ hz hn.symm)) (abs_nonneg _)

/-- The native access is carried pointwise to this path in the round half. -/
theorem roundWhisker_native (A : OutsideMeridianAccess h i r hr) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    heightHalfRound b (nativeSliceInclusion b h hh (A.whisker t)) =
      roundSliceLevel b h hh (A.whisker t) := by
  rw [heightHalfRound_nativeSliceInclusion]
  have hw : slicePlanarAuto h (A.whisker t) = A.whisker t := by
    apply Subtype.ext
    change slicePlanarHomeo h.val (A.whisker t).val = (A.whisker t).val
    rw [slicePlanarHomeo_apply,A.fixed t]
  rw [hw]

end OutsideMeridianAccess

private theorem norm_add_one_imaginary (r : ℝ) (hr : 0 < r) :
    1 < ‖(r : ℂ)*Complex.I+1‖ := by
  apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,mul_zero,
    mul_one,sub_zero,add_zero,zero_add]
  nlinarith [sq_pos_of_pos hr]

private abbrev outerEdge (h : Height) := Real.sqrt (h.val/2+7/16)
private abbrev innerEdge (h : Height) := Real.sqrt (h.val/2+3/8)

private theorem outerEdge_pos (h : Height) : 0 < outerEdge h :=
  Real.sqrt_pos.mpr (by linarith [h.property.1])

private theorem innerEdge_pos (h : Height) : 0 < innerEdge h :=
  Real.sqrt_pos.mpr (by linarith [h.property.1])

/-- The actual supporting annulus's straight radial access joins its outer and inner
edge along the positive imaginary ray, inside the original outside overlap. -/
def outsideAnnularSpoke (h : Height) :
    Path (outsideRayBase h (outerEdge h) (outerEdge_pos h))
      (outsideRayBase h (innerEdge h) (innerEdge_pos h)) where
  toFun t := outsideRayBase h (Real.sqrt (sliceAnnulusRadiusSq h t))
    (Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h t))
  continuous_toFun := by
    have hc : Continuous (sliceAnnulusRadiusSq h) := by unfold sliceAnnulusRadiusSq; fun_prop
    exact (((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).mul
      continuous_const).subtype_mk _)
  source' := by
    apply Subtype.ext
    have he : sliceAnnulusRadiusSq h 0 = h.val/2+7/16 := by
      unfold sliceAnnulusRadiusSq
      change h.val/2+7/16-0/16 = _
      ring
    change (↑(Real.sqrt (sliceAnnulusRadiusSq h 0)) : ℂ)*Complex.I = _
    rw [he]
    rfl
  target' := by
    apply Subtype.ext
    have he : sliceAnnulusRadiusSq h 1 = h.val/2+3/8 := by
      unfold sliceAnnulusRadiusSq
      change h.val/2+7/16-1/16 = _
      ring
    change (↑(Real.sqrt (sliceAnnulusRadiusSq h 1)) : ℂ)*Complex.I = _
    rw [he]
    rfl

theorem outsideAnnularSpoke_outside (h : Height) (t : I) :
    1 < ‖(outsideAnnularSpoke h t).val+1‖ :=
  norm_add_one_imaginary _ (Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h t))

/-- The two positive punctures have physical meridian whiskers from the same
original point on the outside of the crossing circle. -/
theorem exists_outsideCommonMeridianWhiskers (h : Height) :
    ∃ (A : OutsideMeridianAccess h 2 (innerEdge h) (innerEdge_pos h))
      (B : OutsideMeridianAccess h 3 (outerEdge h) (outerEdge_pos h)),
        (∀ t, 1 < ‖(((outsideAnnularSpoke h).trans A.whisker) t).val+1‖) ∧
        ∀ t, 1 < ‖(B.whisker t).val+1‖ := by
  obtain ⟨A⟩ := exists_outsideInnerMeridianAccess h
  obtain ⟨B⟩ := exists_outsideOuterMeridianAccess h
  refine ⟨A,B,fun t ↦ ?_,B.outside⟩
  rw [Path.trans_apply]
  split
  · exact outsideAnnularSpoke_outside h _
  · exact A.outside _

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

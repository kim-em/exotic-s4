import ExoticS4.Paper.Manifold.FourPlatCrossingLocalMeridians
import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapGroups

/-!
# Physical positive-strand meridians in the normalized outside plane

Interpolating the radial distance from the crossing-disk center to the normalized
exterior radius preserves the direction and is injective at each time. This
identifies the orientation of a local physical meridian with its winding in the
normalized plane (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private abbrev ExteriorPlane := {w : ℂ // 1 < ‖w + 1‖}

private def exteriorRadius (h : Height) (r : ℝ) : ℝ :=
  Real.exp ((Real.log (r - 1) - Real.log (inner h)) /
    (Real.log (outer h) - Real.log (inner h)))

private theorem exteriorRadius_strictMonoOn (h : Height) :
    StrictMonoOn (exteriorRadius h) (Ioi 1) := by
  intro r hr R hR hlt
  have hd : 0 < Real.log (outer h) - Real.log (inner h) :=
    sub_pos.mpr (Real.log_lt_log (inner_outer_bounds h).1 (inner_outer_bounds h).2.1)
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
    (sub_lt_sub_right (Real.log_lt_log (sub_pos.mpr hr) (sub_lt_sub_right hlt 1)) _) hd)

private def exteriorDirection (w : ExteriorPlane) : Circle :=
  ⟨‖w.val + 1‖⁻¹ • (w.val + 1),
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm
      (norm_pos_iff.mp (zero_lt_one.trans w.property)))⟩

private theorem exteriorDirection_rescale (w : ExteriorPlane) :
    ‖w.val + 1‖ • ((exteriorDirection w : Circle) : ℂ) = w.val + 1 := by
  change ‖w.val + 1‖ • (‖w.val + 1‖⁻¹ • (w.val + 1)) = _
  rw [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans w.property).ne', one_smul]

private def interpolatingRadius (h : Height) (s : I) (r : ℝ) : ℝ :=
  (1 - s.val) * r + s.val * exteriorRadius h r

private theorem interpolatingRadius_pos (h : Height) (s : I) {r : ℝ} (hr : 1 < r) :
    0 < interpolatingRadius h s r := by
  unfold interpolatingRadius
  rcases s.property.1.eq_or_lt with hs | hs
  · rw [← hs]
    simpa using zero_lt_one.trans hr
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.property.2)
      (zero_lt_one.trans hr).le) (mul_pos hs (Real.exp_pos _))

private theorem interpolatingRadius_strictMonoOn (h : Height) (s : I) :
    StrictMonoOn (interpolatingRadius h s) (Ioi 1) := by
  intro r hr R hR hlt
  unfold interpolatingRadius
  rcases s.property.1.eq_or_lt with hs | hs
  · rw [← hs]
    simpa using hlt
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr s.property.2))
      (mul_lt_mul_of_pos_left (exteriorRadius_strictMonoOn h hr hR hlt) hs)

private def exteriorRadialInterpolation (h : Height) (s : I) (w : ExteriorPlane) : ℂ :=
  interpolatingRadius h s ‖w.val + 1‖ • (exteriorDirection w : ℂ)

private theorem exteriorRadialInterpolation_zero (h : Height) (w : ExteriorPlane) :
    exteriorRadialInterpolation h 0 w = w.val + 1 := by
  simpa [exteriorRadialInterpolation, interpolatingRadius] using exteriorDirection_rescale w

private theorem exteriorRadialInterpolation_one (h : Height) (w : ExteriorPlane) :
    exteriorRadialInterpolation h 1 w =
      exteriorRadius h ‖w.val + 1‖ • (exteriorDirection w : ℂ) := by
  simp [exteriorRadialInterpolation, interpolatingRadius]

private theorem exteriorRadialInterpolation_injective (h : Height) (s : I) :
    Function.Injective (exteriorRadialInterpolation h s) := by
  intro w z e
  have hnorm (x : ExteriorPlane) :
      ‖exteriorRadialInterpolation h s x‖ = interpolatingRadius h s ‖x.val + 1‖ := by
    rw [exteriorRadialInterpolation, norm_smul, Real.norm_of_nonneg
      (interpolatingRadius_pos h s x.property).le, Circle.norm_coe, mul_one]
  have hrad : ‖w.val + 1‖ = ‖z.val + 1‖ :=
    (interpolatingRadius_strictMonoOn h s).injOn
      (show ‖w.val + 1‖ ∈ Ioi (1 : ℝ) from w.property)
      (show ‖z.val + 1‖ ∈ Ioi (1 : ℝ) from z.property)
      (by simpa only [hnorm] using congrArg norm e)
  have hdir : (exteriorDirection w : ℂ) = (exteriorDirection z : ℂ) := by
    apply smul_right_injective ℂ (interpolatingRadius_pos h s z.property).ne'
    simpa only [exteriorRadialInterpolation, hrad] using e
  apply Subtype.ext
  exact add_right_cancel (by
    rw [← exteriorDirection_rescale w, ← exteriorDirection_rescale z, hrad, hdir])

private theorem exteriorRadialInterpolation_continuous (h : Height) :
    Continuous (fun sw : I × ExteriorPlane => exteriorRadialInterpolation h sw.1 sw.2) := by
  let w (sw : I × ExteriorPlane) := sw.2.val + 1
  have hw : Continuous w := (continuous_subtypeVal.comp continuous_snd).add continuous_const
  have hr : Continuous (fun sw => ‖w sw‖) := hw.norm
  have hs : Continuous (fun sw : I × ExteriorPlane => sw.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hlog : Continuous (fun sw => Real.log (‖w sw‖ - 1)) :=
    (hr.sub continuous_const).log (fun sw => (sub_pos.mpr sw.2.property).ne')
  have hf : Continuous (fun sw => exteriorRadius h ‖w sw‖) := by
    unfold exteriorRadius
    exact Real.continuous_exp.comp ((hlog.sub continuous_const).div_const _)
  exact (((continuous_const.sub hs).mul hr).add (hs.mul hf)).smul
    ((hr.inv₀ (fun sw => (zero_lt_one.trans sw.2.property).ne')).smul hw)

private def toExteriorPlane (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) : ExteriorPlane :=
  ⟨x.val.val.1, by
    simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le]
      using x.property.2⟩

private theorem outsidePlaneCoordinate_eq_interpolation (x : Side ((closedBall (-1 : ℂ) 1)ᶜ))
    (h : Height) (hh : x.val.val.2 = h.val) :
    outsidePlaneCoordinate x = exteriorRadialInterpolation h 1 (toExteriorPlane x) := by
  let w := toExteriorPlane x
  have hheight : (outsideProduct.symm x).1 = h := by
    apply Subtype.ext
    rw [← outsideProduct_height (outsideProduct.symm x), Homeomorph.apply_symm_apply, hh]
  have hr : 0 < ‖w.val + 1‖ - 1 := sub_pos.mpr w.property
  have hc : x.val.val.1 = (1 + (‖w.val + 1‖ - 1)) • (exteriorDirection w : ℂ) - 1 := by
    rw [show 1 + (‖w.val + 1‖ - 1) = ‖w.val + 1‖ by ring, exteriorDirection_rescale,
      add_sub_cancel_right]
    rfl
  have H := outsideProduct_symm_radial x hr (exteriorDirection w) hc
  dsimp only at H
  rw [hheight] at H
  rw [outsidePlaneCoordinate_apply, H, exteriorRadialInterpolation_one]
  rfl

/-- The normalized exterior coordinate map preserves the closed upper half-plane
(X, lines 947–955 and 1034–1039). -/
theorem outsidePlaneCoordinate_im_nonneg_iff (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) :
    0 ≤ (outsidePlaneCoordinate x).im ↔ 0 ≤ x.val.val.1.im := by
  let h := (outsideProduct.symm x).1
  have hh : x.val.val.2 = h.val := by
    change x.val.val.2 = (outsideProduct.symm x).1.val
    rw [← outsideProduct_height (outsideProduct.symm x), Homeomorph.apply_symm_apply]
  rw [outsidePlaneCoordinate_eq_interpolation x h hh, exteriorRadialInterpolation_one]
  let w := toExteriorPlane x
  change 0 ≤ (exteriorRadius h ‖w.val + 1‖ • (‖w.val + 1‖⁻¹ • (w.val + 1))).im ↔ _
  simp only [Complex.smul_im, Complex.add_im, Complex.one_im, add_zero, smul_eq_mul]
  rw [mul_nonneg_iff_of_pos_left (show 0 < exteriorRadius h _ from Real.exp_pos _),
    mul_nonneg_iff_of_pos_left (inv_pos.mpr (zero_lt_one.trans w.property))]
  rfl

/-- The normalized point of the positive inner strand is `1`, and the normalized point of
the positive outer strand is `exp 1` (X, lines 947–955 and 1034–1039). -/
def outsideStrandNormalizedPuncture (i : Fin 4) : ℂ :=
  if i = 2 then 1 else (Real.exp 1 : ℝ)

/-- The right-factor coordinate map on the normalized exterior
(X, lines 947–955 and 1034–1039). -/
def outsideRightCoordinate (z : ℂ) : ℂ := ⟨Real.log z.re, z.im⟩

/-- In the right-factor coordinate the two positive-strand points are `0` and `1`
(X, lines 947–955 and 1034–1039). -/
def outsideStrandRightPuncture (i : Fin 4) : ℂ :=
  if i = 2 then 0 else 1

private theorem normalizedPuncture_re_ge_one (i : Fin 4) :
    1 ≤ (outsideStrandNormalizedPuncture i).re := by
  unfold outsideStrandNormalizedPuncture
  split_ifs
  · simp
  · rw [Complex.ofReal_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)

private theorem outsideRightCoordinate_puncture (i : Fin 4) :
    outsideRightCoordinate (outsideStrandNormalizedPuncture i) = outsideStrandRightPuncture i := by
  by_cases hi : i = 2
  · rw [outsideStrandNormalizedPuncture, ite_eq_left hi, outsideStrandRightPuncture, ite_eq_left hi]
    apply Complex.ext <;>
      simp only [outsideRightCoordinate, Complex.one_re, Complex.one_im, Complex.zero_re,
        Complex.zero_im, Real.log_one]
  · rw [outsideStrandNormalizedPuncture, ite_eq_right hi, outsideStrandRightPuncture,
      ite_eq_right hi]
    apply Complex.ext <;>
      simp only [outsideRightCoordinate, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im, Real.log_exp]

private theorem punctureOutside (h : Height) (i : Fin 4) (hi : 2 ≤ i.val) :
    1 < ‖slicePuncture h i + 1‖ := by
  have hs := slicePuncture_mem_side h i
  rwa [originalPunctureSide, ite_eq_right (not_lt.mpr hi), mem_compl_iff, mem_closedBall,
    dist_eq_norm, sub_neg_eq_add, not_le] at hs

private def punctureExterior (h : Height) (i : Fin 4) (hi : 2 ≤ i.val) : ExteriorPlane :=
  ⟨slicePuncture h i, punctureOutside h i hi⟩

private theorem exteriorRadialInterpolation_one_real (h : Height) (w : ExteriorPlane) (r : ℝ)
    (hr : 0 < r) (hw : w.val = (r : ℂ)) :
    exteriorRadialInterpolation h 1 w = (exteriorRadius h (r + 1) : ℂ) := by
  have hp : 0 < r + 1 := by linarith
  have hv : w.val + 1 = ((r + 1 : ℝ) : ℂ) := by simp [hw]
  have hn : ‖w.val + 1‖ = r + 1 := by rw [hv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hdir : (exteriorDirection w : ℂ) = 1 := by
    change ‖w.val + 1‖⁻¹ • (w.val + 1) = _
    rw [hn, hv, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  rw [exteriorRadialInterpolation_one, hn, hdir, Complex.real_smul, mul_one]

private theorem puncture_interpolation_one (h : Height) (i : Fin 4) (hi : 2 ≤ i.val) :
    exteriorRadialInterpolation h 1 (punctureExterior h i hi) =
      outsideStrandNormalizedPuncture i := by
  obtain ⟨hinner, hio, _⟩ := inner_outer_bounds h
  have hd : Real.log (outer h) - Real.log (inner h) ≠ 0 :=
    (sub_pos.mpr (Real.log_lt_log hinner hio)).ne'
  fin_cases i
  · norm_num at hi
  · norm_num at hi
  · rw [exteriorRadialInterpolation_one_real h _ (inner h) hinner (by simp [punctureExterior,
      slicePuncture])]
    simp [exteriorRadius, outsideStrandNormalizedPuncture]
  · rw [exteriorRadialInterpolation_one_real h _ (outer h) (hinner.trans hio)
      (by simp [punctureExterior, slicePuncture])]
    simp [exteriorRadius, outsideStrandNormalizedPuncture, hd]

/-- Given a local meridian ball `B` around a positive strand (`2 ≤ i.val`) at height `h`,
the physical counterclockwise meridian takes values in the original outside overlap
(X, lines 947–955 and 1034–1039). -/
def outsideStrandMeridian {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hi : 2 ≤ i.val) : C(Circle, Side ((closedBall (-1 : ℂ) 1)ᶜ)) where
  toFun z := by
    let w := B.meridian z
    have hw : w.val ∈ (closedBall (-1 : ℂ) 1)ᶜ := by
      simpa only [originalPunctureSide, ite_eq_right (not_lt.mpr hi)] using B.meridian_in_side z
    have hn : 1 < ‖w.val + 1‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le] using hw
    have hp : (w.val, h.val) ∈ ChartLinkComplement := by
      rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact w.property ⟨a, ha⟩
      · have he := congrArg Prod.fst ha
        change (a : ℂ) - 1 = w.val at he
        exact hn.ne' (by rw [← he, sub_add_cancel, Circle.norm_coe])
    refine ⟨⟨(w.val, h.val), hp⟩, ⟨⟨?_, hn.ne'⟩, hw⟩⟩
    change |h.val| < 1 / 12
    exact abs_lt.mpr ⟨by linarith [h.property.1], h.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtypeVal.comp B.meridian.continuous).prodMk continuous_const

private def exteriorMeridian {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hi : 2 ≤ i.val) : C(Circle, ExteriorPlane) where
  toFun z := toExteriorPlane (outsideStrandMeridian B hi z)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_fst.comp (continuous_subtypeVal.comp
      (continuous_subtypeVal.comp (outsideStrandMeridian B hi).continuous))

private theorem exteriorMeridian_ne_puncture {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (hi : 2 ≤ i.val) (z : Circle) :
    exteriorMeridian B hi z ≠ punctureExterior h i hi := by
  intro he
  have hv := congrArg Subtype.val he
  change slicePuncture h i + (B.radius / 2 : ℝ) * (z : ℂ) = slicePuncture h i at hv
  have hz : (B.radius / 2 : ℝ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos B.radius_pos).ne') (Circle.coe_ne_zero z)
  exact hz (add_left_cancel (hv.trans (add_zero _).symm))

private theorem normalizedMeridian_eq {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (hi : 2 ≤ i.val) (z : Circle) :
    outsidePlaneCoordinate (outsideStrandMeridian B hi z) =
      exteriorRadialInterpolation h 1 (exteriorMeridian B hi z) :=
  outsidePlaneCoordinate_eq_interpolation _ _ rfl

private def normalizedMeridian {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (hi : 2 ≤ i.val) :
    C(Circle, ↥((univ : Set ℂ) \ {outsideStrandNormalizedPuncture i})) where
  toFun z := ⟨outsidePlaneCoordinate (outsideStrandMeridian B hi z), mem_univ _, by
    rw [normalizedMeridian_eq, ← puncture_interpolation_one h i hi]
    exact fun e => exteriorMeridian_ne_puncture B hi z
      (exteriorRadialInterpolation_injective h 1 e)⟩
  continuous_toFun := (outsidePlaneCoordinate.continuous.comp
    (outsideStrandMeridian B hi).continuous).subtype_mk _

private def meridianDirectionLoop {c : ℂ}
    (q : C(Circle, ↥((univ : Set ℂ) \ {c}))) :
    Path ((c.directionFrom univ) (q 1)) ((c.directionFrom univ) (q 1)) :=
  Circle.expLoop.map ((c.directionFrom univ).continuous.comp q.continuous)

private theorem normalizedMeridian_winding {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (hi : 2 ≤ i.val) :
    Circle.degree (meridianDirectionLoop (normalizedMeridian B hi)) = 1 := by
  let M := exteriorMeridian B hi
  let c := punctureExterior h i hi
  let E : C(I × ExteriorPlane, ℂ) :=
    ⟨fun sw => exteriorRadialInterpolation h sw.1 sw.2, exteriorRadialInterpolation_continuous h⟩
  let A : C(I × I, I × ExteriorPlane) := ⟨fun st => (st.1, M (Circle.expLoop st.2)),
    continuous_fst.prodMk (M.continuous.comp (Circle.expLoop.continuous.comp continuous_snd))⟩
  let D : C(I × I, I × ExteriorPlane) :=
    ⟨fun st => (st.1, c), continuous_fst.prodMk continuous_const⟩
  let F : C(I × I, ℂ) := E.comp A - E.comp D
  have hne (st : I × I) : F st ≠ 0 := by
    intro he
    have he' : exteriorRadialInterpolation h st.1 (M (Circle.expLoop st.2)) =
        exteriorRadialInterpolation h st.1 c := sub_eq_zero.mp he
    exact exteriorMeridian_ne_puncture B hi (Circle.expLoop st.2)
      (exteriorRadialInterpolation_injective h st.1 he')
  have h₀ (t : I) : (Circle.expLoop t : ℂ) = F (0, t) / ‖F (0, t)‖ := by
    have he : F (0, t) = (B.radius / 2 : ℝ) * (Circle.expLoop t : ℂ) := by
      change exteriorRadialInterpolation h 0 (M (Circle.expLoop t)) -
        exteriorRadialInterpolation h 0 c = _
      rw [exteriorRadialInterpolation_zero, exteriorRadialInterpolation_zero]
      change (slicePuncture h i + (B.radius / 2 : ℝ) * (Circle.expLoop t : ℂ) + 1) -
        (slicePuncture h i + 1) = _
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos B.radius_pos).le,
      Circle.norm_coe, mul_one, mul_comm, mul_div_assoc,
      div_self (Complex.ofReal_ne_zero.mpr (half_pos B.radius_pos).ne'), mul_one]
  have h₁ (t : I) :
      (meridianDirectionLoop (normalizedMeridian B hi) t : ℂ) = F (1, t) / ‖F (1, t)‖ := by
    change ((outsideStrandNormalizedPuncture i).directionFrom univ
      (normalizedMeridian B hi (Circle.expLoop t)) : ℂ) = _
    rw [Complex.coe_directionFrom_apply]
    have he : F (1, t) = outsidePlaneCoordinate (outsideStrandMeridian B hi (Circle.expLoop t)) -
        outsideStrandNormalizedPuncture i := by
      change exteriorRadialInterpolation h 1 (M (Circle.expLoop t)) -
        exteriorRadialInterpolation h 1 c = _
      rw [puncture_interpolation_one h i hi, normalizedMeridian_eq]
    rw [he]
    rfl
  have hl (s : I) : F (s, 0) = F (s, 1) := by
    simp [F, A, D]
  rw [← Circle.degree_eq_of_homotopy_div_norm _ _ F hne h₀ h₁ hl, Circle.degree_expLoop]

private abbrev PositiveRePlane := {z : ℂ // 0 < z.re}

private def rightInterpolation (s : I) (z : PositiveRePlane) : ℂ :=
  ⟨(1 - s.val) * z.val.re + s.val * Real.log z.val.re, z.val.im⟩

private theorem rightInterpolation_zero (z : PositiveRePlane) : rightInterpolation 0 z = z.val := by
  apply Complex.ext <;> simp [rightInterpolation]

private theorem rightInterpolation_one (z : PositiveRePlane) :
    rightInterpolation 1 z = outsideRightCoordinate z.val := by
  apply Complex.ext <;> simp [rightInterpolation, outsideRightCoordinate]

private theorem rightInterpolation_injective (s : I) :
    Function.Injective (rightInterpolation s) := by
  intro u v e
  have hre : (1 - s.val) * u.val.re + s.val * Real.log u.val.re =
      (1 - s.val) * v.val.re + s.val * Real.log v.val.re := congrArg Complex.re e
  have him := congrArg Complex.im e
  change u.val.im = v.val.im at him
  apply Subtype.ext
  apply Complex.ext _ him
  have hm : StrictMonoOn (fun r : ℝ => (1 - s.val) * r + s.val * Real.log r) (Ioi 0) := by
    intro x hx y hy hxy
    rcases s.property.1.eq_or_lt with hs | hs
    · rw [← hs]
      simpa using hxy
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr s.property.2))
        (mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy) hs)
  exact hm.injOn (show u.val.re ∈ Ioi (0 : ℝ) from u.property)
    (show v.val.re ∈ Ioi (0 : ℝ) from v.property) hre

private theorem rightInterpolation_continuous :
    Continuous (fun sz : I × PositiveRePlane => rightInterpolation sz.1 sz.2) := by
  have hs : Continuous (fun sz : I × PositiveRePlane => sz.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hz : Continuous (fun sz : I × PositiveRePlane => sz.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hre := Complex.continuous_re.comp hz
  have him := Complex.continuous_im.comp hz
  have hlog := hre.log (fun sz => sz.2.property.ne')
  change Continuous (fun sz : I × PositiveRePlane => Complex.equivRealProdCLM.symm
    ((1 - sz.1.val) * sz.2.val.re + sz.1.val * Real.log sz.2.val.re, sz.2.val.im))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_const.sub hs).mul hre).add (hs.mul hlog)).prodMk him)

private theorem outsideRightCoordinate_continuousAt {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt outsideRightCoordinate z := by
  change ContinuousAt (fun w : ℂ => Complex.equivRealProdCLM.symm (Real.log w.re, w.im)) z
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (((Real.continuousAt_log hz.ne').comp Complex.continuous_re.continuousAt).prodMk
      Complex.continuous_im.continuousAt)

private def positiveReMeridian {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hi : 2 ≤ i.val) (hz : ∀ z, 0 < (normalizedMeridian B hi z).val.re) :
    C(Circle, PositiveRePlane) :=
  ⟨fun z => ⟨(normalizedMeridian B hi z).val, hz z⟩,
    ((normalizedMeridian B hi).continuous.subtypeVal).subtype_mk _⟩

private def puncturePositiveRe (i : Fin 4) : PositiveRePlane :=
  ⟨outsideStrandNormalizedPuncture i, zero_lt_one.trans_le (normalizedPuncture_re_ge_one i)⟩

private def rightMeridian {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hi : 2 ≤ i.val) (hz : ∀ z, 0 < (normalizedMeridian B hi z).val.re) :
    C(Circle, ↥((univ : Set ℂ) \ {outsideStrandRightPuncture i})) where
  toFun z := ⟨rightInterpolation 1 (positiveReMeridian B hi hz z), mem_univ _, by
    have hc : rightInterpolation 1 (puncturePositiveRe i) = outsideStrandRightPuncture i := by
      rw [rightInterpolation_one]
      exact outsideRightCoordinate_puncture i
    rw [← hc]
    intro he
    exact (normalizedMeridian B hi z).property.2 (congrArg Subtype.val
      (rightInterpolation_injective 1 he))⟩
  continuous_toFun := (rightInterpolation_continuous.comp
    (continuous_const.prodMk (positiveReMeridian B hi hz).continuous)).subtype_mk _

private theorem rightMeridian_winding {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (hi : 2 ≤ i.val) (hz : ∀ z, 0 < (normalizedMeridian B hi z).val.re) :
    Circle.degree (meridianDirectionLoop (rightMeridian B hi hz)) = 1 := by
  let M := positiveReMeridian B hi hz
  let c := puncturePositiveRe i
  have hM : Continuous (fun st : I × I => (st.1, M (Circle.expLoop st.2))) :=
    continuous_fst.prodMk (M.continuous.comp (Circle.expLoop.continuous.comp continuous_snd))
  have hc : Continuous (fun st : I × I => (st.1, c)) :=
    continuous_fst.prodMk continuous_const
  let F : C(I × I, ℂ) :=
    ⟨fun st => rightInterpolation st.1 (M (Circle.expLoop st.2)) - rightInterpolation st.1 c,
      (rightInterpolation_continuous.comp hM).sub (rightInterpolation_continuous.comp hc)⟩
  have hne (st : I × I) : F st ≠ 0 := by
    intro he
    have he' : rightInterpolation st.1 (M (Circle.expLoop st.2)) = rightInterpolation st.1 c :=
      sub_eq_zero.mp he
    exact (normalizedMeridian B hi (Circle.expLoop st.2)).property.2
      (congrArg Subtype.val (rightInterpolation_injective st.1 he'))
  have h₀ (t : I) :
      (meridianDirectionLoop (normalizedMeridian B hi) t : ℂ) = F (0, t) / ‖F (0, t)‖ := by
    change ((outsideStrandNormalizedPuncture i).directionFrom univ
      (normalizedMeridian B hi (Circle.expLoop t)) : ℂ) = _
    rw [Complex.coe_directionFrom_apply]
    have he : F (0, t) = (normalizedMeridian B hi (Circle.expLoop t)).val -
        outsideStrandNormalizedPuncture i := by
      change rightInterpolation 0 (M (Circle.expLoop t)) - rightInterpolation 0 c = _
      rw [rightInterpolation_zero, rightInterpolation_zero]
      rfl
    rw [he]
  have h₁ (t : I) :
      (meridianDirectionLoop (rightMeridian B hi hz) t : ℂ) = F (1, t) / ‖F (1, t)‖ := by
    change ((outsideStrandRightPuncture i).directionFrom univ
      (rightMeridian B hi hz (Circle.expLoop t)) : ℂ) = _
    rw [Complex.coe_directionFrom_apply]
    have he : F (1, t) =
        (rightMeridian B hi hz (Circle.expLoop t)).val - outsideStrandRightPuncture i := by
      change rightInterpolation 1 (M (Circle.expLoop t)) - rightInterpolation 1 c = _
      rw [rightInterpolation_one c]
      change _ - outsideRightCoordinate (outsideStrandNormalizedPuncture i) = _
      rw [outsideRightCoordinate_puncture]
      rfl
    rw [he]
  have hl (s : I) : F (s, 0) = F (s, 1) := by
    simp [F]
  rw [← Circle.degree_eq_of_homotopy_div_norm _ _ F hne h₀ h₁ hl, normalizedMeridian_winding]

/-- Given a band height `h` and a positive strand index `i` (`2 ≤ i.val`), there exists `δ > 0`
such that for every local meridian ball `B` with `B.radius < δ`, the positive physical meridian
takes values in the open right half-plane of the normalized exterior, and its images in both the
normalized exterior coordinate and the right-factor coordinate stay within distance `1/2` of the
corresponding puncture and have winding number `1` there (X, lines 947–955 and 1034–1039). -/
theorem exists_outsideStrandMeridian_winding_radius (h : Height) (i : Fin 4) (hi : 2 ≤ i.val) :
    ∃ δ > 0, ∀ (B : StrandMeridianBall h i), B.radius < δ →
      ∃ (x : ↥((univ : Set ℂ) \ {outsideStrandNormalizedPuncture i})) (p : Path x x)
        (y : ↥((univ : Set ℂ) \ {outsideStrandRightPuncture i})) (q : Path y y),
        (∀ t : I, let z := outsidePlaneCoordinate (outsideStrandMeridian B hi (Circle.expLoop t))
          (p t).val = z ∧ 0 < z.re ∧ ‖z - outsideStrandNormalizedPuncture i‖ < 1 / 2 ∧
            (q t).val = outsideRightCoordinate z ∧
              ‖(q t).val - outsideStrandRightPuncture i‖ < 1 / 2) ∧
        Circle.degree
          (p.map ((outsideStrandNormalizedPuncture i).directionFrom univ).continuous) = 1 ∧
        Circle.degree
          (q.map ((outsideStrandRightPuncture i).directionFrom univ).continuous) = 1 := by
  let c := punctureExterior h i hi
  let E : C(I × ExteriorPlane, ℂ) :=
    ⟨fun sw => exteriorRadialInterpolation h sw.1 sw.2, exteriorRadialInterpolation_continuous h⟩
  let atOne : C(ExteriorPlane, I × ExteriorPlane) :=
    ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩
  let f := E.comp atOne
  have hfc : f c = outsideStrandNormalizedPuncture i := puncture_interpolation_one h i hi
  have hfa : ContinuousAt f c := f.continuous.continuousAt
  obtain ⟨δ₀, hδ₀, hnear₀⟩ :=
    Metric.continuousAt_iff.mp hfa (1 / 2) (by norm_num)
  have hc : 0 < (f c).re := by
    rw [hfc]
    exact zero_lt_one.trans_le (normalizedPuncture_re_ge_one i)
  have hg : ContinuousAt (outsideRightCoordinate ∘ f) c :=
    (outsideRightCoordinate_continuousAt hc).comp hfa
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := Metric.continuousAt_iff.mp hg (1 / 2) (by norm_num)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun B hB => ?_⟩
  have hBdist (z : Circle) : dist (exteriorMeridian B hi z) c < min δ₀ δ₁ := by
    change dist (B.meridianCoord z) (slicePuncture h i) < min δ₀ δ₁
    exact (mem_ball.mp (B.meridianCoord_ball z)).trans hB
  have hN (z : Circle) :
      ‖(normalizedMeridian B hi z).val - outsideStrandNormalizedPuncture i‖ < 1 / 2 := by
    have ht := hnear₀ ((hBdist z).trans_le (min_le_left _ _))
    rw [dist_eq_norm, hfc] at ht
    change ‖outsidePlaneCoordinate (outsideStrandMeridian B hi z) -
      outsideStrandNormalizedPuncture i‖ < 1 / 2
    rw [normalizedMeridian_eq]
    exact ht
  have hpos (z : Circle) : 0 < (normalizedMeridian B hi z).val.re := by
    have hr := Complex.re_le_norm (outsideStrandNormalizedPuncture i -
      (normalizedMeridian B hi z).val)
    rw [norm_sub_rev, Complex.sub_re] at hr
    linarith [hN z, normalizedPuncture_re_ge_one i]
  let P := normalizedMeridian B hi
  let Q := rightMeridian B hi hpos
  refine ⟨P 1, Circle.expLoop.map P.continuous, Q 1, Circle.expLoop.map Q.continuous, ?_, ?_, ?_⟩
  · intro t
    let z := Circle.expLoop t
    have ht := hnear₁ ((hBdist z).trans_le (min_le_right _ _))
    rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, hfc,
      outsideRightCoordinate_puncture] at ht
    refine ⟨rfl, hpos z, hN z, rightInterpolation_one _, ?_⟩
    change ‖rightInterpolation 1 (positiveReMeridian B hi hpos z) -
      outsideStrandRightPuncture i‖ < 1 / 2
    rw [rightInterpolation_one]
    change ‖outsideRightCoordinate (outsidePlaneCoordinate (outsideStrandMeridian B hi z)) -
      outsideStrandRightPuncture i‖ < 1 / 2
    rw [normalizedMeridian_eq]
    exact ht
  · simpa only [meridianDirectionLoop, Path.map_map] using normalizedMeridian_winding B hi
  · simpa only [meridianDirectionLoop, Path.map_map] using rightMeridian_winding B hi hpos

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

import ExoticS4.Paper.Manifold.FourPlatCrossingPlanarHalf
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Real gaps and angular untwisting on every crossing-band slice

The actual untwisting takes place only in a specified annulus about zero.
The four real strand points are outside its support. The round squared
radius on the real axis factors by the two actual pairs of punctures.
-/

open TauCeti Set Topology Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The angular parameter recovered from the original horizontal coordinate and height. -/
def sliceTurnParam (h : ℝ) (w : ℂ) : ℝ := 2 * (h - 2 * normSq w + 1)

/-- The horizontal action of the actual untwisting on each physical height slice. -/
theorem planarize_slice (w : ℂ) (h : ℝ) :
    planarize (w,h) = (w * ((turn (sliceTurnParam h w))⁻¹ : Circle),h) := by
  refine Prod.ext rfl ?_
  exact planarize_height (w,h)

/-- The untwisting fixes the inner disk and the exterior of the stated annulus. -/
theorem planarize_slice_fixed (w : ℂ) (h : ℝ)
    (hw : normSq w ≤ h / 2 + 3 / 8 ∨ h / 2 + 7 / 16 ≤ normSq w) :
    planarize (w,h) = (w,h) := by
  have ht : turn (sliceTurnParam h w) = 1 := by
    rcases hw with hw | hw
    · exact turn_high (by unfold sliceTurnParam; linarith)
    · exact turn_low (by unfold sliceTurnParam; linarith)
  rw [planarize_slice,ht]
  simp

private def delta (h : Height) : ℝ := Real.sqrt (33 - 32 * h.val)
private def sInner (h : Height) : ℝ := (1 + delta h) / 8
private def sOuter (h : Height) : ℝ := (1 - delta h) / 8

private theorem delta_sq (h : Height) : delta h ^ 2 = 33 - 32 * h.val :=
  Real.sq_sqrt (by linarith [h.property.2])

private theorem delta_bounds (h : Height) : 5 < delta h ∧ delta h < 6 := by
  have hn : 0 ≤ delta h := Real.sqrt_nonneg _
  have ha : (5:ℝ)^2 < delta h^2 := by rw [delta_sq]; linarith [h.property.2]
  have hb : delta h^2 < (6:ℝ)^2 := by rw [delta_sq]; linarith [h.property.1]
  exact ⟨(sq_lt_sq₀ (by norm_num) hn).1 ha,(sq_lt_sq₀ hn (by norm_num)).1 hb⟩

private theorem sInner_bounds (h : Height) : 3/4 < sInner h ∧ sInner h < 7/8 := by
  unfold sInner
  constructor <;> linarith [(delta_bounds h).1,(delta_bounds h).2]

private theorem sOuter_bounds (h : Height) : -5/8 < sOuter h ∧ sOuter h < -1/2 := by
  unfold sOuter
  constructor <;> linarith [(delta_bounds h).1,(delta_bounds h).2]

private theorem inner_sq' (h : Height) : inner h ^ 2 = 1 - sInner h ^ 2 := by
  change (Real.sqrt (1-sInner h^2))^2 = _
  apply Real.sq_sqrt
  have ha : |sInner h| ≤ 1 := abs_le.mpr ⟨by linarith [(sInner_bounds h).1],
    by linarith [(sInner_bounds h).2]⟩
  have he := (sq_le_sq₀ (abs_nonneg (sInner h)) zero_le_one).2 ha
  rw [sq_abs] at he
  linarith

private theorem outer_sq' (h : Height) : outer h ^ 2 = 1 - sOuter h ^ 2 := by
  change (Real.sqrt (1-sOuter h^2))^2 = _
  apply Real.sq_sqrt
  have ha : |sOuter h| ≤ 1 := abs_le.mpr ⟨by linarith [(sOuter_bounds h).1],
    by linarith [(sOuter_bounds h).2]⟩
  have he := (sq_le_sq₀ (abs_nonneg (sOuter h)) zero_le_one).2 ha
  rw [sq_abs] at he
  linarith

private theorem sliceTurnParam_real (h x : ℝ) :
    sliceTurnParam h (x : ℂ) = 2 * (h - 2 * x ^ 2 + 1) := by
  simp [sliceTurnParam,Complex.normSq_ofReal,sq]

private theorem sliceTurnParam_inner (h : Height) :
    sliceTurnParam h.val (inner h : ℂ) = sInner h := by
  rw [sliceTurnParam_real,inner_sq']
  have hs := delta_sq h
  unfold sInner
  nlinarith

private theorem sliceTurnParam_outer (h : Height) :
    sliceTurnParam h.val (outer h : ℂ) = sOuter h := by
  rw [sliceTurnParam_real,outer_sq']
  have hs := delta_sq h
  unfold sOuter
  nlinarith

/-- Both actual inner punctures lie strictly inside the fixed disk. -/
theorem inner_sq_lt_fixedDisk (h : Height) : inner h ^ 2 < h.val/2 + 3/8 := by
  have hs := (sInner_bounds h).1
  rw [← sliceTurnParam_inner h,sliceTurnParam_real] at hs
  linarith

/-- Both actual outer punctures lie strictly outside the twisting annulus. -/
theorem fixedAnnulus_lt_outer_sq (h : Height) : h.val/2 + 7/16 < outer h ^ 2 := by
  have hs := (sOuter_bounds h).2
  rw [← sliceTurnParam_outer h,sliceTurnParam_real] at hs
  linarith

private theorem factor_of_roots (c a b : ℝ) (hab : a ≠ b)
    (ha : a + (c - 4*a)^2 = 1) (hb : b + (c - 4*b)^2 = 1) (x : ℝ) :
    x + (c - 4*x)^2 - 1 = 16*(x-a)*(x-b) := by
  have h₀ : (a-b)*(16*(a+b)+1-8*c) = 0 := by linear_combination ha-hb
  have hs : 16*(a+b)+1-8*c = 0 :=
    (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr hab)
  have hc : c^2-1 = 16*a*b := by linear_combination ha-a*hs
  linear_combination hc+x*hs

/-- Exact factorization of the round squared radius minus one along the real axis. -/
theorem slice_radius_factor (h : Height) (x : ℝ) :
    x ^ 2 + sliceTurnParam h.val (x : ℂ) ^ 2 - 1 =
      16 * (x ^ 2 - inner h ^ 2) * (x ^ 2 - outer h ^ 2) := by
  have ha : inner h ^ 2 + (2*(h.val+1)-4*inner h^2)^2 = 1 := by
    have hs := sliceTurnParam_inner h
    rw [sliceTurnParam_real] at hs
    have he : 2*(h.val+1)-4*inner h^2 = sInner h := by linarith
    rw [he,inner_sq']
    ring
  have hb : outer h ^ 2 + (2*(h.val+1)-4*outer h^2)^2 = 1 := by
    have hs := sliceTurnParam_outer h
    rw [sliceTurnParam_real] at hs
    have he : 2*(h.val+1)-4*outer h^2 = sOuter h := by linarith
    rw [he,outer_sq']
    ring
  obtain ⟨hpos,hlt,_⟩ := inner_outer_bounds h
  have hne := ((sq_lt_sq₀ hpos.le (hpos.trans hlt).le).2 hlt).ne
  rw [sliceTurnParam_real,show 2*(h.val-2*x^2+1) = 2*(h.val+1)-4*x^2 by ring]
  exact factor_of_roots _ _ _ hne ha hb _

/-- The round planar inside gaps are precisely the two real intervals between inner and outer punctures. -/
theorem slice_radius_lt_one_iff (h : Height) (x : ℝ) :
    x ^ 2 + sliceTurnParam h.val (x : ℂ) ^ 2 < 1 ↔ inner h < |x| ∧ |x| < outer h := by
  obtain ⟨hpos,hlt,_⟩ := inner_outer_bounds h
  have hout := hpos.trans hlt
  have h16 (v : ℝ) : 16 * v < 0 ↔ v < 0 := by
    constructor <;> intro hv <;> linarith only [hv]
  rw [← sub_neg,slice_radius_factor,mul_assoc,h16,mul_neg_iff]
  have horder := (sq_lt_sq₀ hpos.le hout.le).2 hlt
  constructor
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · refine ⟨(sq_lt_sq₀ hpos.le (abs_nonneg x)).1 ?_,
        (sq_lt_sq₀ (abs_nonneg x) hout.le).1 ?_⟩ <;> rw [sq_abs] <;> linarith
    · exact False.elim (by linarith)
  · rintro ⟨ha,hb⟩
    have ha' := (sq_lt_sq₀ hpos.le (abs_nonneg x)).2 ha
    have hb' := (sq_lt_sq₀ (abs_nonneg x) hout.le).2 hb
    rw [sq_abs] at ha' hb'
    exact Or.inl ⟨by linarith,by linarith⟩

/-- Squared radius across the annulus, measured from the outside inward. -/
def sliceAnnulusRadiusSq (h : Height) (t : I) : ℝ := h.val/2 + 7/16 - t.val/16

theorem sliceAnnulusRadiusSq_pos (h : Height) (t : I) : 0 < sliceAnnulusRadiusSq h t := by
  unfold sliceAnnulusRadiusSq
  linarith [h.property.1,t.property.2]

/-- The actual angular lift of the untwisting along the inward radial track. -/
def sliceUntwistAngle (t : I) : ℝ := -(4 * Real.pi * Real.smoothTransition t.val)

private theorem continuous_sliceUntwistAngle : Continuous sliceUntwistAngle :=
  (continuous_const.mul (Real.smoothTransition.continuous.comp continuous_subtypeVal)).neg

/-- On the annulus the inverse turn reads this same lift on every physical height. -/
theorem planarize_annulus (h : Height) (t : I) (w : ℂ)
    (hw : normSq w = sliceAnnulusRadiusSq h t) :
    planarize (w,h.val) = (w * (Circle.exp (sliceUntwistAngle t) : ℂ),h.val) := by
  have he : 4 * sliceTurnParam h.val w - 1 = t.val := by
    unfold sliceTurnParam
    rw [hw]
    unfold sliceAnnulusRadiusSq
    ring
  rw [planarize_slice]
  change (w * ((Circle.exp (2 * Real.pi *
    (2 * Real.smoothTransition (4 * sliceTurnParam h.val w - 1))))⁻¹ : Circle),h.val) = _
  rw [he,← Circle.exp_neg]
  have ha : -(2 * Real.pi * (2 * Real.smoothTransition t.val)) = sliceUntwistAngle t := by
    unfold sliceUntwistAngle
    ring
  rw [ha]

/-- The phase goes once across the radial annulus, with the actual inner and outer phases fixed. -/
def sliceUntwistPhase : Path (1 : Circle) 1 where
  toFun t := Circle.exp (sliceUntwistAngle t)
  continuous_toFun := (by fun_prop : Continuous Circle.exp).comp continuous_sliceUntwistAngle
  source' := by
    simp [sliceUntwistAngle,Real.smoothTransition.zero_of_nonpos]
  target' := by
    have he : Circle.exp (4 * Real.pi) = 1 := by
      convert Circle.exp_two_pi_mul_int 2 using 2
      push_cast
      ring
    simp [sliceUntwistAngle,Real.smoothTransition.one_of_one_le,Circle.exp_neg,he]

/-- The actual untwisting makes two negative turns along the inward radial track. -/
theorem sliceUntwistPhase_degree : Circle.degree sliceUntwistPhase = -2 := by
  apply Circle.degree_eq_of_sub_eq _ continuous_sliceUntwistAngle (fun _ ↦ rfl)
  norm_num [sliceUntwistAngle,Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.zero_of_nonpos]
  ring

/-- The actual supporting annulus lies in the puncture-free part of the slice. -/
def sliceAnnularPoint (h : Height) : C(I × Circle, ↥(strandSlice h.val)ᶜ) where
  toFun p := ⟨((Real.sqrt (sliceAnnulusRadiusSq h p.1) : ℝ) : ℂ) * Complex.I * (p.2 : ℂ),by
    let w := ((Real.sqrt (sliceAnnulusRadiusSq h p.1) : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)
    have hw : normSq w = sliceAnnulusRadiusSq h p.1 := by
      unfold w
      simpa [Complex.normSq_mul,Complex.normSq_ofReal,pow_two] using
        (Real.sq_sqrt (sliceAnnulusRadiusSq_pos h p.1).le)
    have hl : inner h^2 < normSq w := by
      rw [hw]
      unfold sliceAnnulusRadiusSq
      linarith [inner_sq_lt_fixedDisk h,p.1.property.2]
    have hu : normSq w < outer h^2 := by
      rw [hw]
      unfold sliceAnnulusRadiusSq
      linarith [fixedAnnulus_lt_outer_sq h,p.1.property.1]
    change w ∉ strandSlice h.val
    rw [strandSlice_eq h]
    rintro (he | he | he | he)
    all_goals
      have hh := congrArg normSq he
      simp only [Complex.normSq_ofReal,neg_mul_neg] at hh
      nlinarith⟩
  continuous_toFun := by
    have hr : Continuous (fun p : I × Circle ↦ sliceAnnulusRadiusSq h p.1) := by
      unfold sliceAnnulusRadiusSq
      fun_prop
    exact ((((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hr)).mul
      continuous_const).mul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)

private theorem sliceAnnularPoint_normSq (h : Height) (t : I) (u : Circle) :
    normSq (sliceAnnularPoint h (t,u)).val = sliceAnnulusRadiusSq h t := by
  change normSq (((Real.sqrt (sliceAnnulusRadiusSq h t) : ℝ) : ℂ) * Complex.I * (u : ℂ)) = _
  simpa [Complex.normSq_mul,Complex.normSq_ofReal,pow_two] using
    (Real.sq_sqrt (sliceAnnulusRadiusSq_pos h t).le)

private def phaseTime (q : I × I) : I :=
  ⟨q.1.val*q.2.val,mul_nonneg q.1.property.1 q.2.property.1,
    (mul_le_of_le_one_left q.2.property.1 q.1.property.2).trans q.2.property.2⟩

private theorem phaseTime_zero_left (t : I) : phaseTime (0,t) = 0 := Subtype.ext (zero_mul _)
private theorem phaseTime_one_left (t : I) : phaseTime (1,t) = t := Subtype.ext (one_mul _)
private theorem phaseTime_zero_right (t : I) : phaseTime (t,0) = 0 := Subtype.ext (mul_zero _)
private theorem phaseTime_one_right (t : I) : phaseTime (t,1) = t := Subtype.ext (mul_one _)

/-- The actual punctured horizontal slice at band height `h`. -/
abbrev Slice (h : Height) := ↥(strandSlice h.val)ᶜ

/-- The untwisting square on the actual puncture-free annulus. -/
def sliceAnnularSquare (h : Height) : C(I × I, Slice h) :=
  (sliceAnnularPoint h).comp
    ⟨fun q ↦ (q.2,sliceUntwistPhase (phaseTime q)),continuous_snd.prodMk
      (sliceUntwistPhase.continuous.comp (((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk (fun q ↦ (phaseTime q).property)))⟩

private def sliceAnnularArc (h : Height) (t : I) : C(I,Slice h) :=
  (sliceAnnularSquare h).comp ⟨fun s ↦ (t,s),continuous_const.prodMk continuous_id⟩

private def sliceAnnularSweep (h : Height) :
    (sliceAnnularArc h 0).Homotopy (sliceAnnularArc h 1) where
  toContinuousMap := sliceAnnularSquare h
  map_zero_left _ := rfl
  map_one_left _ := rfl

private theorem annular_outer (h : Height) (t : I) :
    sliceAnnularArc h t 0 = sliceAnnularPoint h (0,1) := by
  change sliceAnnularPoint h (0,sliceUntwistPhase (phaseTime (t,0))) = _
  rw [phaseTime_zero_right,Path.source]

private theorem annular_inner (h : Height) (t : I) :
    sliceAnnularArc h t 1 = sliceAnnularPoint h (1,sliceUntwistPhase t) := by
  change sliceAnnularPoint h (1,sliceUntwistPhase (phaseTime (t,1))) = _
  rw [phaseTime_one_right]

/-- The original radial access path before untwisting. -/
def sliceAnnularIncoming (h : Height) :
    Path (sliceAnnularPoint h (0,1)) (sliceAnnularPoint h (1,1)) :=
  (Path.id.map (sliceAnnularArc h 0).continuous).cast (annular_outer h 0).symm
    ((annular_inner h 0).trans (congrArg (fun u ↦ sliceAnnularPoint h (1,u))
      sliceUntwistPhase.source)).symm

/-- The original radial access follows the positive imaginary ray at every time. -/
theorem sliceAnnularIncoming_coordinates (h : Height) (t : I) :
    (sliceAnnularIncoming h t).val = (Real.sqrt (sliceAnnulusRadiusSq h t) : ℂ) * Complex.I := by
  change (sliceAnnularPoint h (t,sliceUntwistPhase (phaseTime (0,t)))).val = _
  rw [phaseTime_zero_left,Path.source]
  simp [sliceAnnularPoint]

/-- The original radial access path after actual untwisting. -/
def sliceAnnularOutgoing (h : Height) :
    Path (sliceAnnularPoint h (0,1)) (sliceAnnularPoint h (1,1)) :=
  (Path.id.map (sliceAnnularArc h 1).continuous).cast (annular_outer h 1).symm
    ((annular_inner h 1).trans (congrArg (fun u ↦ sliceAnnularPoint h (1,u))
      sliceUntwistPhase.target)).symm

theorem sliceAnnularOutgoing_planarize (h : Height) (t : I) :
    ((sliceAnnularOutgoing h t).val,h.val) =
      planarize ((sliceAnnularIncoming h t).val,h.val) := by
  have hn : normSq (sliceAnnularIncoming h t).val = sliceAnnulusRadiusSq h t := by
    change normSq (sliceAnnularPoint h (t,sliceUntwistPhase (phaseTime (0,t)))).val = _
    rw [sliceAnnularPoint_normSq]
  rw [planarize_annulus h t _ hn]
  apply Prod.ext
  · change (sliceAnnularPoint h (t,sliceUntwistPhase (phaseTime (1,t)))).val =
      (sliceAnnularPoint h (t,sliceUntwistPhase (phaseTime (0,t)))).val *
        (Circle.exp (sliceUntwistAngle t) : ℂ)
    rw [phaseTime_zero_left,phaseTime_one_left,Path.source]
    change (_ * (Circle.exp (sliceUntwistAngle t) : ℂ)) =
      (_ * (1 : ℂ)) * (Circle.exp (sliceUntwistAngle t) : ℂ)
    rw [mul_one]
  · rfl

/-- One positive circuit of the actual inner edge of the puncture-free annulus. -/
def sliceAnnularInnerLoop (h : Height) :
    Path (sliceAnnularPoint h (1,1)) (sliceAnnularPoint h (1,1)) :=
  Circle.expLoop.map ((sliceAnnularPoint h).continuous.comp (continuous_const.prodMk continuous_id))

private theorem sliceUntwistPhase_homotopic :
    sliceUntwistPhase.Homotopic (Circle.expLoop.symm.trans Circle.expLoop.symm) := by
  have hh : Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.fromPath (.mk sliceUntwistPhase)) =
      Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.fromPath
        (.mk (Circle.expLoop.symm.trans Circle.expLoop.symm))) := by
    rw [Circle.fundamentalGroupMulEquiv_fromPath,Circle.fundamentalGroupMulEquiv_fromPath,
      sliceUntwistPhase_degree,Circle.degree_trans,Circle.degree_symm,Circle.degree_expLoop]
    rfl
  exact Path.Homotopic.Quotient.eq.mp
    (congrArg FundamentalGroup.toPath ((Circle.fundamentalGroupMulEquiv 1).injective hh))

/-- In the actual punctured horizontal slice the untwisted radial access differs by two
negative inner-boundary circuits, with both original endpoints kept fixed. -/
theorem sliceAnnularOutgoing_homotopic (h : Height) :
    ((sliceAnnularIncoming h).trans ((sliceAnnularInnerLoop h).symm.trans
      (sliceAnnularInnerLoop h).symm)).Homotopic (sliceAnnularOutgoing h) := by
  let a := sliceAnnularPoint h (0,1)
  let c := sliceAnnularPoint h (1,1)
  have hc0 : c = sliceAnnularArc h 0 1 :=
    ((annular_inner h 0).trans (congrArg (fun u ↦ sliceAnnularPoint h (1,u))
      sliceUntwistPhase.source)).symm
  have hc1 : c = sliceAnnularArc h 1 1 :=
    ((annular_inner h 1).trans (congrArg (fun u ↦ sliceAnnularPoint h (1,u))
      sliceUntwistPhase.target)).symm
  have ha0 : a = sliceAnnularArc h 0 0 := (annular_outer h 0).symm
  have ha1 : a = sliceAnnularArc h 1 0 := (annular_outer h 1).symm
  have ho : ((sliceAnnularSweep h).evalAt 0).cast ha0 ha1 = Path.refl a := by
    apply Path.ext
    funext t
    exact annular_outer h t
  let innerMap : C(Circle,Slice h) := (sliceAnnularPoint h).comp
    ⟨fun u ↦ (1,u),continuous_const.prodMk continuous_id⟩
  have hi : ((sliceAnnularSweep h).evalAt 1).cast hc0 hc1 =
      sliceUntwistPhase.map innerMap.continuous := by
    apply Path.ext
    funext t
    exact annular_inner h t
  have hs := (Path.Homotopic.map_trans_evalAt (sliceAnnularSweep h) Path.id).pathCast ha0 hc1
  rw [Path.cast_trans _ _ ha0 hc0,Path.cast_trans _ _ ha0 ha1,ho,hi] at hs
  have hp := sliceUntwistPhase_homotopic.map innerMap
  simp only [Path.map_trans,← Path.map_symm] at hp
  exact ((Path.Homotopic.refl (sliceAnnularIncoming h)).hcomp hp.symm).trans
    (hs.trans (Path.Homotopic.refl_trans (sliceAnnularOutgoing h)))

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

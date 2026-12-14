import ExoticS4.Paper.Manifold.FourPlatCrossingInsideHeightTransport
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideOverlapBasis
import ExoticS4.Paper.Manifold.FourPlatCrossingExteriorWhiskers

/-!
# The outer strand meridian at the inside crossing marking

The radial cutoff path and the access to the negative outer strand lie in the
positive transverse piece after untwisting. This gives the two vertex words for
the same meridian based at the original inside marking.
See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private abbrev cutoffToRound (b : Bool) : C(Slice (cutoffHeight b), roundHalf b) :=
  (heightHalfRound b).toContinuousMap.comp
    (nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_le b))

private theorem cutoffToRound_fixed (b : Bool) (z : Slice (cutoffHeight b))
    (hz : (cutoffHeight b).val / 2 + 7 / 16 ≤ normSq z.val) :
    cutoffToRound b z = roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b) z := by
  change heightHalfRound b (nativeSliceInclusion b _ _ z) = _
  rw [heightHalfRound_nativeSliceInclusion]
  congr 1
  apply Subtype.ext
  exact (slicePlanarHomeo_apply _ _).trans
    (congrArg Prod.fst (planarize_slice_fixed z.val _ (Or.inr hz)))

private theorem cutoffToRound_meridianBase (b : Bool) {i : Fin 4}
    (B : StrandMeridianBall (cutoffHeight b) i) :
    cutoffToRound b (B.meridian 1) = (B.roundMeridianBase b (cutoffHeight_le b)).val :=
  (congrArg (cutoffToRound b) B.meridianLoop.source.symm).trans
    (B.nativeMeridian_round b (cutoffHeight_le b) 0)

private theorem outerWhisker_round_mem (b : Bool) (W : InsideMeridianWhisker (cutoffHeight b) 0)
    (hW : ∀ t, (cutoffHeight b).val / 2 + 7 / 16 < normSq (W.whisker t).val)
    (t : I) : cutoffToRound b (W.whisker t) ∈ roundCover b true := by
  by_cases ht : t = 1
  · rw [ht, W.whisker.target]
    rw [cutoffToRound_meridianBase]
    exact (W.meridianBall.roundMeridianBase b (cutoffHeight_le b)).property
  rw [cutoffToRound_fixed b _ (hW t).le]
  change 0 < (W.whisker t).val.im +
    roundGap (realRoundPoint (cutoffHeight b) (W.whisker t).val.re)
  exact add_pos_of_pos_of_nonneg (W.im_pos t ht) (abs_nonneg _)

private def outerRoundWhisker (b : Bool) (W : InsideMeridianWhisker (cutoffHeight b) 0)
    (hW : ∀ t, (cutoffHeight b).val / 2 + 7 / 16 < normSq (W.whisker t).val) :
    Path (insideSliceRoundMark b) (W.meridianBall.roundMeridianBase b (cutoffHeight_le b)) :=
  (restrictPath (W.whisker.map (cutoffToRound b).continuous) (roundCover b true)
    (outerWhisker_round_mem b W hW)).cast
      (Subtype.ext (cutoffToRound_fixed b _ (outer_annulus_lt_insideSliceMark _).le).symm)
      (Subtype.ext (cutoffToRound_meridianBase b W.meridianBall).symm)

private def insideCutoffRoundLoop (b : Bool) {i : Fin 4}
    (W : InsideMeridianWhisker (cutoffHeight b) i) :
    Path (insideCutoffRoundMark b).val (insideCutoffRoundMark b).val :=
  ((MeridianFamily.basedPath ((insideCutoffPath b).trans W.whisker)
    W.meridianBall.meridianLoop).map (cutoffToRound b).continuous).cast
      (congrArg (heightHalfRound b) (insideCutoffMarkSlice_native b).symm)
      (congrArg (heightHalfRound b) (insideCutoffMarkSlice_native b).symm)

private theorem outerRoundWhisker_apply (b : Bool)
    (W : InsideMeridianWhisker (cutoffHeight b) 0)
    (hW : ∀ t, (cutoffHeight b).val / 2 + 7 / 16 < normSq (W.whisker t).val) (t : I) :
    (outerRoundWhisker b W hW t).val = cutoffToRound b (W.whisker t) :=
  rfl

private theorem radialOuterRoundWhisker_apply (b : Bool)
    (W : InsideMeridianWhisker (cutoffHeight b) 0)
    (hW : ∀ t, (cutoffHeight b).val / 2 + 7 / 16 < normSq (W.whisker t).val) (t : I) :
    (((insideCutoffRoundPath b).trans (outerRoundWhisker b W hW)) t).val =
      cutoffToRound b (((insideCutoffPath b).trans W.whisker) t) := by
  simp only [Path.trans_apply, apply_dite (f := Subtype.val),
    apply_dite (f := ⇑(cutoffToRound b)), outerRoundWhisker_apply]
  rfl

private theorem basedPath_map_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} {x' y' : Y} (f : X → Y) (a : Path x y) (c : Path y y)
    (q : Path x' y') (m : Path y' y') (ha : ∀ s, f (a s) = q s) (hc : ∀ s, f (c s) = m s)
    (t : I) : f (MeridianFamily.basedPath a c t) = MeridianFamily.basedPath q m t := by
  simp only [MeridianFamily.basedPath, Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs <;> first | apply ha | apply hc

private theorem insideCutoffRoundLoop_outer (b : Bool)
    (W : InsideMeridianWhisker (cutoffHeight b) 0)
    (hW : ∀ t, (cutoffHeight b).val / 2 + 7 / 16 < normSq (W.whisker t).val) :
    let q := ((insideCutoffRoundPath b).trans (outerRoundWhisker b W hW)).map
      (into (roundCover b true)).continuous
    let m := W.meridianBall.roundMeridian b (cutoffHeight_le b)
    insideCutoffRoundLoop b W = MeridianFamily.basedPath q (m.cast m.source m.source) := by
  apply Path.ext
  funext t
  let q := ((insideCutoffRoundPath b).trans (outerRoundWhisker b W hW)).map
    (into (roundCover b true)).continuous
  let m := W.meridianBall.roundMeridian b (cutoffHeight_le b)
  exact basedPath_map_apply (cutoffToRound b) ((insideCutoffPath b).trans W.whisker)
    W.meridianBall.meridianLoop q (m.cast m.source m.source)
    (fun s ↦ (radialOuterRoundWhisker_apply b W hW s).symm)
    (W.meridianBall.nativeMeridian_round b (cutoffHeight_le b)) t

set_option backward.isDefEq.respectTransparency false in
private theorem insideCutoffRoundLoop_eq (b : Bool) (W : InsideMeridianWhisker (cutoffHeight b) 0)
    (hW : ∀ t, (cutoffHeight b).val / 2 + 7 / 16 < normSq (W.whisker t).val)
    (l : Arrow (roundStar b).center (insideCutoffRoundMark b)) :
    toLoop (l.map (into (roundCover b true)) ▷
      Path.Homotopic.Quotient.mk (insideCutoffRoundLoop b W) ▷
      (l.map (into (roundCover b true))).symm) =
        W.meridianBall.basedRoundMeridian b (cutoffHeight_le b)
          (l ▷ Path.Homotopic.Quotient.mk ((insideCutoffRoundPath b).trans
            (outerRoundWhisker b W hW))) := by
  apply toPathClass_injective
  rw [StrandMeridianBall.basedRoundMeridian]
  dsimp only
  simp only [toPathClass_toLoop, insideCutoffRoundLoop_outer b W hW]
  simp only [MeridianFamily.basedPath,
    Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, map_trans,
    ← Path.Homotopic.Quotient.mk_map, rev_trans, Path.Homotopic.Quotient.trans_assoc]

private theorem insideTransportedMark_zero :
    insideTransportedMark crossingZeroHeight = insideSliceMark crossingZeroHeight := by
  apply (bandSliceToZero crossingZeroHeight).injective
  change (bandSliceToZero crossingZeroHeight)
    ((bandSliceToZero crossingZeroHeight).symm (overlapProjectionZero insideMarkInOverlap)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem zeroMeridian_projection {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) (b : Bool)
    (V : InsideMeridianWhisker (cutoffHeight b) i) :
    (toPathClass (MulOpposite.op (W.overlapMeridianClass hi hW))).map
        (overlapProjectionZero.comp insideComponentIntoOverlap) =
      Path.Homotopic.Quotient.mk (insideMeridianZeroLoop b V) := by
  have h := congrArg FundamentalGroup.toPath (W.overlapMeridianClass_projection hi hW)
  change _ = Path.Homotopic.Quotient.mk _ at h
  refine h.trans ?_
  let a := W.whisker.cast insideTransportedMark_zero rfl
  have hv := insidePhysicalMeridianZeroLoop_homotopic_cutoff W.meridianBall a W.im_pos b V
  refine Eq.trans ?_ (Path.Homotopic.Quotient.eq.mpr hv)
  let e := insideDiskIntoZeroPlane_mark.symm
  let q := MeridianFamily.basedPath W.whisker W.meridianBall.meridianLoop
  have hq : Path.Homotopic.Quotient.mk
      (((W.whisker.trans W.meridianBall.meridianLoop).trans W.whisker.symm).cast e e) =
      Path.Homotopic.Quotient.mk (q.cast e e) := by
    exact congrArg (fun p : Arrow (insideSliceMark crossingZeroHeight)
      (insideSliceMark crossingZeroHeight) ↦ p.cast e e)
      (Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk W.whisker)
        (Path.Homotopic.Quotient.mk W.meridianBall.meridianLoop)
        (Path.Homotopic.Quotient.mk W.whisker.symm))
  refine hq.trans (congrArg Path.Homotopic.Quotient.mk ?_)
  apply Path.ext
  funext t
  apply Subtype.ext
  exact (bandStraighten_zero_height (q t).val).symm

private def sideToRound (b : Bool) : C(coverSide b, roundHalf b) :=
  (heightHalfRound b).toContinuousMap.comp (heightHalfEquiv b).invFun

private theorem sideToRound_roundIntoSide (b : Bool) :
    (sideToRound b).comp (roundIntoSide b) = ContinuousMap.id (roundHalf b) := by
  apply ContinuousMap.ext
  intro z
  let x := (heightHalfRound b).symm z
  let y := (heightHalfEquiv b).toFun x
  have e : (heightHalfEquiv b).invFun y = x := Subtype.ext
    (congrArg (fun z : coverSide b ↦ z.val) (sideMotion_fixed b 1 y x.property))
  change heightHalfRound b ((heightHalfEquiv b).invFun y) = z
  rw [e, Homeomorph.apply_symm_apply]

private theorem sideToRound_section (b : Bool) (z : roundHalf b) :
    sideToRound b (roundIntoSide b z) = z :=
  ContinuousMap.congr_fun (sideToRound_roundIntoSide b) z

private theorem sideToRound_zero (b : Bool) (x : crossingOverlap)
    (hx : x.val.val.2 = 0) :
    sideToRound b (overlapIntoSide b x) = zeroToRoundHalf b (overlapProjectionZero x) := by
  have hcut : directed b x.val.val.2 ≤ cutoff := by
    rw [hx]
    cases b <;> norm_num [directed, cutoff]
  have e : (heightHalfEquiv b).invFun (overlapIntoSide b x) = cutoffOverlap b x := by
    apply Subtype.ext
    apply Subtype.ext
    rw [cutoffOverlap_coordinates]
    exact sideMotion_one_coordinates b (overlapIntoSide b x) hcut (overlapHeight x)
      (cutoffHeight b) rfl rfl
  change heightHalfRound b ((heightHalfEquiv b).invFun (overlapIntoSide b x)) = _
  rw [e]
  exact ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) x

private theorem insideZeroToRoundMark (b : Bool) :
    zeroToRoundHalf b (overlapProjectionZero insideMarkInOverlap) =
      (insideCutoffRoundMark b).val :=
  (ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) insideMarkInOverlap).symm

private theorem zeroToRound_meridian (b : Bool) {i : Fin 4}
    (V : InsideMeridianWhisker (cutoffHeight b) i) :
    (insideMeridianZeroLoop b V).map (zeroToRoundHalf b).continuous =
      (insideCutoffRoundLoop b V).cast (insideZeroToRoundMark b) (insideZeroToRoundMark b) := by
  apply Path.ext
  funext t
  let z := MeridianFamily.basedPath ((insideCutoffPath b).trans V.whisker)
    V.meridianBall.meridianLoop t
  change zeroToRoundHalf b (bandSliceToZero (cutoffHeight b) z) = cutoffToRound b z
  change roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
    (slicePlanarAuto (cutoffHeight b) ((bandSliceToZero (cutoffHeight b)).symm
      (bandSliceToZero (cutoffHeight b) z))) = _
  rw [Homeomorph.symm_apply_apply]
  exact (heightHalfRound_nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_le b) z).symm

private abbrev insideIntoSide (b : Bool) : C(Side (ball (-1 : ℂ) 1), coverSide b) :=
  (overlapIntoSide b).comp insideComponentIntoOverlap

private theorem insideSideToRoundMark (b : Bool) :
    sideToRound b (insideIntoSide b insideMark) = (insideCutoffRoundMark b).val :=
  (sideToRound_zero b insideMarkInOverlap rfl).trans (insideZeroToRoundMark b)

set_option backward.isDefEq.respectTransparency false in
private theorem sideToRound_meridian (b : Bool) {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1)
    (V : InsideMeridianWhisker (cutoffHeight b) i) :
    (toPathClass (MulOpposite.op (W.overlapMeridianClass hi hW))).map
      ((sideToRound b).comp (insideIntoSide b)) =
      Path.Homotopic.Quotient.mk ((insideCutoffRoundLoop b V).cast
        (insideSideToRoundMark b) (insideSideToRoundMark b)) := by
  let f := (sideToRound b).comp (insideIntoSide b)
  let g := (zeroToRoundHalf b).comp (overlapProjectionZero.comp insideComponentIntoOverlap)
  let p := (W.diskMeridianLoop hi hW).map (insideDiskIntoOverlap crossingZeroHeight).continuous
  have he : f.comp (insideDiskIntoOverlap crossingZeroHeight) =
      g.comp (insideDiskIntoOverlap crossingZeroHeight) := by
    apply ContinuousMap.ext
    intro x
    exact sideToRound_zero b (insideComponentIntoOverlap (insideDiskIntoOverlap _ x)) rfl
  have hp : (p.map f.continuous).cast (insideSideToRoundMark b).symm
      (insideSideToRoundMark b).symm = (p.map g.continuous).cast
        (insideZeroToRoundMark b).symm (insideZeroToRoundMark b).symm := by
    apply Path.ext
    funext t
    exact ContinuousMap.congr_fun he (W.diskMeridianLoop hi hW t)
  have hg : (toPathClass (MulOpposite.op (W.overlapMeridianClass hi hW))).map g =
      Path.Homotopic.Quotient.mk ((insideCutoffRoundLoop b V).cast
        (insideZeroToRoundMark b) (insideZeroToRoundMark b)) := by
    dsimp only [g]
    rw [Path.Homotopic.Quotient.map_comp, zeroMeridian_projection W hi hW,
      ← Path.Homotopic.Quotient.mk_map, zeroToRound_meridian]
  have hcast := congrArg Path.Homotopic.Quotient.mk hp
  change ((toPathClass (MulOpposite.op (W.overlapMeridianClass hi hW))).map f).cast
      (insideSideToRoundMark b).symm (insideSideToRoundMark b).symm =
    ((toPathClass (MulOpposite.op (W.overlapMeridianClass hi hW))).map g).cast
      (insideZeroToRoundMark b).symm (insideZeroToRoundMark b).symm at hcast
  rw [hg, ← Path.Homotopic.Quotient.mk_cast] at hcast
  have H := congrArg (fun q : Arrow (insideCutoffRoundMark b).val
    (insideCutoffRoundMark b).val ↦
      q.cast (insideSideToRoundMark b) (insideSideToRoundMark b)) hcast
  rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at H
  exact H.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))

private theorem transport_vertical_pos (h k : Height) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧
      (bandStraighten.symm (k, (bandStraighten (h, r • Complex.I - 1)).2)).2 =
        s • Complex.I - 1 := by
  rcases lt_trichotomy r 1 with hl | he | hh
  · obtain ⟨s, hs, e⟩ := bandStraighten_transport_vertical h k ⟨hr, hl⟩
    exact ⟨s, hs.1, e⟩
  · subst r
    have hc : ‖(1 : ℝ) • Complex.I - 1 + 1‖ = 1 := by simp
    rw [bandStraighten_crossing_circle h _ hc, ← bandStraighten_crossing_circle k _ hc]
    exact ⟨1, one_pos, congrArg Prod.snd (bandStraighten.symm_apply_apply (k, _))⟩
  · obtain ⟨s, hs, e⟩ := bandStraighten_outside_vertical h r hh
    rw [e]
    obtain ⟨u, hu, e'⟩ := bandStraighten_symm_outside_vertical k s hs
    exact ⟨u, zero_lt_one.trans hu, e'⟩

private theorem heightHalfRound_vertical_mem (b : Bool) (x : heightHalf b) {r : ℝ}
    (hr : 0 < r) (hz : x.val.val.1 = r • Complex.I - 1) (hh : x.val.val.2 ≤ 1 / 12) :
    heightHalfRound b x ∈ roundCover b true := by
  have hfix : planarize x.val.val = x.val.val := planarize_slice_fixed _ _ (Or.inr (by
    have hre : x.val.val.1.re = -1 := by simp [hz, Complex.real_smul]
    rw [Complex.normSq_apply, hre]
    nlinarith [sq_nonneg x.val.val.1.im]))
  change 0 < (planarize x.val.val).1.im + roundGap _
  rw [hfix, hz]
  have him : (r • Complex.I - 1).im = r := by simp [Complex.real_smul]
  rw [him]
  exact add_pos_of_pos_of_nonneg hr (abs_nonneg _)

private theorem sideToRound_vertical_mem (b : Bool) (x : coverSide b) {r : ℝ}
    (hr : 0 < r) (hz : x.val.val.1 = r • Complex.I - 1)
    (hh : |x.val.val.2| ≤ 1 / 12) (hb : 0 ≤ directed b x.val.val.2) :
    sideToRound b x ∈ roundCover b true := by
  let y := (heightHalfEquiv b).invFun x
  by_cases hc : cutoff ≤ directed b x.val.val.2
  · have hy : y.val.val = x.val.val := congrArg (fun z : coverSide b ↦ z.val.val)
      (sideMotion_fixed b 1 x hc)
    exact heightHalfRound_vertical_mem b y hr ((congrArg Prod.fst hy).trans hz)
      ((congrArg Prod.snd hy).trans_le (le_abs_self _ |>.trans hh))
  · have h : x.val.val.2 ∈ Height := by
      have hu := lt_of_not_ge hc
      cases b <;> simp [Height, directed] at hu hb ⊢ <;>
        constructor <;> linarith [show cutoff = 1 / 24 by rfl]
    let k := cutoffHeight b
    let h₀ : Height := ⟨x.val.val.2, h⟩
    have hy : y.val.val =
      ((bandStraighten.symm (k, (bandStraighten (h₀, x.val.val.1)).2)).2, k.val) :=
      sideMotion_one_coordinates b x (le_of_not_ge hc) h₀ k rfl rfl
    obtain ⟨s, hs, he⟩ := transport_vertical_pos h₀ k hr
    rw [← hz] at he
    exact heightHalfRound_vertical_mem b y hs ((congrArg Prod.fst hy).trans he)
      ((congrArg Prod.snd hy).trans_le k.property.2.le)

private def normalAccess : (b : Bool) →
    Path (overlapIntoSide b (outsideIntoOverlap outsideMark)) (insideIntoSide b insideMark)
  | false => restrictPath crossingLowerArc crossingLower crossingLowerArc_mem
  | true => restrictPath crossingUpperArc.symm crossingUpper
      (fun t ↦ crossingUpperArc_mem (unitInterval.symm t))

private def normalPhase (b : Bool) (t : I) : Circle :=
  if b then twistBoxLeftHalfCircle (unitInterval.symm t) else twistBoxRightHalfCircle t

private theorem normalAccess_coordinates (b : Bool) (t : I) :
    (normalAccess b t).val.val =
      ((1 - (normalPhase b t : ℂ).re / 12) • Complex.I - 1, (normalPhase b t : ℂ).im / 12) := by
  cases b <;> rfl

private theorem normalAccess_round_mem (b : Bool) (t : I) :
    sideToRound b (normalAccess b t) ∈ roundCover b true := by
  let z := (normalPhase b t : ℂ)
  have he := normalAccess_coordinates b t
  have hr := (Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe (normalPhase b t))
  have hi := (Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe (normalPhase b t))
  refine sideToRound_vertical_mem b (normalAccess b t) (r := 1 - z.re / 12)
    (by linarith [(abs_le.mp hr).2]) (congrArg Prod.fst he) ?_ ?_
  · rw [congrArg Prod.snd he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    exact (div_le_div_iff_of_pos_right (by norm_num)).mpr hi
  · cases b
    · change 0 ≤ -((Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).im / 12)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le t.property.1)
          (mul_le_of_le_one_right Real.pi_pos.le t.property.2))) (by norm_num))
    · change 0 ≤ (crossingUpperArc (unitInterval.symm t)).val.2
      change 0 ≤ (Circle.exp (Real.pi * ((unitInterval.symm t : I) : ℝ)) : ℂ).im / 12
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (unitInterval.symm t).property.1)
        (mul_le_of_le_one_right Real.pi_pos.le (unitInterval.symm t).property.2)) (by norm_num)

private theorem outsideMarkToRoundMark_round_mem (b : Bool) (t : I) :
    sideToRound b (outsideMarkToRoundMark b t) ∈ roundCover b true := by
  have hv (h : Height) : ∃ r : ℝ, 0 < r ∧ shiftHorizontal outsideCrossingMark h =
      r • Complex.I - 1 := by
    have hx : outsideCrossingMark.val.val.1 = (13 / 12 : ℝ) • Complex.I - 1 :=
      congrArg (fun z : ChartLinkComplement ↦ z.val.1) outsideCrossingMark_val
    unfold shiftHorizontal
    rw [hx]
    exact transport_vertical_pos (overlapHeight outsideCrossingMark) h (by norm_num)
  obtain ⟨r, hr, hz⟩ : ∃ r : ℝ, 0 < r ∧
      (outsideMarkToRoundMark b t).val.val.1 = r • Complex.I - 1 := hv _
  have hh : (outsideMarkToRoundMark b t).val.val.2 = (t : ℝ) * directed b cutoff := by
    change (1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * directed b cutoff = _
    ring
  apply sideToRound_vertical_mem b _ hr hz
  · rw [hh, abs_mul, abs_of_nonneg t.property.1]
    have hcut : |directed b cutoff| = cutoff := by cases b <;> norm_num [directed, cutoff]
    rw [hcut]
    linarith [mul_le_of_le_one_left (show 0 ≤ cutoff by norm_num [cutoff]) t.property.2,
      show cutoff = 1 / 24 by rfl]
  · rw [hh]
    cases b <;> simp [directed, cutoff, t.property.1]

private theorem outsideMarkToCutoffCircle_round_mem (b : Bool) (t : I) :
    sideToRound b (outsideMarkToCutoffCircle b t) ∈ roundCover b true := by
  have he : outsideMarkToCutoffCircle b = (outsideMarkToRoundMark b).trans
      ((outsideCircuitCutoffTrace b).map (roundIntoSide b).continuous) := Path.ext rfl
  rw [he, Path.trans_apply]
  split_ifs
  · exact outsideMarkToRoundMark_round_mem b _
  · change sideToRound b (roundIntoSide b (outsideCircuitCutoffTrace b _)) ∈ roundCover b true
    rw [sideToRound_section]
    exact outsideCircuitCutoffTrace_mem b _

private def nativeInsideAccess (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    Path (nativeSideMark b) (insideIntoSide b insideMark) :=
  ((v.map (into (roundCover b true)).continuous).map (roundIntoSide b).continuous).trans
    ((outsideMarkToCutoffCircle b).symm.trans (normalAccess b))

set_option backward.isDefEq.respectTransparency false in
private theorem nativeInsideAccess_class (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    Path.Homotopic.Quotient.mk (nativeInsideAccess b v) =
      outsideMarkWhisker b (Path.Homotopic.Quotient.mk v) ▷
        Path.Homotopic.Quotient.mk (normalAccess b) := by
  unfold nativeInsideAccess outsideMarkWhisker
  simp only [← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem nativeInsideAccess_round_mem (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) (t : I) :
    sideToRound b (nativeInsideAccess b v t) ∈ roundCover b true := by
  unfold nativeInsideAccess
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · change sideToRound b (roundIntoSide b (v _).val) ∈ roundCover b true
    rw [sideToRound_section]
    exact Subtype.property _
  · exact outsideMarkToCutoffCircle_round_mem b _
  · exact normalAccess_round_mem b _

private theorem sideToRound_nativeMark (b : Bool) :
    sideToRound b (nativeSideMark b) = roundHalfMark b 2 :=
  sideToRound_section b (roundHalfMark b 2)

private def nativeInsideRoundAccess (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    Path (roundStar b).center (insideCutoffRoundMark b) :=
  (restrictPath ((nativeInsideAccess b v).map (sideToRound b).continuous) (roundCover b true)
    (nativeInsideAccess_round_mem b v)).cast
      (Subtype.ext (sideToRound_nativeMark b).symm) (Subtype.ext (insideSideToRoundMark b).symm)

private theorem sideToRound_map_injective (b : Bool) (x : coverSide b) :
    Function.Injective (fun p : Arrow x x ↦ p.map (sideToRound b)) := by
  let e := (heightHalfEquiv b).symm.trans (heightHalfRound b).toHomotopyEquiv
  intro p q h
  have H := (e.fundamentalGroup_map_bijective x).1
    (congrArg FundamentalGroup.fromPath h)
  exact congrArg FundamentalGroup.toPath H

set_option backward.isDefEq.respectTransparency false in
private theorem roundSectionLoop (b : Bool) (g : Loops (roundHalf b) (roundHalfMark b 2)) :
    ((toPathClass (nativeSideLoopTransport b g)).map (sideToRound b)).cast
      (sideToRound_nativeMark b).symm (sideToRound_nativeMark b).symm =
      toPathClass g := by
  rw [nativeSideLoopTransport_toPathClass]
  induction (toPathClass g) using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    exact sideToRound_section b (p t)

private theorem cast_basedArrow {X : Type*} [TopologicalSpace X] {o x o' x' : X}
    (a : Arrow o x) (g : Arrow x' x') (ho : o' = o) (hx : x = x') :
    (a ▷ g.cast hx hx ▷ a.symm).cast ho ho =
      a.cast ho hx.symm ▷ g ▷ (a.cast ho hx.symm).symm := by
  subst o' x'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem castLoop_injective {X : Type*} [TopologicalSpace X] {x y : X} (e : y = x) :
    Function.Injective (fun p : Arrow x x ↦ p.cast e e) := by
  subst y
  intro p q h
  simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using h

set_option backward.isDefEq.respectTransparency false in
private theorem insideOuterMeridian_native_word (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b))
    (W : InsideMeridianWhisker crossingZeroHeight 0)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    mapBasedLoops (insideIntoSide b) (outsideMarkWhisker b (Path.Homotopic.Quotient.mk v) ▷
      Path.Homotopic.Quotient.mk (normalAccess b)) (MulOpposite.op (W.overlapMeridianClass
      (by decide) hW)) =
      nativeSideLoopTransport b (if b then ((roundStar b).stableLetter () 0)⁻¹
        else (roundStar b).stableLetter () 0) := by
  obtain ⟨V, _, hV, _, hsmall, _⟩ := exists_insideCommonMeridianWhiskers (cutoffHeight b)
  let l := Path.Homotopic.Quotient.mk (nativeInsideRoundAccess b v)
  have hw := insideCutoffRoundLoop_eq b V hV l
  have hw' : V.meridianBall.basedRoundMeridian b (cutoffHeight_le b)
      (l ▷ Path.Homotopic.Quotient.mk ((insideCutoffRoundPath b).trans
        (outerRoundWhisker b V hV))) =
      if b then ((roundStar b).stableLetter () 0)⁻¹ else (roundStar b).stableLetter () 0 := by
    cases b
    · exact V.meridianBall.basedRoundMeridian_lower _ _ hsmall.1
    · exact V.meridianBall.basedRoundMeridian_upper _ _ hsmall.1
  apply toPathClass_injective
  apply sideToRound_map_injective
  apply castLoop_injective (sideToRound_nativeMark b).symm
  dsimp only
  rw [roundSectionLoop, ← hw', ← hw, toPathClass_toLoop, ← nativeInsideAccess_class,
    toPathClass_mapBasedLoops, map_trans, map_trans, map_rev,
    ← Path.Homotopic.Quotient.map_comp,
    sideToRound_meridian b W (by decide) hW V, Path.Homotopic.Quotient.mk_cast,
    cast_basedArrow]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeSideAtOutside_normal (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b))
    (g : crossingChartStar.OverlapGroup () true) :
    nativeSideAtOutside b (Path.Homotopic.Quotient.mk v)
      (mapBasedLoops (insideIntoSide b)
        (outsideMarkWhisker b (Path.Homotopic.Quotient.mk v) ▷
          Path.Homotopic.Quotient.mk (normalAccess b)) g) =
      mapBasedLoops ((into (coverSide b)).comp (insideIntoSide b))
        ((Path.Homotopic.Quotient.mk (normalAccess b)).map (into (coverSide b))) g := by
  rw [← MonoidHom.comp_apply, nativeSideAtOutside, mapBasedLoops_comp, map_trans, map_rev,
    left_cancelled]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem crossingChartStar_fromU_inside (g : crossingChartStar.OverlapGroup () true) :
    crossingChartStar.fromU (crossingChartStar.left () true g) =
      mapBasedLoops ((into (coverSide true)).comp (insideIntoSide true))
        ((Path.Homotopic.Quotient.mk (normalAccess true)).map (into (coverSide true))) g := by
  rw [StarCover.fromU, StarCover.left, ← MonoidHom.comp_apply, mapBasedLoops_comp,
    Path.Homotopic.Quotient.refl_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem crossingChartStar_fromV_inside (g : crossingChartStar.OverlapGroup () true) :
    crossingChartStar.fromV () (crossingChartStar.right () true g) =
      mapBasedLoops ((into (coverSide false)).comp (insideIntoSide false))
        ((Path.Homotopic.Quotient.mk (normalAccess false)).map (into (coverSide false))) g := by
  rw [StarCover.fromV, StarCover.right, ← MonoidHom.comp_apply, mapBasedLoops_comp]
  have h : crossingChartStar.connectingPath () crossingChartStar.preferred =
      Path.Homotopic.Quotient.refl crossingChartStar.basepoint := by
    change (Path.Homotopic.Quotient.mk (Path.refl crossingChartStar.center)).map
      (into crossingUpper) ▷
      ((Path.Homotopic.Quotient.mk (Path.refl (crossingChartStar.sideBasepoint ()))).map
        (into crossingLower)).symm = _
    simp only [Path.Homotopic.Quotient.mk_refl, map_refl, rev_refl,
      Path.Homotopic.Quotient.refl_trans]
    rfl
  rw [h, Path.Homotopic.Quotient.refl_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The negative outer strand meridian in the marked crossing presentation is represented
by the inverse first upper letter and the first lower letter, with the normal semicircles
as the paths to the inside overlap (X, lines 947–955 and 1034–1039). -/
theorem insideOuterMeridian_nativeWords
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false))
    (W : InsideMeridianWhisker crossingZeroHeight 0)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    let g : crossingChartStar.OverlapGroup () true :=
      MulOpposite.op (W.overlapMeridianClass (by decide) hW)
    crossingChartStar.fromU (crossingChartStar.left () true g) =
      (nativeSideAtOutside true (Path.Homotopic.Quotient.mk u) (nativeSideLetter true 0))⁻¹ ∧
    crossingChartStar.fromV () (crossingChartStar.right () true g) =
      nativeSideAtOutside false (Path.Homotopic.Quotient.mk v) (nativeSideLetter false 0) := by
  dsimp only
  constructor
  · rw [crossingChartStar_fromU_inside, ← nativeSideAtOutside_normal true u,
      insideOuterMeridian_native_word true u W hW]
    rw [ite_eq_left (show true = true from rfl)]
    exact map_inv ((nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)).comp
      (nativeSideLoopTransport true).toMonoidHom)
      ((roundStar true).stableLetter () (Fin.castSucc 0))
  · rw [crossingChartStar_fromV_inside, ← nativeSideAtOutside_normal false v,
      insideOuterMeridian_native_word false v W hW, ite_eq_right Bool.false_ne_true]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual marked cover identifies the two outer inside words by conjugation
with its nonpreferred stable letter (X, lines 947–955 and 1034–1039). -/
theorem insideOuterMeridian_chart_relation
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false)) :
    let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
    let L := nativeSideAtOutside false (Path.Homotopic.Quotient.mk v)
    let q : PathGroup ChartLinkComplement (crossingMark false) :=
      crossingChartStar.stableLetter () true
    (U (nativeSideLetter true 0))⁻¹ = q * L (nativeSideLetter false 0) * q⁻¹ := by
  obtain ⟨V, _, hV, _, _⟩ := exists_insideOverlapMeridianBasis 1 zero_lt_one
  let W : InsideMeridianWhisker crossingZeroHeight 0 := V 0
  have hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1 := (hV 0).2.1
  let g : crossingChartStar.OverlapGroup () true :=
    MulOpposite.op (W.overlapMeridianClass (by decide) hW)
  obtain ⟨hu, hv⟩ := insideOuterMeridian_nativeWords u v W hW
  exact hu.symm.trans ((crossingChartStar.compat () true g).trans
    (congrArg (MulAut.conj (crossingChartStar.stableLetter () true)) hv))

private theorem conjugateInverseWord {G : Type*} [Group G]
    (q u l : G) (h : u⁻¹ = q * l * q⁻¹) : q⁻¹ * u⁻¹ * q = l := by
  rw [h]
  group

set_option backward.isDefEq.respectTransparency false in
/-- The two physical outer meridians identify the inverse upper native letters
by conjugation with the inverse of the nonpreferred stable letter
(X, lines 1034–1039). -/
theorem outerMeridians_chart_relation
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false)) :
    let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
    let q : PathGroup ChartLinkComplement (crossingMark false) :=
      crossingChartStar.stableLetter () true
    q⁻¹ * (U (nativeSideLetter true 0))⁻¹ * q = (U (nativeSideLetter true 1))⁻¹ := by
  let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
  let L := nativeSideAtOutside false (Path.Homotopic.Quotient.mk v)
  let q : PathGroup ChartLinkComplement (crossingMark false) :=
    crossingChartStar.stableLetter () true
  change q⁻¹ * (U (nativeSideLetter true 0))⁻¹ * q = (U (nativeSideLetter true 1))⁻¹
  have h := insideOuterMeridian_chart_relation u v
  have hL := outsideOuterMeridian_lowerNativeLetter (Path.Homotopic.Quotient.mk u)
    (Path.Homotopic.Quotient.mk v)
  exact (conjugateInverseWord q (U (nativeSideLetter true 0)) (L (nativeSideLetter false 0))
    h).trans hL

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

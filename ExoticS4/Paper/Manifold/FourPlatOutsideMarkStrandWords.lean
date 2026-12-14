import ExoticS4.Paper.Manifold.FourPlatCrossingAssembly
import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideMarkLowerWord
import ExoticS4.Paper.Manifold.FourPlatOutsideMarkAnnularPath

/-!
# The positive strand meridians based at the original outside marking

The outside access from the original marking ends at the exact preimage of the outer
annular endpoint. Given the meridian accesses and a common basing in each half,
this gives the lower and upper words of the positive meridians (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Metric Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The native outer annular endpoint at the cutoff (X, lines 947–955 and 1034–1039). -/
abbrev outsideCutoffRay (b : Bool) : Slice (cutoffHeight b) :=
  outsideRayBase (cutoffHeight b) (Real.sqrt ((cutoffHeight b).val / 2 + 7 / 16))
    (Real.sqrt_pos.mpr (by linarith [(cutoffHeight b).property.1]))

/-- The outer annular endpoint in the positive transverse piece at the cutoff
(X, lines 947–955 and 1034–1039). -/
abbrev outsideCutoffAnnularBase (b : Bool) : roundCover b true :=
  roundOuterBase b (cutoffHeight b) (cutoffHeight_le b)

/-- The selected cutoff ray starts at the outer endpoint of the annular access
(X, lines 947–955 and 1034–1039). -/
theorem outsideCutoffRay_eq (b : Bool) :
    outsideCutoffRay b = sliceAnnularPoint (cutoffHeight b) (0, 1) := by
  apply Subtype.ext
  rw [sliceAnnularPoint_outer_val]
  change (Real.sqrt ((cutoffHeight b).val / 2 + 7 / 16) : ℂ) * Complex.I =
    (Real.sqrt (sliceAnnulusRadiusSq (cutoffHeight b) 0) : ℂ) * Complex.I
  simp [sliceAnnulusRadiusSq]

private def cutoffSliceToRound (b : Bool) : C(Slice (cutoffHeight b), roundHalf b) :=
  (heightHalfRound b).toContinuousMap.comp
    (nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_le b))

private theorem zeroToRoundHalf_bandSliceToZero (b : Bool) (x : Slice (cutoffHeight b)) :
    zeroToRoundHalf b (bandSliceToZero (cutoffHeight b) x) = cutoffSliceToRound b x := by
  change roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
    (slicePlanarAuto (cutoffHeight b) ((bandSliceToZero (cutoffHeight b)).symm
      (bandSliceToZero (cutoffHeight b) x))) = _
  rw [Homeomorph.symm_apply_apply]
  exact (heightHalfRound_nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_le b) x).symm

private theorem outsideCutoffAnnularBase_eq (b : Bool) :
    (outsideCutoffAnnularBase b).val = cutoffSliceToRound b (outsideCutoffRay b) := by
  rw [← zeroToRoundHalf_bandSliceToZero, outsideCutoffRay_eq]
  exact (zeroToRoundHalf_annularBaseZero b).symm

/-- The native cutoff loop in round coordinates (X, lines 947–955 and 1034–1039). -/
def outsideCutoffLoopRound (b : Bool) (γ : Path (outsideCutoffRay b) (outsideCutoffRay b)) :
    Path (outsideCutoffAnnularBase b).val (outsideCutoffAnnularBase b).val :=
  (γ.map (cutoffSliceToRound b).continuous).cast (outsideCutoffAnnularBase_eq b)
    (outsideCutoffAnnularBase_eq b)

/-- The cutoff loop carried to the common zero plane by band straightening
(X, lines 947–955 and 1034–1039). -/
def outsideCutoffLoopZero (b : Bool) (γ : Path (outsideCutoffRay b) (outsideCutoffRay b)) :
    Path (annularBaseZero b) (annularBaseZero b) :=
  let e := congrArg (bandSliceToZero (cutoffHeight b)) (outsideCutoffRay_eq b).symm
  (γ.map (bandSliceToZero (cutoffHeight b)).continuous).cast e e

/-- In the common zero plane, whisker the cutoff image by the original outside access
(X, lines 947–955 and 1034–1039). -/
def outsideMarkedZeroLoop (b : Bool) (γ : Path (outsideCutoffRay b) (outsideCutoffRay b)) :
    Path (overlapProjectionZero outsideCrossingMark) (overlapProjectionZero outsideCrossingMark) :=
  let p := outsideMarkAnnularZeroPath b
  p.trans ((outsideCutoffLoopZero b γ).trans p.symm)

/-- Given a cutoff loop in the exterior of the crossing disk, the corresponding marked loop
in the common zero plane stays in that exterior
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedZeroLoop_outside (b : Bool)
    (γ : Path (outsideCutoffRay b) (outsideCutoffRay b))
    (hγ : ∀ t, 1 < ‖(γ t).val + 1‖) (t : I) :
    1 < ‖(outsideMarkedZeroLoop b γ t).val + 1‖ := by
  let f (s : I) := ‖(outsideCutoffLoopZero b γ s).val + 1‖
  have hf : Continuous f :=
    ((continuous_subtypeVal.comp (outsideCutoffLoopZero b γ).continuous).add continuous_const).norm
  have hf₀ : 1 < f 0 := by
    change 1 < ‖(outsideCutoffLoopZero b γ 0).val + 1‖
    rw [(outsideCutoffLoopZero b γ).source]
    exact (annularBaseZero_upper_outside b).2
  have hcut (u : I) : 1 < f u := by
    by_contra! hu
    obtain ⟨s, hs⟩ := intermediate_value_univ u (0 : I) hf ⟨hu, hf₀.le⟩
    change ‖(bandStraighten (cutoffHeight b, (γ s).val)).2 + 1‖ = 1 at hs
    exact (hγ s).ne' ((bandStraighten_norm_one_iff _ _).mp hs)
  simp only [outsideMarkedZeroLoop, Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact outsideMarkAnnularZeroPath_outside b _
  · exact hcut _
  · exact outsideMarkAnnularZeroPath_outside b _

/-- The height-zero point of the original outside component over a point in the punctured exterior
(X, lines 947–955 and 1034–1039). -/
def zeroOutsideSidePoint (z : ZeroSlice) (hz : 1 < ‖z.val + 1‖) :
    Side ((closedBall (-1 : ℂ) 1)ᶜ) := by
  have hn : (z.val, (0 : ℝ)) ∈ ChartLinkComplement := by
    rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact z.property ⟨v, hv⟩
    · have h := congrArg Prod.fst hv
      change (v : ℂ) - 1 = z.val at h
      exact hz.ne' (by rw [← h, sub_add_cancel, Circle.norm_coe])
  refine ⟨⟨(z.val, 0), hn⟩, ⟨⟨?_, hz.ne'⟩, ?_⟩⟩
  · change |(0 : ℝ)| < 1 / 12
    norm_num
  · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le]
    exact hz

/-- The zero-plane outside marking has the original horizontal coordinate
(X, lines 947–955 and 1034–1039). -/
theorem outsideProjection_val :
    (overlapProjectionZero outsideCrossingMark).val = (crossingMark false).val.1 := by
  change (bandStraighten (overlapHeight outsideCrossingMark, outsideCrossingMark.val.val.1)).2 = _
  rw [outsideCrossingMark_val]
  exact bandStraighten_zero_height _

/-- An actual loop in the outside component at the original marking. The based cutoff loop
is carried to the common zero plane by the band straightening and whiskered by the selected
outside access (X, lines 947–955 and 1034–1039). -/
def outsideMarkedCutoffLoop (b : Bool) (γ : Path (outsideCutoffRay b) (outsideCutoffRay b))
    (hγ : ∀ t, 1 < ‖(γ t).val + 1‖) : Path outsideMark outsideMark := by
  let p := outsideMarkedZeroLoop b γ
  have hp := outsideMarkedZeroLoop_outside b γ hγ
  refine
    { toFun := fun t => zeroOutsideSidePoint (p t) (hp t)
      continuous_toFun := ?_
      source' := ?_
      target' := ?_ }
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtypeVal.comp p.continuous).prodMk continuous_const
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((congrArg Subtype.val p.source).trans outsideProjection_val) rfl
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((congrArg Subtype.val p.target).trans outsideProjection_val) rfl

/-- Given a cutoff loop in the exterior of the crossing disk, its height-zero lift projects to
the prescribed marked loop
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedCutoffLoop_projection (b : Bool)
    (γ : Path (outsideCutoffRay b) (outsideCutoffRay b))
    (hγ : ∀ t, 1 < ‖(γ t).val + 1‖) (t : I) :
    overlapProjectionZero (outsideIntoOverlap (outsideMarkedCutoffLoop b γ hγ t)) =
      outsideMarkedZeroLoop b γ t :=
  Subtype.ext (bandStraighten_zero_height _)

private def outsideCutoffMarkToAnnular (b : Bool) :
    Path ((heightHalfEquiv b).toFun (cutoffOverlap b outsideCrossingMark))
      (roundIntoSide b (outsideCutoffAnnularBase b).val) :=
  ((outsideMarkAnnularRoundPath b).map (roundIntoSide b).continuous).cast
    (roundIntoSide_cutoffMark b).symm rfl

private def outsideOverlapMarkToAnnular (b : Bool) :
    Path (overlapIntoSide b outsideCrossingMark)
      (roundIntoSide b (outsideCutoffAnnularBase b).val) :=
  (cutoffMarkTrace b outsideCrossingMark).trans (outsideCutoffMarkToAnnular b)

/-- From the original outside marking, follow the cutoff trace and the selected exterior
access to the outer annular endpoint (X, lines 947–955 and 1034–1039). -/
def outsideMarkToAnnularBase (b : Bool) :
    Path (overlapIntoSide b (outsideIntoOverlap outsideMark))
      (roundIntoSide b (outsideCutoffAnnularBase b).val) :=
  (outsideOverlapMarkToAnnular b).cast (congrArg (overlapIntoSide b) outsideIntoOverlap_mark) rfl

/-- The path to the annular endpoint is the cutoff trace followed by the exterior access
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkToAnnularBase_decomp (b : Bool) :
    outsideMarkToAnnularBase b = (outsideMarkToRoundMark b).trans
      ((outsideMarkAnnularRoundPath b).map (roundIntoSide b).continuous) :=
  Path.ext rfl

/-- Given a path class to the outer annular endpoint, use it to base the two exterior
meridians at the preferred point of the native half
(X, lines 947–955 and 1034–1039). -/
def outsideMarkAnnularWhisker (b : Bool)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b)) :
    Arrow (nativeSideMark b) (overlapIntoSide b (outsideIntoOverlap outsideMark)) :=
  (l.map (into (roundCover b true))).map (roundIntoSide b) ▷
    (Path.Homotopic.Quotient.mk (outsideMarkToAnnularBase b)).symm

set_option maxHeartbeats 500000 in
-- Comparing the concatenated paths requires reducing the native and round subtype casts.
/-- Given a cutoff loop in the exterior of the crossing disk, inclusion of the marked
loop into the native half is homotopic to the round cutoff loop conjugated by the
access from the original outside marking (X, lines 947–955 and 1034–1039). -/
private theorem outsideMarkedCutoffLoop_cutoff_comparison (b : Bool)
    (γ : Path (outsideCutoffRay b) (outsideCutoffRay b)) (hγ : ∀ t, 1 < ‖(γ t).val + 1‖) :
    ((outsideMarkedCutoffLoop b γ hγ).map
      ((overlapIntoSide b).comp outsideIntoOverlap).continuous).Homotopic
      ((outsideMarkToAnnularBase b).trans
        (((outsideCutoffLoopRound b γ).map (roundIntoSide b).continuous).trans
          (outsideMarkToAnnularBase b).symm)) := by
  let δ := ((outsideMarkedCutoffLoop b γ hγ).map outsideIntoOverlap.continuous).cast
    outsideIntoOverlap_mark.symm outsideIntoOverlap_mark.symm
  let p := cutoffMarkTrace b outsideCrossingMark
  let q := outsideCutoffMarkToAnnular b
  let c := (outsideCutoffLoopRound b γ).map (roundIntoSide b).continuous
  let e : (zeroOverlapIntoSide b) outsideCrossingMark =
      (heightHalfEquiv b).toFun (cutoffOverlap b outsideCrossingMark) :=
    roundIntoSide_cutoffMark b
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
  have hp := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    (overlapIntoSide_pi1_zero b outsideCrossingMark g)
  rw [MulEquiv.symm_apply_apply, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
    FundamentalGroup.mapOfEq_apply] at hp
  have he := congrArg FundamentalGroup.toPath hp
  change (Path.Homotopic.Quotient.mk δ).map (overlapIntoSide b) =
    Path.Homotopic.Quotient.mk p ▷
      ((Path.Homotopic.Quotient.mk δ).map (zeroOverlapIntoSide b)).cast e.symm e.symm ▷
      (Path.Homotopic.Quotient.mk p).symm at he
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast] at he
  have htarget :
      ((δ.map (zeroOverlapIntoSide b).continuous).cast e.symm e.symm) =
        q.trans (c.trans q.symm) := by
    apply Path.ext
    funext t
    have H (s : I) : overlapProjectionZero (δ s) = outsideMarkedZeroLoop b γ s :=
      outsideMarkedCutoffLoop_projection b γ hγ s
    change roundIntoSide b (zeroToRoundHalf b (overlapProjectionZero (δ t))) = _
    rw [H t]
    simp only [outsideMarkedZeroLoop, q, outsideCutoffMarkToAnnular, outsideMarkAnnularRoundPath,
      c, outsideCutoffLoopRound, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
      Function.comp_apply]
    split_ifs
    · rfl
    · rw [← zeroToRoundHalf_bandSliceToZero]
      rfl
    · rfl
  rw [htarget] at he
  have hm : (δ.map (overlapIntoSide b).continuous).Homotopic
      ((p.trans q).trans (c.trans (p.trans q).symm)) := by
    apply Path.Homotopic.Quotient.eq.mp
    rw [he]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      rev_trans, Path.Homotopic.Quotient.trans_assoc]
  exact hm.pathCast (congrArg (overlapIntoSide b) outsideIntoOverlap_mark)
    (congrArg (overlapIntoSide b) outsideIntoOverlap_mark)

set_option backward.isDefEq.respectTransparency false in
/-- Given a cutoff loop in the exterior of the crossing disk and a path class to the
outer annular endpoint in the positive transverse piece, the native marked loop maps
to the based cutoff loop (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedCutoffLoop_intoSide (b : Bool)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b))
    (γ : Path (outsideCutoffRay b) (outsideCutoffRay b)) (hγ : ∀ t, 1 < ‖(γ t).val + 1‖) :
    mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap) (outsideMarkAnnularWhisker b l)
        (toLoop (Path.Homotopic.Quotient.mk (outsideMarkedCutoffLoop b γ hγ))) =
      nativeSideLoopTransport b (toLoop (l.map (into (roundCover b true)) ▷
        Path.Homotopic.Quotient.mk (outsideCutoffLoopRound b γ) ▷
        (l.map (into (roundCover b true))).symm)) := by
  apply toPathClass_injective
  simp only [toPathClass_mapBasedLoops, toPathClass_toLoop, outsideMarkAnnularWhisker,
    nativeSideLoopTransport_toPathClass, ← Path.Homotopic.Quotient.mk_map]
  rw [Path.Homotopic.Quotient.eq.mpr (outsideMarkedCutoffLoop_cutoff_comparison b γ hγ)]
  rw [map_trans, map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, rev_trans,
    rev_rev, Path.Homotopic.Quotient.trans_assoc, left_cancelled]

/-- A small meridian of the positive inner strand at the selected cutoff
(X, lines 947–955 and 1034–1039). -/
abbrev OutsideCutoffInnerAccess (b : Bool) :=
  OutsideMeridianAccess (cutoffHeight b) 2 (Real.sqrt ((cutoffHeight b).val / 2 + 3 / 8))
    (Real.sqrt_pos.mpr (by linarith [(cutoffHeight b).property.1]))

/-- A small meridian of the positive outer strand at the selected cutoff
(X, lines 947–955 and 1034–1039). -/
abbrev OutsideCutoffOuterAccess (b : Bool) :=
  OutsideMeridianAccess (cutoffHeight b) 3 (Real.sqrt ((cutoffHeight b).val / 2 + 7 / 16))
    (Real.sqrt_pos.mpr (by linarith [(cutoffHeight b).property.1]))

/-- Given a meridian ball about an exterior puncture and a path to its meridian in the
exterior, the based meridian stays in the exterior (X, lines 947–955 and 1034–1039). -/
private theorem basedExteriorMeridian_outside {h : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i) {x : Slice h} (p : Path x (B.meridian 1))
    (hp : ∀ t, 1 < ‖(p t).val + 1‖) (t : I) :
    1 < ‖(((p.trans B.meridianLoop).trans p.symm) t).val + 1‖ := by
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact hp _
  · have hm (s : I) : 1 < ‖(B.meridianLoop s).val + 1‖ := by
      have hm := B.meridian_in_side (Circle.expLoop s)
      rw [originalPunctureSide, ite_eq_right (not_lt.mpr hi), mem_compl_iff, mem_closedBall,
        dist_eq_norm, sub_neg_eq_add, not_le] at hm
      exact hm
    exact hm _
  · exact hp _

/-- The native positive inner meridian with its inward annular access
(X, lines 947–955 and 1034–1039). -/
def outsideCutoffInnerMeridian (b : Bool) (A : OutsideCutoffInnerAccess b) :
    Path (outsideCutoffRay b) (outsideCutoffRay b) :=
  let p := (outsideAnnularSpoke (cutoffHeight b)).trans A.whisker
  (p.trans A.meridianBall.meridianLoop).trans p.symm

/-- The native positive outer meridian with its fixed access
(X, lines 947–955 and 1034–1039). -/
def outsideCutoffOuterMeridian (b : Bool) (B : OutsideCutoffOuterAccess b) :
    Path (outsideCutoffRay b) (outsideCutoffRay b) :=
  (B.whisker.trans B.meridianBall.meridianLoop).trans B.whisker.symm

/-- Given the small inner-strand meridian and its access, the based cutoff meridian
lies outside the crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem outsideCutoffInnerMeridian_outside (b : Bool) (A : OutsideCutoffInnerAccess b)
    (t : I) :
    1 < ‖(outsideCutoffInnerMeridian b A t).val + 1‖ := by
  apply basedExteriorMeridian_outside (by decide)
  intro s
  rw [Path.trans_apply]
  split_ifs
  · exact outsideAnnularSpoke_outside _ _
  · exact A.outside _

/-- Given the small outer-strand meridian and its access, the based cutoff meridian
lies outside the crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem outsideCutoffOuterMeridian_outside (b : Bool) (B : OutsideCutoffOuterAccess b)
    (t : I) :
    1 < ‖(outsideCutoffOuterMeridian b B t).val + 1‖ :=
  basedExteriorMeridian_outside (by decide) B.meridianBall B.whisker B.outside t

/-- The positive meridian of the inner positive strand, at the original outside marking,
formed using the actual annular and terminal access at the cutoff (X, lines 947–955 and
1034–1039). -/
def outsideMarkedInnerMeridian (b : Bool) (A : OutsideCutoffInnerAccess b) :
    Path outsideMark outsideMark :=
  outsideMarkedCutoffLoop b (outsideCutoffInnerMeridian b A)
    (outsideCutoffInnerMeridian_outside b A)

/-- The positive meridian of the outer positive strand, at the original outside marking,
formed using the fixed exterior access at the cutoff (X, lines 947–955 and 1034–1039). -/
def outsideMarkedOuterMeridian (b : Bool) (B : OutsideCutoffOuterAccess b) :
    Path outsideMark outsideMark :=
  outsideMarkedCutoffLoop b (outsideCutoffOuterMeridian b B)
    (outsideCutoffOuterMeridian_outside b B)

/-- Given the inner meridian access and a basing in the positive transverse piece,
the round loop class is the one based by the radial path
(X, lines 947–955 and 1034–1039). -/
private theorem innerMeridian_round_eq (b : Bool) (A : OutsideCutoffInnerAccess b)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b)) :
    toLoop (l.map (into (roundCover b true)) ▷
      Path.Homotopic.Quotient.mk (outsideCutoffLoopRound b (outsideCutoffInnerMeridian b A)) ▷
      (l.map (into (roundCover b true))).symm) =
        roundBasedViaRadial b true (cutoffHeight b) (cutoffHeight_le b) l
          (innerMeridianAtAnnulus A b (cutoffHeight_le b)) :=
  outsideInnerMeridian_native_eq_twisted A b (cutoffHeight_le b) l

private def outsideOuterWhiskerAbove (b : Bool) (B : OutsideCutoffOuterAccess b) :
    Path (outsideCutoffAnnularBase b) (B.meridianBall.roundMeridianBase b (cutoffHeight_le b)) :=
  (outsideWhiskerAbove B b (cutoffHeight_le b)).cast (Subtype.ext
    (congrArg (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b))
      (outsideCutoffRay_eq b).symm)) rfl

set_option backward.isDefEq.respectTransparency false in
/-- Given the outer meridian access and a basing in the positive transverse piece,
the round loop class is the meridian based along the mapped access
(X, lines 947–955 and 1034–1039). -/
private theorem outerMeridian_round_eq (b : Bool) (B : OutsideCutoffOuterAccess b)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b)) :
    toLoop (l.map (into (roundCover b true)) ▷
      Path.Homotopic.Quotient.mk (outsideCutoffLoopRound b (outsideCutoffOuterMeridian b B)) ▷
      (l.map (into (roundCover b true))).symm) =
        B.meridianBall.basedRoundMeridian b (cutoffHeight_le b)
          (l ▷ Path.Homotopic.Quotient.mk (outsideOuterWhiskerAbove b B)) := by
  let m := B.meridianBall.roundMeridian b (cutoffHeight_le b)
  let w := (outsideOuterWhiskerAbove b B).map (into (roundCover b true)).continuous
  have he : outsideCutoffLoopRound b (outsideCutoffOuterMeridian b B) =
      (w.trans (m.cast m.source m.source)).trans w.symm := by
    apply Path.ext
    funext t
    change cutoffSliceToRound b
      (((B.whisker.trans B.meridianBall.meridianLoop).trans B.whisker.symm) t) =
      ((w.trans (m.cast m.source m.source)).trans w.symm) t
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe]
    split_ifs
    · exact B.roundWhisker_native b (cutoffHeight_le b) _
    · exact B.meridianBall.nativeMeridian_round b (cutoffHeight_le b) _
    · exact B.roundWhisker_native b (cutoffHeight_le b) _
  apply toPathClass_injective
  simp only [toPathClass_toLoop, StrandMeridianBall.basedRoundMeridian, he, map_trans,
    ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- Given the inner-strand meridian access and a basing in the upper half, the marked
meridian gives the annular conjugate of the inverse second letter
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedInnerMeridian_upper_word (A : OutsideCutoffInnerAccess true)
    (l : Arrow (roundStar true).center (outsideCutoffAnnularBase true)) :
    let u := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
    mapBasedLoops ((overlapIntoSide true).comp outsideIntoOverlap)
        (outsideMarkAnnularWhisker true l)
        (toLoop (Path.Homotopic.Quotient.mk (outsideMarkedInnerMeridian true A))) =
      u⁻¹ * u⁻¹ * (nativeSideLetter true 1)⁻¹ * u * u := by
  dsimp only [outsideMarkedInnerMeridian]
  rw [outsideMarkedCutoffLoop_intoSide]
  erw [innerMeridian_round_eq _ A l]
  have hw := outsideInnerMeridian_twisted_upper A (cutoffHeight_le true) l
  dsimp only at hw
  rw [hw]
  let e := nativeSideLoopTransport true
  let g₀ : Loops (roundHalf true) (roundHalfMark true 2) := (roundStar true).stableLetter () 0
  let g₁ : Loops (roundHalf true) (roundHalfMark true 2) := (roundStar true).stableLetter () 1
  let u := g₀ * g₁⁻¹
  let v := e g₀ * (e g₁)⁻¹
  change e (u⁻¹ * u⁻¹ * g₁⁻¹ * u * u) = v⁻¹ * v⁻¹ * (e g₁)⁻¹ * v * v
  have hm (x y) : e (x * y) = e x * e y := e.map_mul x y
  have hi (x) : e x⁻¹ = (e x)⁻¹ := map_inv e x
  simp only [u, v, hm, hi]

/-- Given the inner-strand meridian access and a basing in the lower half, the marked
meridian gives the second letter
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedInnerMeridian_lower_word (A : OutsideCutoffInnerAccess false)
    (l : Arrow (roundStar false).center (outsideCutoffAnnularBase false)) :
    mapBasedLoops ((overlapIntoSide false).comp outsideIntoOverlap)
        (outsideMarkAnnularWhisker false l)
        (toLoop (Path.Homotopic.Quotient.mk (outsideMarkedInnerMeridian false A))) =
      nativeSideLetter false 1 := by
  dsimp only [outsideMarkedInnerMeridian]
  rw [outsideMarkedCutoffLoop_intoSide]
  erw [innerMeridian_round_eq _ A l,
    outsideInnerMeridian_twisted_lower A (cutoffHeight_le false) l]
  rfl

/-- Given the outer-strand meridian access and a basing in the upper half, the marked
meridian gives the second letter
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedOuterMeridian_upper_word (B : OutsideCutoffOuterAccess true)
    (l : Arrow (roundStar true).center (outsideCutoffAnnularBase true)) :
    mapBasedLoops ((overlapIntoSide true).comp outsideIntoOverlap)
        (outsideMarkAnnularWhisker true l)
        (toLoop (Path.Homotopic.Quotient.mk (outsideMarkedOuterMeridian true B))) =
      nativeSideLetter true 1 := by
  dsimp only [outsideMarkedOuterMeridian]
  rw [outsideMarkedCutoffLoop_intoSide]
  erw [outerMeridian_round_eq _ B l]
  exact congrArg (nativeSideLoopTransport true)
    (outsideOuterMeridian_upper B (cutoffHeight_le true) l)

/-- Given the outer-strand meridian access and a basing in the lower half, the marked
meridian gives the inverse first letter (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedOuterMeridian_lower_word (B : OutsideCutoffOuterAccess false)
    (l : Arrow (roundStar false).center (outsideCutoffAnnularBase false)) :
    mapBasedLoops ((overlapIntoSide false).comp outsideIntoOverlap)
        (outsideMarkAnnularWhisker false l)
        (toLoop (Path.Homotopic.Quotient.mk (outsideMarkedOuterMeridian false B))) =
      (nativeSideLetter false 0)⁻¹ := by
  dsimp only [outsideMarkedOuterMeridian]
  rw [outsideMarkedCutoffLoop_intoSide]
  erw [outerMeridian_round_eq _ B l,
    outsideOuterMeridian_lower B (cutoffHeight_le false) l, map_inv]
  rfl

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

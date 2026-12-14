import ExoticS4.Paper.Manifold.FourPlatCrossingInsideHeightTransport
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideLowerWords
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideOverlapBasis
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideUpperWords

/-!
# The two positive inside meridian words under the native overlap inclusions

Both calculations use the same positive meridians at the original inside marking.
The actual cutoff slide and the vertical comparison give their preferred positive
transverse basings. See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Metric Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem atCutoff (b : Bool) : cutoff ≤ directed b (cutoffHeight b).val := by
  cases b <;> norm_num [cutoffHeight, directed]

private def roundToNative (b : Bool) : C(roundHalf b, coverSide b) :=
  (heightHalfEquiv b).toFun.comp (heightHalfRound b).symm.toContinuousMap

private theorem roundToNative_cutoff (b : Bool) :
    roundToNative b (insideCutoffRoundMark b).val =
      (heightHalfEquiv b).toFun (cutoffOverlap b insideMarkInOverlap) :=
  congrArg (heightHalfEquiv b).toFun
    ((heightHalfRound b).symm_apply_apply (cutoffOverlap b insideMarkInOverlap))

/-- The actual inclusion of the inside overlap component into the selected original side
(X, lines 947–955 and 1034–1039). -/
def insideOverlapIntoSide (b : Bool) : C(Side (ball (-1 : ℂ) 1), coverSide b) :=
  (overlapIntoSide b).comp insideComponentIntoOverlap

/-- Given an access path class `l` in the positive transverse piece from the preferred point to
the cutoff mark, map it into the native side and follow the native cutoff trace in reverse to
the original inside mark (X, lines 947–955 and 1034–1039). -/
def insideNativeMarkWhisker (b : Bool)
    (l : Arrow (roundStar b).center (insideCutoffRoundMark b)) :
    Arrow (nativeSideMark b) (insideOverlapIntoSide b insideMark) :=
  ((l.map (into (roundCover b true))).map (roundToNative b)).cast
    rfl (roundToNative_cutoff b).symm ▷
    (Path.Homotopic.Quotient.mk (cutoffMarkTrace b insideMarkInOverlap)).symm

/-- Given a positive transverse access path class `l` to the cutoff mark, the native inside
inclusion induces this homomorphism in traversal order using `insideNativeMarkWhisker b l`
as the basing path (X, lines 947–955 and 1034–1039). -/
def insideNativeOverlapMap (b : Bool)
    (l : Arrow (roundStar b).center (insideCutoffRoundMark b)) :
    Loops (Side (ball (-1 : ℂ) 1)) insideMark →* Loops (coverSide b) (nativeSideMark b) :=
  mapBasedLoops (insideOverlapIntoSide b) (insideNativeMarkWhisker b l)

private theorem bandSliceToZero_zero (w : Slice crossingZeroHeight) :
    bandSliceToZero crossingZeroHeight w = w :=
  Subtype.ext (bandStraighten_zero_height w.val)

private theorem insideTransportedMark_zero :
    insideTransportedMark crossingZeroHeight = insideSliceMark crossingZeroHeight := by
  apply (bandSliceToZero crossingZeroHeight).injective
  change bandSliceToZero crossingZeroHeight ((bandSliceToZero crossingZeroHeight).symm
    (overlapProjectionZero insideMarkInOverlap)) = _
  rw [Homeomorph.apply_symm_apply, bandSliceToZero_zero]
  exact insideDiskIntoZeroPlane_mark.symm

private theorem inCutoffCoordinates (b : Bool) (w : Slice (cutoffHeight b)) :
    zeroToRoundHalf b (bandSliceToZero (cutoffHeight b) w) =
      roundSliceLevel b (cutoffHeight b) (atCutoff b) (slicePlanarAuto (cutoffHeight b) w) := by
  change roundSliceLevel b (cutoffHeight b) (atCutoff b) (slicePlanarAuto (cutoffHeight b)
    ((bandSliceToZero (cutoffHeight b)).symm (bandSliceToZero (cutoffHeight b) w))) = _
  rw [Homeomorph.symm_apply_apply]

private theorem cutoffRound_mark (b : Bool) :
    (insideCutoffRoundMark b).val = zeroToRoundHalf b (overlapProjectionZero insideMarkInOverlap) :=
  ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) insideMarkInOverlap

private def cutoffRadial (b : Bool) : Path (insideCutoffRoundMark b).val
    (insideSliceRoundMark b).val :=
  (insideCutoffRoundPath b).map (into (roundCover b true)).continuous

private def cutoffMeridianAccess (b : Bool) {i : Fin 4}
    (W : InsideMeridianWhisker (cutoffHeight b) i) :
    Path (insideSliceRoundMark b).val (W.meridianBall.roundMeridian b (atCutoff b) 0) :=
  (W.untwisted.map (roundSliceLevel b (cutoffHeight b) (atCutoff b)).continuous).cast rfl
    (W.meridianBall.roundMeridian b (atCutoff b)).source

private def cutoffMeridianCircle (b : Bool) {i : Fin 4}
    (W : InsideMeridianWhisker (cutoffHeight b) i) :
    Path (W.meridianBall.roundMeridian b (atCutoff b) 0)
      (W.meridianBall.roundMeridian b (atCutoff b) 0) :=
  let γ := W.meridianBall.roundMeridian b (atCutoff b)
  γ.cast γ.source γ.source

private def cutoffMeridianRoundLoop (b : Bool) {i : Fin 4}
    (W : InsideMeridianWhisker (cutoffHeight b) i) :
    Path (insideCutoffRoundMark b).val (insideCutoffRoundMark b).val :=
  let a := (cutoffRadial b).trans (cutoffMeridianAccess b W)
  a.trans ((cutoffMeridianCircle b W).trans a.symm)

private theorem circuit_apply_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} {x' y' : Y} (f : X → Y) (a : Path x y) (m : Path y y)
    (a' : Path x' y') (m' : Path y' y') (ha : ∀ t, f (a t) = a' t)
    (hm : ∀ t, f (m t) = m' t) (t : I) :
    f ((a.trans (m.trans a.symm)) t) = (a'.trans (m'.trans a'.symm)) t := by
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs <;> first | exact ha _ | exact hm _

private theorem cutoffMeridianRoundLoop_eq (b : Bool) {i : Fin 4}
    (W : InsideMeridianWhisker (cutoffHeight b) i) :
    (((insideMeridianZeroLoop b W).map (zeroToRoundHalf b).continuous).cast
      (cutoffRound_mark b) (cutoffRound_mark b)) = cutoffMeridianRoundLoop b W := by
  let h := cutoffHeight b
  let f := roundSliceLevel b h (atCutoff b)
  let A := (insideCutoffPath b).trans W.whisker
  let a := (cutoffRadial b).trans (cutoffMeridianAccess b W)
  have ha (t : I) : f (slicePlanarAuto h (A t)) = a t := by
    dsimp only [A, a]
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rw [insideCutoffPath_fixed]
      exact (insideCutoffRoundPath_apply b _).symm
    · rfl
  have hc (t : I) : f (slicePlanarAuto h (W.meridianBall.meridianLoop t)) =
      cutoffMeridianCircle b W t := by
    apply congrArg f
    apply Subtype.ext
    change slicePlanarHomeo h.val (W.meridianBall.meridianLoop t).val =
      (W.meridianBall.meridianLoop t).val
    rw [slicePlanarHomeo_apply, W.meridianBall.meridianLoop_planarize]
  apply Path.ext
  funext t
  change zeroToRoundHalf b (bandSliceToZero h
      ((A.trans (W.meridianBall.meridianLoop.trans A.symm)) t)) =
    (a.trans ((cutoffMeridianCircle b W).trans a.symm)) t
  rw [inCutoffCoordinates]
  exact circuit_apply_eq (fun w ↦ f (slicePlanarAuto h w)) A W.meridianBall.meridianLoop
    a (cutoffMeridianCircle b W) ha hc t

private theorem diskMeridian_zero_homotopic {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i)
    (b : Bool) (V : InsideMeridianWhisker (cutoffHeight b) i) :
    (((W.whisker.trans W.meridianBall.meridianLoop).trans W.whisker.symm).cast
      insideDiskIntoZeroPlane_mark.symm insideDiskIntoZeroPlane_mark.symm).Homotopic
        (insideMeridianZeroLoop b V) := by
  let A := W.whisker.cast insideTransportedMark_zero rfl
  have hA (t : I) (ht : t ≠ 1) : 0 < (A t).val.im := W.im_pos t ht
  have hV (t : I) (ht : t ≠ 1) : 0 < (((insideCutoffPath b).trans V.whisker) t).val.im := by
    rw [Path.trans_apply]
    split_ifs
    · exact (insideCutoffPath_radial b _).2.2
    · apply V.im_pos
      intro he
      have hh := congrArg Subtype.val he
      apply ht
      apply Subtype.ext
      change 2 * t.val - 1 = 1 at hh
      change t.val = 1
      linarith
  have hom := insidePhysicalMeridianZeroLoop_homotopic W.meridianBall V.meridianBall
    A ((insideCutoffPath b).trans V.whisker) hA hV
  have he :
      insidePhysicalMeridianZeroLoop W.meridianBall A =
        ((W.whisker.trans (W.meridianBall.meridianLoop.trans W.whisker.symm)).cast
          insideDiskIntoZeroPlane_mark.symm insideDiskIntoZeroPlane_mark.symm) := by
    apply Path.ext
    funext t
    change bandSliceToZero crossingZeroHeight
      ((W.whisker.trans (W.meridianBall.meridianLoop.trans W.whisker.symm)) t) = _
    exact bandSliceToZero_zero _
  rw [he] at hom
  apply Path.Homotopic.trans _ hom
  exact (Path.Homotopic.trans_assoc W.whisker W.meridianBall.meridianLoop W.whisker.symm).pathCast
    insideDiskIntoZeroPlane_mark.symm insideDiskIntoZeroPlane_mark.symm

private def cutoffNativeLoop (b : Bool) {i : Fin 4}
    (V : InsideMeridianWhisker (cutoffHeight b) i) :
    Path ((heightHalfEquiv b).toFun (cutoffOverlap b insideMarkInOverlap))
      ((heightHalfEquiv b).toFun (cutoffOverlap b insideMarkInOverlap)) :=
  ((cutoffMeridianRoundLoop b V).map (roundToNative b).continuous).cast
    (roundToNative_cutoff b).symm (roundToNative_cutoff b).symm

private theorem map_cast_circuit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x x' : X} {y : Y} (f : C(X, Y)) (p : Path x x) (q : Path x' x')
    (hx : x' = x) (hy : y = f x) (hy' : y = f x') (hq : p.cast hx hx = q) :
    (p.map f.continuous).cast hy hy = (q.map f.continuous).cast hy' hy' := by
  subst q
  exact Path.ext rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCutoff_meridian {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1)
    (b : Bool) (V : InsideMeridianWhisker (cutoffHeight b) i) :
    ((W.overlapMeridianClass hi hW).toPath).map (insideOverlapIntoSide b) =
      Path.Homotopic.Quotient.mk (cutoffMarkTrace b insideMarkInOverlap) ▷
        Path.Homotopic.Quotient.mk (cutoffNativeLoop b V) ▷
        (Path.Homotopic.Quotient.mk (cutoffMarkTrace b insideMarkInOverlap)).symm := by
  let ρ := W.overlapMeridianClass hi hW
  let g := FundamentalGroup.map insideComponentIntoOverlap insideMark ρ
  let p := cutoffMarkTrace b insideMarkInOverlap
  let f := roundToNative b
  let z := zeroToRoundHalf b
  let e := ContinuousMap.congr_fun (zeroOverlapIntoSide_eq b) insideMarkInOverlap
  have hproj : g.toPath.map overlapProjectionZero =
      Path.Homotopic.Quotient.mk (insideMeridianZeroLoop b V) := by
    change (ρ.toPath.map insideComponentIntoOverlap).map overlapProjectionZero = _
    rw [← Path.Homotopic.Quotient.map_comp]
    exact (congrArg FundamentalGroup.toPath (W.overlapMeridianClass_projection hi hW)).trans
      (Path.Homotopic.Quotient.eq.mpr (diskMeridian_zero_homotopic W b V))
  have hcut : FundamentalGroup.mapOfEq (zeroOverlapIntoSide b) e g =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cutoffNativeLoop b V)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    have heq : g.toPath.map (zeroOverlapIntoSide b) =
        ((g.toPath.map overlapProjectionZero).map z).map f := by
      change g.toPath.map (f.comp (z.comp overlapProjectionZero)) = _
      rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
    rw [heq, hproj, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg (fun q ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    exact map_cast_circuit f ((insideMeridianZeroLoop b V).map z.continuous)
      (cutoffMeridianRoundLoop b V) (cutoffRound_mark b) e.symm (roundToNative_cutoff b).symm
      (cutoffMeridianRoundLoop_eq b V)
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let n := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cutoffNativeLoop b V))
  have hg : FundamentalGroup.map (overlapIntoSide b) insideMarkInOverlap g = E.symm n :=
    (E.symm_apply_apply _).symm.trans (congrArg E.symm
      ((overlapIntoSide_pi1_zero b insideMarkInOverlap g).trans hcut))
  change ρ.toPath.map ((overlapIntoSide b).comp insideComponentIntoOverlap) = _
  rw [Path.Homotopic.Quotient.map_comp]
  exact congrArg FundamentalGroup.toPath
    (hg.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply p n))

private theorem nativeSideLoopTransport_toPathClass (b : Bool)
    (g : Loops (roundHalf b) (roundHalfMark b 2)) :
    toPathClass (nativeSideLoopTransport b g) = (toPathClass g).map (roundToNative b) := by
  change (FundamentalGroup.map (heightHalfEquiv b).toFun _
    (FundamentalGroup.homeomorphMulEquiv (heightHalfRound b).symm _
      (MulOpposite.unop g))).asHom = _
  rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]
  exact (Path.Homotopic.Quotient.map_comp (p := toPathClass g)
    (f := (heightHalfRound b).symm.toContinuousMap) (g := (heightHalfEquiv b).toFun)).symm

private theorem conjugate_cast {X : Type*} [TopologicalSpace X] {x y y' : X}
    (a : Arrow x y) (c : Arrow y y) (e : y' = y) :
    (a.cast rfl e) ▷ (c.cast e e) ▷ (a.cast rfl e).symm = a ▷ c ▷ a.symm := by
  cases e
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

set_option backward.isDefEq.respectTransparency false in
private theorem cutoffMeridian_toPathClass (b : Bool) {i : Fin 4}
    (V : InsideMeridianWhisker (cutoffHeight b) i)
    (l : Arrow (roundStar b).center (insideCutoffRoundMark b)) :
    toPathClass (V.basedNativeRoundMeridian b (atCutoff b)
        (l ▷ Path.Homotopic.Quotient.mk (insideCutoffRoundPath b))) =
      l.map (into (roundCover b true)) ▷
        Path.Homotopic.Quotient.mk (cutoffMeridianRoundLoop b V) ▷
        (l.map (into (roundCover b true))).symm := by
  simp only [InsideMeridianWhisker.basedNativeRoundMeridian, cutoffMeridianRoundLoop,
    toPathClass_toLoop, map_trans, rev_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Given an inside puncture `i`, a positive meridian `W` at height zero with whisker in the
crossing disk, a positive meridian `V` of the same puncture at the selected cutoff height,
and a positive transverse access path class `l` to the cutoff mark, the native inclusion
sends the class of `W` to the native transport of the round class of `V`. The round basing
appends the positive radial path to `l` (X, lines 947–955 and 1034–1039). -/
theorem insideMeridian_nativeCutoff {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1)
    (b : Bool) (V : InsideMeridianWhisker (cutoffHeight b) i)
    (l : Arrow (roundStar b).center (insideCutoffRoundMark b)) :
    insideNativeOverlapMap b l (MulOpposite.op (W.overlapMeridianClass hi hW)) =
      nativeSideLoopTransport b (V.basedNativeRoundMeridian b (atCutoff b)
        (l ▷ Path.Homotopic.Quotient.mk (insideCutoffRoundPath b))) := by
  apply toPathClass_injective
  simp only [insideNativeOverlapMap, toPathClass_mapBasedLoops, insideNativeMarkWhisker,
    nativeSideLoopTransport_toPathClass, cutoffMeridian_toPathClass]
  change _ ▷ ((W.overlapMeridianClass hi hW).toPath.map (insideOverlapIntoSide b)) ▷ _ = _
  rw [nativeCutoff_meridian W hi hW b V]
  simp only [rev_trans, rev_rev, Path.Homotopic.Quotient.trans_assoc, left_cancelled, map_trans,
    map_rev, cutoffNativeLoop, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
  exact conjugate_cast _ _ (roundToNative_cutoff b).symm

set_option backward.isDefEq.respectTransparency false in
/-- Given positive meridians of the two inside punctures at height zero whose whiskers lie
in the crossing disk, the lower and upper native inclusions have these values on those same
two classes at the original inside mark, for every positive transverse access path class
to the corresponding cutoff mark. The letters are the native stable letters based at the
preferred point (X, lines 947–955 and 1034–1039). -/
theorem insideMarkNativeMeridianWords
    (W₀ : InsideMeridianWhisker crossingZeroHeight 0)
    (W₁ : InsideMeridianWhisker crossingZeroHeight 1)
    (hW₀ : ∀ t, (W₀.whisker t).val ∈ ball (-1 : ℂ) 1)
    (hW₁ : ∀ t, (W₁.whisker t).val ∈ ball (-1 : ℂ) 1) :
    (∀ l : Arrow (roundStar false).center (insideCutoffRoundMark false),
      insideNativeOverlapMap false l
          (MulOpposite.op (W₀.overlapMeridianClass (by decide) hW₀)) =
        nativeSideLetter false 0 ∧
      insideNativeOverlapMap false l
          (MulOpposite.op (W₁.overlapMeridianClass (by decide) hW₁)) =
        (nativeSideLetter false 1)⁻¹) ∧
    (∀ l : Arrow (roundStar true).center (insideCutoffRoundMark true),
      let u := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
      insideNativeOverlapMap true l
          (MulOpposite.op (W₀.overlapMeridianClass (by decide) hW₀)) =
        (nativeSideLetter true 0)⁻¹ ∧
      insideNativeOverlapMap true l
          (MulOpposite.op (W₁.overlapMeridianClass (by decide) hW₁)) =
        u ^ (-2 : ℤ) * nativeSideLetter true 0 * u ^ (2 : ℕ)) := by
  constructor
  · intro l
    obtain ⟨V₀, V₁, _, _, hw⟩ := exists_insideLowerMeridianWords _ (atCutoff false)
    obtain ⟨h₀, h₁⟩ := hw (l ▷ Path.Homotopic.Quotient.mk (insideCutoffRoundPath false))
    constructor
    · rw [insideMeridian_nativeCutoff W₀ (by decide) hW₀ false V₀ l, h₀]
      rfl
    · rw [insideMeridian_nativeCutoff W₁ (by decide) hW₁ false V₁ l, h₁, map_inv]
      rfl
  · intro l
    obtain ⟨V₀, V₁, _, _, hw⟩ := exists_insideCutoffUpperMeridianWords _ (atCutoff true)
    obtain ⟨h₀, h₁⟩ := hw (l ▷ Path.Homotopic.Quotient.mk (insideCutoffRoundPath true))
    dsimp only at h₁ ⊢
    constructor
    · rw [insideMeridian_nativeCutoff W₀ (by decide) hW₀ true V₀ l, h₀, map_inv]
      rfl
    · rw [insideMeridian_nativeCutoff W₁ (by decide) hW₁ true V₁ l, h₁]
      simp only [map_mul, map_inv]
      let u := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
      change u⁻¹ * u⁻¹ * nativeSideLetter true 0 * u * u =
        u ^ (-2 : ℤ) * nativeSideLetter true 0 * u ^ (2 : ℕ)
      rw [pow_two]
      group

/-- Given a positive radius bound `ε`, there are two positive meridians at the original
inside mark with radii less than `ε` and whiskers contained in the upper half of the crossing
disk. They form one free basis on which both native inclusion formulas hold for every
positive transverse access path class to the corresponding cutoff mark
(X, lines 947–955 and 1034–1039). -/
theorem exists_insideMarkNativeMeridianWords (ε : ℝ) (hε : 0 < ε) :
    ∃ (W₀ : InsideMeridianWhisker crossingZeroHeight 0)
      (W₁ : InsideMeridianWhisker crossingZeroHeight 1)
      (e : FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark ≃* FreeGroup (Fin 2))
      (hW₀ : W₀.IsSmallAndInUpperDisk) (hW₁ : W₁.IsSmallAndInUpperDisk),
      W₀.meridianBall.radius < ε ∧ W₁.meridianBall.radius < ε ∧
      e (W₀.overlapMeridianClass (by decide) hW₀.2.1) = FreeGroup.of 0 ∧
      e (W₁.overlapMeridianClass (by decide) hW₁.2.1) = FreeGroup.of 1 ∧
      (∀ l : Arrow (roundStar false).center (insideCutoffRoundMark false),
        insideNativeOverlapMap false l
          (MulOpposite.op (W₀.overlapMeridianClass (by decide) hW₀.2.1)) =
          nativeSideLetter false 0 ∧
        insideNativeOverlapMap false l
          (MulOpposite.op (W₁.overlapMeridianClass (by decide) hW₁.2.1)) =
          (nativeSideLetter false 1)⁻¹) ∧
      (∀ l : Arrow (roundStar true).center (insideCutoffRoundMark true),
        let u := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
        insideNativeOverlapMap true l
          (MulOpposite.op (W₀.overlapMeridianClass (by decide) hW₀.2.1)) =
          (nativeSideLetter true 0)⁻¹ ∧
        insideNativeOverlapMap true l
          (MulOpposite.op (W₁.overlapMeridianClass (by decide) hW₁.2.1)) =
          u ^ (-2 : ℤ) * nativeSideLetter true 0 * u ^ (2 : ℕ)) := by
  obtain ⟨W, e, hW, hr, he⟩ := exists_insideOverlapMeridianBasis ε hε
  exact ⟨W 0, W 1, e, hW 0, hW 1, hr 0, hr 1, he 0, he 1,
    insideMarkNativeMeridianWords (W 0) (W 1) (hW 0).2.1 (hW 1).2.1⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

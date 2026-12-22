import ExoticS4.Paper.Manifold.FourPlatCrossingCircleLowerWord
import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapGroups
import ExoticS4.Paper.Manifold.FourPlatCrossingZeroCircle

/-!
# The marked outside crossing circuit in the native sides

Transport the positive crossing circle based at the original outside marking to the
cutoff and then to the preferred point of the positive transverse piece.
See X, lines 947–955 and 1034–1039.
-/

open Set Metric Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Inclusion of the original outside component into the full crossing overlap. -/
def outsideIntoOverlap : C(Side ((closedBall (-1 : ℂ) 1)ᶜ), crossingOverlap) :=
  ⟨fun x ↦ ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩

theorem outsideIntoOverlap_mark : outsideIntoOverlap outsideMark = outsideCrossingMark :=
  Subtype.ext outsideCrossingMark_val.symm

/-- The positive circuit of the crossing disk in the outside component, based at `outsideMark`
(X l.947–955 and 1034–1039). -/
def outsideMarkCircuit : Path outsideMark outsideMark := by
  let p := outsideOverlapCircuit.map continuous_subtypeVal
  have hp (t : I) : p t ∈ {x : ChartLinkComplement |
      x ∈ crossingOverlap ∧ x.val.1 ∈ (closedBall (-1 : ℂ) 1)ᶜ} := by
    refine ⟨(outsideOverlapCircuit t).property, ?_⟩
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    change ¬ ‖crossingCirclePoint _ + 1‖ ≤ 1
    rw [norm_crossingCirclePoint_add_one]
    norm_num
  have he : outsideMark.val = outsideCrossingMark.val := outsideCrossingMark_val.symm
  exact (restrictPath p _ hp).cast (Subtype.ext he) (Subtype.ext he)

private theorem outsideMarkCircuit_map :
    outsideMarkCircuit.map outsideIntoOverlap.continuous =
      outsideOverlapCircuit.cast outsideIntoOverlap_mark outsideIntoOverlap_mark :=
  Path.ext rfl

/-- Return from round coordinates to the original crossing region. -/
def roundIntoSide (b : Bool) : C(roundHalf b, coverSide b) :=
  (heightHalfEquiv b).toFun.comp (heightHalfRound b).symm.toContinuousMap

/-- The projected original outside marking maps to the native cutoff marking
(X, lines 947–955 and 1034–1039). -/
theorem roundIntoSide_cutoffMark (b : Bool) :
    roundIntoSide b (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark)) =
      (heightHalfEquiv b).toFun (cutoffOverlap b outsideCrossingMark) :=
  ContinuousMap.congr_fun (zeroOverlapIntoSide_eq b) outsideCrossingMark

/-- The point at the top of the cutoff circle in the positive transverse piece. -/
abbrev cutoffCrossingCircleBase (b : Bool) : roundCover b true :=
  roundCrossingCircleBase b (cutoffHeight b) (cutoffHeight_le b)

private def outsideOverlapToCutoffCircle (b : Bool) : Path
    (overlapIntoSide b outsideCrossingMark)
    (roundIntoSide b (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
      (crossingCircleMap (cutoffHeight b) 1))) :=
  (cutoffMarkTrace b outsideCrossingMark).trans
    (((outsideCircuitCutoffTrace b).map (roundIntoSide b).continuous).cast
      (roundIntoSide_cutoffMark b).symm rfl)

/-- From the original outside marking, follow the native cutoff trace and then the
trace to the top of the physical cutoff circle (X l.947–955 and 1034–1039). -/
def outsideMarkToCutoffCircle (b : Bool) : Path
    ((overlapIntoSide b) (outsideIntoOverlap outsideMark))
    (roundIntoSide b (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
      (crossingCircleMap (cutoffHeight b) 1))) :=
  (outsideOverlapToCutoffCircle b).cast
    (congrArg (overlapIntoSide b) outsideIntoOverlap_mark) rfl

/-- The common cutoff trace stops at the round image of the original outside mark
(X, lines 947–955 and 1034–1039). -/
def outsideMarkToRoundMark (b : Bool) : Path
    (overlapIntoSide b (outsideIntoOverlap outsideMark))
    (roundIntoSide b (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark))) :=
  (cutoffMarkTrace b outsideCrossingMark).cast
    (congrArg (overlapIntoSide b) outsideIntoOverlap_mark) (roundIntoSide_cutoffMark b)

/-- From the preferred point of the original crossing region, follow the image of a
positive transverse access to the cutoff circle and then return along the marking traces. -/
def outsideMarkWhisker (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    Arrow (nativeSideMark b) ((overlapIntoSide b) (outsideIntoOverlap outsideMark)) :=
  (l.map (into (roundCover b true))).map (roundIntoSide b) ▷
    (Path.Homotopic.Quotient.mk (outsideMarkToCutoffCircle b)).symm

/-- The physical cutoff circle based at the preferred point in the positive transverse piece. -/
def cutoffCrossingCircleLoop (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  let a := l.map (into (roundCover b true))
  toLoop (a ▷ Path.Homotopic.Quotient.mk (cutoffCrossingCircle b) ▷ a.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem outsideOverlapCircuit_cutoff_homotopic (b : Bool) :
    (outsideOverlapCircuit.map (overlapIntoSide b).continuous).Homotopic
      ((outsideOverlapToCutoffCircle b).trans
        (((cutoffCrossingCircle b).map (roundIntoSide b).continuous).trans
          (outsideOverlapToCutoffCircle b).symm)) := by
  let p := cutoffMarkTrace b outsideCrossingMark
  let q := ((outsideCircuitCutoffTrace b).map (roundIntoSide b).continuous).cast
    (roundIntoSide_cutoffMark b).symm rfl
  let c := (cutoffCrossingCircle b).map (roundIntoSide b).continuous
  let e : (zeroOverlapIntoSide b) outsideCrossingMark =
      (heightHalfEquiv b).toFun (cutoffOverlap b outsideCrossingMark) := roundIntoSide_cutoffMark b
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk outsideOverlapCircuit)
  have h := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    (overlapIntoSide_pi1_zero b outsideCrossingMark g)
  rw [MulEquiv.symm_apply_apply, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
    FundamentalGroup.mapOfEq_apply] at h
  have he := congrArg FundamentalGroup.toPath h
  change (Path.Homotopic.Quotient.mk outsideOverlapCircuit).map (overlapIntoSide b) =
    Path.Homotopic.Quotient.mk p ▷
      ((Path.Homotopic.Quotient.mk outsideOverlapCircuit).map (zeroOverlapIntoSide b)).cast
        e.symm e.symm ▷ (Path.Homotopic.Quotient.mk p).symm at he
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast] at he
  have hround := ((outsideZeroCircuit_round_homotopic b).map (roundIntoSide b)).pathCast
    e.symm e.symm
  have hsource :
      ((outsideOverlapCircuit.map (zeroOverlapIntoSide b).continuous).cast e.symm e.symm) =
        (((outsideZeroCircuit.map (zeroToRoundHalf b).continuous).map
          (roundIntoSide b).continuous).cast e.symm e.symm) := Path.ext rfl
  have htarget :
      ((((outsideCircuitCutoffTrace b).trans (cutoffCrossingCircle b)).trans
        (outsideCircuitCutoffTrace b).symm).map (roundIntoSide b).continuous).cast e.symm e.symm =
        (q.trans c).trans q.symm := by
    simp only [Path.map_trans, ← Path.map_symm]
    rfl
  rw [hsource, Path.Homotopic.Quotient.eq.mpr hround, htarget] at he
  apply Path.Homotopic.Quotient.eq.mp
  rw [he]
  simp only [outsideOverlapToCutoffCircle, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

private theorem outsideMarkCircuit_cutoff_homotopic (b : Bool) :
    (outsideMarkCircuit.map ((overlapIntoSide b).comp outsideIntoOverlap).continuous).Homotopic
      ((outsideMarkToCutoffCircle b).trans
        (((cutoffCrossingCircle b).map (roundIntoSide b).continuous).trans
          (outsideMarkToCutoffCircle b).symm)) := by
  let e := congrArg (overlapIntoSide b) outsideIntoOverlap_mark
  have h := (outsideOverlapCircuit_cutoff_homotopic b).pathCast e e
  have hs : ((outsideOverlapCircuit.map (overlapIntoSide b).continuous).cast e e) =
      outsideMarkCircuit.map ((overlapIntoSide b).comp outsideIntoOverlap).continuous := by
    apply Path.ext
    funext t
    exact (congrArg (fun q : Path _ _ ↦ overlapIntoSide b (q t)) outsideMarkCircuit_map).symm
  have ht :
      (((outsideOverlapToCutoffCircle b).trans
        (((cutoffCrossingCircle b).map (roundIntoSide b).continuous).trans
          (outsideOverlapToCutoffCircle b).symm)).cast e e) =
      ((outsideMarkToCutoffCircle b).trans
        (((cutoffCrossingCircle b).map (roundIntoSide b).continuous).trans
          (outsideMarkToCutoffCircle b).symm)) := Path.ext rfl
  rwa [hs, ht] at h

/-- Native transport on based loops is induced by the inverse round coordinates
(X, lines 947–955 and 1034–1039). -/
theorem nativeSideLoopTransport_toPathClass (b : Bool)
    (g : Loops (roundHalf b) (roundHalfMark b 2)) :
    toPathClass (nativeSideLoopTransport b g) = (toPathClass g).map (roundIntoSide b) := by
  change (FundamentalGroup.map (heightHalfEquiv b).toFun _
    (FundamentalGroup.homeomorphMulEquiv (heightHalfRound b).symm _
      (MulOpposite.unop g))).asHom = _
  rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]
  exact (Path.Homotopic.Quotient.map_comp (p := toPathClass g)
    (f := (heightHalfRound b).symm.toContinuousMap) (g := (heightHalfEquiv b).toFun)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual overlap inclusion, based along the two marking traces, carries the positive
circuit to the based physical cutoff circle in either original side (X l.947–955 and 1034–1039). -/
theorem outsideMarkCircuit_intoSide (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap) (outsideMarkWhisker b l)
        (toLoop (Path.Homotopic.Quotient.mk outsideMarkCircuit)) =
      nativeSideLoopTransport b (cutoffCrossingCircleLoop b l) := by
  apply toPathClass_injective
  simp only [toPathClass_mapBasedLoops, toPathClass_toLoop, outsideMarkWhisker,
    nativeSideLoopTransport_toPathClass, cutoffCrossingCircleLoop,
    ← Path.Homotopic.Quotient.mk_map]
  rw [Path.Homotopic.Quotient.eq.mpr (outsideMarkCircuit_cutoff_homotopic b)]
  rw [map_trans, map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, rev_trans,
    rev_rev, Path.Homotopic.Quotient.trans_assoc, left_cancelled]

set_option backward.isDefEq.respectTransparency false in
/-- At the preferred point of the original lower region, the positive circuit based at
`outsideMark` gives the first stable letter times the inverse second stable letter
(X l.947–955 and 1034–1039). -/
theorem outsideMarkCircuit_lower_word
    (l : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    mapBasedLoops ((overlapIntoSide false).comp outsideIntoOverlap) (outsideMarkWhisker false l)
        (toLoop (Path.Homotopic.Quotient.mk outsideMarkCircuit)) =
      nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹ := by
  rw [outsideMarkCircuit_intoSide]
  change nativeSideLoopTransport false
      (physicalLowerCrossingCircleLoop (cutoffHeight false) (cutoffHeight_le false) l) = _
  rw [physicalLowerCrossingCircleLoop_word, map_mul, map_inv]
  rfl

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

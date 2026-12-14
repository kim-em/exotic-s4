import ExoticS4.Paper.Manifold.FourPlatCrossingInsideAccess
import ExoticS4.Paper.Manifold.FourPlatCrossingCircleUntwist

/-!
# Angular untwisting of the actual inside meridian whiskers

The outer inside whisker is fixed. The inner inside whisker acquires two negative circuits
at its exact inner-edge crossing (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The angular untwisting fixes the original inside marking (X, lines 947–955). -/
theorem insideSliceMark_untwist (h : Height) :
    slicePlanarAuto h (insideSliceMark h) = insideSliceMark h :=
  untwist_fixed h _ (Or.inr (outer_annulus_lt_insideSliceMark h).le)

private theorem roundSliceLevel_mem_positive (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) {w : Slice h} (hw : 0 ≤ w.val.im) :
    roundSliceLevel b h hh w ∈ roundCover b true := by
  let q := roundSliceLevel b h hh w
  have hp : 0 ≤ q.val.1 := hw
  change 0 < q.val.1 + roundGap q.val.2
  by_cases hz : q.val.1 = 0
  · have hn := q.property.2.resolve_left (by simp [hz])
    exact add_pos_of_nonneg_of_pos hp (abs_pos.mpr (sub_ne_zero.mpr hn))
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp (Ne.symm hz)) (abs_nonneg _)

/-- The inside mark in the positive transverse member of the round cover (X, lines 947–955). -/
def insideRoundMark (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundCover b true :=
  ⟨roundSliceLevel b h hh (insideSliceMark h), roundSliceLevel_mem_positive b h hh
    (by rw [insideSliceMark_im]; norm_num)⟩

namespace InsideMeridianWhisker

variable {h : Height} {i : Fin 4} (W : InsideMeridianWhisker h i)

/-- The whisker lies in the closed upper half-plane, including its real endpoint
(X, lines 947–955 and 1034–1039). -/
theorem im_nonneg (t : I) : 0 ≤ (W.whisker t).val.im := by
  by_cases ht : t = 1
  · rw [ht, W.whisker.target]
    change 0 ≤ (W.meridianBall.meridianCoord 1).im
    simp [StrandMeridianBall.meridianCoord, slicePuncture]
  · exact (W.im_pos t ht).le

/-- The unrotated whisker lies in the positive transverse piece (X, lines 947–955). -/
def positiveWhisker (b : Bool) (hh : cutoff ≤ directed b h.val) :
    Path (insideRoundMark b h hh) (W.meridianBall.roundMeridianBase b hh) where
  toFun t := ⟨roundSliceLevel b h hh (W.whisker t),
    roundSliceLevel_mem_positive b h hh (W.im_nonneg t)⟩
  continuous_toFun := ((roundSliceLevel b h hh).continuous.comp W.whisker.continuous).subtype_mk _
  source' := Subtype.ext (congrArg (roundSliceLevel b h hh) W.whisker.source)
  target' := Subtype.ext ((congrArg (roundSliceLevel b h hh) W.whisker.target).trans
    (W.meridianBall.roundMeridian b hh).source.symm)

private theorem end_untwist :
    slicePlanarAuto h (W.meridianBall.meridian 1) = W.meridianBall.meridian 1 := by
  apply Subtype.ext
  change slicePlanarHomeo h.val (W.meridianBall.meridian 1).val = (W.meridianBall.meridian 1).val
  rw [slicePlanarHomeo_apply, W.meridianBall.meridian_planarize]

/-- Angular untwisting of the original inside whisker, with its fixed endpoints
(X, lines 947–955 and 1034–1039). -/
def untwisted : Path (insideSliceMark h) (W.meridianBall.meridian 1) :=
  (W.whisker.map (slicePlanarAuto h).continuous).cast (insideSliceMark_untwist h).symm
    W.end_untwist.symm

/-- Given an inside whisker lying at or beyond the outer boundary of the annulus, untwisting
fixes it (X, lines 947–955 and 1034–1039). -/
theorem untwisted_outer (hrad : ∀ t, h.val / 2 + 7 / 16 ≤ normSq (W.whisker t).val) :
    W.untwisted = W.whisker := by
  apply Path.ext
  funext t
  exact untwist_fixed h (W.whisker t) (Or.inr (hrad t))

/-- The native whisker in round coordinates is the untwisted whisker (X, lines 947–955). -/
theorem nativeWhisker_round (b : Bool) (hh : cutoff ≤ directed b h.val) (t : I) :
    heightHalfRound b (nativeSliceInclusion b h hh (W.whisker t)) =
      roundSliceLevel b h hh (W.untwisted t) :=
  heightHalfRound_nativeSliceInclusion b h hh _

/-- Inclusion of the unrotated whisker from the positive transverse piece
(X, lines 947–955 and 1034–1039). -/
theorem positiveWhisker_map (b : Bool) (hh : cutoff ≤ directed b h.val) :
    (W.positiveWhisker b hh).map (into (roundCover b true)).continuous =
      (W.whisker.map (roundSliceLevel b h hh).continuous).cast rfl
        (W.meridianBall.roundMeridian b hh).source :=
  Path.ext rfl

/-- The actual native inside meridian after inclusion in the round half, based by the
original inside whisker and the given path from the positive transverse center
(X, lines 947–955 and 1034–1039). -/
def basedNativeRoundMeridian (b : Bool) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (insideRoundMark b h hh)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  let γ := W.meridianBall.roundMeridian b hh
  let q := (W.untwisted.map (roundSliceLevel b h hh).continuous).cast rfl γ.source
  let a := l.map (into (roundCover b true)) ▷ Path.Homotopic.Quotient.mk q
  toLoop (a ▷ Path.Homotopic.Quotient.mk (γ.cast γ.source γ.source) ▷ a.symm)

/-- Given a homotopy rel endpoints in the round half from the untwisted whisker to the
unrotated whisker, the native based meridian agrees with the local meridian based through the
positive transverse piece (X, lines 947–955 and 1034–1039). -/
theorem basedNativeRoundMeridian_eq_of_whisker (b : Bool) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (insideRoundMark b h hh))
    (hom : (W.untwisted.map (roundSliceLevel b h hh).continuous).Homotopic
      (W.whisker.map (roundSliceLevel b h hh).continuous)) :
    W.basedNativeRoundMeridian b hh l =
      W.meridianBall.basedRoundMeridian b hh
        (l ▷ Path.Homotopic.Quotient.mk (W.positiveWhisker b hh)) := by
  let γ := W.meridianBall.roundMeridian b hh
  have he := Path.Homotopic.Quotient.eq.mpr (hom.pathCast rfl γ.source)
  simp only [basedNativeRoundMeridian, StrandMeridianBall.basedRoundMeridian]
  erw [he, map_trans, ← Path.Homotopic.Quotient.mk_map, W.positiveWhisker_map]
  rfl

private theorem radius_subpath_bounds (s t : I) (hst : s ≤ t) (u : I) :
    normSq (W.whisker t).val ≤ normSq (W.whisker.subpath s t u).val ∧
      normSq (W.whisker.subpath s t u).val ≤ normSq (W.whisker s).val := by
  have hm := mem_range_self (f := W.whisker.subpath s t) u
  rw [Path.range_subpath_of_le _ _ _ hst] at hm
  obtain ⟨v, hv, he⟩ := hm
  rw [← he]
  exact ⟨W.radius_strictAnti.antitone hv.2, W.radius_strictAnti.antitone hv.1⟩

/-- Given the outer and inner annulus crossings of an inward whisker in that order,
untwisting inserts two negative circuits at the inner crossing
(X, lines 947–955 and 1034–1039). -/
theorem untwisted_inward (s t : I) (hst : s ≤ t)
    (hs : normSq (W.whisker s).val = h.val / 2 + 7 / 16)
    (ht : normSq (W.whisker t).val = h.val / 2 + 3 / 8) :
    W.untwisted.Homotopic
      (((W.whisker.subpath 0 s).trans (((W.whisker.subpath s t).trans
        ((innerCircuitAt h (W.whisker t) ht).symm.trans
          (innerCircuitAt h (W.whisker t) ht).symm)).trans
        (W.whisker.subpath t 1))).cast W.whisker.source.symm W.whisker.target.symm) := by
  let γ := W.whisker
  have ha : slicePlanarAuto h (γ 0) = γ 0 := by rw [γ.source, insideSliceMark_untwist]
  have hb : slicePlanarAuto h (γ 1) = γ 1 := by rw [γ.target, W.end_untwist]
  have hprefix (u : I) : h.val / 2 + 7 / 16 ≤ normSq (γ.subpath 0 s u).val :=
    hs ▸ (W.radius_subpath_bounds 0 s (show 0 ≤ s from s.property.1) u).1
  have hmiddle (u : I) : h.val / 2 + 3 / 8 ≤ normSq (γ.subpath s t u).val ∧
      normSq (γ.subpath s t u).val ≤ h.val / 2 + 7 / 16 :=
    ⟨ht ▸ (W.radius_subpath_bounds s t hst u).1, hs ▸ (W.radius_subpath_bounds s t hst u).2⟩
  have hsuffix (u : I) : normSq (γ.subpath t 1 u).val ≤ h.val / 2 + 3 / 8 :=
    ht ▸ (W.radius_subpath_bounds t 1 (show t ≤ 1 from t.property.2) u).2
  have hsplit := ((Path.Homotopic.refl (γ.subpath 0 s)).hcomp
    (Path.Homotopic.subpath_trans_subpath γ s t 1)).trans
      (Path.Homotopic.subpath_trans_subpath γ 0 s 1)
  have hinward := untwist_inward_trans h (γ.subpath 0 s) (γ.subpath s t) (γ.subpath t 1)
    hprefix hmiddle hsuffix hs ht ha hb
  have H := (((hsplit.symm.map (slicePlanarAuto h).toContinuousMap).pathCast
    ha.symm hb.symm).trans hinward).pathCast γ.source.symm γ.target.symm
  rw [Path.subpath_zero_one] at H
  exact H

/-- Given the outer and inner annulus crossings, strictly decreasing squared radius puts
the outer crossing first
(X, lines 947–955 and 1034–1039). -/
theorem outer_time_lt_inner_time {s t : I}
    (hs : normSq (W.whisker s).val = h.val / 2 + 7 / 16)
    (ht : normSq (W.whisker t).val = h.val / 2 + 3 / 8) : s < t := by
  by_contra! hst
  have hle := W.radius_strictAnti.antitone hst
  rw [hs, ht] at hle
  linarith

end InsideMeridianWhisker
end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

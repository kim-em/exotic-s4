import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularSemicircleWords
import ExoticS4.Paper.Manifold.FourPlatCrossingCircleCutSigns
import ExoticS4.Paper.Manifold.FourPlatCrossingInsertedCircuits

/-!
# The two based insertions on the upper physical crossing circle

The two access paths follow the unrotated circle to the inward interruption
and backwards to the outward interruption (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

variable {h : Height} (s : CrossingCircleSubdivision h) (hh : cutoff ≤ directed true h.val)
    (l : Arrow (roundStar true).center (roundCrossingCircleBase true h hh))

/-- The upper physical loop in the angularly untwisted round coordinates. -/
def physicalUpperCrossingCircleLoop : Loops (roundHalf true) (roundHalfMark true 2) :=
  let a := l.map (into (roundCover true true))
  toLoop (a ▷ Path.Homotopic.Quotient.mk
    ((crossingCircleUntwisted h).map (roundSliceLevel true h hh).continuous) ▷ a.symm)

/-- Access to the inward interruption along the initial part of the unrotated circle. -/
def CrossingCircleSubdivision.inwardAccess :=
  let γ := roundCrossingCircle true h hh
  l.map (into (roundCover true true)) ▷
    Path.Homotopic.Quotient.mk ((γ.subpath 0 s.t₂).cast γ.source.symm rfl)

/-- Access to the outward interruption along the reversed terminal part of the circle. -/
def CrossingCircleSubdivision.outwardAccess :=
  let γ := roundCrossingCircle true h hh
  l.map (into (roundCover true true)) ▷
    (Path.Homotopic.Quotient.mk ((γ.subpath s.t₃ 1).cast rfl γ.target.symm)).symm

private theorem map_cast_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y x' y' : X} (p : Path x y) (f : C(X, Y)) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).map f.continuous =
      (p.map f.continuous).cast (congrArg f hx) (congrArg f hy) := by
  subst x' y'
  rfl

private theorem three_classes {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (s t : unitInterval) :
    Path.Homotopic.Quotient.mk ((γ.subpath 0 s).cast γ.source.symm rfl) ▷
      Path.Homotopic.Quotient.mk (γ.subpath s t) ▷
      Path.Homotopic.Quotient.mk ((γ.subpath t 1).cast rfl γ.target.symm) =
      Path.Homotopic.Quotient.mk γ := by
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  apply Path.Homotopic.Quotient.eq.mpr
  have ha := (Path.Homotopic.refl (γ.subpath 0 s)).hcomp
    (Path.Homotopic.subpath_trans_subpath γ s t 1)
  have hc := (ha.trans (Path.Homotopic.subpath_trans_subpath γ 0 s 1)).pathCast
    γ.source.symm γ.target.symm
  rw [Path.subpath_zero_one, Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ rfl] at hc
  exact hc

private theorem merge_subpaths {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b c : unitInterval) {x' y' : X} (ha : x' = γ a) (hc : y' = γ c) :
    Path.Homotopic.Quotient.mk (((γ.subpath a b).trans (γ.subpath b c)).cast ha hc) =
      Path.Homotopic.Quotient.mk ((γ.subpath a c).cast ha hc) :=
  Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.subpath_trans_subpath γ a b c).pathCast ha hc)

private theorem compare_classes {X : Type*} [TopologicalSpace X] {a b c d e f a' f' : X}
    (A : Path a b) (B : Path b c) (C : Path c d) (D : Path d e) (E : Path e f)
    (i : Path c c) (j : Path d d) (ha : a' = a) (hf : f' = f) :
    Path.Homotopic.Quotient.mk ((A.trans ((B.trans (i.symm.trans i.symm)).trans
      (C.trans (((j.trans j).trans D).trans E)))).cast ha hf) =
      Path.Homotopic.Quotient.mk ((A.trans B).cast ha rfl) ▷
        (Path.Homotopic.Quotient.mk i).symm ▷ (Path.Homotopic.Quotient.mk i).symm ▷
        Path.Homotopic.Quotient.mk C ▷ Path.Homotopic.Quotient.mk j ▷
        Path.Homotopic.Quotient.mk j ▷ Path.Homotopic.Quotient.mk ((D.trans E).cast rfl hf) := by
  subst a' f'
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

set_option maxHeartbeats 1200000 in
-- The mapped five-arc comparison needs dependent endpoint casts before paths can be concatenated.
set_option backward.isDefEq.respectTransparency false in
/-- The actual untwisted comparison factors into the two based circuits with the
unrotated circle between them. The latter is trivial in the upper half. -/
theorem CrossingCircleSubdivision.physicalUpper_factor :
    let f := roundSliceLevel true h hh
    let i := Path.Homotopic.Quotient.mk
      ((innerCircuitAt h (crossingCircleSlice h s.t₂) s.second_eq).map f.continuous)
    let j := Path.Homotopic.Quotient.mk
      ((innerCircuitAt h (crossingCircleSlice h s.t₃) s.third_eq).map f.continuous)
    let u := s.inwardAccess hh l
    let v := s.outwardAccess hh l
    physicalUpperCrossingCircleLoop hh l =
      (toLoop (u ▷ i ▷ u.symm))⁻¹ ^ 2 * toLoop (v ▷ j ▷ v.symm) ^ 2 := by
  let f := roundSliceLevel true h hh
  let γ := roundCrossingCircle true h hh
  let a := l.map (into (roundCover true true))
  let p := (γ.subpath 0 s.t₂).cast γ.source.symm rfl
  let q := (γ.subpath s.t₃ 1).cast rfl γ.target.symm
  let i := (innerCircuitAt h (crossingCircleSlice h s.t₂) s.second_eq).map f.continuous
  let j := (innerCircuitAt h (crossingCircleSlice h s.t₃) s.third_eq).map f.continuous
  let m := γ.subpath s.t₂ s.t₃
  have ht := compare_classes (γ.subpath 0 s.t₁) (γ.subpath s.t₁ s.t₂) m
    (γ.subpath s.t₃ s.t₄) (γ.subpath s.t₄ 1) i j γ.source.symm γ.target.symm
  rw [merge_subpaths, merge_subpaths] at ht
  have ht' : Path.Homotopic.Quotient.mk (s.comparison.map f.continuous) =
      Path.Homotopic.Quotient.mk p ▷ (Path.Homotopic.Quotient.mk i).symm ▷
      (Path.Homotopic.Quotient.mk i).symm ▷ Path.Homotopic.Quotient.mk m ▷
      Path.Homotopic.Quotient.mk j ▷ Path.Homotopic.Quotient.mk j ▷
      Path.Homotopic.Quotient.mk q := by
    refine Eq.trans ?_ ht
    apply congrArg Path.Homotopic.Quotient.mk
    simp only [CrossingCircleSubdivision.comparison, map_cast_path, Path.map_trans, ← Path.map_symm]
    rfl
  have hc : Path.Homotopic.Quotient.mk p ▷ Path.Homotopic.Quotient.mk m ▷
      Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.mk γ := three_classes γ s.t₂ s.t₃
  have hplain : toLoop ((a ▷ Path.Homotopic.Quotient.mk p) ▷ Path.Homotopic.Quotient.mk m ▷
      (Path.Homotopic.Quotient.mk q ▷ a.symm)) = 1 := by
    have H := roundCrossingCircleLoop_words true h hh l
    change toLoop (a ▷ Path.Homotopic.Quotient.mk γ ▷ a.symm) = 1 at H
    refine Eq.trans ?_ H
    have e := congrArg (fun z => toLoop (a ▷ z ▷ a.symm)) hc
    simpa only [Path.Homotopic.Quotient.trans_assoc] using e
  have H := insertedCircuits_factor (a ▷ Path.Homotopic.Quotient.mk p)
    (Path.Homotopic.Quotient.mk m) (Path.Homotopic.Quotient.mk q ▷ a.symm)
    (Path.Homotopic.Quotient.mk i) (Path.Homotopic.Quotient.mk j)
  rw [hplain, mul_one] at H
  dsimp only
  unfold physicalUpperCrossingCircleLoop
  have e := (Path.Homotopic.Quotient.eq.mpr (s.untwist_homotopic.map f)).trans ht'
  refine Eq.trans (congrArg (fun z => toLoop (a ▷ z ▷ a.symm)) e) ?_
  simpa only [CrossingCircleSubdivision.inwardAccess, CrossingCircleSubdivision.outwardAccess,
    rev_trans, rev_rev, Path.Homotopic.Quotient.trans_assoc] using H

private theorem initial_split {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b : unitInterval) :
    Path.Homotopic.Quotient.mk ((γ.subpath 0 b).cast γ.source.symm rfl) =
      Path.Homotopic.Quotient.mk ((γ.subpath 0 a).cast γ.source.symm rfl) ▷
        Path.Homotopic.Quotient.mk (γ.subpath a b) := by
  have H := ((Path.Homotopic.subpath_trans_subpath γ 0 a b).pathCast γ.source.symm rfl).symm
  rw [Path.cast_trans _ _ _ rfl] at H
  exact Path.Homotopic.Quotient.eq.mpr H

set_option backward.isDefEq.respectTransparency false in
/-- At the inward interruption the actual prefix is the inclusion of an access
path in the negative piece, since the first crossing is in the preferred component. -/
theorem CrossingCircleSubdivision.inwardAccess_negative :
    ∃ (hx : roundCrossingCircle true h hh s.t₂ ∈ roundCover true false)
      (w : Arrow ((roundStar true).sideBasepoint ())
        (⟨roundCrossingCircle true h hh s.t₂, hx⟩ : roundCover true false)),
      w.map (into (roundCover true false)) = s.inwardAccess hh l := by
  let γ := roundCrossingCircle true h hh
  let t := crossingCircleLeftTime
  let fromTop := (γ.subpath 0 t).cast γ.source.symm rfl
  let toInner := γ.subpath t s.t₂
  have h₁ (u) : fromTop u ∈ roundCover true true := (s.subpath_cover true hh u).1
  obtain ⟨ha, hab, hb, _⟩ := s.time_order
  have hle : t ≤ s.t₂ := by
    change (1 / 4 : ℝ) ≤ s.t₂
    have := hab.le
    change (s.t₁ : ℝ) ≤ s.t₂ at this
    linarith
  have h₂ (u) : toInner u ∈ roundCover true false :=
    roundCrossingCircle_subpath_middle_mem true h hh hle le_rfl hb.le u
  let u := Path.Homotopic.Quotient.mk (restrictPath fromTop (roundCover true true) h₁)
  let v := Path.Homotopic.Quotient.mk (restrictPath toInner (roundCover true false) h₂)
  let P := roundStar true
  let left : roundOverlapRegion true 2 := ⟨γ t, roundCrossingCircle_left_preferred h hh⟩
  let : PathConnectedSpace (roundOverlapRegion true 2) := roundOverlapRegion_pathConnected true 2
  let bridge : Arrow (P.overlapBasepoint () 2) left :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  let bp := bridge.map (P.leftInclusion () 2)
  let bn := bridge.map (P.rightInclusion () 2)
  have he : l ▷ u = bp := by
    have hs := @SimplyConnectedSpace.ofContractible (roundCover true true) _
      (roundCover_contractible true true)
    let : Unique (Arrow P.center ((P.leftInclusion () 2) left)) :=
      ((simply_connected_iff_unique_homotopic _).mp hs).2 _ _ |>.some
    exact Subsingleton.elim (α := Arrow P.center ((P.leftInclusion () 2) left)) _ _
  have hb' : bn.map (into (roundCover true false)) = bp.map (into (roundCover true true)) :=
    P.bridge_map bridge
  have hu : u.map (into (roundCover true true)) = Path.Homotopic.Quotient.mk fromTop := rfl
  have hv : v.map (into (roundCover true false)) = Path.Homotopic.Quotient.mk toInner := rfl
  refine ⟨_, bn ▷ v, ?_⟩
  rw [map_trans, hb', ← he, map_trans, hu, hv]
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
    (congrArg (fun z => l.map (into (roundCover true true)) ▷ z) (initial_split γ t s.t₂).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The actual reversed suffix gives a whisker entirely in the positive piece. -/
theorem CrossingCircleSubdivision.outwardAccess_positive :
    ∃ (hx : roundCrossingCircle true h hh s.t₃ ∈ roundCover true true)
      (w : Arrow (roundStar true).center
        (⟨roundCrossingCircle true h hh s.t₃, hx⟩ : roundCover true true)),
      w.map (into (roundCover true true)) = s.outwardAccess hh l := by
  let γ := roundCrossingCircle true h hh
  let tail := (γ.subpath s.t₃ 1).cast rfl γ.target.symm
  have hm (u) : tail u ∈ roundCover true true :=
    roundCrossingCircle_subpath_final_mem true h hh (show s.t₃ ≤ 1 from s.t₃.property.2)
      s.time_order.2.2.2.1.le u
  let v := Path.Homotopic.Quotient.mk (restrictPath tail (roundCover true true) hm)
  refine ⟨_, l ▷ v.symm, ?_⟩
  rw [map_trans, map_rev]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The upper physical crossing circle with an arbitrary positive-piece whisker
has the inward inverse square followed by the outward square (X, lines 947–955
and 1034–1039). -/
theorem physicalUpperCrossingCircleLoop_word (h : Height) (hh : cutoff ≤ directed true h.val)
    (l : Arrow (roundStar true).center (roundCrossingCircleBase true h hh)) :
    physicalUpperCrossingCircleLoop hh l =
      (((roundStar true).stableLetter () 1)⁻¹ * (roundStar true).stableLetter () 0) ^ (-2 : ℤ) *
        ((roundStar true).stableLetter () 0 * ((roundStar true).stableLetter () 1)⁻¹) ^ 2 := by
  obtain ⟨s⟩ := crossingCircleSubdivision_nonempty h
  obtain ⟨_, wi, hi⟩ := s.inwardAccess_negative hh l
  obtain ⟨_, wo, ho⟩ := s.outwardAccess_positive hh l
  have hin := innerCircuitAt_true_negative_word h hh _ s.second_eq s.inward_im_neg.le wi
  have hout := innerCircuitAt_true_positive_word h hh _ s.third_eq s.outward_im_pos.le wo
  dsimp only at hin
  rw [roundStar_connectingPath_preferred] at hin
  have hid : Path.Homotopic.Quotient.refl (roundHalfMark true 2) ▷
      wi.map (into (roundCover true false)) = wi.map (into (roundCover true false)) :=
    Path.Homotopic.Quotient.refl_trans _
  rw [hid] at hin
  have W := s.physicalUpper_factor hh l
  dsimp only at W
  rw [← hi, ← ho, hin, hout] at W
  exact W.trans (by simp [zpow_neg, pow_two])

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

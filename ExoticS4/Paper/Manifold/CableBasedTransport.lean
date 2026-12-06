import ExoticS4.Paper.Manifold.CableCornerBasing
import ExoticS4.Paper.Manifold.SeamFourBasing

/-!
# Based transport across the open cable attachment

The B-node loop `b` crosses the product using the end exchange. The exceptional
C turn `q` crosses in the reverse direction. The approaches retain their
original basepoint in the core (X l.732–743, 786–792).
-/

set_option autoImplicit false

open Topology

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- The coordinates of the B-node marking in the common cable product. -/
abbrev matchedBNode := matchedLeftParameters bCableNodeBase

/-- The B-node loop in the common cable section, read using the actual end
exchange (X l.788–791). -/
def matchedBNodeLoop : Path matchedBNode.1 matchedBNode.1 :=
  bCableNodeLoop.map (matchedLeftParameters.continuous.fst)

private theorem matchedBNodeLoop_left (t : Set.Icc (0 : ℝ) 1) :
    leftCoreSlice matchedEndCollars matchedBNode.2 (matchedBNodeLoop t) =
      leftProductCollar (bCableNodeLoop t) :=
  matchedEndCollars_left (bCableNodeLoop t)

/-- The original B approach, with its endpoint in the common cable coordinates. -/
def matchedBLeftApproach : Path oBase
    (leftCoreSlice matchedEndCollars matchedBNode.2 matchedBNode.1) :=
  bCableNodeApproach.cast rfl (matchedEndCollars_left bCableNodeBase)

private theorem matchedBNodeLoop_left_basing :
    PathGroup.conjPath matchedBLeftApproach
      (PathGroup.map (leftCoreSlice matchedEndCollars matchedBNode.2) matchedBNode.1
        (pathClass matchedBNodeLoop)) = pathClass oLoopB := by
  let f : C(LeftSection × LeftBand, OSpace) :=
    ⟨leftProductCollar, isOpenEmbedding_leftProductCollar.continuous⟩
  let h : leftCoreSlice matchedEndCollars matchedBNode.2 matchedBNode.1 = f bCableNodeBase :=
    matchedEndCollars_left bCableNodeBase
  have he : (matchedBNodeLoop.map
      (leftCoreSlice matchedEndCollars matchedBNode.2).continuous).cast h.symm h.symm =
        bCableNodeLoop.map f.continuous :=
    Path.ext (funext matchedBNodeLoop_left)
  change PathGroup.conjPath (bCableNodeApproach.cast rfl h) (PathGroup.map _ _ _) = _
  rw [PathGroup.map_pathClass, conjPath_cast_target, he]
  exact bCableNodeLoop_basing

/-- Follow the marked B-node approach and then cross to the C collar. -/
def matchedBRightApproach : Path (coreMap matchedEndCollars oBase)
    (coreMap matchedEndCollars (rightCoreSlice matchedEndCollars matchedBNode.2 matchedBNode.1)) :=
  (matchedBLeftApproach.map (coreMap matchedEndCollars).continuous).trans
    (coreAcross matchedEndCollars matchedBNode.1 matchedBNode.2)

/-- The transported B-node loop in the C collar represents the marked `b`
with the approach through the actual open cable bar (X l.788–791). -/
theorem matchedBNodeLoop_right_basing : PathGroup.conjPath matchedBRightApproach
    (PathGroup.map ((coreMap matchedEndCollars).comp (rightCoreSlice matchedEndCollars
      matchedBNode.2)) matchedBNode.1 (pathClass matchedBNodeLoop)) =
      PathGroup.map (coreMap matchedEndCollars) oBase (pathClass oLoopB) := by
  rw [matchedBRightApproach, PathGroup.conjPath_trans, coreAcross_conjPath, PathGroup.map_comp,
    MonoidHom.comp_apply, ← PathGroup.map_conjPath, matchedBNodeLoop_left_basing]

/-- Follow the marked C exceptional approach and cross back into the B collar. -/
def matchedExceptionalLeftApproach : Path (coreMap matchedEndCollars oBase)
    (coreMap matchedEndCollars (leftCoreSlice matchedEndCollars cornerRadius exceptionalBase)) :=
  (exceptionalApproach.map (coreMap matchedEndCollars).continuous).trans
    (coreAcross matchedEndCollars exceptionalBase cornerRadius).symm

/-- The turn in the B collar corresponding to the positive C exceptional turn
represents the marked `q` when approached through the bar (X l.786–788). -/
theorem matchedExceptionalTurn_left_basing : PathGroup.conjPath matchedExceptionalLeftApproach
    (PathGroup.map ((coreMap matchedEndCollars).comp (leftCoreSlice matchedEndCollars
      cornerRadius)) exceptionalBase (pathClass exceptionalTurn)) =
      PathGroup.map (coreMap matchedEndCollars) oBase (pathClass oLoopQ) := by
  rw [matchedExceptionalLeftApproach, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
    ← coreAcross_conjPath matchedEndCollars exceptionalBase cornerRadius,
    MulEquiv.symm_apply_apply, PathGroup.map_comp, MonoidHom.comp_apply,
    ← PathGroup.map_conjPath]
  exact congrArg (PathGroup.map (coreMap matchedEndCollars) oBase) exceptionalTurn_basing

/-- The two remaining based readings suffice for the meridian-square relation
in the open attachment (X l.786–792). The `p` witness uses the B-node approach.
At a common C approach it has image in `⟨q, y⟩`, and the transported node loop
has the marked slope `y * q²`, up to conjugacy in that subgroup. -/
theorem matchedMeridianSquares_of_comparisons
    (η : Path oBase (rightCoreSlice matchedEndCollars matchedBNode.2 matchedBNode.1))
    (u : PathGroup Section matchedBNode.1) (j : PathGroup OSpace oBase) :
    let L := matchedEndCollars
    let l := leftCoreSlice L matchedBNode.2
    let r := rightCoreSlice L matchedBNode.2
    let C := (PathGroup.conjPath η).toMonoidHom.comp (PathGroup.map r matchedBNode.1)
    let J := Pi1.seamJ (pathClass oLoopQ) (pathClass oLoopY)
    let i := PathGroup.map (coreMap L) oBase
    PathGroup.conjPath matchedBLeftApproach (PathGroup.map l matchedBNode.1 u) =
      pathClass oLoopP →
    C u ∈ J → j ∈ J →
    C (pathClass matchedBNodeLoop) = j * (pathClass oLoopY * pathClass oLoopQ ^ 2) * j⁻¹ →
    i (pathClass oLoopP) ^ 2 = i (pathClass oLoopQ) ^ 2 := by
  intro L l r C J i hp hu hj hb
  let m := PathGroup.map ((coreMap L).comp r) matchedBNode.1
  let a := PathGroup.conjPath (η.map (coreMap L).continuous)
  let b := PathGroup.conjPath matchedBRightApproach
  have hC (v : PathGroup Section matchedBNode.1) : a (m v) = i (C v) := by
    change a (PathGroup.map ((coreMap L).comp r) matchedBNode.1 v) = i (C v)
    rw [PathGroup.map_comp, MonoidHom.comp_apply]
    exact (PathGroup.map_conjPath (coreMap L) η _).symm
  have hP : b (m u) = i (pathClass oLoopP) := by
    change PathGroup.conjPath matchedBRightApproach
      (PathGroup.map ((coreMap L).comp r) matchedBNode.1 u) = _
    rw [matchedBRightApproach, PathGroup.conjPath_trans, coreAcross_conjPath,
      PathGroup.map_comp, MonoidHom.comp_apply, ← PathGroup.map_conjPath]
    exact congrArg i hp
  have hcomm : Commute (C (pathClass matchedBNodeLoop)) (C u ^ 2) := by
    rw [hb]
    exact (ospace_bundleRel.comm_sq_conj hu hj).symm
  have ha : Commute (a (m (pathClass matchedBNodeLoop))) (a (m u) ^ 2) := by
    rw [hC, hC, ← map_pow]
    exact hcomm.map i
  have hm : Commute (m (pathClass matchedBNodeLoop)) (m u ^ 2) := by
    simpa only [MulEquiv.coe_toMonoidHom, map_pow, MulEquiv.symm_apply_apply] using
      ha.map a.symm.toMonoidHom
  have hB : b (m (pathClass matchedBNodeLoop)) = i (pathClass oLoopB) :=
    matchedBNodeLoop_right_basing
  have hbp : Commute (i (pathClass oLoopB)) (i (pathClass oLoopP) ^ 2) := by
    simpa only [MulEquiv.coe_toMonoidHom, map_pow, hP, hB] using hm.map b.toMonoidHom
  exact (bundleRel_map i ospace_bundleRel).sq_eq hbp

end

end ExoticS4.KnotBar.CableBar

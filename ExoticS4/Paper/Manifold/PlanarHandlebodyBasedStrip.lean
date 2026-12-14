import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLoopWords

/-! # Based arcs along the upper semicircles of the holes

The lower edge of each cut strip, traversed from left to right at height zero,
represents the positive disk-dual generator when based through the central
region. This gives the individual crossings for the real-gap cuff words
(X 1489–1496).
-/

open Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The full lower edge of the strip above hole `i` at height zero, from
the left real endpoint to the right real endpoint (X 1489–1496). -/
def cutStripPath {g : ℕ} (i : Fin g) :
    Path (wallCentralPoint i false).val (wallCentralPoint i true).val where
  toFun r := closedCutHandle i (((0 : I), (⟨1 / 2, by norm_num⟩ : I)), r)
  continuous_toFun := (closedCutHandle i).continuous.comp (by fun_prop)
  source' := by
    rw [closedCutHandle_upperWall]
    exact congrArg (fun u => (wallCoreCircle (some i) u).val) (Circle.ext (by
      norm_num [upperWallAngle, Circle.coe_upperSemicircle]))
  target' := by
    rw [closedCutHandle_upperWall]
    exact congrArg (fun u => (wallCoreCircle (some i) u).val) (Circle.ext (by
      norm_num [upperWallAngle, Circle.coe_upperSemicircle]))

private theorem cutStripPath_eq_wallUpperPath {g : ℕ} (i : Fin g) :
    α⦃cutStripPath i⦄ = α⦃(wallUpperPath i).map continuous_subtypeVal⦄ := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let : ContractibleSpace (range (closedCutHandle i)) :=
    (closedCutHandle_isClosedEmbedding i).isEmbedding.toHomeomorph.symm.contractibleSpace
  apply RunsIn.eq (U := range (closedCutHandle i))
  · exact RunsIn.mk (fun r => ⟨_, rfl⟩)
  · exact RunsIn.mk (fun t => ⟨_, (wallUpperPath_eq_handle i t).symm⟩)

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

set_option backward.isDefEq.respectTransparency false in
/-- With any two central tails from the fixed basepoint, the strip from left
to right represents the positive disk-dual class (X 1493–1496). -/
theorem cutStripPath_based_class {g : ℕ} (i : Fin g)
    (left : Arrow (cutHandleStarCover g).center (wallCentralPoint i false))
    (right : Arrow (cutHandleStarCover g).center (wallCentralPoint i true)) :
    toLoop (left.map (into (cutHandleStarCover g).U) ▷ α⦃cutStripPath i⦄ ▷
      (right.map (into (cutHandleStarCover g).U)).symm) = cutDualLoop i := by
  let : ContractibleSpace (cutHandleStarCover g).U :=
    (cutClosedHandles g).contractible_center
  have hleft : left ▷ α⦃wallCentralBridge i false⦄ =
      (cutHandleStarCover g).leftPath i false := Subsingleton.elim _ _
  have hright : right ▷ α⦃wallCentralBridge i true⦄ =
      (cutHandleStarCover g).leftPath i true := Subsingleton.elim _ _
  rw [cutStripPath_eq_wallUpperPath, wallUpperPath_class,
    cutDualLoop_eq_crossing, ← hleft, ← hright]
  simp only [map_trans, rev_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.trans_assoc]
  rfl

end ExoticS4.KnotBar.PlanarHandlebody

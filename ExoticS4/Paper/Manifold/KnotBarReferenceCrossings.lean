import ExoticS4.Paper.Manifold.KnotBarReferenceCuffs
import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCrossings

/-! # The actual C7 reference cuffs meet their labelled disks

The three reference-edge circles of X 1493–1496 contain explicit arcs
obtained by moving the original disk crossings to their actual boundary
walls. They meet exactly the disk selected by their nonreference endpoint,
at the displayed original unit-disk coordinate. Whole-circle word
homotopies and the complementary pants remain separate constructions.
-/

open TauCeti Set Topology Function
open scoped unitInterval
noncomputable section

namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- The original basis position at a reference edge's other endpoint
(X 1493–1496). -/
def referenceBasisLabel {n : ℕ} (r : Fin 3) : BasisLabel n :=
  (basisVertexEquiv n).symm ⟨referenceNeighbor r, referenceNeighbor_ne_zero r⟩

/-- The endpoint vertex is unchanged (X 1493–1496). -/
theorem basisVertex_referenceBasisLabel {n : ℕ} (r : Fin 3) :
    basisVertex (referenceBasisLabel (n := n) r) = referenceNeighbor r :=
  congrArg Subtype.val ((basisVertexEquiv n).apply_symm_apply _)

/-- The actual wall and the original cutting disk have the same hole
label (X 1493–1496). -/
theorem vertexWallEquiv_referenceNeighbor {n : ℕ} (r : Fin 3) :
    vertexWallEquiv n (referenceNeighbor r) = some (basisHoleEquiv n (referenceBasisLabel r)) := by
  simpa only [basisVertex_referenceBasisLabel] using
    vertexWallEquiv_basisVertex (referenceBasisLabel (n := n) r)

/-- The specified boundary arc lies on the actual reference-edge cuff
(X 1493–1496). -/
def referenceCuffCrossing {n : ℕ} (r : Fin 3) : C(unitInterval, ModelBoundary n) :=
  wallCrossing (basisHoleEquiv n (referenceBasisLabel r))

/-- Every angular parameter is the original actual cuff parameter
(X 1493–1496). -/
theorem referenceCuffCrossing_eq {n : ℕ} (r : Fin 3) (t : unitInterval) :
    referenceCuffCrossing (n := n) r t =
      referenceCuff r (upperWallAngle (wallCrossingParameter t)) := by
  simp only [referenceCuffCrossing, wallCrossing, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, referenceCuff, modelVertexCircle, vertexWallEquiv_referenceNeighbor]

/-- The actual reference-edge arc meets exactly its labelled disk, with
its original full unit-disk parametrization and unique time (X 1493–1496). -/
theorem referenceCuffCrossing_disk_iff {n : ℕ} (r : Fin 3) (j : BasisLabel n)
    (z : Metric.closedBall (0 : ℂ) 1) (t : unitInterval) :
    (referenceCuffCrossing r t).val = modelCutDisk j z ↔
      referenceBasisLabel r = j ∧
        ((0 : unitInterval), (⟨1 / 2, by norm_num⟩ : unitInterval)) =
          (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z ∧
        t = (⟨1 / 2, by norm_num⟩ : unitInterval) := by
  simpa only [referenceCuffCrossing, modelCutDisk, cutUnitDisk, Function.comp_apply,
    (basisHoleEquiv n).injective.eq_iff] using
    wallCrossing_disk_iff (basisHoleEquiv n (referenceBasisLabel r)) (basisHoleEquiv n j)
      ((squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z) t

end ExoticS4.KnotBar.Pants

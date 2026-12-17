import ExoticS4.Paper.Manifold.KnotBarCuffNontrivial
import ExoticS4.Paper.Manifold.PlanarHandlebodyDiskBoundaries

/-! # Product-disk boundaries cannot realize the C7 exterior cuffs

For X 1489–1496, a graph edge meridian bounds a disk on the
graph-neighbourhood side, not in the exterior. Every continuous disk in
the chosen solid has trivial boundary class, whereas each required cuff
difference is nontrivial. Basing paths, orientation and free-basis changes
cannot remove this obstruction. No smooth existence statement is assumed.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- Any change of free basis preserves nontriviality of every prescribed
edge meridian word (X 1493–1496, 1513–1522). -/
theorem cuffWord_aut_ne_one {n : ℕ}
    (A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n)) (e : Edge n) :
    A (cuffWord e) ≠ 1 := by
  exact fun h => cuffWord_ne_one e (A.injective (h.trans (map_one _).symm))

/-- No continuous disk in the chosen solid has the prescribed based
cuff word, even after an arbitrary change of free basis
(X 1493–1496, 1513–1522). -/
theorem basedDiskBoundaryLoop_ne_cuffWord {n : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, ModelHandlebody n))
    (a : Path (modelCutBasepoint n) (F (circleToUnitDisk 1)))
    (A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n)) (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk (basedDiskBoundaryLoop F a)) ≠
      modelCutFreeBasis n (A (cuffWord e)) := by
  exact fun h => cuffWord_aut_ne_one A e ((modelCutFreeBasis n).injective
    ((h.symm.trans (basedDiskBoundaryLoop_class F a)).trans (map_one _).symm))

/-- Reversing the whole disk boundary does not remove the obstruction
to the prescribed cuff word (X 1493–1496, 1513–1522). -/
theorem basedDiskBoundaryLoop_symm_ne_cuffWord {n : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, ModelHandlebody n))
    (a : Path (modelCutBasepoint n) (F (circleToUnitDisk 1)))
    (A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n)) (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk (basedDiskBoundaryLoop F a).symm) ≠
      modelCutFreeBasis n (A (cuffWord e)) := by
  simpa only [Path.Homotopic.Quotient.mk_symm, toLoop_symm,
    basedDiskBoundaryLoop_class, inv_one] using basedDiskBoundaryLoop_ne_cuffWord F a A e

/-- The whole boundary of any disk cannot be homotopic in the solid,
with the basepoint fixed, to the actual angular edge representative
(X 1493–1496). -/
theorem basedDiskBoundaryLoop_not_homotopic_angularEdge {n : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, ModelHandlebody n))
    (a : Path (modelCutBasepoint n) (F (circleToUnitDisk 1))) (e : Edge n) :
    ¬ (basedDiskBoundaryLoop F a).Homotopic
      ((modelAngularEdgeLoop e).map (boundaryInclusion (genus n)).continuous) := by
  exact fun h => modelAngularEdgeLoop_not_nullhomotopic e
    (h.symm.trans (basedDiskBoundaryLoop_nullhomotopic F a))

/-- In particular, the actual product-disk boundary circles, with any
basing path, cannot realize even one of the required exterior cuffs
(X 1477–1480, 1493–1496). -/
theorem cutBoundaryCircle_not_homotopic_angularEdge {n : ℕ} (i : Fin (genus n))
    (a : Path (modelCutBasepoint n) ((cutBoundaryCircle i) 1).val) (e : Edge n) :
    ¬ ((a.trans ((Circle.expLoop.map (cutBoundaryCircle i).continuous).map
      (boundaryInclusion (genus n)).continuous)).trans a.symm).Homotopic
        ((modelAngularEdgeLoop e).map (boundaryInclusion (genus n)).continuous) := by
  exact basedDiskBoundaryLoop_not_homotopic_angularEdge (cutUnitDiskMap i) a e

end ExoticS4.KnotBar.Pants

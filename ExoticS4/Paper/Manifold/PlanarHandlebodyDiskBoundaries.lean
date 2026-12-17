import ExoticS4.Paper.Manifold.PlanarHandlebodyCuts
import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryPaths
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandles
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Circle.Degree

/-! # Boundary circles of the actual product cutting disks

The disks constructed for X 1477–1480 and 1489–1496 have complete embedded
boundary circles on the intrinsic boundary. Their angular loops contract
in the solid containing the disks. Thus these circles are compressing
meridians, rather than the exterior edge meridians of X 1493–1496.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The full unit circle as the boundary of the closed complex unit disk
(X 1489–1496). -/
def circleToUnitDisk : C(Circle, Metric.closedBall (0 : ℂ) 1) where
  toFun u := ⟨(u : ℂ), by simp⟩
  continuous_toFun := by fun_prop

/-- The unit disk is contractible; this uses only its convexity. -/
private instance unitDisk_contractible :
    ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

/-- The entire angular boundary loop of any continuous disk in the
solid, at angular parameter one (X 1477–1480, 1493–1496). -/
def diskBoundaryLoop {g : ℕ} (F : C(Metric.closedBall (0 : ℂ) 1, Solid g)) :
    Path (F (circleToUnitDisk 1)) (F (circleToUnitDisk 1)) :=
  Circle.expLoop.map (F.comp circleToUnitDisk).continuous

/-- The full disk boundary contracts relative to its chosen basepoint
in the solid, for every continuous disk map (X 1477–1480, 1493–1496). -/
theorem diskBoundaryLoop_nullhomotopic {g : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, Solid g)) :
    (diskBoundaryLoop F).Homotopic (Path.refl (F (circleToUnitDisk 1))) := by
  exact (SimplyConnectedSpace.paths_homotopic
    (Circle.expLoop.map circleToUnitDisk.continuous) (Path.refl _)).map F

/-- The entire disk boundary with an arbitrary solid basing path
(X 1477–1480, 1493–1496). -/
def basedDiskBoundaryLoop {g : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, Solid g)) {x : Solid g}
    (a : Path x (F (circleToUnitDisk 1))) : Path x x :=
  (a.trans (diskBoundaryLoop F)).trans a.symm

/-- Basing the complete disk boundary along any solid path still gives
a nullhomotopic loop (X 1477–1480, 1493–1496). -/
theorem basedDiskBoundaryLoop_nullhomotopic {g : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, Solid g)) {x : Solid g}
    (a : Path x (F (circleToUnitDisk 1))) :
    (basedDiskBoundaryLoop F a).Homotopic (Path.refl x) := by
  exact ((Path.Homotopic.trans_right_of_nullhomotopic
    (diskBoundaryLoop_nullhomotopic F)).hcomp (.refl a.symm)).trans (.trans_symm a)

/-- Every based complete disk boundary represents the identity in the
solid group (X 1477–1480, 1493–1496). -/
theorem basedDiskBoundaryLoop_class {g : ℕ}
    (F : C(Metric.closedBall (0 : ℂ) 1, Solid g)) {x : Solid g}
    (a : Path x (F (circleToUnitDisk 1))) :
    toLoop (Path.Homotopic.Quotient.mk (basedDiskBoundaryLoop F a)) = 1 := by
  exact (congrArg toLoop (Path.Homotopic.Quotient.eq.mpr
    (basedDiskBoundaryLoop_nullhomotopic F a))).trans rfl

/-- The original embedded product disk, with its closed unit-disk
parametrization, as a continuous map (X 1477–1480). -/
def cutUnitDiskMap {g : ℕ} (i : Fin g) : C(Metric.closedBall (0 : ℂ) 1, Solid g) :=
  ⟨cutUnitDisk i, (cutUnitDisk_isClosedEmbedding i).continuous⟩

/-- The complete boundary circle of an original product disk on the
intrinsic boundary (X 1477–1480). -/
def cutBoundaryCircle {g : ℕ} (i : Fin g) : C(Circle, Boundary g) where
  toFun u := ⟨cutUnitDisk i (circleToUnitDisk u),
    (cutUnitDisk_boundary_iff i _).mpr (by simp [circleToUnitDisk])⟩
  continuous_toFun := ((cutUnitDisk_isClosedEmbedding i).continuous.comp
    circleToUnitDisk.continuous).subtype_mk _

/-- Each entire product-disk boundary circle is closed embedded in the
actual intrinsic boundary (X 1477–1480). -/
theorem cutBoundaryCircle_isClosedEmbedding {g : ℕ} (i : Fin g) :
    IsClosedEmbedding (cutBoundaryCircle i) := by
  exact (cutBoundaryCircle i).continuous.isClosedEmbedding (fun _ _ h =>
    Subtype.ext (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ))
      ((cutUnitDisk_isClosedEmbedding i).injective
      (congrArg Subtype.val h))))

/-- The original distinct product disks have disjoint whole boundary
circles (X 1477–1480). -/
theorem cutBoundaryCircles_disjoint {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Disjoint (range (cutBoundaryCircle i)) (range (cutBoundaryCircle j)) := by
  refine disjoint_left.mpr (fun x ⟨u, hu⟩ ⟨v, hv⟩ => ?_)
  exact disjoint_left.mp (cutDisks_disjoint hij)
    ((range_cutUnitDisk i) ▸ (show x.val ∈ range (cutUnitDisk i) from
      ⟨circleToUnitDisk u, congrArg Subtype.val hu⟩))
    ((range_cutUnitDisk j) ▸ (show x.val ∈ range (cutUnitDisk j) from
      ⟨circleToUnitDisk v, congrArg Subtype.val hv⟩))

/-- Boundary inclusion retains the whole angular loop of the original
product disk, with its original angular parameter (X 1477–1480). -/
theorem cutBoundaryCircle_loop {g : ℕ} (i : Fin g) :
    ((Circle.expLoop.map (cutBoundaryCircle i).continuous).map
      (boundaryInclusion g).continuous) = diskBoundaryLoop (cutUnitDiskMap i) := rfl

end ExoticS4.KnotBar.PlanarHandlebody

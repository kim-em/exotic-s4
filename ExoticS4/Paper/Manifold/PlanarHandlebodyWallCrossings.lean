import ExoticS4.Paper.Manifold.PlanarHandlebodyFreeGroup
import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCuts
import ExoticS4.Lib.HomotopySphere.VanKampen.SubspacePaths
import TauCeti.Analysis.Complex.Circle.Basic

/-! # Moving a disk crossing to its actual circular wall

At X 1493–1496 the original straight crossing of a product disk can be
moved explicitly to an arc of the actual boundary circle. The homotopy
retains the longitudinal parameter; both endpoint motions stay in the
central region. It does not yet compare the entire circular loop with
the disk-dual generator.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The upper unit semicircle with real coordinate `2r-1`, from left to
right (X 1493–1496). -/
def upperWallAngle (r : I) : Circle :=
  Circle.upperSemicircle ⟨2 * (r : ℝ) - 1, by
    constructor <;> linarith [r.property.1, r.property.2]⟩

/-- The entire angular parametrization is continuous (X 1493–1496). -/
theorem upperWallAngle_continuous : Continuous upperWallAngle :=
  Circle.continuous_upperSemicircle.comp ((by fun_prop :
    Continuous (fun r : I => 2 * (r : ℝ) - 1)).subtype_mk _)

/-- The actual boundary of the product handle at planar transverse
coordinate zero is precisely this upper semicircle (X 1493–1496). -/
theorem closedCutHandle_upperWall {g : ℕ} (i : Fin g) (r : I) :
    closedCutHandle i (((0 : I), (⟨1 / 2, by norm_num⟩ : I)), r) =
      (wallCoreCircle (some i) (upperWallAngle r)).val := by
  apply Subtype.ext
  simp [closedCutHandle, productHomeomorph_apply, handleStrip,
    handlePoint, handleAbscissa, handleLower, wallCoreCircle, closedWall,
    wallPoint, wallCenter, wallRadius, upperWallAngle, Circle.coe_upperSemicircle,
    holeCenter, cutAbscissa, Complex.ext_iff]

/-- The original longitudinal crossing parameter (X 1493–1496). -/
def wallCrossingParameter (t : I) : I :=
  ⟨(1 + 4 * (t : ℝ)) / 6, by
    constructor <;> linarith [t.property.1, t.property.2]⟩

/-- The actual upper-wall arc between the two overlap components
(X 1493–1496). -/
def wallCrossing {g : ℕ} (i : Fin g) : C(I, Boundary g) :=
  (wallCoreCircle (some i)).comp
    ⟨fun t => upperWallAngle (wallCrossingParameter t),
      upperWallAngle_continuous.comp (by unfold wallCrossingParameter; fun_prop)⟩

/-- The original straight crossing in the solid (X 1493–1496). -/
def straightCutCrossing {g : ℕ} (i : Fin g) : C(I, Solid g) :=
  ⟨fun t => ((cutClosedHandles g).crossingPath cutDiskCenter i t).val,
    continuous_subtypeVal.comp ((cutClosedHandles g).crossingPath cutDiskCenter i).continuous⟩

/-- Push the planar transverse coordinate from `1/2` to zero, keeping
vertical interval height `1/2` and the original longitudinal parameter
throughout (X 1493–1496). -/
def wallCrossingDeformation {g : ℕ} (i : Fin g) :
    (straightCutCrossing i).Homotopy
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary g, Solid g)).comp (wallCrossing i)) where
  toFun p := closedCutHandle i
    ((⟨(1 - (p.1 : ℝ)) / 2, by
      constructor <;> linarith [p.1.property.1, p.1.property.2]⟩,
        ⟨1 / 2, by norm_num⟩), wallCrossingParameter p.2)
  continuous_toFun := (closedCutHandle i).continuous.comp
    (by unfold wallCrossingParameter; fun_prop)
  map_zero_left t := by
    exact congrArg (closedCutHandle i) (by simp [cutDiskCenter, wallCrossingParameter])
  map_one_left t := by
    simpa [wallCrossing] using closedCutHandle_upperWall i (wallCrossingParameter t)

/-- Both endpoint motions remain in the original central region throughout
(X 1493–1496). -/
theorem wallCrossingDeformation_endpoint_center {g : ℕ} (i : Fin g) (s : I) (b : Bool) :
    wallCrossingDeformation i (s, if b then 1 else 0) ∈ (cutHandleStarCover g).U := by
  apply ((cutClosedHandles g).mem_center_handle i _).mpr
  cases b <;> norm_num [wallCrossingParameter]

/-- The wall crossing has the exact original handle coordinates, with
planar transverse coordinate zero (X 1493–1496). -/
theorem wallCrossing_eq_handle {g : ℕ} (i : Fin g) (t : I) :
    (wallCrossing i t).val =
      closedCutHandle i (((0 : I), (⟨1 / 2, by norm_num⟩ : I)), wallCrossingParameter t) :=
  (closedCutHandle_upperWall i (wallCrossingParameter t)).symm

/-- The actual boundary arc meets precisely its own product disk, at its
boundary point with the displayed original coordinates and unique time
(X 1493–1496). -/
theorem wallCrossing_disk_iff {g : ℕ} (i j : Fin g) (q : I × I) (t : I) :
    (wallCrossing i t).val = cutDisk j q ↔
      i = j ∧ ((0 : I), (⟨1 / 2, by norm_num⟩ : I)) = q ∧
        t = (⟨1 / 2, by norm_num⟩ : I) := by
  rw [wallCrossing_eq_handle, ← closedCutHandle_middle j q]
  change (cutClosedHandles g).handle i _ = (cutClosedHandles g).handle j _ ↔ _
  rw [(cutClosedHandles g).handle_eq_iff, Prod.mk.injEq]
  simp only [Subtype.ext_iff, wallCrossingParameter]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => by linarith, fun h => by linarith⟩

end ExoticS4.KnotBar.PlanarHandlebody

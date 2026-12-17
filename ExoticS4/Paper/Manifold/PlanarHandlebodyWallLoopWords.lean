import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLoopPaths

/-! # Whole circular wall classes in the original disk-dual basis

For X 1493–1496, compare the complete wall loop, including its lower
return and both endpoint bridges, with the original disk-dual generator.
The upper path is clockwise. Its complete return, rather than an
intersection count, determines the sign of the oriented wall class.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.PlanarHandlebody

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

local instance (g : ℕ) : ContractibleSpace (cutHandleStarCover g).U :=
  (cutClosedHandles g).contractible_center

/-- The two wall endpoints, as points of the actual central region
(X 1493–1496). -/
def wallCentralPoint {g : ℕ} (i : Fin g) (b : Bool) : (cutHandleStarCover g).U :=
  ⟨(wallCoreCircle (some i) (if b then 1 else -1)).val,
    by simpa using wallHandleBridge_mem_center i b 0⟩

/-- The lower return, retaining every point in the central region
(X 1493–1496). -/
def wallCentralReturn {g : ℕ} (i : Fin g) :
    Path (wallCentralPoint i true) (wallCentralPoint i false) where
  toFun t := ⟨(wallLowerPath i t).val, wallLowerPath_mem_center i t⟩
  continuous_toFun := (continuous_subtypeVal.comp (wallLowerPath i).continuous).subtype_mk _
  source' := Subtype.ext
    (congrArg (Subtype.val : Boundary g → Solid g) (wallLowerPath i).source)
  target' := Subtype.ext
    (congrArg (Subtype.val : Boundary g → Solid g) (wallLowerPath i).target)

/-- Both endpoint bridges, retained inside the central region
(X 1493–1496). -/
def wallCentralBridge {g : ℕ} (i : Fin g) (b : Bool) :
    Path (wallCentralPoint i b)
      ((cutClosedHandles g).crossingEnd (cutCorePoint g) cutDiskCenter i b) where
  toFun t := ⟨wallHandleBridge i b t, wallHandleBridge_mem_center i b t⟩
  continuous_toFun := (wallHandleBridge i b).continuous.subtype_mk _
  source' := Subtype.ext (wallHandleBridge i b).source
  target' := Subtype.ext (wallHandleBridge i b).target

/-- A basing path to the wall through the original central region
(X 1493–1496). -/
def wallCentralTail {g : ℕ} (i : Fin g) :
    Path (cutHandleStarCover g).center (wallCentralPoint i false) :=
  PathConnectedSpace.somePath _ _

/-- This tail in the actual solid, with no change of basepoint
(X 1493–1496). -/
def wallLeftTail {g : ℕ} (i : Fin g) :
    Path (cutBasepoint g) (wallCoreCircle (some i) (-1)).val :=
  (wallCentralTail i).map continuous_subtypeVal

/-- The complete clockwise loop, with its actual central basing path
(X 1493–1496). -/
def wallClockwiseLoop {g : ℕ} (i : Fin g) : Path (cutBasepoint g) (cutBasepoint g) :=
  (wallLeftTail i).trans
    (((wallUpperPath i).map continuous_subtypeVal).trans
      (((wallLowerPath i).map continuous_subtypeVal).trans (wallLeftTail i).symm))

/-- The entire based clockwise wall loop is exactly the original disk-dual
class. No homotopy of a partial arc is substituted for the complete loop
(X 1493–1496). -/
theorem wallClockwiseLoop_class {g : ℕ} (i : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk (wallClockwiseLoop i)) = cutDualLoop i := by
  have h := (cutClosedHandles g).crossingWithTails_reference (cutCorePoint g)
    cutDiskCenter (cutHandleStarCover g).center i
    (Path.Homotopic.Quotient.mk ((wallCentralTail i).trans (wallCentralBridge i false)))
    (Path.Homotopic.Quotient.mk
      (((wallCentralTail i).trans (wallCentralReturn i).symm).trans (wallCentralBridge i true)))
    (Path.Homotopic.Quotient.mk ((cutClosedHandles g).crossingPath cutDiskCenter i))
    (Path.Homotopic.Quotient.mk (Path.refl (cutHandleStarCover g).center))
  simp only [ClosedHandles.crossingWithTails, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, map_trans, map_rev,
    ← Path.Homotopic.Quotient.mk_map] at h
  change toLoop
    (((Path.Homotopic.Quotient.mk (wallLeftTail i) ▷
        Path.Homotopic.Quotient.mk (wallHandleBridge i false)) ▷
      Path.Homotopic.Quotient.mk
        (((cutClosedHandles g).crossingPath cutDiskCenter i).map continuous_subtypeVal) ▷
      ((Path.Homotopic.Quotient.mk (wallLeftTail i) ▷
        (Path.Homotopic.Quotient.mk ((wallLowerPath i).map continuous_subtypeVal)).symm) ▷
        Path.Homotopic.Quotient.mk (wallHandleBridge i true)).symm) ▷
      (Path.Homotopic.Quotient.mk (Path.refl (cutBasepoint g))).symm) = cutDualLoop i at h
  simpa [wallClockwiseLoop, Path.Homotopic.Quotient.mk_trans, wallUpperPath_class,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc] using h

/-- The two reverse semicircles give exactly the standard positive angular
loop, with its original unit-interval parameter (X 1493–1496). -/
theorem wallCounterclockwiseAngle :
    wallUpperAngle.symm.trans wallLowerAngle.symm = Circle.expLoop := by
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.symm_apply, wallUpperAngle, wallLowerAngle,
    Path.coe_mk_mk, Circle.expLoop_apply, Function.comp_apply, unitInterval.coe_symm_eq]
  split_ifs
  · congr 1; ring
  · rw [show -Real.pi * (1 - (2 * (t : ℝ) - 1)) =
        2 * Real.pi * (t : ℝ) - 2 * Real.pi by ring, Circle.exp_sub]
    simp

/-- A basing path to angular parameter `1` on the actual wall
(X 1493–1496). -/
def wallTail {g : ℕ} (i : Fin g) :
    Path (cutBasepoint g) (wallCoreCircle (some i) 1).val :=
  (wallLeftTail i).trans ((wallUpperPath i).map continuous_subtypeVal)

/-- The standard counterclockwise traversal of the actual embedded wall
with its full basing path (X 1493–1496). -/
def wallBasedLoop {g : ℕ} (i : Fin g) : Path (cutBasepoint g) (cutBasepoint g) :=
  ((wallTail i).trans
    ((Circle.expLoop.map (wallCoreCircle (some i)).continuous).map continuous_subtypeVal)).trans
      (wallTail i).symm

/-- The oriented whole-circle wall class is the inverse disk-dual generator
(X 1493–1496). Both semicircles and the complete basing path are included. -/
theorem wallBasedLoop_class {g : ℕ} (i : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk (wallBasedLoop i)) = (cutDualLoop i)⁻¹ := by
  have hangle :
      ((Circle.expLoop.map (wallCoreCircle (some i)).continuous).map continuous_subtypeVal) =
        ((wallUpperPath i).map continuous_subtypeVal).symm.trans
          ((wallLowerPath i).map continuous_subtypeVal).symm := by
    simp only [← wallCounterclockwiseAngle, Path.map_trans, ← Path.map_symm,
      wallUpperPath, wallLowerPath]
  rw [← wallClockwiseLoop_class]
  apply toPathClass_injective
  simp [wallBasedLoop, wallTail, hangle, wallClockwiseLoop, -Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

end ExoticS4.KnotBar.PlanarHandlebody

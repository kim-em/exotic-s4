import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCrossings
import TauCeti.Topology.Circle.Degree
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandlePaths

/-! # Complete angular paths on the circular walls

For X 1493–1496 we retain both semicircles of each actual inner wall.
The upper semicircle crosses its product handle; the lower semicircle
returns through the original contractible central region. This supplies
the return path missing from a comparison of one disk crossing alone.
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

/-- The upper angular path, clockwise from `-1` to `1` (X 1493–1496). -/
def wallUpperAngle : Path (-1 : Circle) 1 where
  toFun t := Circle.exp (Real.pi * (1 - (t : ℝ)))
  continuous_toFun := by fun_prop
  source' := by exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  target' := by simp

/-- The lower angular return, clockwise from `1` to `-1` (X 1493–1496). -/
def wallLowerAngle : Path (1 : Circle) (-1) where
  toFun t := Circle.exp (-Real.pi * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- The complete clockwise angular loop (X 1493–1496). -/
def wallClockwiseAngle : Path (-1 : Circle) (-1) :=
  wallUpperAngle.trans wallLowerAngle

/-- Its angle is displayed at every time, including the return half
(X 1493–1496). -/
theorem wallClockwiseAngle_apply (t : I) :
    wallClockwiseAngle t = Circle.exp (Real.pi - 2 * Real.pi * (t : ℝ)) := by
  simp only [wallClockwiseAngle, Path.trans_apply, wallUpperAngle, wallLowerAngle,
    Path.coe_mk_mk]
  split_ifs <;> congr 1 <;> ring

/-- This is one clockwise traversal, rather than a loop inferred from
its intersection count (X 1493–1496). -/
theorem wallClockwiseAngle_degree : Circle.degree wallClockwiseAngle = -1 :=
  Circle.degree_eq_of_sub_eq wallClockwiseAngle (θ := fun t => Real.pi - 2 * Real.pi * (t : ℝ))
    (by fun_prop) (fun t => (wallClockwiseAngle_apply t).symm) (by simp)

/-- The actual full upper path on the intrinsic boundary (X 1493–1496). -/
def wallUpperPath {g : ℕ} (i : Fin g) :
    Path (wallCoreCircle (some i) (-1)) (wallCoreCircle (some i) 1) :=
  wallUpperAngle.map (wallCoreCircle (some i)).continuous

/-- The actual full return path on the intrinsic boundary (X 1493–1496). -/
def wallLowerPath {g : ℕ} (i : Fin g) :
    Path (wallCoreCircle (some i) 1) (wallCoreCircle (some i) (-1)) :=
  wallLowerAngle.map (wallCoreCircle (some i)).continuous

private theorem wallLowerAngle_im_nonpos (t : I) : (wallLowerAngle t : ℂ).im ≤ 0 := by
  simp only [wallLowerAngle, Path.coe_mk_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simpa only [neg_mul, Real.sin_neg, neg_nonpos] using
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)

/-- The lower return stays in the actual compact core, not just in a
set with the same homotopy type (X 1493–1496). -/
theorem wallLowerPath_mem_core {g : ℕ} (i : Fin g) (t : I) :
    (wallLowerPath i t).val ∈ SolidCore g := by
  have h : (((productHomeomorph g).symm (wallLowerPath i t).val).1).val =
      (wallLowerPath i t).val.val.1 :=
    congrArg (fun x : Solid g => x.val.1) ((productHomeomorph g).apply_symm_apply _)
  change ∀ j : Fin g, _ ∨ _
  exact fun _ => Or.inr (by
    rw [h]
    simpa [wallLowerPath, Path.map, Path.map', Path.coe_mk_mk, wallCoreCircle,
      closedWall, wallPoint, wallCenter, wallRadius, holeCenter] using wallLowerAngle_im_nonpos t)


/-- The complete return lies in the original central region (X 1493–1496). -/
theorem wallLowerPath_mem_center {g : ℕ} (i : Fin g) (t : I) :
    (wallLowerPath i t).val ∈ (cutHandleStarCover g).U :=
  (cutClosedHandles g).core_subset_center (wallLowerPath_mem_core i t)

/-- Longitudinal handle coordinate of the upper angular path (X 1493–1496). -/
def wallUpperLongitude (t : I) : I :=
  ⟨(Real.cos (Real.pi * (1 - (t : ℝ))) + 1) / 2, by
    constructor <;> linarith [Real.neg_one_le_cos (Real.pi * (1 - (t : ℝ))),
      Real.cos_le_one (Real.pi * (1 - (t : ℝ)))]⟩

/-- The complete upper angular path has the original handle coordinates
at every time (X 1493–1496). -/
theorem upperWallAngle_longitude (t : I) :
    upperWallAngle (wallUpperLongitude t) = wallUpperAngle t := by
  apply Circle.ext
  simp only [upperWallAngle, wallUpperLongitude, wallUpperAngle, Path.coe_mk_mk,
    Circle.coe_upperSemicircle, Circle.coe_exp]
  rw [show 2 * ((Real.cos (Real.pi * (1 - (t : ℝ))) + 1) / 2) - 1 =
      Real.cos (Real.pi * (1 - (t : ℝ))) by ring,
    ← Real.sin_eq_sqrt_one_sub_cos_sq
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.property.2))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith [t.property.1]))]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The entire upper path is in its original closed handle (X 1493–1496). -/
theorem wallUpperPath_eq_handle {g : ℕ} (i : Fin g) (t : I) :
    (wallUpperPath i t).val =
      closedCutHandle i (((0 : I), (⟨1 / 2, by norm_num⟩ : I)), wallUpperLongitude t) := by
  simpa [upperWallAngle_longitude, wallUpperPath] using
    (closedCutHandle_upperWall i (wallUpperLongitude t)).symm

private theorem upperWallAngle_end (b : Bool) :
    upperWallAngle (if b then 1 else 0) = if b then 1 else -1 := by
  cases b <;> apply Circle.ext <;>
    norm_num [upperWallAngle, Circle.coe_upperSemicircle]

/-- Move a wall endpoint to the original crossing endpoint through the
outer sixth of the closed handle (X 1493–1496). -/
def wallHandleBridge {g : ℕ} (i : Fin g) (b : Bool) :
    Path (wallCoreCircle (some i) (if b then 1 else -1)).val
      ((cutClosedHandles g).crossingEnd (cutCorePoint g) cutDiskCenter i b).val where
  toFun t := closedCutHandle i
    ((⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩,
      ⟨1 / 2, by norm_num⟩),
      ⟨if b then 1 - (t : ℝ) / 6 else (t : ℝ) / 6, by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          constructor <;> linarith [t.property.1, t.property.2]⟩)
  continuous_toFun := (closedCutHandle i).continuous.comp
    (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop)
  source' := by
    convert (closedCutHandle_upperWall i (if b then 1 else 0)).trans
      (congrArg (fun u => (wallCoreCircle (some i) u).val) (upperWallAngle_end b)) using 1;
      cases b <;> norm_num
  target' := by
    cases b <;>
      norm_num [ClosedHandles.crossingEnd, ClosedHandles.overlapPoint, cutDiskCenter] <;> rfl

/-- Every point of both bridges is in the original central region
(X 1493–1496). -/
theorem wallHandleBridge_mem_center {g : ℕ} (i : Fin g) (b : Bool) (t : I) :
    wallHandleBridge i b t ∈ (cutHandleStarCover g).U := by
  apply ((cutClosedHandles g).mem_center_handle i _).mpr
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first | left; linarith [t.property.2] | right; linarith [t.property.2]

/-- The whole upper semicircle, including both ends, represents the
original disk crossing preceded and followed by the displayed bridges
(X 1493–1496). The proof takes place in the actual embedded closed handle. -/
theorem wallUpperPath_class {g : ℕ} (i : Fin g) :
    Path.Homotopic.Quotient.mk ((wallUpperPath i).map continuous_subtypeVal) =
      Path.Homotopic.Quotient.mk (wallHandleBridge i false) ▷
        Path.Homotopic.Quotient.mk
          (((cutClosedHandles g).crossingPath cutDiskCenter i).map continuous_subtypeVal) ▷
        (Path.Homotopic.Quotient.mk (wallHandleBridge i true)).symm := by
  let : ContractibleSpace (range (closedCutHandle i)) :=
    (closedCutHandle_isClosedEmbedding i).isEmbedding.toHomeomorph.symm.contractibleSpace
  apply RunsIn.eq (U := range (closedCutHandle i))
  · exact RunsIn.mk (fun t => ⟨_, (wallUpperPath_eq_handle i t).symm⟩)
  · have hb (b : Bool) : RunsIn (range (closedCutHandle i))
        (Path.Homotopic.Quotient.mk (wallHandleBridge i b)) :=
      RunsIn.mk (fun t => ⟨_, rfl⟩)
    have hc : RunsIn (range (closedCutHandle i))
        (Path.Homotopic.Quotient.mk
          (((cutClosedHandles g).crossingPath cutDiskCenter i).map continuous_subtypeVal)) :=
      RunsIn.mk (fun t => ⟨_, rfl⟩)
    exact (hb false).comp (hc.comp (hb true).rev)

end ExoticS4.KnotBar.PlanarHandlebody

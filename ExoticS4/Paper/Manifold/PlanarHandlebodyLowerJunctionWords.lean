import ExoticS4.Paper.Manifold.PlanarHandlebodyJunctionWords

/-! # Junction turns based through the planar core

For X 1493–1496, a junction in the lower planar half-plane can be
based through the actual contractible core. Such tails give the
original disk-dual generator, without an unspecified angular access
path.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance : ContractibleSpace (Icc (-1 : ℝ) 1) :=
  (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

local instance (g : ℕ) : ContractibleSpace (cutHandleStarCover g).U :=
  (cutClosedHandles g).contractible_center

/-- Parametrize the lower unit semicircle by its real coordinate
(X 1493–1496). -/
def lowerAngleMap : C(Icc (-1 : ℝ) 1, Circle) :=
  ⟨fun x => ⟨(starRingEnd ℂ) (Circle.upperSemicircle x),
      mem_sphere_zero_iff_norm.mpr (by simp)⟩, by fun_prop⟩

/-- The lower angular parametrization has nonpositive imaginary part
(X 1493–1496). -/
theorem lowerAngleMap_im (x : Icc (-1 : ℝ) 1) :
    (lowerAngleMap x : ℂ).im ≤ 0 := by
  simp [lowerAngleMap, Circle.coe_upperSemicircle]

/-- The real coordinate of a unit angular parameter (X 1493–1496). -/
def lowerAngleCoordinate (u : Circle) : Icc (-1 : ℝ) 1 :=
  ⟨(u : ℂ).re, abs_le.mp ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))⟩

/-- Recover every point of the lower unit semicircle from its real
coordinate (X 1493–1496). -/
theorem lowerAngleMap_coordinate (u : Circle) (hu : (u : ℂ).im ≤ 0) :
    lowerAngleMap (lowerAngleCoordinate u) = u := by
  apply Circle.ext
  apply Complex.ext
  all_goals simp only [lowerAngleMap, lowerAngleCoordinate, ContinuousMap.coe_mk,
    Circle.coe_upperSemicircle, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  rw [show 1 - (u : ℂ).re ^ 2 = (u : ℂ).im ^ 2 from by
    nlinarith [show (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 from by
      simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe u],
    Real.sqrt_sq_eq_abs, abs_of_nonpos hu, neg_neg]

/-- Move the angular basepoint through the lower semicircle
(X 1493–1496). -/
def lowerAnglePath (u : Circle) (hu : (u : ℂ).im ≤ 0) : Path (-1 : Circle) u :=
  ((PathConnectedSpace.somePath (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)
    (lowerAngleCoordinate u)).map lowerAngleMap.continuous).cast
      (by apply Circle.ext; simp [lowerAngleMap, Circle.coe_upperSemicircle])
      (lowerAngleMap_coordinate u hu).symm

/-- The complete angular basing path stays in the lower half-plane
(X 1493–1496). -/
theorem lowerAnglePath_im (u : Circle) (hu : (u : ℂ).im ≤ 0) (t : I) :
    (lowerAnglePath u hu t : ℂ).im ≤ 0 :=
  lowerAngleMap_im _

/-- The inner-wall circle based at angle `-1` (X 1493–1496). -/
def wallLeftCircle {g : ℕ} (i : Fin g) : C(Circle, Boundary g) :=
  ⟨fun w => wallCoreCircle (some i) (-w), by fun_prop⟩

/-- Rotate the basepoint through the lower half-plane and move down
to the actual junction height (X 1493–1496). -/
def lowerJunctionHomotopy {g : ℕ} (i : Fin g) (u : Circle) (hu : (u : ℂ).im ≤ 0) :
    (wallLeftCircle i).Homotopy (junctionTurnCircle (some i) u) where
  toFun q := closedWall (some i) (lowerAnglePath u hu q.1 * q.2,
    ⟨-(q.1 : ℝ), by constructor <;> linarith [q.1.property.1, q.1.property.2]⟩)
  continuous_toFun := (closedWall_continuous (some i)).comp
    ((((lowerAnglePath u hu).continuous.comp continuous_fst).mul continuous_snd).prodMk
      ((continuous_fst.subtypeVal.neg).subtype_mk _))
  map_zero_left w := by simp [wallLeftCircle, wallCoreCircle]
  map_one_left w := by simp [junctionTurnCircle, wallJunction]

/-- The product identification preserves the planar coordinate in
both directions (X 1493–1496). -/
theorem productHomeomorph_symm_planar {g : ℕ} (x : Solid g) :
    (((productHomeomorph g).symm x).1).val = x.val.1 :=
  congrArg (fun y : Solid g => y.val.1) ((productHomeomorph g).apply_symm_apply x)

/-- Every solid point over the lower half-plane belongs to the
actual compact core (X 1493–1496). -/
theorem solid_mem_core_of_im_nonpos {g : ℕ} (x : Solid g) (hx : x.val.1.im ≤ 0) :
    x ∈ SolidCore g := by
  exact fun _ => Or.inr (by rw [productHomeomorph_symm_planar]; exact hx)

/-- The whole trace of the lower angular homotopy remains in the
actual central region (X 1493–1496). -/
theorem lowerJunctionHomotopy_trace_mem_center {g : ℕ} (i : Fin g) (u : Circle)
    (hu : (u : ℂ).im ≤ 0) (t : I) :
    ((lowerJunctionHomotopy i u hu).evalAt 1 t).val ∈ (cutHandleStarCover g).U := by
  apply (cutClosedHandles g).core_subset_center
  apply solid_mem_core_of_im_nonpos
  change (wallPoint (some i) (lowerAnglePath u hu t * 1)).im ≤ 0
  simpa [wallPoint, wallCenter, wallRadius, holeCenter] using lowerAnglePath_im u hu t

private theorem circle_exp_pi : Circle.exp Real.pi = -1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- The negative standard angular traversal based at the left wall
point is the complete clockwise wall loop (X 1493–1496). -/
theorem wallLeftCircle_clockwise {g : ℕ} (i : Fin g) :
    Circle.expLoop.symm.map (wallLeftCircle i).continuous =
      wallClockwiseAngle.map (wallCoreCircle (some i)).continuous := by
  apply Path.ext
  funext t
  apply congrArg (wallCoreCircle (some i))
  rw [Path.symm_apply, Function.comp_apply, Circle.expLoop_apply, unitInterval.coe_symm_eq,
    wallClockwiseAngle_apply, show Real.pi - 2 * Real.pi * (t : ℝ) =
      Real.pi + 2 * Real.pi * (1 - (t : ℝ)) - 2 * Real.pi by ring]
  simp [Circle.exp_sub, Circle.exp_add, circle_exp_pi]

/-- The whole clockwise circle based at its left point by the original
central tail gives the positive disk-dual generator (X 1493–1496). -/
theorem wallLeftCircle_based_class {g : ℕ} (i : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk
      (((wallLeftTail i).trans
        ((Circle.expLoop.symm.map (wallLeftCircle i).continuous).map
          continuous_subtypeVal)).trans (wallLeftTail i).symm)) = cutDualLoop i := by
  simpa only [wallClockwiseLoop, wallLeftCircle_clockwise, wallClockwiseAngle,
    wallUpperPath, wallLowerPath, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc] using wallClockwiseLoop_class i

/-- A lower junction point, retained as a point of the actual central
region (X 1493–1496). -/
def lowerJunctionCentralPoint {g : ℕ} (i : Fin g) (u : Circle) (hu : (u : ℂ).im ≤ 0) :
    (cutHandleStarCover g).U :=
  ⟨(wallJunction (some i) false u).val,
    (cutClosedHandles g).core_subset_center
      (solid_mem_core_of_im_nonpos _ (by
        simpa [wallJunction, closedWall, wallPoint, wallCenter, wallRadius, holeCenter] using hu))⟩

/-- The full trace, now a path in the actual central region
(X 1493–1496). -/
def lowerJunctionCentralTrace {g : ℕ} (i : Fin g) (u : Circle) (hu : (u : ℂ).im ≤ 0) :
    Path (wallCentralPoint i false) (lowerJunctionCentralPoint i u hu) where
  toFun t := ⟨((lowerJunctionHomotopy i u hu).evalAt 1 t).val,
    lowerJunctionHomotopy_trace_mem_center i u hu t⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp ((lowerJunctionHomotopy i u hu).evalAt 1).continuous).subtype_mk _
  source' := Subtype.ext (by simp [wallLeftCircle, wallCentralPoint])
  target' := Subtype.ext (by simp [junctionTurnCircle, lowerJunctionCentralPoint])

/-- Base the lower junction turn through the actual central region
(X 1493–1496). -/
def lowerJunctionTurnTail {g : ℕ} (i : Fin g) (u : Circle) (hu : (u : ℂ).im ≤ 0) :
    Path (cutBasepoint g) (wallJunction (some i) false u).val :=
  ((wallCentralTail i).trans (lowerJunctionCentralTrace i u hu)).map continuous_subtypeVal

/-- The whole lower junction turn, with this actual central tail,
represents the positive original disk-dual generator (X 1493–1496). -/
theorem lowerJunctionTurnTail_class {g : ℕ} (i : Fin g) (u : Circle)
    (hu : (u : ℂ).im ≤ 0) :
    pathClass (((lowerJunctionTurnTail i u hu).trans
      ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
        (lowerJunctionTurnTail i u hu).symm) = cutDualLoop i := by
  have h := Path.Homotopic.Quotient.map_trans_evalAt (lowerJunctionHomotopy i u hu)
    (Path.Homotopic.Quotient.mk Circle.expLoop.symm)
  have h' := congrArg (fun p =>
    ((Path.Homotopic.Quotient.mk (wallLeftTail i) ▷
      p.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary g, Solid g))) ▷
      (Path.Homotopic.Quotient.mk
        (((lowerJunctionHomotopy i u hu).evalAt 1).map continuous_subtypeVal)).symm) ▷
      (Path.Homotopic.Quotient.mk (wallLeftTail i)).symm) h
  simp only [map_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.trans_assoc, right_cancelled] at h'
  have he : (((lowerJunctionTurnTail i u hu).trans
      ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
        (lowerJunctionTurnTail i u hu).symm) =
      (((wallLeftTail i).trans (((lowerJunctionHomotopy i u hu).evalAt 1).map
        continuous_subtypeVal)).trans
          ((Circle.expLoop.symm.map (junctionTurnCircle (some i) u).continuous).map
            continuous_subtypeVal)).trans
              ((wallLeftTail i).trans (((lowerJunctionHomotopy i u hu).evalAt 1).map
                continuous_subtypeVal)).symm := by
    simp only [lowerJunctionTurnTail, Path.map_trans]
    exact Path.ext (funext fun _ => rfl)
  simpa only [he, ← wallLeftCircle_based_class i, pathClass, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.trans_assoc]
    using congrArg toLoop h'.symm

/-- Every actual central tail at a lower junction gives the same
positive disk-dual generator (X 1493–1496). -/
theorem lowerJunctionTurn_class_of_centralTail {g : ℕ} (i : Fin g) (u : Circle)
    (hu : (u : ℂ).im ≤ 0)
    (tail : Path (cutHandleStarCover g).center (lowerJunctionCentralPoint i u hu)) :
    pathClass ((((tail.map continuous_subtypeVal).trans
      ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
        (tail.map continuous_subtypeVal).symm)) = cutDualLoop i := by
  have ht := Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic tail
      ((wallCentralTail i).trans (lowerJunctionCentralTrace i u hu))).map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C((cutHandleStarCover g).U, Solid g)))
  simpa only [pathClass, lowerJunctionTurnTail, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ht] using lowerJunctionTurnTail_class i u hu

end ExoticS4.KnotBar.PlanarHandlebody

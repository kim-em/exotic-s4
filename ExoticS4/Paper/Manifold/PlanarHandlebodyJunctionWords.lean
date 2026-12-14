import ExoticS4.Paper.Manifold.PlanarHandlebodySemicircleHelices
import ExoticS4.Paper.Manifold.PlanarHandlebodyWallHelices

/-! # Full angular turns at the actual cap junctions

For X 1493–1496, separate the full junction helix into its clockwise
angular turn and its vertical displacement. All paths include their
actual endpoints at heights minus one and one. The reference wall has
no angular turn.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Affine height on the full closed wall (X 1493–1496). -/
def junctionHeightPath : Path (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)
    ⟨1, by norm_num⟩ where
  toFun t := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
  continuous_toFun := (show Continuous (fun t : I => 2 * (t : ℝ) - 1) from by fun_prop).subtype_mk
    (fun t => by constructor <;> linarith [t.property.1, t.property.2])
  source' := Subtype.ext (by norm_num)
  target' := Subtype.ext (by norm_num)

/-- One clockwise turn based at the specified angle, or the constant
path on the reference wall (X 1493–1496). -/
def junctionAngleLoop {g : ℕ} (i : WallLabel g) (u : Circle) : Path u u :=
  match i with
  | none => Path.refl u
  | some _ => (Circle.expLoop.symm.map (continuous_const.mul continuous_id)).cast
      (mul_one u).symm (mul_one u).symm

/-- The angular path has exactly the phase used by the full helix
(X 1493–1496). -/
theorem junctionAngleLoop_apply {g : ℕ} (i : WallLabel g) (u : Circle) (t : I) :
    junctionAngleLoop i u t = junctionWallPhase i u t := by
  cases i <;> simp [junctionAngleLoop, junctionWallPhase, Path.symm_apply,
    Circle.expLoop_apply, unitInterval.coe_symm_eq]

/-- The whole angular turn on the actual lower junction circle
(X 1493–1496). -/
def junctionWallTurn {g : ℕ} (i : WallLabel g) (u : Circle) :
    Path (wallJunction i false u) (wallJunction i false u) :=
  ((junctionAngleLoop i u).prod (Path.refl (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1))).map
    (closedWall_continuous i)

/-- The full helix is the product of the angular path and height path,
with its original time parameter (X 1493–1496). -/
theorem junctionWallPath_prod {g : ℕ} (i : WallLabel g) (u : Circle) :
    junctionWallPath i u = ((junctionAngleLoop i u).prod junctionHeightPath).map
      (closedWall_continuous i) := by
  exact Path.ext (funext fun t => congrArg (closedWall i)
    (Prod.ext (junctionAngleLoop_apply i u t).symm rfl))

/-- The vertical wall path is the other product factor
(X 1493–1496). -/
theorem junctionWallVerticalPath_prod {g : ℕ} (i : WallLabel g) (u : Circle) :
    junctionWallVerticalPath i u = ((Path.refl u).prod junctionHeightPath).map
      (closedWall_continuous i) := rfl

/-- Separate the full angular turn from vertical motion at the actual
cap junctions, relative to both endpoints (X 1493–1496). -/
theorem junctionWallPath_homotopic {g : ℕ} (i : WallLabel g) (u : Circle) :
    (junctionWallPath i u).Homotopic
      ((junctionWallTurn i u).trans (junctionWallVerticalPath i u)) := by
  simpa only [junctionWallPath_prod, junctionWallVerticalPath_prod, junctionWallTurn,
    Path.map_trans] using
    ((Path.Homotopic.prod_refl_trans_refl_prod (junctionAngleLoop i u) junctionHeightPath).map
      ⟨closedWall i, closedWall_continuous i⟩).symm

/-- The exact full path class is the angular turn followed by the
vertical path (X 1493–1496). -/
theorem junctionWallPath_class {g : ℕ} (i : WallLabel g) (u : Circle) :
    Path.Homotopic.Quotient.mk (junctionWallPath i u) =
      Path.Homotopic.Quotient.mk (junctionWallTurn i u) ▷
        Path.Homotopic.Quotient.mk (junctionWallVerticalPath i u) :=
  Path.Homotopic.Quotient.eq.mpr (junctionWallPath_homotopic i u)

/-- The angular turn on the reference wall is the constant loop,
including its original parameter (X 1494–1496). -/
theorem junctionWallTurn_none {g : ℕ} (u : Circle) :
    junctionWallTurn (none : WallLabel g) u = Path.refl (wallJunction none false u) := rfl

/-- The lower junction circle with its basepoint rotated to `u`
(X 1493–1496). -/
def junctionTurnCircle {g : ℕ} (i : WallLabel g) (u : Circle) : C(Circle, Boundary g) :=
  ⟨fun w => wallJunction i false (u * w),
    (closedWall_continuous i).comp ((continuous_const.mul continuous_id).prodMk
      continuous_const)⟩

/-- Move the core wall circle to the lower junction and rotate its
basepoint to the specified angle (X 1493–1496). -/
def junctionTurnHomotopy {g : ℕ} (i : WallLabel g) (u : Circle) :
    (wallCoreCircle i).Homotopy
      (junctionTurnCircle i u) where
  toFun q := closedWall i
    ((PathConnectedSpace.somePath (1 : Circle) u) q.1 * q.2,
      ⟨-(q.1 : ℝ), by constructor <;> linarith [q.1.property.1, q.1.property.2]⟩)
  continuous_toFun := (closedWall_continuous i).comp
    ((((PathConnectedSpace.somePath (1 : Circle) u).continuous.comp continuous_fst).mul
      continuous_snd).prodMk ((continuous_fst.subtypeVal.neg).subtype_mk _))
  map_zero_left w := by simp [wallCoreCircle]
  map_one_left w := by simp [junctionTurnCircle, wallJunction]

/-- The standard negative angular loop at the rotated lower junction
is exactly the complete inner-wall turn (X 1493–1496). -/
theorem junctionWallTurn_map {g : ℕ} (i : Fin g) (u : Circle) :
    junctionWallTurn (some i) u =
      (Circle.expLoop.symm.map (junctionTurnCircle (some i) u).continuous).cast
        (by simp [junctionTurnCircle]) (by simp [junctionTurnCircle]) := by
  exact Path.ext (funext fun t => rfl)

/-- The solid basing path for a complete turn at any lower junction
angle, retaining both its angular and height motion (X 1493–1496). -/
def junctionTurnTail {g : ℕ} (i : Fin g) (u : Circle) :
    Path (cutBasepoint g) (wallJunction (some i) false u).val :=
  ((wallTail i).trans (((junctionTurnHomotopy (some i) u).evalAt 1).map
    continuous_subtypeVal)).cast rfl (by simp [junctionTurnCircle])

/-- A complete clockwise turn at any lower junction represents the
positive original disk-dual generator with this actual tail
(X 1493–1496). -/
theorem junctionTurnTail_class {g : ℕ} (i : Fin g) (u : Circle) :
    toLoop (Path.Homotopic.Quotient.mk
      (((junctionTurnTail i u).trans ((junctionWallTurn (some i) u).map
        continuous_subtypeVal)).trans (junctionTurnTail i u).symm)) = cutDualLoop i := by
  have h := Path.Homotopic.Quotient.map_trans_evalAt (junctionTurnHomotopy (some i) u)
    (Path.Homotopic.Quotient.mk Circle.expLoop.symm)
  have h' := congrArg (fun p =>
    ((Path.Homotopic.Quotient.mk (wallTail i) ▷
      p.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary g, Solid g))) ▷
      (Path.Homotopic.Quotient.mk
        (((junctionTurnHomotopy (some i) u).evalAt 1).map continuous_subtypeVal)).symm) ▷
      (Path.Homotopic.Quotient.mk (wallTail i)).symm) h
  simp only [map_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h'
  have he : (((junctionTurnTail i u).trans ((junctionWallTurn (some i) u).map
      continuous_subtypeVal)).trans (junctionTurnTail i u).symm) =
      (((wallTail i).trans (((junctionTurnHomotopy (some i) u).evalAt 1).map
        continuous_subtypeVal)).trans
          ((Circle.expLoop.symm.map (junctionTurnCircle (some i) u).continuous).map
            continuous_subtypeVal)).trans
        ((wallTail i).trans (((junctionTurnHomotopy (some i) u).evalAt 1).map
          continuous_subtypeVal)).symm := Path.ext (funext fun _ => rfl)
  rw [he]
  have hc : toLoop (Path.Homotopic.Quotient.mk (wallBasedLoop i).symm) = cutDualLoop i := by
    simp only [Path.Homotopic.Quotient.mk_symm, toLoop_symm, wallBasedLoop_class, inv_inv]
  rw [← hc]
  apply toPathClass_injective
  simpa only [toPathClass_toLoop, wallBasedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.symm_symm,
    Path.Homotopic.Quotient.trans_assoc, ← Path.map_symm] using h'.symm

/-- Changing the tail of a complete inner-wall turn retains its exact
conjugation by the two actual access paths (X 1493–1496). -/
theorem junctionWallTurn_based_class {g : ℕ} (i : Fin g) (u : Circle)
    (tail : Path (cutBasepoint g) (wallJunction (some i) false u).val) :
    pathClass ((tail.trans ((junctionWallTurn (some i) u).map
      continuous_subtypeVal)).trans tail.symm) =
      pathClass (tail.trans (junctionTurnTail i u).symm) * cutDualLoop i *
        (pathClass (tail.trans (junctionTurnTail i u).symm))⁻¹ := by
  rw [← junctionTurnTail_class i u]
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk
    ((tail.trans ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans tail.symm) =
      (Path.Homotopic.Quotient.mk (tail.trans (junctionTurnTail i u).symm) ▷
        Path.Homotopic.Quotient.mk (((junctionTurnTail i u).trans
          ((junctionWallTurn (some i) u).map continuous_subtypeVal)).trans
            (junctionTurnTail i u).symm)) ▷
              (Path.Homotopic.Quotient.mk (tail.trans (junctionTurnTail i u).symm)).symm
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    rev_trans, Path.Homotopic.Quotient.symm_symm, Path.Homotopic.Quotient.trans_assoc,
    left_cancelled]

end ExoticS4.KnotBar.PlanarHandlebody

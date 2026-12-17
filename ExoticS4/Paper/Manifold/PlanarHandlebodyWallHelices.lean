import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLevelWords
import TauCeti.Topology.Homotopy.Product

/-! # Parallel helical segments in the actual C7 walls

For the proposed direct construction at X 1489–1496, the ascending
inner-wall segment turns clockwise. All initial angles use the same
height and angular displacement, so their images are disjoint. These
segments run between actual heights -1/2 and 1/2. Joining them across
the rounded caps and constructing the complementary pants is separate.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- One clockwise turn while ascending the open wall, smoothly extended
to all real parameters (X 1493–1496). -/
def wallHelixCurve {g : ℕ} (i : WallLabel g) (u : Circle) (r : ℝ) : Boundary g :=
  wallCollar i (u * Circle.exp (2 * Real.pi * (1 - r)), 2 * r - 1)

/-- The full helical curve is smooth in the intrinsic boundary atlas
(X 1493–1496). -/
theorem wallHelixCurve_smooth {g : ℕ} (i : WallLabel g) (u : Circle) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (wallHelixCurve i u) := by
  exact (wallCollar_smooth i).comp
    ((contMDiff_const.mul (contMDiff_circleExp.comp
      ((contMDiff_const.mul (contMDiff_const.sub contMDiff_id))))).prodMk
        ((contMDiff_const.mul contMDiff_id).sub contMDiff_const))

/-- The strictly increasing transverse coordinate makes every helix
injective, even before restricting to one turn (X 1493–1496). -/
theorem wallHelixCurve_injective {g : ℕ} (i : WallLabel g) (u : Circle) :
    Injective (wallHelixCurve i u) := by
  exact fun r s h => (by
    linarith [congrArg Prod.snd ((wallCollarMap_isOpenEmbedding i).injective h)])

/-- A closed single-turn segment in the actual boundary (X 1493–1496). -/
def wallHelix {g : ℕ} (i : WallLabel g) (u : Circle) : C(I, Boundary g) :=
  ⟨fun t => wallHelixCurve i u t,
    (wallHelixCurve_smooth i u).continuous.comp continuous_subtypeVal⟩

/-- Each closed helical segment is embedded (X 1493–1496). -/
theorem wallHelix_isClosedEmbedding {g : ℕ} (i : WallLabel g) (u : Circle) :
    IsClosedEmbedding (wallHelix i u) := by
  exact (wallHelix i u).continuous.isClosedEmbedding
    ((wallHelixCurve_injective i u).comp Subtype.val_injective)

private theorem wallHelix_time_eq {g : ℕ} {i : WallLabel g} {u v : Circle} {r s : ℝ}
    (h : wallHelixCurve i u r = wallHelixCurve i v s) : r = s := by
  linarith [congrArg Prod.snd ((wallCollarMap_isOpenEmbedding i).injective h)]

/-- Parallel helices with distinct initial angles are disjoint for the
entire turn, including both endpoints (X 1493–1496). -/
theorem wallHelices_disjoint {g : ℕ} (i : WallLabel g) {u v : Circle} (huv : u ≠ v) :
    Disjoint (range (wallHelix i u)) (range (wallHelix i v)) := by
  exact disjoint_left.mpr fun _ ⟨r, hr⟩ ⟨s, hs⟩ => huv
    (mul_right_cancel (by
      simpa only [wallHelix_time_eq (hr.trans hs.symm)] using
        congrArg Prod.fst ((wallCollarMap_isOpenEmbedding i).injective
          (hr.trans hs.symm))))

/-- Helices on distinct walls are disjoint regardless of their initial
angles (X 1493–1496). -/
theorem wallHelices_disjoint_walls {g : ℕ} {i j : WallLabel g} (hij : i ≠ j)
    (u v : Circle) : Disjoint (range (wallHelix i u)) (range (wallHelix j v)) := by
  exact disjoint_left.mpr fun _ ⟨r, hr⟩ ⟨s, hs⟩ => wallPoint_ne hij _ _
    (congrArg (fun x : Boundary g => x.val.val.1) (hr.trans hs.symm))

/-- Both ends retain their initial angle and the chosen wall levels
(X 1493–1496). -/
theorem wallHelix_end (g : ℕ) (i : WallLabel g) (u : Circle) (b : Bool) :
    wallHelix i u (if b then 1 else 0) = wallLevelCircle i (if b then 1 else -1) u := by
  cases b <;> norm_num [wallHelix, wallHelixCurve, wallLevelCircle]

/-- The oriented ascending helical segment, with exact endpoints
(X 1493–1496). -/
def wallHelixPath {g : ℕ} (i : WallLabel g) (u : Circle) :
    Path (wallLevelCircle i (-1) u) (wallLevelCircle i 1 u) where
  toFun := wallHelix i u
  continuous_toFun := (wallHelix i u).continuous
  source' := wallHelix_end g i u false
  target' := wallHelix_end g i u true

/-- The endpoints have actual heights -1/2 and 1/2, rather than just
formal collar parameters (X 1493–1496). -/
theorem wallHelix_end_height {g : ℕ} (i : WallLabel g) (u : Circle) (b : Bool) :
    (wallHelixPath i u (if b then 1 else 0)).val.val.2 =
      if b then 1 / 2 else -1 / 2 := by
  exact (congrArg (fun x : Boundary g => x.val.val.2) (wallHelix_end g i u b)).trans
    (wallHeightParam_sign b)

private def wallHeightLine : Path (-1 : ℝ) 1 where
  toFun t := 2 * (t : ℝ) - 1
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- The straight vertical segment joining the same two levels
(X 1493–1496). -/
def wallVerticalPath {g : ℕ} (i : WallLabel g) (u : Circle) :
    Path (wallLevelCircle i (-1) u) (wallLevelCircle i 1 u) :=
  ((Path.refl u).prod wallHeightLine).map (wallCollar_smooth i).continuous

private theorem wallHelixPath_one {g : ℕ} (i : WallLabel g) :
    wallHelixPath i 1 = (Circle.expLoop.symm.prod wallHeightLine).map
      (wallCollar_smooth i).continuous := by
  exact Path.ext (funext fun t => congrArg (wallCollar i)
    (Prod.ext (by simp [Path.symm_apply, Circle.expLoop_apply, unitInterval.coe_symm_eq]) rfl))

private theorem wallTurn_prod_map {g : ℕ} (i : WallLabel g) :
    (Circle.expLoop.symm.prod (Path.refl (-1 : ℝ))).map (wallCollar_smooth i).continuous =
      (Circle.expLoop.map (wallLevelCircle i (-1)).continuous).symm := by
  exact Path.ext (funext fun _ => rfl)

/-- Separate the clockwise turn from the vertical motion, using the
explicit product-path homotopy (X 1493–1496). -/
theorem wallHelixPath_homotopic {g : ℕ} (i : WallLabel g) :
    (wallHelixPath i 1).Homotopic
      (((Circle.expLoop.map (wallLevelCircle i (-1)).continuous).symm).trans
        (wallVerticalPath i 1)) := by
  simpa only [Path.map_trans, wallTurn_prod_map, ← wallHelixPath_one,
    wallVerticalPath, wallLevelCircle, ContinuousMap.coe_mk] using
    ((Path.Homotopic.prod_refl_trans_refl_prod Circle.expLoop.symm wallHeightLine).map
      ⟨wallCollar i, (wallCollar_smooth i).continuous⟩).symm

/-- Closing the ascending helix by the reverse vertical segment gives
exactly one clockwise angular loop (X 1493–1496). -/
theorem wallHelix_return_class {g : ℕ} (i : WallLabel g) :
    Path.Homotopic.Quotient.mk ((wallHelixPath i 1).trans (wallVerticalPath i 1).symm) =
      Path.Homotopic.Quotient.mk (Circle.expLoop.map (wallLevelCircle i (-1)).continuous).symm := by
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using
    congrArg (fun p => p ▷ (Path.Homotopic.Quotient.mk (wallVerticalPath i 1)).symm)
      (Path.Homotopic.Quotient.eq.mpr (wallHelixPath_homotopic i))

/-- A helix closed vertically and based by the original level tail in
the solid, retaining both copies of that tail (X 1493–1496). -/
def wallHelixBasedLoop {g : ℕ} (i : Fin g) :
    Path (cutBasepoint g) (cutBasepoint g) :=
  ((wallLevelTail i (-1)).trans
    (((wallHelixPath (some i) 1).trans (wallVerticalPath (some i) 1).symm).map
      continuous_subtypeVal)).trans (wallLevelTail i (-1)).symm

/-- The ascending clockwise turn contributes the positive original
disk-dual generator, with the actual solid basing path (X 1493–1496). -/
theorem wallHelixBasedLoop_class {g : ℕ} (i : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk (wallHelixBasedLoop i)) = cutDualLoop i := by
  have h := congrArg (fun p => toLoop
    ((Path.Homotopic.Quotient.mk (wallLevelTail i (-1)) ▷
      p.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary g, Solid g))) ▷
      (Path.Homotopic.Quotient.mk (wallLevelTail i (-1))).symm))
    (wallHelix_return_class (some i))
  simpa only [← wallLevelBasedLoop_symm_class i (-1), wallLevelBasedLoop,
    wallHelixBasedLoop, Path.trans_symm, Path.symm_symm, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.trans_assoc] using h

/-- Reversing the complete helix-and-vertical-return loop contributes
the inverse original generator (X 1493–1496). -/
theorem wallHelixBasedLoop_symm_class {g : ℕ} (i : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk (wallHelixBasedLoop i).symm) =
      (cutDualLoop i)⁻¹ := by
  simp only [Path.Homotopic.Quotient.mk_symm, toLoop_symm, wallHelixBasedLoop_class]

end ExoticS4.KnotBar.PlanarHandlebody

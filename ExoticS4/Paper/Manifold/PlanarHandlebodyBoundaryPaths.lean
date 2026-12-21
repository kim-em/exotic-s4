import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryConnected
import ExoticS4.Lib.HomotopySphere.VanKampen.SubspacePaths

/-! # Paths on the actual boundary of the planar solid

For X 1493–1496, project a path to the planar region and lift it to the
actual upper boundary face. The vertical deformation gives the exact
comparison in the solid, with both endpoint paths retained. This produces
boundary representatives, not embedded cuffs or complementary pants.
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Inclusion of the actual intrinsic boundary (X 1489–1496). -/
def boundaryInclusion (g : ℕ) : C(Boundary g, Solid g) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- The actual upper rounded face, retaining the entire planar parameter
(X 1489–1496). -/
def upperFace (g : ℕ) : C(Region g, Boundary g) :=
  (sharpBoundaryHomeomorph g).toContinuousMap.comp (sharpUpperFace g)

/-- Project to the planar coordinate and then lift to the upper boundary
face (X 1493–1496). This map is not a boundary identification. -/
def liftToBoundary (g : ℕ) : C(Solid g, Boundary g) :=
  (upperFace g).comp (ContinuousMap.fst.comp (productHomeomorph g).symm.toContinuousMap)

private def raiseToOne (t s : I) : I :=
  unitInterval.symm (unitInterval.symm t * unitInterval.symm s)

private theorem raiseToOne_zero (s : I) : raiseToOne 0 s = s := by simp [raiseToOne]

private theorem raiseToOne_one (s : I) : raiseToOne 1 s = 1 := by simp [raiseToOne]

/-- The vertical deformation of the entire solid to its upper face
(X 1493–1496). The planar coordinate is fixed at every time. -/
def upperFaceDeformation (g : ℕ) :
    (ContinuousMap.id (Solid g)).Homotopy ((boundaryInclusion g).comp (liftToBoundary g)) where
  toFun q := productHomeomorph g
    (((productHomeomorph g).symm q.2).1,
      raiseToOne q.1 ((productHomeomorph g).symm q.2).2)
  continuous_toFun := by unfold raiseToOne; fun_prop
  map_zero_left x := by simp [raiseToOne]
  map_one_left x := congrArg (fun s => productHomeomorph g
    (((productHomeomorph g).symm x).1, s)) (by simp [raiseToOne])

/-- A point over a planar boundary circle lies on the intrinsic solid
boundary, for every interval height (X 1489–1496). -/
theorem mem_boundary_of_planar_zero {g : ℕ} (x : Solid g)
    (hx : planar g (((productHomeomorph g).symm x).1 : ℂ) = 0) : x ∈ Boundary g :=
  (mem_boundary_iff g x).mpr
    ((congrArg (fun y : Solid g => equation g y.val)
      ((productHomeomorph g).apply_symm_apply x)).symm.trans
        ((product_boundary_iff g _ _).mpr (Or.inr hx)))

/-- The path from a point of a circular wall to its upper endpoint,
entirely in the actual boundary (X 1493–1496). -/
def wallToUpper {g : ℕ} (x : Boundary g)
    (hx : planar g (((productHomeomorph g).symm x.val).1 : ℂ) = 0) :
    Path x (liftToBoundary g x.val) where
  toFun t := sharpBoundaryHomeomorph g
    ⟨(((productHomeomorph g).symm x.val).1,
      raiseToOne t ((productHomeomorph g).symm x.val).2), Or.inr hx⟩
  continuous_toFun := by unfold raiseToOne; fun_prop
  source' := Subtype.ext ((congrArg (fun s => productHomeomorph g
    (((productHomeomorph g).symm x.val).1, s)) (raiseToOne_zero _)).trans
      ((productHomeomorph g).apply_symm_apply x.val))
  target' := Subtype.ext (congrArg (fun s => productHomeomorph g
    (((productHomeomorph g).symm x.val).1, s)) (raiseToOne_one _))

/-- Inclusion retains the full vertical endpoint path, with its given
time parameter (X 1493–1496). -/
theorem wallToUpper_map {g : ℕ} (x : Boundary g)
    (hx : planar g (((productHomeomorph g).symm x.val).1 : ℂ) = 0) :
    (wallToUpper x hx).map (boundaryInclusion g).continuous =
      (upperFaceDeformation g).evalAt x.val := Path.ext (funext fun _ => rfl)

/-- Replace a solid path between circular-wall points by an actual
boundary path with exactly the same endpoints (X 1493–1496). -/
def boundaryPath {g : ℕ} {x y : Boundary g}
    (hx : planar g (((productHomeomorph g).symm x.val).1 : ℂ) = 0)
    (hy : planar g (((productHomeomorph g).symm y.val).1 : ℂ) = 0)
    (p : Path x.val y.val) : Path x y :=
  ((wallToUpper x hx).trans (p.map (liftToBoundary g).continuous)).trans
    (wallToUpper y hy).symm

private theorem boundaryPath_map {g : ℕ} {x y : Boundary g}
    (hx : planar g (((productHomeomorph g).symm x.val).1 : ℂ) = 0)
    (hy : planar g (((productHomeomorph g).symm y.val).1 : ℂ) = 0)
    (p : Path x.val y.val) :
    (boundaryPath hx hy p).map (boundaryInclusion g).continuous =
      (((upperFaceDeformation g).evalAt x.val).trans
        (p.map ((boundaryInclusion g).comp (liftToBoundary g)).continuous)).trans
          ((upperFaceDeformation g).evalAt y.val).symm := by
  simp only [boundaryPath, Path.map_trans, ← Path.map_symm, wallToUpper_map, Path.map_map]

/-- The boundary replacement is homotopic to the original path relative
to both endpoints in the actual solid (X 1493–1496). -/
theorem boundaryPath_homotopic {g : ℕ} {x y : Boundary g}
    (hx : planar g (((productHomeomorph g).symm x.val).1 : ℂ) = 0)
    (hy : planar g (((productHomeomorph g).symm y.val).1 : ℂ) = 0)
    (p : Path x.val y.val) :
    ((boundaryPath hx hy p).map (boundaryInclusion g).continuous).Homotopic p := by
  apply Path.Homotopic.Quotient.eq.mp
  have h := homotopy_naturality (upperFaceDeformation g) (Path.Homotopic.Quotient.mk p)
  have hid : (Path.Homotopic.Quotient.mk p).map (ContinuousMap.id (Solid g)) =
      Path.Homotopic.Quotient.mk p := congrArg Path.Homotopic.Quotient.mk (Path.map_id p)
  rw [hid] at h
  have h' := congrArg (fun q => q ▷
    (Path.Homotopic.Quotient.mk ((upperFaceDeformation g).evalAt y.val)).symm) h
  rw [boundaryPath_map, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_map]
  simpa using h'.symm

end ExoticS4.KnotBar.PlanarHandlebody

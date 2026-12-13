import ExoticS4.Paper.Manifold.BarPositiveIdentification
import ExoticS4.Paper.Manifold.SurfacePantsTransport

/-! # Pants on the fixed positive splitting surface

The whole source decomposition is transferred along the boundary
restriction of the handlebody map, without moving the splitting surface
(X 1490–1496, 1512–1522).
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar

private theorem pathClass_cast_tail {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path z z) (h : y = z) :
    pathClass (((p.cast rfl h.symm).trans q).trans (p.cast rfl h.symm).symm) =
      pathClass ((p.trans (q.cast h h)).trans p.symm) := by
  subst h
  rfl

variable {H : CollaredGenusTwoEnd} {g : ℕ} {S : BarHeegaardSplitting H g}
  (F : PlanarPositiveDiffeomorph S)
  {v : PlanarHandlebody.Solid g} {w : S.positive}
  (δ : Path H.basepoint w.val) (η : Path w (F.toHomeomorph v))
  (c : Fin (3 * g - 3) → C(Circle, (𝓡∂ 3).boundary (PlanarHandlebody.Solid g)))
  (σ : ∀ e, Path v (c e 1).val)

/-- Transfer the actual circle parameters and base paths (X 1493–1496).
The endpoint cast is precisely the boundary-restriction equation of `F`. -/
def PlanarPositiveDiffeomorph.transferCuffs : BarCuffPlacement S.surface where
  cuff e := F.boundary.toHomeomorph.toContinuousMap.comp (c e)
  tail e := (((δ.trans (η.map continuous_subtypeVal)).trans
    ((σ e).map F.placedMap.continuous)).cast rfl (F.boundary_eq (c e 1)).symm)

/-- Transfer all smooth annuli, complementary pants and leg equations,
retaining the already chosen based circles (X 1490–1496, 1512–1522). -/
def PlanarPositiveDiffeomorph.transferPants
    {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : SurfacePantsComplement (𝓡 2) _ legs c) :
    BarPantsDecomposition S.surface legs :=
  BarPantsComplement.complete (F.transferCuffs δ η c σ) (D.transfer F.boundary)

/-- The original based model cuff, in the fundamental group of the whole
solid rather than its boundary (X 1493–1496). -/
def planarBasedCuffClass (e : Fin (3 * g - 3)) :
    PathGroup (PlanarHandlebody.Solid g) v :=
  PathGroup.conjPath (σ e)
    (pathClass ((Circle.expLoop.map (c e).continuous).map continuous_subtypeVal))

/-- Transfer commutes with the whole based ambient inclusion, including
both basepoint paths (X 1493–1496, 1512–1522). -/
theorem PlanarPositiveDiffeomorph.transferCuffs_cuffClass (e : Fin (3 * g - 3)) :
    (F.transferCuffs δ η c σ).cuffClass e =
      F.basedAmbientMap δ η (planarBasedCuffClass c σ e) := by
  let p := (δ.trans (η.map continuous_subtypeVal)).trans ((σ e).map F.placedMap.continuous)
  let q := (Circle.expLoop.map
    (F.boundary.toHomeomorph.toContinuousMap.comp (c e)).continuous).map S.surface.incl.continuous
  change pathClass (((p.cast rfl (F.boundary_eq (c e 1)).symm).trans q).trans
    (p.cast rfl (F.boundary_eq (c e 1)).symm).symm) = _
  rw [pathClass_cast_tail p q (F.boundary_eq (c e 1))]
  have hq : q.cast (F.boundary_eq (c e 1)) (F.boundary_eq (c e 1)) =
      (((Circle.expLoop.map (c e).continuous).map continuous_subtypeVal).map
        F.placedMap.continuous) :=
    Path.ext (funext fun t => (F.boundary_eq (c e (Circle.expLoop t))).symm)
  rw [hq]
  simp only [basedAmbientMap, basedMap, planarBasedCuffClass,
    BarHeegaardSplitting.positiveInclusion, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, PathGroup.conjPath_pathClass]
  erw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass]
  apply pathClass_eq
  simp only [p, Path.map_trans, Path.map_symm, Path.map_map, placedMap,
    ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap,
    Path.trans_symm, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

/-- Completing the transferred cuffs retains the same based equation
(X 1493–1496, 1512–1522). -/
theorem PlanarPositiveDiffeomorph.transferPants_cuffClass
    {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : SurfacePantsComplement (𝓡 2) _ legs c) (e : Fin (3 * g - 3)) :
    (F.transferPants δ η c σ D).cuffClass e =
      F.basedAmbientMap δ η (planarBasedCuffClass c σ e) :=
  F.transferCuffs_cuffClass δ η c σ e

end ExoticS4.KnotBar

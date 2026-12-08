import ExoticS4.Paper.Manifold.SatelliteBarMeridian
import ExoticS4.Paper.Manifold.SatelliteBarVanKampen
import ExoticS4.Topology.Pi1.KnotBarPushout

/-!
# The marked presentation of the actual compact satellite bar

The physical meridional-annulus square and the algebraic quotient square have
the same attaching maps in their marked coordinates. Their comparison gives
(2.6) for the actual compact satellite bar, using the fundamental group of its
actual knot exterior. It preserves the two based strand loops (X l.857–898).
-/

open CategoryTheory Limits
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

noncomputable section

variable (p : ℕ) (hp : Odd p) (t : I)

/-- The geometric satellite meridian in the path-order group of the actual exterior. -/
def compactBarMeridian : PathGroup (Exterior p hp) (meridionalAnnulus p hp (1,t)) :=
  pathClass (satelliteAnnulusMeridian p hp t)

private abbrev exteriorGroup := PathGroup (Exterior p hp) (meridionalAnnulus p hp (1,t))
private abbrev barGroup := FundamentalGroup (Bar p hp) (compactBarBase p hp (1,t))
private abbrev meridian := compactBarMeridian p hp t
private abbrev relation := Pi1.KnotBarGroup (exteriorGroup p hp t) (meridian p hp t)

private abbrev exteriorGroupEquiv :
    FundamentalGroup (Exterior p hp) (meridionalAnnulus p hp (1,t)) ≃* exteriorGroup p hp t :=
  pathGroupEquiv.symm

private def barPantsMap : FreeGroup (Fin 2) →* barGroup p hp t :=
  (FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp (1,t))).comp
    (pantsProductOrdinaryGroupEquiv t).symm.toMonoidHom

private def barExteriorMap : exteriorGroup p hp t →* barGroup p hp t :=
  (FundamentalGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp (1,t))).comp
    (exteriorGroupEquiv p hp t).symm.toMonoidHom

private theorem compareCyclic {A B : Type} [Group A] [Group B] (e : A ≃* Multiplicative ℤ)
    (f : A →* B) (b : B) (h : f (e.symm (Multiplicative.ofAdd (1 : ℤ))) = b) :
    f = (Pi1.KnotBarGroup.powers b).comp e.toMonoidHom := by
  have h' : f.comp e.symm.toMonoidHom = Pi1.KnotBarGroup.powers b :=
    (Pi1.KnotBarGroup.eq_powers _).trans (congrArg Pi1.KnotBarGroup.powers h)
  apply MonoidHom.ext
  intro a
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    DFunLike.congr_fun h' (e a)

private theorem geometricPresentationPushout :
    IsPushout
      (GrpCat.ofHom (Pi1.KnotBarGroup.powers (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)))
      (GrpCat.ofHom (Pi1.KnotBarGroup.powers (meridian p hp t)))
      (GrpCat.ofHom (barPantsMap p hp t)) (GrpCat.ofHom (barExteriorMap p hp t)) := by
  let e := annulusOrdinaryGroupEquiv t
  let ep := pantsProductOrdinaryGroupEquiv t
  let ee := exteriorGroupEquiv p hp t
  have hpos : e.symm (Multiplicative.ofAdd (1 : ℤ)) = pathGroupEquiv (pathClass (positiveAnnulusLoop t)) :=
    e.symm_apply_eq.mpr (annulusOrdinaryGroupEquiv_positive t).symm
  refine (isPushout_compactBar_fundamentalGroup p hp (1,t)).of_iso
    e.toGrpIso ep.toGrpIso ee.toGrpIso (Iso.refl _) ?_ ?_ ?_ ?_
  · apply GrpCat.hom_ext
    change ep.toMonoidHom.comp (FundamentalGroup.map pantsAnnulus (1,t)) =
      (Pi1.KnotBarGroup.powers _).comp e.toMonoidHom
    apply compareCyclic
    exact (congrArg (fun γ : FundamentalGroup (Circle × I) (1,t) ↦
      ep (FundamentalGroup.map pantsAnnulus (1,t) γ)) hpos).trans
        (pantsProductOrdinaryGroupEquiv_attaching t)
  · apply GrpCat.hom_ext
    change ee.toMonoidHom.comp (FundamentalGroup.map (meridionalAnnulus p hp) (1,t)) =
      (Pi1.KnotBarGroup.powers _).comp e.toMonoidHom
    apply compareCyclic
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hpos, meridionalAnnulus_map_attaching]
    exact MulEquiv.symm_apply_apply pathGroupEquiv _
  · apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    change FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp (1,t)) x =
      FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp (1,t)) (ep.symm (ep x))
    exact congrArg (FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp (1,t)))
      (ep.symm_apply_apply x).symm
  · apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    change FundamentalGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp (1,t)) x =
      FundamentalGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp (1,t)) (ee.symm (ee x))
    rw [MulEquiv.symm_apply_apply]

private def compactBarOrdinaryIso : GrpCat.of (barGroup p hp t) ≅ GrpCat.of (relation p hp t) :=
  (geometricPresentationPushout p hp t).isColimit.coconePointUniqueUpToIso
    (Pi1.KnotBarGroup.isPushout (meridian p hp t)).isColimit

/-- The actual compact satellite bar has the marked knot-bar group of its physical exterior. -/
def compactBarGroupEquiv : PathGroup (Bar p hp) (compactBarBase p hp (1,t)) ≃*
    Pi1.KnotBarGroup (exteriorGroup p hp t) (compactBarMeridian p hp t) :=
  pathGroupEquiv.trans (compactBarOrdinaryIso p hp t).groupIsoToMulEquiv

private theorem barPantsMap_iso :
    GrpCat.ofHom (barPantsMap p hp t) ≫ (compactBarOrdinaryIso p hp t).hom =
      GrpCat.ofHom (Pi1.KnotBarGroup.pants (meridian p hp t)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (geometricPresentationPushout p hp t).isColimit
    (Pi1.KnotBarGroup.isPushout (meridian p hp t)).isColimit WalkingSpan.left

private theorem barExteriorMap_iso :
    GrpCat.ofHom (barExteriorMap p hp t) ≫ (compactBarOrdinaryIso p hp t).hom =
      GrpCat.ofHom (Pi1.KnotBarGroup.exterior (meridian p hp t)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (geometricPresentationPushout p hp t).isColimit
    (Pi1.KnotBarGroup.isPushout (meridian p hp t)).isColimit WalkingSpan.right

private theorem pathOrder_mapOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x : X} {y : Y} (h : f x = y) (a : PathGroup X x) :
    pathGroupEquiv (PathGroup.mapOfEq f h a) =
      FundamentalGroup.mapOfEq f h (pathGroupEquiv a) := by
  change (FundamentalGroup.mapOfEq f h (MulOpposite.unop a))⁻¹ =
    FundamentalGroup.mapOfEq f h (MulOpposite.unop a)⁻¹
  exact (map_inv _ _).symm

/-- The two actual compact-bar self cuffs use the native pants basing paths. -/
def compactBarSelfClass (i : Fin 2) : PathGroup (Bar p hp) (compactBarBase p hp (1,t)) :=
  PathGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp (1,t))
    (pathClass (pantsProductSelfLoop t i))

theorem compactBarGroupEquiv_self (i : Fin 2) :
    compactBarGroupEquiv p hp t (compactBarSelfClass p hp t i) =
      Pi1.KnotBarGroup.pants (meridian p hp t) (FreeGroup.of i) := by
  let e := pantsProductOrdinaryGroupEquiv t
  have h : barPantsMap p hp t (FreeGroup.of i) =
      pathGroupEquiv (compactBarSelfClass p hp t i) := by
    rw [compactBarSelfClass, pathOrder_mapOfEq, ← pantsProductOrdinaryGroupEquiv_self t i]
    change FundamentalGroup.mapOfEq (fromPants p hp).hom (fromPants_base_eq p hp (1,t))
      (e.symm (e (pathGroupEquiv (pathClass (pantsProductSelfLoop t i))))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  exact (congrArg (fun x : barGroup p hp t ↦ (compactBarOrdinaryIso p hp t).hom x) h).symm.trans
    (DFunLike.congr_fun (congrArg GrpCat.Hom.hom (barPantsMap_iso p hp t)) (FreeGroup.of i))

theorem compactBarGroupEquiv_exterior (g : exteriorGroup p hp t) :
    compactBarGroupEquiv p hp t
        (PathGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp (1,t)) g) =
      Pi1.KnotBarGroup.exterior (meridian p hp t) g := by
  change (compactBarOrdinaryIso p hp t).hom (pathGroupEquiv
    (PathGroup.mapOfEq (fromExterior p hp).hom (fromExterior_base_eq p hp (1,t)) g)) = _
  rw [pathOrder_mapOfEq]
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (barExteriorMap_iso p hp t)) g

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite

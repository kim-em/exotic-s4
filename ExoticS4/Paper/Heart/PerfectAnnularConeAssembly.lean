/-
Perfect annular cone assembly (Geometric Foundation #5; Paper X §4 & §7, lines 1748–1775,
3868–3896, 3931–4046, 4202–4222, 4294–4353, 4915–4929; Paper F lines 1272–1283, 2587–2601;
targeting `AnnularClosure.lean:39`).
-/

import ExoticS4.Lib.Annular.CrossingCone
import ExoticS4.Lib.Annular.CutTriangles
import ExoticS4.Lib.Annular.ExtensionConeTest
import ExoticS4.Lib.Annular.FoamConePair
import ExoticS4.Lib.Annular.GeometricCut
import ExoticS4.Lib.Annular.ProjectorComparison
import ExoticS4.Lib.Annular.RealizationProjection
import ExoticS4.Lib.Annular.RepresentedCone
import ExoticS4.Lib.Annular.SummandHom
import ExoticS4.Lib.Annular.TiltingSummand
import ExoticS4.Paper.Annular
import ExoticS4.Paper.Heart.UnitClassZigzag

/-!
# Perfect Annular Cone Assembly (Geometric Foundation #5)

This module unifies the four algebraic-geometric pillars of **Geometric Foundation #5**
(`blueprint/spikes/GEOMETRIC-INPUTS.md` lines 28–29 & 41) toward `AnnularClosure.lean:39`:

1. **Single-Crossing Cone Pair & Placed Foam Trace Additivity (`CrossingConePairPackage`)**:
   Combines `CrossingCone`, `FoamConePair`, and `RepresentedCone` to formalize Foundation #5's
   First Lemma under any dg placement `G`:
   - `[crossing] = [oriented] - [unoriented]` in the normalized trace (and under any exterior
     insertion chain map),
   - the placed foam cone pair identifies `(saddle, target inclusion)` with the localized
     right-module cone pair `(moduleArrow, moduleConeInclusion)`,
   - transport across `Cx.singleMapConeIso` proves that the placed positive crossing object
     itself represents the localized module cone and forms a localized cone pair with the
     oriented smoothing inclusion.
2. **Power-Summand Projector Reduction & Tilting Retract Evaluation (`ProjectorSummandPackage`,
   `OrdinaryProjectorMarking`)**:
   Unifies `SummandHom`, `TiltingSummand`, and `ProjectorComparison`:
   - extracts `DGCat.PowerSummand` and `DeformationRetract` from chain-level homotopy retract
     witnesses, proving idempotence and quasi-isomorphism of `summandEvaluation`,
   - transfers `CohGE 0`, boundary concentration (`Hδ 0 = Hdeg 0 0`), and `evenShiftEnvelope`
     negative/unequal-character vanishing from power Homs to summands,
   - in characteristic zero, proves `identityClass ≠ 0`, `Module.Finite`, `finrank = 1` on the
     diagonal and orthogonality / `finrank = 0` off-diagonal in fixed winding—discharging the
     shape of `AnnularCoreGeometry.prop_7_3` from power-level bounds and projector markings.
3. **Homological Cut Augmentation, Extension-Cone Criterion & Annular Defect Projection
   (`HomologicalCutConePackage`, `MonoidalDefectProjectionBridge`)**:
   Wires `CutTriangles`, `GeometricCut`, `ExtensionConeTest`, `RealizationProjection`, and
   `ExoticS4.AnnularTheory`:
   - proves `derivedCutFiber` is homological on any pretriangulated realization of cone pairs,
     recovers exactness on placed single-crossing cone pairs and on arbitrary derived extension
     maps, and computes shifted-label and power fibers,
   - specializes zero- and extension-cone representability to the generating core family,
   - packages strong-monoidal realization projection (`realizationProjection`,
     `realizationDefectIso`, `realizationDefectUnit_adjoint`) alongside `AnnularTheory` heart,
     wire-jet, and defect summaries.
4. **Four-Holed Cut-Complex Unit-Class Zigzag & Secondary Differential
   (`unitClass_zigzag_obstruction_bridge`)**:
   Wires `Paper/Heart/UnitClassZigzag.lean` (`total_total`, `unitClass_zigzag`, `theta_cycle`,
   `theta_notMem`, `del_injective_1101`, `del_injective_1110`):
   - upgrades `(D + ∂)² = 0` to arbitrary window-supported chains,
   - proves `theta ≠ 0` and homotopy-independence of the nonzero `E₂`-page secondary
     differential `d₂[u] = -[θ]` over every nontrivial commutative ring, providing the concrete
     finite-window witness matching Prop X:7.2(2) alongside `AnnularTheory`.
-/

noncomputable section

namespace ExoticS4.Paper.Heart.PerfectAnnularConeAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ComposableArrows CategoryTheory.MonoidalCategory
open DGCat Strict TensorProduct Annular Gl2 Gl2.Tangle Gl2.Tangle.FoamCat
open Matrix Representation TauCeti
open ExoticS4.PageTrace.Cube (Gen chain chain_cons)
open ExoticS4.PageTrace.CutWindow

/-! ## Section 1: Single-Crossing Cone Pair & Placed Foam Trace Additivity -/

section CrossingConePair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [Algebra k R]
  {P : Pigments R} {B : Type}

/-- Placed single-crossing cone package: a foam web `web` with two distinct edges `u ≠ v`,
together with a dg placement of `PositiveCrossing.cutFamily` into a target dg category `E`
(Foundation #5 First Lemma; X 1766–1775, 4214–4222; F 1272–1283, 2587–2601). -/
structure CrossingConePairPackage (P : Pigments R) (k : Type) [Field k] [Algebra k R]
    (B : Type) (E : DGCat k) where
  /-- Ambient foam web before surgery at the crossing. -/
  web : FoamCat P k B
  /-- First edge involved in the crossing saddle. -/
  edgeU : web.E
  /-- Second edge involved in the crossing saddle. -/
  edgeV : web.E
  /-- The two crossing edges are distinct. -/
  distinct : edgeU ≠ edgeV
  /-- DG placement of the crossing, smoothings, shifted source, and cone into `E`. -/
  placement : DGFunctor (dgCatOn (PositiveCrossing.cutFamily web distinct)) E

namespace CrossingConePairPackage

variable {E : DGCat k} (pkg : CrossingConePairPackage P k B E)

/-- The placed unoriented smoothing object in `E`. -/
abbrev unorientedObj : E.Obj := pkg.placement.obj (.inl 0)

/-- The placed oriented smoothing object in `E`. -/
abbrev orientedObj : E.Obj := pkg.placement.obj (.inl 1)

/-- The placed positive crossing object in `E`. -/
abbrev crossingObj : E.Obj := pkg.placement.obj (.inl 2)

/-- The placed shifted-source object of the saddle cone in `E`. -/
abbrev shiftedSourceObj : E.Obj := pkg.placement.obj (.inr .shiftedSource)

/-- The placed finite foam cone object of the saddle arrow in `E`. -/
abbrev coneObj : E.Obj := pkg.placement.obj (.inr .cone)

/-- The four placed dg block maps for the single-crossing saddle cone in `E`. -/
def placedConeBlocks :
    Trace.ConeBlocks pkg.shiftedSourceObj pkg.orientedObj pkg.coneObj :=
  mapConeBlocks pkg.placement
    (FoamCat.coneBlocks (PositiveCrossing.family pkg.web pkg.distinct)
      (PositiveCrossing.arrow pkg.web pkg.distinct))

/-- The placed saddle arrow from the unoriented smoothing to the oriented smoothing. -/
def saddleArrow : (E.Hom pkg.unorientedObj pkg.orientedObj).V :=
  (pkg.placement.map (.inl 0) (.inl 1)).f
    (matrixIncl (PositiveCrossing.family pkg.web pkg.distinct 0)
      (PositiveCrossing.family pkg.web pkg.distinct 1)
      (PositiveCrossing.arrow pkg.web pkg.distinct).f)

/-- The placed saddle arrow is closed in `E`. -/
theorem saddleArrow_closed :
    (E.Hom pkg.unorientedObj pkg.orientedObj).d pkg.saddleArrow = 0 :=
  (pkg.placement.map (.inl 0) (.inl 1)).map_closed
    ((coneFamily_diff (PositiveCrossing.family pkg.web pkg.distinct)
        (PositiveCrossing.arrow pkg.web pkg.distinct) (.inl 0) (.inl 1) _).trans
      ((congrArg (matrixIncl _ _)
          (Cx.Hom.closed (k := k) (PositiveCrossing.arrow pkg.web pkg.distinct))).trans
        (map_zero _)))

/-- The placed saddle arrow has bidegree `(0, 0)` in `E`. -/
theorem saddleArrow_deg :
    pkg.saddleArrow ∈ (E.Hom pkg.unorientedObj pkg.orientedObj).deg 0 0 :=
  (pkg.placement.map (.inl 0) (.inl 1)).map_mem_deg
    (matrixIncl_homog _ _ _ _ (PositiveCrossing.arrow pkg.web pkg.distinct).deg)

/-- **Foundation #5 First Lemma (trace additivity)**: under any dg placement, the cyclic
identity class of the positive crossing equals `[oriented] - [unoriented]`
(X 1766–1775; F 2595–2601). -/
theorem crossing_trace_additivity :
    Trace.identityClass pkg.crossingObj =
      Trace.identityClass pkg.orientedObj - Trace.identityClass pkg.unorientedObj :=
  PositiveCrossing.identityClass_crossing pkg.web pkg.distinct pkg.placement

/-- The cyclic identity class of the placed saddle cone equals `[oriented] - [unoriented]`
(F 2595–2601). -/
theorem cone_trace_additivity :
    Trace.identityClass pkg.coneObj =
      Trace.identityClass pkg.orientedObj - Trace.identityClass pkg.unorientedObj :=
  identityClass_map_cone (PositiveCrossing.family pkg.web pkg.distinct)
    (PositiveCrossing.arrow pkg.web pkg.distinct) pkg.placement

/-- The placed crossing and placed saddle cone carry the same cyclic identity class in `E`. -/
theorem crossing_trace_eq_cone_trace :
    Trace.identityClass pkg.crossingObj = Trace.identityClass pkg.coneObj :=
  pkg.crossing_trace_additivity.trans pkg.cone_trace_additivity.symm

/-- Any chain map from the normalized trace of `E` into an exterior complex `Z` preserves
the signed crossing resolution `[crossing] = [oriented] - [unoriented]` (F 2587–2601). -/
theorem exterior_crossing_trace_additivity {Z : GComplex k}
    (insert : GComplex.Hom (Trace.complex (Bimodule.diagonal E)) Z) :
    insert.mapH (Trace.identityClass pkg.crossingObj) =
      insert.mapH (Trace.identityClass pkg.orientedObj) -
        insert.mapH (Trace.identityClass pkg.unorientedObj) := by
  rw [pkg.crossing_trace_additivity, map_sub]

/-- The localized right-module cone pair of the placed saddle arrow and its target inclusion
into the finite foam cone object (X 4214–4222). -/
def placedConePair :
    let Q := E.rightModuleQuasiIso.Q
    mk₂ (Q.map (yonedaArrow (C := E) pkg.saddleArrow pkg.saddleArrow_closed pkg.saddleArrow_deg))
      (Q.map (yonedaArrow (C := E) pkg.placedConeBlocks.inclY pkg.placedConeBlocks.d_inclY
        pkg.placedConeBlocks.inclY_deg)) ≅
      mk₂ (Q.map pkg.placedConeBlocks.moduleArrow)
        (Q.map (Annular.moduleConeInclusion pkg.placedConeBlocks.moduleArrow)) :=
  placedFoamConePair (PositiveCrossing.family pkg.web pkg.distinct)
    (PositiveCrossing.arrow pkg.web pkg.distinct) pkg.placement

/-- The placed cone object represents the localized right-module cone of the saddle arrow. -/
def coneObjRepresentsModuleCone :
    E.rightModuleQuasiIso.Q.obj (RightModule.cone pkg.placedConeBlocks.moduleArrow) ≅
      E.derivedRepresentable pkg.coneObj :=
  pkg.placedConeBlocks.representedCone

/-- Chain-level isomorphism map from the placed saddle cone to the placed crossing. -/
def coneToCrossingHom : (E.Hom pkg.coneObj pkg.crossingObj).V :=
  (pkg.placement.map (.inr .cone) (.inl 2)).f
    (matrixIncl _ _ (Cx.singleMapConeIso ((pkg.web.shiftBy (-1)).saddle pkg.distinct)).hom.f)

/-- Inverse chain-level isomorphism map from the placed crossing to the placed saddle cone. -/
def crossingToConeHom : (E.Hom pkg.crossingObj pkg.coneObj).V :=
  (pkg.placement.map (.inl 2) (.inr .cone)).f
    (matrixIncl _ _ (Cx.singleMapConeIso ((pkg.web.shiftBy (-1)).saddle pkg.distinct)).inv.f)

/-- The forward cone-to-crossing map is closed. -/
theorem coneToCrossingHom_closed :
    (E.Hom pkg.coneObj pkg.crossingObj).d pkg.coneToCrossingHom = 0 :=
  (pkg.placement.map (.inr .cone) (.inl 2)).map_closed
    ((matrixIncl_d _ _ _).trans
      ((congrArg (matrixIncl _ _)
          (Cx.Hom.closed (k := k)
            (Cx.singleMapConeIso ((pkg.web.shiftBy (-1)).saddle pkg.distinct)).hom)).trans
        (map_zero _)))

/-- The forward cone-to-crossing map has bidegree `(0, 0)`. -/
theorem coneToCrossingHom_deg :
    pkg.coneToCrossingHom ∈ (E.Hom pkg.coneObj pkg.crossingObj).deg 0 0 :=
  (pkg.placement.map (.inr .cone) (.inl 2)).map_mem_deg
    (matrixIncl_homog _ _ _ _
      (Cx.singleMapConeIso ((pkg.web.shiftBy (-1)).saddle pkg.distinct)).hom.deg)

/-- Left inverse identity between the placed cone-to-crossing and crossing-to-cone maps. -/
theorem crossingToCone_comp_coneToCrossing :
    E.compL pkg.coneObj pkg.crossingObj pkg.coneObj pkg.crossingToConeHom pkg.coneToCrossingHom =
      E.id pkg.coneObj := by
  let e := Cx.singleMapConeIso ((pkg.web.shiftBy (-1)).saddle pkg.distinct)
  exact (pkg.placement.map_comp (.inr .cone) (.inl 2) (.inr .cone) _ _).symm.trans
    ((congrArg (pkg.placement.map (.inr .cone) (.inr .cone)).f
      ((TensorProduct.lift.tmul _ _).trans
        ((matrixIncl_comp _ _ _ e.hom.f e.inv.f).trans
          (congrArg (matrixIncl _ _) (congrArg Cx.Hom.f e.hom_inv_id))))).trans
      (pkg.placement.map_id (.inr .cone)))

/-- Right inverse identity between the placed cone-to-crossing and crossing-to-cone maps. -/
theorem coneToCrossing_comp_crossingToCone :
    E.compL pkg.crossingObj pkg.coneObj pkg.crossingObj
        pkg.coneToCrossingHom pkg.crossingToConeHom =
      E.id pkg.crossingObj := by
  let e := Cx.singleMapConeIso ((pkg.web.shiftBy (-1)).saddle pkg.distinct)
  exact (pkg.placement.map_comp (.inl 2) (.inr .cone) (.inl 2) _ _).symm.trans
    ((congrArg (pkg.placement.map (.inl 2) (.inl 2)).f
      ((TensorProduct.lift.tmul _ _).trans
        ((matrixIncl_comp _ _ _ e.inv.f e.hom.f).trans
          (congrArg (matrixIncl _ _) (congrArg Cx.Hom.f e.inv_hom_id))))).trans
      (pkg.placement.map_id (.inl 2)))

/-- The Yoneda map from the placed cone to the placed crossing is pointwise bijective. -/
theorem yonedaConeToCrossing_bijective (a : E.Obj) :
    Function.Bijective
      ((yonedaArrow (C := E) pkg.coneToCrossingHom pkg.coneToCrossingHom_closed
        pkg.coneToCrossingHom_deg).app a).f := by
  let inv := E.compL a pkg.crossingObj pkg.coneObj pkg.crossingToConeHom
  have left : Function.LeftInverse inv
      ((yonedaArrow (C := E) pkg.coneToCrossingHom pkg.coneToCrossingHom_closed
        pkg.coneToCrossingHom_deg).app a).f := fun x =>
    (E.compL_assoc a pkg.coneObj pkg.crossingObj pkg.coneObj x
      pkg.coneToCrossingHom pkg.crossingToConeHom).symm.trans
      (pkg.crossingToCone_comp_coneToCrossing ▸ E.id_compL a pkg.coneObj x)
  have right : Function.RightInverse inv
      ((yonedaArrow (C := E) pkg.coneToCrossingHom pkg.coneToCrossingHom_closed
        pkg.coneToCrossingHom_deg).app a).f := fun y =>
    (E.compL_assoc a pkg.crossingObj pkg.coneObj pkg.crossingObj y
      pkg.crossingToConeHom pkg.coneToCrossingHom).symm.trans
      (pkg.coneToCrossing_comp_crossingToCone ▸ E.id_compL a pkg.crossingObj y)
  exact ⟨left.injective, right.surjective⟩

/-- Derived Yoneda isomorphism between the placed saddle cone and the placed positive
crossing in `E.DerivedRightModules`. -/
def coneIsoCrossing :
    E.derivedRepresentable pkg.coneObj ≅ E.derivedRepresentable pkg.crossingObj :=
  Localization.isoOfHom _ E.rightModuleQuasiIso
    (yonedaArrow (C := E) pkg.coneToCrossingHom pkg.coneToCrossingHom_closed
      pkg.coneToCrossingHom_deg)
    fun a => ((yonedaArrow (C := E) pkg.coneToCrossingHom pkg.coneToCrossingHom_closed
      pkg.coneToCrossingHom_deg).app a).quasiIso_of_bijective (pkg.yonedaConeToCrossing_bijective a)

/-- The placed positive crossing object itself represents the localized right-module cone
of the saddle arrow (Foundation #5 First Lemma; X 4214–4222). -/
def crossingRepresentsModuleCone :
    E.rightModuleQuasiIso.Q.obj (RightModule.cone pkg.placedConeBlocks.moduleArrow) ≅
      E.derivedRepresentable pkg.crossingObj :=
  pkg.coneObjRepresentsModuleCone ≪≫ pkg.coneIsoCrossing

/-- The inclusion of the placed oriented smoothing into the placed positive crossing. -/
def orientedToCrossingIncl : (E.Hom pkg.orientedObj pkg.crossingObj).V :=
  E.compL pkg.orientedObj pkg.coneObj pkg.crossingObj
    pkg.coneToCrossingHom pkg.placedConeBlocks.inclY

/-- The oriented-smoothing-to-crossing inclusion is closed. -/
theorem orientedToCrossingIncl_closed :
    (E.Hom pkg.orientedObj pkg.crossingObj).d pkg.orientedToCrossingIncl = 0 := by
  change (E.Hom pkg.orientedObj pkg.crossingObj).d
    (E.compL pkg.orientedObj pkg.coneObj pkg.crossingObj
      pkg.coneToCrossingHom pkg.placedConeBlocks.inclY) = 0
  rw [E.d_compL, pkg.coneToCrossingHom_closed, pkg.placedConeBlocks.d_inclY,
    map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- The oriented-smoothing-to-crossing inclusion has bidegree `(0, 0)`. -/
theorem orientedToCrossingIncl_deg :
    pkg.orientedToCrossingIncl ∈ (E.Hom pkg.orientedObj pkg.crossingObj).deg 0 0 :=
  E.compL_mem pkg.orientedObj pkg.coneObj pkg.crossingObj
    pkg.coneToCrossingHom_deg pkg.placedConeBlocks.inclY_deg (add_zero 0) (add_zero 0)

/-- **Foundation #5 First Lemma (localized cone pair for the crossing)**:
in `E.DerivedRightModules`, the placed saddle arrow and the inclusion of the oriented smoothing
into the actual positive crossing form a localized right-module cone pair
(X 1766–1775, 4214–4222). -/
def placedCrossingConePair :
    let Q := E.rightModuleQuasiIso.Q
    mk₂ (Q.map (yonedaArrow (C := E) pkg.saddleArrow pkg.saddleArrow_closed pkg.saddleArrow_deg))
      (Q.map (yonedaArrow (C := E) pkg.orientedToCrossingIncl
        pkg.orientedToCrossingIncl_closed pkg.orientedToCrossingIncl_deg)) ≅
      mk₂ (Q.map pkg.placedConeBlocks.moduleArrow)
        (Q.map (Annular.moduleConeInclusion pkg.placedConeBlocks.moduleArrow)) := by
  let Q := E.rightModuleQuasiIso.Q
  let iCone := yonedaArrow (C := E) pkg.placedConeBlocks.inclY pkg.placedConeBlocks.d_inclY
    pkg.placedConeBlocks.inclY_deg
  let iCross := yonedaArrow (C := E) pkg.orientedToCrossingIncl
    pkg.orientedToCrossingIncl_closed pkg.orientedToCrossingIncl_deg
  let cToX := yonedaArrow (C := E) pkg.coneToCrossingHom pkg.coneToCrossingHom_closed
    pkg.coneToCrossingHom_deg
  have hcomp : @CategoryStruct.comp E.RightModule _ _ _ _ iCone cToX = iCross := by
    apply rightModuleHom_ext
    intro a x
    exact (E.compL_assoc a pkg.orientedObj pkg.coneObj pkg.crossingObj x
      pkg.placedConeBlocks.inclY pkg.coneToCrossingHom).symm
  have hq : Q.map iCone ≫ pkg.coneIsoCrossing.hom = Q.map iCross := by
    change Q.map iCone ≫ Q.map cToX = Q.map iCross
    rw [← Q.map_comp, hcomp]
  let transport :
      mk₂ (Q.map (yonedaArrow (C := E) pkg.saddleArrow pkg.saddleArrow_closed pkg.saddleArrow_deg))
        (Q.map iCross) ≅
      mk₂ (Q.map (yonedaArrow (C := E) pkg.saddleArrow pkg.saddleArrow_closed pkg.saddleArrow_deg))
        (Q.map iCone) :=
    isoMk₂ (Iso.refl _) (Iso.refl _) pkg.coneIsoCrossing.symm
      (by simp)
      (by
        change Q.map iCross ≫ pkg.coneIsoCrossing.inv = 𝟙 _ ≫ Q.map iCone
        rw [Category.id_comp, Iso.comp_inv_eq, hq])
  exact transport ≪≫ pkg.placedConePair

/-- Functoriality of the crossing cone package under postcomposition with a dg functor
(e.g. passing from a cut category into the completed annulus). -/
def compose {E' : DGCat k} (H : DGFunctor E E') : CrossingConePairPackage P k B E' where
  web := pkg.web
  edgeU := pkg.edgeU
  edgeV := pkg.edgeV
  distinct := pkg.distinct
  placement := pkg.placement.comp H

/-- Canonical instantiation of `CrossingConePairPackage` at the degree-aware reduced foam
specialization `Reduced.dgCatOn` (X 1758–1775). -/
def reduced (X : FoamCat P k B) {u v : X.E} (h : u ≠ v) :
    CrossingConePairPackage P k B (Reduced.dgCatOn (PositiveCrossing.cutFamily X h)) where
  web := X
  edgeU := u
  edgeV := v
  distinct := h
  placement := reduceFamily (PositiveCrossing.cutFamily X h)

/-- Applying `derivedCutFiber L n` to the placed crossing cone pair yields an exact 2-step
composable arrow in `ModuleCat k` in every perverse degree `n` (X 4214–4222, 4294–4298). -/
theorem crossingConePair_exact_on_cutFiber (L : E.LeftModule) (n : ℤ) :
    let F := derivedCutFiber L n
    let Q := E.rightModuleQuasiIso.Q
    (mk₂ (F.map (Q.map (yonedaArrow (C := E) pkg.saddleArrow pkg.saddleArrow_closed
        pkg.saddleArrow_deg)))
      (F.map (Q.map (yonedaArrow (C := E) pkg.orientedToCrossingIncl
        pkg.orientedToCrossingIncl_closed pkg.orientedToCrossingIncl_deg)))).Exact := by
  let F := derivedCutFiber L n
  let Q := E.rightModuleQuasiIso.Q
  let f := pkg.placedConeBlocks.moduleArrow
  let i := Annular.moduleConeInclusion f
  let d := Localization.fac (cutBarFiber L n) (cutBarFiber_inverts L n) Q
  let s : mk₂ (F.map (Q.map f)) (F.map (Q.map i)) ≅
      mk₂ ((cutBarFiber L n).map f) ((cutBarFiber L n).map i) :=
    isoMk₂ (d.app _) (d.app _) (d.app _) (d.hom.naturality f) (d.hom.naturality i)
  have h := cutBar_exact f L n
  have w : (cutBarFiber L n).map f ≫ (cutBarFiber L n).map i = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => (h _).2 ⟨x, rfl⟩)
  exact exact_of_iso ((F.mapComposableArrowsObjMk₂Iso _ _).symm ≪≫
    (F.mapComposableArrows 2).mapIso pkg.placedCrossingConePair ≪≫
    F.mapComposableArrowsObjMk₂Iso _ _ ≪≫ s).symm
    (exact₂_mk _ w ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h))

end CrossingConePairPackage

end CrossingConePair

/-! ## Section 2: Power-Summand Projector Reduction & Tilting Retract Evaluation -/

section ProjectorSummand

variable {k : Type} [Field k]

/-- Unified power-summand and tilting retract package: bundles a cut dg functor `F : P → D`,
a weight-zero matching action on `P`, a cut power object `powerObj` with incoming
quasi-isomorphisms, and a geometric label object `labelObj` split off `F.obj powerObj` by
chain-level homotopy retract witnesses (X 3945–3981, 4214–4216, 4294–4298). -/
structure ProjectorSummandPackage (P D : DGCat k) where
  /-- DG functor from the power cut category into `D`. -/
  cutFunctor : DGFunctor P D
  /-- Power cut support for the weight-zero matching coefficient. -/
  support : PowerCutSupport P
  /-- Ordinary weight-zero matching action on `P`. -/
  weightAction : WeightZeroAction P
  /-- Ambient power object in `P`. -/
  powerObj : P.Obj
  /-- Incoming Hom quasi-isomorphism test at the ambient power. -/
  incomingQuasiIso : ∀ b, (cutFunctor.map b powerObj).QuasiIso
  /-- Geometric label object split off `cutFunctor.obj powerObj` up to homotopy. -/
  labelObj : D.Obj
  /-- Closed degree-zero chain inclusion of the label into the power. -/
  incl : (D.Hom labelObj (cutFunctor.obj powerObj)).V
  /-- Closed degree-zero chain retraction from the power onto the label. -/
  retr : (D.Hom (cutFunctor.obj powerObj) labelObj).V
  /-- Closedness of the chain inclusion. -/
  incl_closed : (D.Hom labelObj (cutFunctor.obj powerObj)).d incl = 0
  /-- Closedness of the chain retraction. -/
  retr_closed : (D.Hom (cutFunctor.obj powerObj) labelObj).d retr = 0
  /-- Bidegree `(0, 0)` homogeneity of the chain inclusion. -/
  incl_deg : incl ∈ (D.Hom labelObj (cutFunctor.obj powerObj)).deg 0 0
  /-- Bidegree `(0, 0)` homogeneity of the chain retraction. -/
  retr_deg : retr ∈ (D.Hom (cutFunctor.obj powerObj) labelObj).deg 0 0
  /-- Chain-level homotopy witness that `retr ∘ incl ≃ id`. -/
  split_homotopy : ∃ h, D.compL labelObj (cutFunctor.obj powerObj) labelObj retr incl =
    D.id labelObj + (D.Hom labelObj labelObj).d h

namespace ProjectorSummandPackage

variable {P D : DGCat k} (pkg : ProjectorSummandPackage P D)

/-- The induced left coefficient dg module on `D`. -/
abbrev inducedCoeff : D.LeftModule :=
  pkg.cutFunctor.induceLeft (pkg.weightAction.coefficient pkg.support)

/-- The cohomology-level `PowerSummand` extracted from the chain-level retract witnesses. -/
def toPowerSummand : DGCat.PowerSummand pkg.labelObj (pkg.cutFunctor.obj pkg.powerObj) :=
  DGCat.PowerSummand.ofHomotopy pkg.incl pkg.retr pkg.incl_closed pkg.retr_closed
    pkg.incl_deg pkg.retr_deg pkg.split_homotopy

/-- Deformation retract of the induced coefficient at the ambient power onto its ordinary
tensor space (X 3962–3981). -/
abbrev powerRetract :=
  cutPowerRetract pkg.cutFunctor pkg.support pkg.weightAction pkg.powerObj pkg.incomingQuasiIso

/-- The chain map evaluating the induced coefficient at the label into the ordinary power
space. -/
abbrev evalAlpha :=
  pkg.powerRetract.project.comp
    (closedAction pkg.inducedCoeff pkg.incl pkg.incl_closed pkg.incl_deg)

/-- The chain map embedding the ordinary power space into the induced coefficient at the
label. -/
abbrev evalBeta :=
  (closedAction pkg.inducedCoeff pkg.retr pkg.retr_closed pkg.retr_deg).comp
    pkg.powerRetract.embed

/-- The ordinary tilting endomorphism on the power tensor space is idempotent, and
`summandEvaluation` is a quasi-isomorphism onto its range (X 3966–3976). -/
theorem tilting_retract_evaluation :
    (∀ w, (pkg.evalAlpha.f ∘ₗ pkg.evalBeta.f) ((pkg.evalAlpha.f ∘ₗ pkg.evalBeta.f) w) =
        (pkg.evalAlpha.f ∘ₗ pkg.evalBeta.f) w) ∧
      (summandEvaluation pkg.evalAlpha pkg.evalBeta).QuasiIso := by
  let I := closedAction (pkg.cutFunctor.induceLeft (pkg.weightAction.coefficient pkg.support))
    pkg.incl pkg.incl_closed pkg.incl_deg
  let R := closedAction (pkg.cutFunctor.induceLeft (pkg.weightAction.coefficient pkg.support))
    pkg.retr pkg.retr_closed pkg.retr_deg
  have split (x)
      (hx : ((pkg.cutFunctor.induceLeft
        (pkg.weightAction.coefficient pkg.support)).obj pkg.labelObj).d x = 0) :
      ∃ t, pkg.evalBeta.f (pkg.evalAlpha.f x) =
        x + ((pkg.cutFunctor.induceLeft
          (pkg.weightAction.coefficient pkg.support)).obj pkg.labelObj).d t := by
    obtain ⟨h, dh⟩ := pkg.split_homotopy
    refine ⟨(pkg.cutFunctor.induceLeft
          (pkg.weightAction.coefficient pkg.support)).actL pkg.labelObj pkg.labelObj h x -
        R.f (pkg.powerRetract.homotopy (I.f x)), ?_⟩
    have eqn := congrArg R.f (pkg.powerRetract.contract (I.f x))
    have left : R.f (I.f x) =
        x + ((pkg.cutFunctor.induceLeft
          (pkg.weightAction.coefficient pkg.support)).obj pkg.labelObj).d
          ((pkg.cutFunctor.induceLeft
            (pkg.weightAction.coefficient pkg.support)).actL pkg.labelObj pkg.labelObj h x) := by
      change (pkg.cutFunctor.induceLeft
          (pkg.weightAction.coefficient pkg.support)).actL _ _ pkg.retr
        ((pkg.cutFunctor.induceLeft
          (pkg.weightAction.coefficient pkg.support)).actL _ _ pkg.incl x) = _
      rw [DGCat.LeftModule.actL_actL, dh, map_add, LinearMap.add_apply,
        DGCat.LeftModule.id_actL, DGCat.LeftModule.d_actL, hx, map_zero, add_zero]
    simp only [I.map_closed hx, map_zero, add_zero, map_sub, left, R.comm_apply] at eqn
    change R.f (pkg.powerRetract.embed.f (pkg.powerRetract.project.f (I.f x))) = _
    rw [map_sub, eqn]
    abel
  exact ⟨tiltingProjector_idempotent pkg.evalAlpha pkg.evalBeta split,
    summandEvaluation_quasiIso pkg.evalAlpha pkg.evalBeta split⟩

/-- The idempotence of the induced ordinary tilting projector on `weightAction.space powerObj`. -/
theorem tiltingProjector_idem (w : pkg.weightAction.space pkg.powerObj) :
    (pkg.evalAlpha.f ∘ₗ pkg.evalBeta.f) ((pkg.evalAlpha.f ∘ₗ pkg.evalBeta.f) w) =
      (pkg.evalAlpha.f ∘ₗ pkg.evalBeta.f) w :=
  pkg.tilting_retract_evaluation.1 w

/-- The projected evaluation map `summandEvaluation` is a quasi-isomorphism onto the range of
the tilting projector (X 3966–3976). -/
theorem tiltingEvaluation_quasiIso :
    (summandEvaluation pkg.evalAlpha pkg.evalBeta).QuasiIso :=
  pkg.tilting_retract_evaluation.2

/-- Bidegree-`(h, j)` endomorphism corner equivalence with the projector image on the power
Hom complex (X 3945–3952). -/
def endCornerEquiv (h j : ℤ) :
    (D.Hom pkg.labelObj pkg.labelObj).Hdeg h j ≃ₗ[k]
      LinearMap.range
        ((pkg.toPowerSummand.toPowers pkg.toPowerSummand h j).comp
          (pkg.toPowerSummand.fromPowers pkg.toPowerSummand h j)) :=
  DGCat.PowerSummand.homCorner pkg.toPowerSummand pkg.toPowerSummand h j

/-- Perverse lower bound `CohGE 0` passes from the ambient power Hom to the summand
endomorphism complex (X 3945–3952, 4214–4216). -/
theorem end_cohGE_zero_of_power
    (bound : (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).CohGE 0) :
    (D.Hom pkg.labelObj pkg.labelObj).CohGE 0 :=
  GComplex.cohGE_iff.mpr fun h j hhj =>
    pkg.toPowerSummand.vanishes pkg.toPowerSummand h j (GComplex.cohGE_iff.mp bound h j hhj)

/-- Boundary concentration on the ambient power Hom forces `Hδ 0 = Hdeg 0 0` on the summand
endomorphism complex (X 4214–4216). -/
theorem end_Hδ_zero_eq_Hdeg_zero
    (edge : ∀ h j : ℤ, h + j = 0 → j ≠ 0 →
      (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).Hdeg h j = ⊥) :
    (D.Hom pkg.labelObj pkg.labelObj).Hδ 0 = (D.Hom pkg.labelObj pkg.labelObj).Hdeg 0 0 := by
  refine le_antisymm (iSup_le fun h => ?_) (GComplex.Hdeg_le_Hδ _ (h := 0) (q := 0) rfl)
  by_cases hh : h = 0
  · subst hh
    simp
  · rw [pkg.toPowerSummand.vanishes pkg.toPowerSummand h (0 - h)
      (edge h (0 - h) (by omega) (by omega))]
    exact bot_le

/-- Shifted negative and unequal-character tests in `D.evenShiftEnvelope` reduce to the
ambient power Hom bounds (X 4214–4216). -/
theorem shifted_end_tests
    (bound : (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).CohGE 0)
    (edge : ∀ h j : ℤ, h + j = 0 → j ≠ 0 →
      (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).Hdeg h j = ⊥)
    (s t : ℤ) :
    (∀ n : ℤ, n < 0 → (D.evenShiftEnvelope.Hom (pkg.labelObj, s) (pkg.labelObj, t)).Hdeg n 0 = ⊥) ∧
      (s ≠ t → (D.evenShiftEnvelope.Hom (pkg.labelObj, s) (pkg.labelObj, t)).Hdeg 0 0 = ⊥) :=
  pkg.toPowerSummand.shifted_tests pkg.toPowerSummand bound edge s t

end ProjectorSummandPackage

/-- Characteristic-zero ordinary `GL₂`-projector marking on a `ProjectorSummandPackage`:
a faithful action of degree-zero power endomorphisms respecting the ordinary label projector
and sending the geometric summand identity to the ordinary projector
(X 1758–1760, 3949–3953, 4214–4216). -/
structure OrdinaryProjectorMarking [CharZero k] {P D : DGCat k}
    (pkg : ProjectorSummandPackage P D) where
  /-- Underlying vector space of the ambient ordinary `GL₂`-representation. -/
  repSpace : Type
  [repAdd : AddCommGroup repSpace]
  [repMod : Module k repSpace]
  /-- Ordinary `GL₂`-representation on `repSpace`. -/
  rep : Representation k (GL (Fin 2) k) repSpace
  /-- Highest weight of the ordinary irreducible label. -/
  weight : ℕ
  /-- Determinant twist of the ordinary irreducible label. -/
  twist : ℤ
  /-- Ordinary projector splitting `label k weight twist` off `rep`. -/
  splitting : Annular.Ordinary.Splitting (Annular.Ordinary.label k weight twist) rep
  /-- Faithful linear action of degree-zero power endomorphisms by `GL₂`-intertwiners. -/
  act : (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).Hdeg 0 0 →ₗ[k]
    rep.IntertwiningMap rep
  /-- Faithfulness of `act`. -/
  act_injective : Function.Injective act
  /-- Two-sided stacking square relating geometric and ordinary projectors. -/
  respects : DGCat.PowerSummand.RespectsProjectors pkg.toPowerSummand pkg.toPowerSummand
    splitting splitting act
  /-- Normalization: the power representative of the summand identity acts as the projector. -/
  markId : ∀ x,
    act (pkg.toPowerSummand.toPowers pkg.toPowerSummand 0 0
      (DGCat.PowerSummand.identityClass pkg.labelObj)) x = splitting.projector x

attribute [instance] OrdinaryProjectorMarking.repAdd OrdinaryProjectorMarking.repMod

namespace OrdinaryProjectorMarking

variable [CharZero k] {P D : DGCat k} {pkg : ProjectorSummandPackage P D}

/-- Every degree-zero endomorphism of the split geometric label is a unique scalar multiple
of its geometric identity class (X 1758–1760, 4214–4216). -/
theorem end_degreeZero_scalar (M : OrdinaryProjectorMarking pkg)
    (f : (D.Hom pkg.labelObj pkg.labelObj).Hdeg 0 0) :
    ∃! c : k, f = c • DGCat.PowerSummand.identityClass pkg.labelObj :=
  DGCat.PowerSummand.degreeZero_scalar pkg.toPowerSummand M.splitting M.act
    M.act_injective M.respects M.markId f

/-- The geometric identity class of a projector-marked summand is nonzero, because the
binary-form label `Sym^n ⊗ det^t` is nontrivial in characteristic zero. -/
theorem identityClass_ne_zero (M : OrdinaryProjectorMarking pkg) :
    DGCat.PowerSummand.identityClass pkg.labelObj ≠ 0 := by
  intro hz
  let x : MvPolynomial.homogeneousSubmodule (Fin 2) k M.weight :=
    ⟨MvPolynomial.X 0 ^ M.weight, MvPolynomial.isHomogeneous_X_pow _ _⟩
  have hx : x ≠ 0 := fun h =>
    pow_ne_zero M.weight (MvPolynomial.X_ne_zero (0 : Fin 2)) (congrArg Subtype.val h)
  have hproj : M.splitting.projector (M.splitting.incl x) = 0 := by
    rw [← M.markId (M.splitting.incl x), hz, map_zero, map_zero]
    rfl
  have hzero : x = 0 := by
    have := congrArg M.splitting.proj hproj
    rw [Annular.Ordinary.Splitting.projector_apply, M.splitting.split x, M.splitting.split x,
      map_zero] at this
    exact this
  exact hx hzero

/-- The degree-zero endomorphism space of the summand is canonically `k`-linearly equivalent
to the ground field `k` via `c ↦ c • identityClass`. -/
def endDegreeZeroEquiv (M : OrdinaryProjectorMarking pkg) :
    k ≃ₗ[k] (D.Hom pkg.labelObj pkg.labelObj).Hdeg 0 0 :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton k ((D.Hom pkg.labelObj pkg.labelObj).Hdeg 0 0)
      (DGCat.PowerSummand.identityClass pkg.labelObj))
    ⟨smul_left_injective k M.identityClass_ne_zero,
     fun f => let ⟨c, hc, _⟩ := M.end_degreeZero_scalar f; ⟨c, hc.symm⟩⟩

/-- **Diagonal Proposition 7.3 test from power bounds and projector marking**:
`CohGE 0`, finiteness of `Hδ 0`, and `finrank k (Hδ 0) = 1` hold on `pkg.labelObj`
(X 4202–4222). -/
theorem diagonal_prop_7_3 (M : OrdinaryProjectorMarking pkg)
    (bound : (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).CohGE 0)
    (edge : ∀ h j : ℤ, h + j = 0 → j ≠ 0 →
      (D.Hom (pkg.cutFunctor.obj pkg.powerObj) (pkg.cutFunctor.obj pkg.powerObj)).Hdeg h j = ⊥) :
    (D.Hom pkg.labelObj pkg.labelObj).CohGE 0 ∧
      Module.Finite k ↥((D.Hom pkg.labelObj pkg.labelObj).Hδ 0) ∧
      Module.finrank k ↥((D.Hom pkg.labelObj pkg.labelObj).Hδ 0) = 1 := by
  have hEq := pkg.end_Hδ_zero_eq_Hdeg_zero edge
  have e : k ≃ₗ[k] ↥((D.Hom pkg.labelObj pkg.labelObj).Hδ 0) :=
    M.endDegreeZeroEquiv.trans (LinearEquiv.ofEq _ _ hEq.symm)
  refine ⟨pkg.end_cohGE_zero_of_power bound, Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_self]

end OrdinaryProjectorMarking

/-- **Off-diagonal Proposition 7.3 orthogonality & shifted tests** for two distinct
projector-marked summands in the same winding (X 3949–3953, 4202–4222). -/
theorem offDiagonal_prop_7_3 [CharZero k] {P₁ P₂ D : DGCat k}
    (pkg₁ : ProjectorSummandPackage P₁ D) (pkg₂ : ProjectorSummandPackage P₂ D)
    {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    {R₁ : Representation k (GL (Fin 2) k) U} {R₂ : Representation k (GL (Fin 2) k) V}
    {n m : ℕ} {s t : ℤ}
    (L₁ : Annular.Ordinary.Splitting (Annular.Ordinary.label k n s) R₁)
    (L₂ : Annular.Ordinary.Splitting (Annular.Ordinary.label k m t) R₂)
    (act : (D.Hom (pkg₁.cutFunctor.obj pkg₁.powerObj)
        (pkg₂.cutFunctor.obj pkg₂.powerObj)).Hdeg 0 0 →ₗ[k] R₁.IntertwiningMap R₂)
    (faith : Function.Injective act)
    (stack : DGCat.PowerSummand.RespectsProjectors pkg₁.toPowerSummand pkg₂.toPowerSummand
      L₁ L₂ act)
    (winding : (n : ℤ) + 2 * s = (m : ℤ) + 2 * t)
    (different : (n, s) ≠ (m, t))
    (bound : (D.Hom (pkg₁.cutFunctor.obj pkg₁.powerObj)
        (pkg₂.cutFunctor.obj pkg₂.powerObj)).CohGE 0)
    (edge : ∀ h j : ℤ, h + j = 0 → j ≠ 0 →
      (D.Hom (pkg₁.cutFunctor.obj pkg₁.powerObj)
        (pkg₂.cutFunctor.obj pkg₂.powerObj)).Hdeg h j = ⊥) :
    (D.Hom pkg₁.labelObj pkg₂.labelObj).CohGE 0 ∧
      Module.Finite k ↥((D.Hom pkg₁.labelObj pkg₂.labelObj).Hδ 0) ∧
      Module.finrank k ↥((D.Hom pkg₁.labelObj pkg₂.labelObj).Hδ 0) = 0 ∧
      (∀ i j : ℤ,
        (∀ d : ℤ, d < 0 →
          (D.evenShiftEnvelope.Hom (pkg₁.labelObj, i) (pkg₂.labelObj, j)).Hdeg d 0 = ⊥) ∧
        (i ≠ j →
          (D.evenShiftEnvelope.Hom (pkg₁.labelObj, i) (pkg₂.labelObj, j)).Hdeg 0 0 = ⊥)) := by
  have h00 : (D.Hom pkg₁.labelObj pkg₂.labelObj).Hdeg 0 0 = ⊥ :=
    DGCat.PowerSummand.degreeZero_orthogonal pkg₁.toPowerSummand pkg₂.toPowerSummand
      L₁ L₂ act faith stack winding different
  have hHδ : (D.Hom pkg₁.labelObj pkg₂.labelObj).Hδ 0 = ⊥ := by
    refine le_antisymm (iSup_le fun h => ?_) bot_le
    by_cases hh : h = 0
    · subst hh
      simpa using h00.le
    · rw [pkg₁.toPowerSummand.vanishes pkg₂.toPowerSummand h (0 - h)
        (edge h (0 - h) (by omega) (by omega))]
  have hSub : Subsingleton ↥((D.Hom pkg₁.labelObj pkg₂.labelObj).Hδ 0) :=
    Submodule.subsingleton_iff_eq_bot.2 hHδ
  refine ⟨GComplex.cohGE_iff.mpr fun h j hhj =>
      pkg₁.toPowerSummand.vanishes pkg₂.toPowerSummand h j (GComplex.cohGE_iff.mp bound h j hhj),
    inferInstance, Submodule.finrank_eq_zero.mpr hHδ,
    fun i j => pkg₁.toPowerSummand.shifted_tests pkg₂.toPowerSummand bound edge i j⟩

end ProjectorSummand

/-! ## Section 3: Homological Cut Augmentation, Extension Cones & Defect Projection -/

section HomologicalCutAndDefect

variable {k : Type} [Field k]

/-- Bundled homological cut augmentation and extension-cone package on a geometric dg
category `D`: combines a `GeometricLabelCut`, core generation, and a pretriangulated
realization satisfying `RealizesConePairs` (X 3931–3938, 4202–4222, 4294–4302). -/
structure HomologicalCutConePackage.{u, v} (D : DGCat k) where
  /-- Parallel core objects indexed by sign words. -/
  core : List Bool → D.Obj
  /-- Unshifted pure label objects indexed by highest weight and determinant twist. -/
  pure : ℕ × ℤ → D.Obj
  /-- Prescribed ordinary irreducible vector spaces. -/
  irrep : ℕ × ℤ → ModuleCat k
  /-- The parallel core family generates `D`. -/
  coresGenerate : D.Generates (Set.range core)
  /-- Normalized meridional label cut with ordinary matching action and evaluations. -/
  cut : GeometricLabelCut core pure irrep
  /-- Pretriangulated geometric perfect category. -/
  triangulated : Type u
  [catT : Category.{v} triangulated]
  [preaddT : Preadditive triangulated]
  [zeroT : HasZeroObject triangulated]
  [shiftT : HasShift triangulated ℤ]
  [addShift : ∀ m : ℤ, (shiftFunctor triangulated m).Additive]
  [pretriangT : Pretriangulated triangulated]
  /-- Geometric Yoneda realization into derived right modules of `D`. -/
  realize : triangulated ⥤ D.DerivedRightModules
  /-- Exactness input: distinguished triangles map to localized right-module cone pairs. -/
  realizesCones : RealizesConePairs realize

attribute [instance] HomologicalCutConePackage.catT HomologicalCutConePackage.preaddT
  HomologicalCutConePackage.zeroT HomologicalCutConePackage.shiftT
  HomologicalCutConePackage.addShift HomologicalCutConePackage.pretriangT

namespace HomologicalCutConePackage

variable {D : DGCat k} (pkg : HomologicalCutConePackage D)

/-- The derived cut fiber is a homological functor on the geometric pretriangulated
category in every perverse degree `n` (X 4294–4298). -/
theorem cutFiber_isHomological (n : ℤ) :
    (pkg.realize ⋙ derivedCutFiber pkg.cut.coefficient n).IsHomological :=
  geometricCut_isHomological pkg.realizesCones pkg.cut.coefficient n

/-- Forgetting the grading sends each shifted geometric simple label to its prescribed
ordinary irreducible space (X 4294–4298). -/
def labelFiberZero (s : ShiftedPureLabel) :
    (derivedCutFiber pkg.cut.coefficient 0).obj (s.module pkg.pure) ≅
      pkg.irrep (s.highestWeight, s.determinantTwist) :=
  pkg.cut.labelFiberZero s

/-- Outside perverse degree zero, every shifted geometric label has zero cut fiber. -/
theorem labelFiber_vanishes (s : ShiftedPureLabel) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((derivedCutFiber pkg.cut.coefficient n).obj (s.module pkg.pure)) :=
  pkg.cut.labelFiber_vanishes s hn

/-- Outside perverse degree zero, every even-shifted parallel power has zero cut fiber. -/
theorem powerFiber_vanishes (w : List Bool) (j : ℤ) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((derivedCutFiber pkg.cut.coefficient n).obj
      (D.shiftedRepresentable (pkg.core w) j)) :=
  (ofModule_perverse_isZero (ModuleCat.of k (pkg.cut.matching.space (pkg.cut.power w))) hn).of_iso
    (pkg.cut.powerFiber w j n)

/-- Core-level zero representability criterion: an object of `D` represents zero in
`D.DerivedRightModules` iff every parallel core has acyclic Hom into it (X 3931–3933, 4219). -/
theorem represents_zero_iff_cores (a : D.Obj) :
    Limits.IsZero (D.derivedRepresentable a) ↔
      ∀ w : List Bool, (D.Hom (pkg.core w) a).Acyclic := by
  rw [represents_zero_iff pkg.coresGenerate a]
  exact ⟨fun h w => h (pkg.core w) ⟨w, rfl⟩, fun h s ⟨w, hw⟩ => hw ▸ h w⟩

/-- Core-level extension-cone representability criterion: `b` represents the cone of an
arbitrary derived arrow `e` out of a representable iff there is a universal cycle tested on
all parallel cores (X 3982–3996, 4214–4222). -/
theorem represents_extension_iff_cores {a : D.Obj} {M : D.RightModule}
    (e : D.derivedRepresentable a ⟶ D.rightModuleQuasiIso.Q.obj M) (b : D.Obj) :
    Nonempty (D.derivedRepresentable b ≅
      D.rightModuleQuasiIso.Q.obj (RightModule.cone (extensionMap e))) ↔
      ∃ x : DGCat.ModuleCycle (RightModule.cone (extensionMap e)) b, ∀ w : List Bool,
        (((RightModule.cone (extensionMap e)).fromCycle b x).app (pkg.core w)).QuasiIso := by
  rw [represents_extension_iff e pkg.coresGenerate b]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, fun w => hx (pkg.core w) ⟨w, rfl⟩⟩,
    fun ⟨x, hx⟩ => ⟨x, fun s ⟨w, hw⟩ => hw ▸ hx w⟩⟩

/-- Every derived extension arrow `e` lifts to a strict module map whose cone pair is exact
under `cutBarFiber pkg.cut.coefficient n` in every perverse degree `n` (X 3982–3996, 4294–4298). -/
theorem extension_cone_exact_on_cutBar {a : D.Obj} {M : D.RightModule}
    (e : D.derivedRepresentable a ⟶ D.rightModuleQuasiIso.Q.obj M) (n : ℤ) :
    D.rightModuleQuasiIso.Q.map (extensionMap e) = e ∧
      Function.Exact ((cutBarFiber pkg.cut.coefficient n).map (extensionMap e))
        ((cutBarFiber pkg.cut.coefficient n).map (moduleConeInclusion (extensionMap e))) :=
  ⟨extensionMap_localizes e, cutBar_exact (extensionMap e) pkg.cut.coefficient n⟩

/-- Any two cycle lifts of the same derived arrow yield isomorphic localized cones preserving
`moduleConeInclusion` (X 4214–4222). -/
theorem extension_cone_canonical {a : D.Obj} {M : D.RightModule}
    (x y : DGCat.ModuleCycle M a)
    (h : D.rightModuleQuasiIso.Q.map (M.fromCycle a x) =
      D.rightModuleQuasiIso.Q.map (M.fromCycle a y)) :
    ∃ i : D.rightModuleQuasiIso.Q.obj (RightModule.cone (M.fromCycle a x)) ≅
        D.rightModuleQuasiIso.Q.obj (RightModule.cone (M.fromCycle a y)),
      D.rightModuleQuasiIso.Q.map (moduleConeInclusion (M.fromCycle a x)) ≫ i.hom =
        D.rightModuleQuasiIso.Q.map (moduleConeInclusion (M.fromCycle a y)) :=
  coneIso_of_equal_arrows x y h

/-- Direct bridge from Section 1 (`CrossingConePairPackage`) into the cut fiber of `pkg`:
any single crossing placed in `D` maps to an exact 2-step sequence under
`derivedCutFiber pkg.cut.coefficient n` in every perverse degree `n`. -/
theorem crossing_exact_on_cutFiber {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {P : Pigments R} {B : Type} (cross : CrossingConePairPackage P k B D) (n : ℤ) :
    let F := derivedCutFiber pkg.cut.coefficient n
    let Q := D.rightModuleQuasiIso.Q
    (mk₂ (F.map (Q.map (yonedaArrow (C := D) cross.saddleArrow cross.saddleArrow_closed
        cross.saddleArrow_deg)))
      (F.map (Q.map (yonedaArrow (C := D) cross.orientedToCrossingIncl
        cross.orientedToCrossingIncl_closed cross.orientedToCrossingIncl_deg)))).Exact :=
  cross.crossingConePair_exact_on_cutFiber pkg.cut.coefficient n

end HomologicalCutConePackage

/-- Monoidal realization projection bridge: packages a strong monoidal functor `L : C ⥤ D`
with a right adjoint `R : D ⥤ C`, exposing the projection formula, defect isomorphism,
and unit adjunction identity (X 3890–3896, 4328–4343, 4923–4926). -/
structure MonoidalDefectProjectionBridge.{v, w, u, u'}
    (C : Type u) (D : Type u') [Category.{v} C] [Category.{w} D]
    [MonoidalCategory C] [MonoidalCategory D] where
  /-- Strong monoidal realization functor. -/
  L : C ⥤ D
  [monoidalL : L.Monoidal]
  /-- Right adjoint of the realization functor. -/
  R : D ⥤ C
  /-- Adjunction `L ⊣ R`. -/
  adj : L ⊣ R

attribute [instance] MonoidalDefectProjectionBridge.monoidalL

namespace MonoidalDefectProjectionBridge

universe v w u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{w} D]
  [MonoidalCategory C] [MonoidalCategory D]
  (B : MonoidalDefectProjectionBridge C D)

/-- Transport of an exact pairing along the strong monoidal realization `L` (X 4328–4332). -/
@[instance_reducible]
def exactPairingImage (X Y : C) [ExactPairing X Y] : ExactPairing (B.L.obj X) (B.L.obj Y) :=
  imageExactPairing B.L X Y

/-- The natural projection formula `R(- ⊗ L(X)) ≅ R(-) ⊗ X` for every left-dualizable `X`
(X 4330–4332). -/
def projectionIso (X : C) [HasLeftDual X] :
    tensorRight (B.L.obj X) ⋙ B.R ≅ B.R ⋙ tensorRight X :=
  realizationProjection B.adj X

/-- Evaluation at the tensor unit identifies `R(L(X)) ≅ R(1_D) ⊗ X` (X 3894–3896). -/
def defectIso (X : C) [HasLeftDual X] :
    B.R.obj (B.L.obj X) ≅ B.R.obj (𝟙_ D) ⊗ X :=
  realizationDefectIso B.adj X

/-- The unit morphism `1_C ⟶ R(1_D)` into the defect object (X 3896, 4923–4926). -/
def defectUnit : 𝟙_ C ⟶ B.R.obj (𝟙_ D) :=
  realizationDefectUnit B.adj

/-- After identifying `L(1_C) ≅ 1_D`, the adjoint of the defect unit is `id (1_D)`
(X 4342–4343, 4923–4926). -/
theorem defectUnit_adjoint_eq_id :
    Functor.LaxMonoidal.ε B.L ≫
      (B.adj.homEquiv (𝟙_ C) (𝟙_ D)).symm B.defectUnit = 𝟙 (𝟙_ D) :=
  realizationDefectUnit_adjoint B.adj

/-- Naturality of the projection formula isomorphism in the `D`-argument (X 4330–4332). -/
theorem projectionIso_naturality (X : C) [HasLeftDual X] {Y Z : D} (f : Y ⟶ Z) :
    B.R.map (f ▷ B.L.obj X) ≫ (B.projectionIso X).hom.app Z =
      (B.projectionIso X).hom.app Y ≫ (B.R.map f ▷ X) :=
  (B.projectionIso X).hom.naturality f

end MonoidalDefectProjectionBridge

/-- On any `AnnularTheory k`, core generation makes zero representability testable strictly on
the parallel core family (X 1742–1816, 3931–3933). -/
theorem annularTheory_represents_zero_iff (T : AnnularTheory k) (a : T.Ann.Obj) :
    Limits.IsZero (T.Ann.derivedRepresentable a) ↔
      ∀ w : List Bool, (T.Ann.Hom (T.core w) a).Acyclic := by
  rw [represents_zero_iff T.cores_generate a]
  exact ⟨fun h w => h (T.core w) ⟨w, rfl⟩, fun h s ⟨w, hw⟩ => hw ▸ h w⟩

/-- On any `AnnularTheory k`, extension-cone representability is testable strictly on the
parallel core family (X 1742–1816, 3982–3996, 4214–4222). -/
theorem annularTheory_represents_extension_iff (T : AnnularTheory k) {a : T.Ann.Obj}
    {M : T.Ann.RightModule}
    (e : T.Ann.derivedRepresentable a ⟶ T.Ann.rightModuleQuasiIso.Q.obj M) (b : T.Ann.Obj) :
    Nonempty (T.Ann.derivedRepresentable b ≅
      T.Ann.rightModuleQuasiIso.Q.obj (RightModule.cone (extensionMap e))) ↔
      ∃ x : DGCat.ModuleCycle (RightModule.cone (extensionMap e)) b, ∀ w : List Bool,
        (((RightModule.cone (extensionMap e)).fromCycle b x).app (T.core w)).QuasiIso := by
  rw [represents_extension_iff e T.cores_generate b]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, fun w => hx (T.core w) ⟨w, rfl⟩⟩,
    fun ⟨x, hx⟩ => ⟨x, fun s ⟨w, hw⟩ => hw ▸ hx w⟩⟩

/-- Combined heart, defect-projection, wire-jet, and purity summary extracted from any
`AnnularTheory k` (X 4202–4293, 4330–4470, 4915–4926). -/
theorem annularTheory_heart_and_defect_summary (T : AnnularTheory k) :
    T.realization.CofiberBound ∧
      Annular.DetectsWireJet T.reconstruction.nu.hom ∧
      T.realization.InvariantsVanish ∧
      (∀ a : ShiftedPureLabel, Simple (T.heartPure a)) ∧
      (∀ X : T.heart.Obj, Simple X → ∃ a, Nonempty (X ≅ T.heartPure a)) ∧
      (∀ X : T.heart.Obj, LabelFiltration T.heartPure X) ∧
      (∀ a b : ℕ × ℤ, a ≠ b → (T.Ann.Hom (T.pure a) (T.pure b)).Hδ 0 = ⊥) ∧
      (∀ (X : T.realization.coordinates.Compact)
        (f : T.realization.L.obj X ⟶
          T.realization.L.obj ⟨T.realization.coordinates.unit, T.realization.unit_compact⟩),
        T.projection.compare.hom.app
          (Opposite.op X, ⟨T.realization.coordinates.unit, T.realization.unit_compact⟩) f ≫
            T.projection.tensorUnitIso.hom =
          T.realization.adjunctionOnUnit.hom.app (Opposite.op X)
            (f ≫ T.realization.unitIso.hom)) :=
  ⟨T.thm_7_1_cofib, T.detectsWireJet, T.thm_7_1_invariants, T.heartPureSimple,
    T.heartSimpleCovered, T.heartLabelFiltration, fun _ _ hab => T.hom_pure_eq_bot hab,
    T.projection.compareUnit⟩

/-- In characteristic zero, every `AnnularTheory k` additionally has vanishing positive
rational cohomology for `PGL₂[[u]]` (Lemma 7.9, X 4830–4913). -/
theorem annularTheory_charZero_arc_cohomology [CharZero k] (T : AnnularTheory k) :
    ArcGroup.PositiveCohomologyVanishes k (ArcGroup.PGL2Arc k) :=
  T.lemma_7_9

end HomologicalCutAndDefect

/-! ## Section 4: Four-Holed Cut-Complex Unit-Class Zigzag & Secondary Differential -/

section UnitClassZigzagBridge

/-- Support predicate for chains lying inside the truncated four-holed cut-complex window
`s ∈ {1100, 1101, 1110, 1111}`, `|r| ≤ 2` (X 3947–3953, 4030–4046). -/
def CutWindowSupported {R : Type} [CommRing R] (w : Gen →₀ R) : Prop :=
  ∀ g, w g ≠ 0 → g ∈ gens

private theorem cutWindowSupported_zero {R : Type} [CommRing R] :
    CutWindowSupported (0 : Gen →₀ R) := by
  intro g hg
  exact (hg rfl).elim

private theorem cutWindowSupported_neg {R : Type} [CommRing R] {w : Gen →₀ R}
    (hw : CutWindowSupported w) : CutWindowSupported (-w) := by
  intro g hg
  exact hw g (neg_ne_zero.mp (by simpa using hg))

private theorem cutWindowSupported_sub {R : Type} [CommRing R] {u v : Gen →₀ R}
    (hu : CutWindowSupported u) (hv : CutWindowSupported v) : CutWindowSupported (u - v) := by
  intro g hg
  by_cases h : u g = 0
  · apply hv g
    intro hvg
    apply hg
    simp [h, hvg]
  · exact hu g h

private theorem cutWindowSupported_chain {R : Type} [CommRing R] (L : List (ℤ × Gen))
    (hL : ∀ t ∈ L, t.2 ∈ gens) : CutWindowSupported (chain R L) := by
  induction L with
  | nil =>
    simpa [chain] using cutWindowSupported_zero (R := R)
  | cons t L ih =>
    intro g hg
    rw [chain_cons, Finsupp.add_apply] at hg
    by_cases h1 : Finsupp.single t.2 (t.1 : R) g = 0
    · rw [h1, zero_add] at hg
      exact ih (fun s hs => hL s (List.mem_cons_of_mem t hs)) g hg
    · have hEq : g = t.2 := by
        by_contra hne
        exact h1 (Finsupp.single_eq_of_ne hne)
      exact hEq ▸ hL t (List.mem_cons_self ..)

private theorem mem_gens_of_bounds {s ρ S : ℕ} (hs : s < 4) (hρ : ρ < 81)
    (hr : ((List.range 4).map (digit ρ)).sum ≤ 2) (hS : S < 64) :
    (81 * s + ρ, S) ∈ gens := by
  simp only [gens, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
    decide_eq_true_eq]
  exact ⟨s, hs, ρ, ⟨hρ, hr⟩, S, hS, rfl⟩

/-- The unit class `u = X_{F₀} - X_{B₁}` lies in the truncated window. -/
theorem unitClass_supported (R : Type) [CommRing R] : CutWindowSupported (unitClass R) := by
  apply cutWindowSupported_chain unitTerms
  intro t ht
  simp only [unitTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact mem_gens_of_bounds (s := 0) (ρ := 0) (S := 2 ^ 0) (by decide) (by decide) (by decide)
      (by decide)
  · exact mem_gens_of_bounds (s := 0) (ρ := 0) (S := 2 ^ 4) (by decide) (by decide) (by decide)
      (by decide)

/-- The first-page homotopy `v = [1101; V0] + [1110; V1]` lies in the truncated window. -/
theorem homotopy_supported (R : Type) [CommRing R] : CutWindowSupported (homotopy R) := by
  apply cutWindowSupported_chain homotopyTerms
  intro t ht
  simp only [homotopyTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact mem_gens_of_bounds (s := 1) (ρ := 1) (S := 0) (by decide) (by decide) (by decide)
      (by decide)
  · exact mem_gens_of_bounds (s := 2) (ρ := 3) (S := 0) (by decide) (by decide) (by decide)
      (by decide)

/-- The secondary class `θ = [1111; V1] - [1111; V0]` lies in the truncated window. -/
theorem theta_supported (R : Type) [CommRing R] : CutWindowSupported (theta R) := by
  apply cutWindowSupported_chain thetaTerms
  intro t ht
  simp only [thetaTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact mem_gens_of_bounds (s := 3) (ρ := 3) (S := 0) (by decide) (by decide) (by decide)
      (by decide)
  · exact mem_gens_of_bounds (s := 3) (ρ := 1) (S := 0) (by decide) (by decide) (by decide)
      (by decide)

/-- `(D + ∂)² = 0` on every chain supported in the truncated four-holed cut-complex window,
over any commutative ring `R` (X 4030–4046). -/
theorem total_sq_zero_on_window {R : Type} [CommRing R] (w : Gen →₀ R)
    (hw : CutWindowSupported w) : total R (total R w) = 0 := by
  have hsum : w = ∑ g ∈ w.support, Finsupp.single g (w g) := (Finsupp.sum_single w).symm
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  exact total_total (hw g (Finsupp.mem_support_iff.mp hg)) (w g)

/-- Over any nontrivial commutative ring, the secondary class `θ` is nonzero. -/
theorem theta_ne_zero (R : Type) [CommRing R] [Nontrivial R] : theta R ≠ 0 := by
  intro h
  have hne := theta_notMem (R := R) 0 0 cutWindowSupported_zero cutWindowSupported_zero (map_zero _)
  rw [map_zero, map_zero, add_zero] at hne
  exact hne h.symm

/-- **Homotopy-independence of the `E₂` secondary differential `d₂ u = -θ`**:
for ANY window-supported first-page homotopy `v'` witnessing `D u + ∂ v' = 0`, the class `D v'`
cannot lie in `im ∂ + D(ker ∂)` over any nontrivial commutative ring `R`. In particular, no
window-supported `v'` can make `D v' = 0` (X 3947–3953, 4030–4046). -/
theorem homotopy_independent_d2_obstruction {R : Type} [CommRing R] [Nontrivial R]
    (v' : Gen →₀ R) (hv' : CutWindowSupported v')
    (hfirst : cube R (unitClass R) + del R v' = 0)
    (a w : Gen →₀ R) (ha : CutWindowSupported a) (hw : CutWindowSupported w)
    (hdel : del R w = 0) :
    cube R v' ≠ del R a + cube R w := by
  intro hEq
  have hdel_diff : del R (v' - homotopy R) = 0 := by
    rw [map_sub, sub_eq_zero]
    have h1 : del R v' = -cube R (unitClass R) := eq_neg_of_add_eq_zero_right hfirst
    have h2 : del R (homotopy R) = -cube R (unitClass R) :=
      eq_neg_of_add_eq_zero_right (cube_unitClass_add_del_homotopy (R := R))
    exact h1.trans h2.symm
  have htheta : del R (-a) + cube R ((v' - homotopy R) - w) = theta R := by
    rw [map_neg, map_sub, map_sub, hEq, cube_homotopy (R := R)]
    abel
  have hker : del R ((v' - homotopy R) - w) = 0 := by
    rw [map_sub, hdel_diff, hdel, sub_zero]
  exact theta_notMem (-a) ((v' - homotopy R) - w) (cutWindowSupported_neg ha)
    (cutWindowSupported_sub (cutWindowSupported_sub hv' (homotopy_supported R)) hw)
    hker htheta

/-- Corollary: no window-supported lift `v'` of the unit class `u` can simultaneously satisfy
`D u + ∂ v' = 0` and `D v' = 0` over any nontrivial commutative ring `R`. -/
theorem no_window_lift_kills_d2 {R : Type} [CommRing R] [Nontrivial R]
    (v' : Gen →₀ R) (hv' : CutWindowSupported v')
    (hfirst : cube R (unitClass R) + del R v' = 0) :
    cube R v' ≠ 0 := by
  intro hzero
  have hne := homotopy_independent_d2_obstruction v' hv' hfirst 0 0
    cutWindowSupported_zero cutWindowSupported_zero (map_zero _)
  rw [map_zero, map_zero, add_zero] at hne
  exact hne hzero

/-- **Four-holed cut-complex unit-class zigzag & secondary differential bridge**
(Prop X:7.2(2), X 3947–3953, 4030–4046): over every nontrivial commutative ring `R`,
1. `(D + ∂)² = 0` on the entire truncated window,
2. `∂ u = 0`, `D u + ∂ v = 0`, `D v = -θ`, and `(D + ∂)(u + v) = -θ`,
3. `(D + ∂) θ = 0`, `∂ θ = 0`, and `θ ≠ 0`,
4. `θ ∉ im ∂ + D(ker ∂)` in the window, and the secondary differential obstruction is
   independent of the choice of window-supported first-page homotopy `v'`,
5. `∂` is injective on all-`1` resolution-degree-one chains at states `1101` and `1110`. -/
theorem unitClass_zigzag_obstruction_bridge (R : Type) [CommRing R] [Nontrivial R] :
    (∀ w : Gen →₀ R, CutWindowSupported w → total R (total R w) = 0) ∧
      del R (unitClass R) = 0 ∧
      cube R (unitClass R) + del R (homotopy R) = 0 ∧
      cube R (homotopy R) = -theta R ∧
      total R (unitClass R + homotopy R) = -theta R ∧
      total R (theta R) = 0 ∧
      del R (theta R) = 0 ∧
      theta R ≠ 0 ∧
      (∀ a w : Gen →₀ R, CutWindowSupported a → CutWindowSupported w → del R w = 0 →
        del R a + cube R w ≠ theta R) ∧
      (∀ v' : Gen →₀ R, CutWindowSupported v' → cube R (unitClass R) + del R v' = 0 →
        cube R v' ≠ 0) ∧
      (∀ c : Fin 4 → R, del R (onesChain 1 c) = 0 → c = 0) ∧
      (∀ c : Fin 4 → R, del R (onesChain 2 c) = 0 → c = 0) :=
  ⟨total_sq_zero_on_window, del_unitClass, cube_unitClass_add_del_homotopy, cube_homotopy,
    unitClass_zigzag, theta_cycle, del_theta, theta_ne_zero R,
    fun a w ha hw hdel => theta_notMem a w ha hw hdel,
    no_window_lift_kills_d2, del_injective_1101, del_injective_1110⟩

/-- Matching the concrete four-holed cut-complex zigzag over the base field `k` of an
`AnnularTheory k` with the theory's `δ ≥ 0` bound and off-diagonal pure-label `Hδ 0 = ⊥`
vanishing (Prop X:7.2(2) & Prop X:7.3). -/
theorem unitClass_zigzag_annularTheory_witness {k : Type} [Field k] (T : AnnularTheory k) :
    (total k (unitClass k + homotopy k) = -theta k ∧ total k (theta k) = 0 ∧ theta k ≠ 0) ∧
      (∀ a w : Gen →₀ k, CutWindowSupported a → CutWindowSupported w → del k w = 0 →
        del k a + cube k w ≠ theta k) ∧
      (∀ P Q : List Bool, (T.Ann.Hom (T.core P) (T.core Q)).CohGE 0) ∧
      (∀ a b : ℕ × ℤ, a ≠ b → (T.Ann.Hom (T.pure a) (T.pure b)).Hδ 0 = ⊥) :=
  ⟨⟨unitClass_zigzag, theta_cycle, theta_ne_zero k⟩,
    fun a w ha hw hdel => theta_notMem a w ha hw hdel,
    T.hom_delta, fun _ _ hab => T.hom_pure_eq_bot hab⟩

end UnitClassZigzagBridge

/-! ## Section 5: Master Geometric Foundation #5 Assembly -/

section MasterAssembly

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [CharZero k]
  [Algebra k R] {P : Pigments R} {B : Type}

/-- **Master Geometric Foundation #5 Assembly** (X 1748–1775, 3868–3896, 3931–4046, 4202–4222,
4294–4353, 4915–4929; F 1272–1283, 2587–2601): unifies in a single theorem:
1. single-crossing trace additivity `[crossing] = [oriented] - [unoriented]` and cut-fiber
   exactness of the placed single-crossing cone pair (`CrossingConePairPackage`),
2. tilting retract quasi-isomorphism and diagonal Proposition 7.3 (`CohGE 0`, `Finite`,
   `finrank = 1`) from power bounds and ordinary projector marking (`ProjectorSummandPackage`,
   `OrdinaryProjectorMarking`),
3. homologicality of `derivedCutFiber` and core-level extension-cone representability
   (`HomologicalCutConePackage`),
4. the nontrivial, homotopy-independent secondary differential zigzag `d₂ u = -θ` in the
   four-holed cut complex over `k` (`unitClass_zigzag_obstruction_bridge`). -/
theorem perfect_annular_cone_foundation_assembly
    {D P₀ : DGCat k}
    (cutPkg : HomologicalCutConePackage D)
    (crossPkg : CrossingConePairPackage P k B D)
    (summandPkg : ProjectorSummandPackage P₀ D)
    (marking : OrdinaryProjectorMarking summandPkg)
    (powerBound : (D.Hom (summandPkg.cutFunctor.obj summandPkg.powerObj)
      (summandPkg.cutFunctor.obj summandPkg.powerObj)).CohGE 0)
    (powerEdge : ∀ h j : ℤ, h + j = 0 → j ≠ 0 →
      (D.Hom (summandPkg.cutFunctor.obj summandPkg.powerObj)
        (summandPkg.cutFunctor.obj summandPkg.powerObj)).Hdeg h j = ⊥) :
    (Trace.identityClass crossPkg.crossingObj =
        Trace.identityClass crossPkg.orientedObj - Trace.identityClass crossPkg.unorientedObj) ∧
      (∀ n : ℤ,
        let F := derivedCutFiber cutPkg.cut.coefficient n
        let Q := D.rightModuleQuasiIso.Q
        (mk₂ (F.map (Q.map (yonedaArrow (C := D) crossPkg.saddleArrow crossPkg.saddleArrow_closed
            crossPkg.saddleArrow_deg)))
          (F.map (Q.map (yonedaArrow (C := D) crossPkg.orientedToCrossingIncl
            crossPkg.orientedToCrossingIncl_closed crossPkg.orientedToCrossingIncl_deg)))).Exact) ∧
      (summandEvaluation summandPkg.evalAlpha summandPkg.evalBeta).QuasiIso ∧
      ((D.Hom summandPkg.labelObj summandPkg.labelObj).CohGE 0 ∧
        Module.Finite k ↥((D.Hom summandPkg.labelObj summandPkg.labelObj).Hδ 0) ∧
        Module.finrank k ↥((D.Hom summandPkg.labelObj summandPkg.labelObj).Hδ 0) = 1) ∧
      (∀ n : ℤ, (cutPkg.realize ⋙ derivedCutFiber cutPkg.cut.coefficient n).IsHomological) ∧
      (total k (unitClass k + homotopy k) = -theta k ∧ theta k ≠ 0 ∧
        ∀ v' : Gen →₀ k, CutWindowSupported v' → cube k (unitClass k) + del k v' = 0 →
          cube k v' ≠ 0) :=
  ⟨crossPkg.crossing_trace_additivity,
    fun n => cutPkg.crossing_exact_on_cutFiber crossPkg n,
    summandPkg.tiltingEvaluation_quasiIso,
    marking.diagonal_prop_7_3 powerBound powerEdge,
    cutPkg.cutFiber_isHomological,
    ⟨unitClass_zigzag, theta_ne_zero k, no_window_lift_kills_d2⟩⟩

end MasterAssembly

end ExoticS4.Paper.Heart.PerfectAnnularConeAssembly

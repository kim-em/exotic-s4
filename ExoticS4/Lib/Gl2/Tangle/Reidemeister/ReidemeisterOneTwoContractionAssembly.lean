/-
Unified pure-library assembly for Reidemeister I & II contractions, four-term cube models,
concrete foams, antiparallel/parallel R2 maps, and bare-circle R1 curl coefficients
(Paper F, l.1272–1283; ETW Lemmas 2.30–2.31, 3.18).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Resolution
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoFoams
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Contraction
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoRelations
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ParallelMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoParallel
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTerm
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTermSwap
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.CurlMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.OneCoefficients

/-!
# Unified Reidemeister I & II Contraction Assembly

This pure-library assembly bridges all 12 Reidemeister I & II leaf modules of
`ExoticS4/Lib/Gl2/Tangle/Reidemeister/` into four interlocking packages and a top-level master
assembly:

1. **Section 1 — Local R1/R2 Diagrams, Resolutions, Concrete Foams & Diamond Contraction**
   (`Basic`, `Resolution`, `TwoFoams`, `Contraction`):
   Establishes the 3-cycle combinatorics of `bigonPerm`, boundary-preserving state encodings and
   exact admissible-state cardinalities (`4, 8, 4, 4`) for all four `Web.bigonResolution s t`
   webs, the encoded-state matrix calculus of `beta`, `gamma`, `edgeA`, `edgeC`, the abstract
   `StrongDeformationRetract` (SDR) interface with all five side-condition axioms
   (`i ≫ p = 𝟙`, `p ≫ i = d ≫ h + h ≫ d + 𝟙`, `h ≫ h = 0`, `h ≫ p = 0`, `i ≫ h = 0`) and
   additive-functor preservation, the proof that every `Cx.RIIDiamond` contraction is an SDR,
   and the complementary orthogonal-idempotent decomposition of the middle-vertex neck-cutting
   identity.
2. **Section 2 — Antiparallel & Parallel R2 Chain Maps and Relations**
   (`TwoMaps`, `TwoRelations`, `ParallelMaps`, `TwoParallel`):
   Upgrades `antiparallelProjection` and `antiparallelInclusion` to a full
   `StrongDeformationRetract` matching the `FourCube` + `RIIDiamond` contraction on the nose,
   proves the nilpotent matching-correction algebra and orthogonal idempotent splittings on
   `resolution true false 0`, establishes the full SDR structure for `Parallel.projection` and
   `Parallel.inclusion`, proves the complete antiparallel-to-parallel signed-transpose duality
   across all four edges, both cap/cup foams, all chain-map entries, and both contracting
   homotopies, and constructs the canonical equivalence `antiCx ≃ parallelCx` factoring strictly
   through `Cx.single swapArcs 0`.
3. **Section 3 — Four-Term & Four-Term Swap Cube Models Package**
   (`FourTerm`, `FourTermSwap`):
   Establishes the 4-edge / 12-zero classification of two-crossing cubes, constructs the
   involutive middle-vertex swap isomorphism `diamondSwapIso` intertwining `FourCube.extractIso`
   and `FourCubeSwap.extractIso`, proves full functoriality of `Cx.singleMap` and `Cx.singleIso`,
   and builds dual-branch universal SDR constructors (`contractFirstMiddle` /
   `contractSecondMiddle`) that recover both antiparallel and parallel R2 contractions on the nose.
4. **Section 4 — Reidemeister I Curl Maps & Bare-Circle Coefficients Package**
   (`Basic`, `CurlMaps` / `One`, `OneCoefficients`):
   Proves the full five-axiom `StrongDeformationRetract` structure for both `posCurl` and
   `negCurl` (using the sphere relation `circleCup_cap` for the side conditions), establishes
   orthogonal-idempotent splittings on `curlCircle`, proves complete 2×4 bare-circle matrix
   evaluations and transpose duality for all four maps (`positiveInsertion`, `positiveRemoval`,
   `negativeInsertion`, `negativeRemoval`), derives antisymmetry and unit-trace identities for
   ETW's singleton factor `Pigments.singletonFactor`, and exhibits the monochromatic/bichromatic
   state-support dichotomy between curl saddles and decorated survivor maps.
5. **Section 5 — Combined Reidemeister I & II Contraction Assembly**:
   Combines all four packages into `ReidemeisterOneTwoContractionMaster`, proves cross-package
   coherence theorems, and states the combined theorem and functorial invariance under arbitrary
   additive functors.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Reidemeister.ReidemeisterOneTwoContractionAssembly

open Equiv CategoryTheory
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.FoamCat
open scoped Web

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Local R1/R2 Diagrams, Resolutions, Concrete Foams & Diamond Contraction -/

section AbstractSDR

variable {A : Type*} [Category A] [Preadditive A]

/-- A strong deformation retract (SDR) in `Cx A`: a homotopy equivalence `K ≃ L` whose
backward-then-forward composite is strictly `𝟙 L`, equipped with an explicit contracting homotopy
`h` satisfying all three Eilenberg–Zilber side conditions (`h² = 0`, `h ≫ p = 0`, `i ≫ h = 0`). -/
structure StrongDeformationRetract (K L : Cx A) where
  /-- The underlying chain-homotopy equivalence `K ≃ L`. -/
  equiv : Cx.HEquiv K L
  /-- Strict retraction on `L`: `inv ≫ hom = 𝟙 L`. -/
  retract : equiv.inv ≫ equiv.hom = 𝟙 L
  /-- Explicit contracting homotopy witnessing `hom ≫ inv ~ 𝟙 K`. -/
  homotopy : Cx.Homotopy (equiv.hom ≫ equiv.inv) (𝟙 K)
  /-- Side condition 1: the contracting homotopy squares to zero. -/
  homotopy_sq : homotopy.h ≫ homotopy.h = 0
  /-- Side condition 2: the contracting homotopy annihilates the projection. -/
  homotopy_hom : homotopy.h ≫ equiv.hom.f = 0
  /-- Side condition 3: the inclusion annihilates the contracting homotopy. -/
  inv_homotopy : equiv.inv.f ≫ homotopy.h = 0

namespace StrongDeformationRetract

/-- The chain projector `hom ≫ inv` of an SDR is strictly idempotent. -/
theorem projector_idempotent {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    (sdr.equiv.hom ≫ sdr.equiv.inv) ≫ (sdr.equiv.hom ≫ sdr.equiv.inv) =
      sdr.equiv.hom ≫ sdr.equiv.inv := by
  calc
    (sdr.equiv.hom ≫ sdr.equiv.inv) ≫ (sdr.equiv.hom ≫ sdr.equiv.inv)
        = sdr.equiv.hom ≫ (sdr.equiv.inv ≫ sdr.equiv.hom) ≫ sdr.equiv.inv := by
          simp only [Category.assoc]
    _ = sdr.equiv.hom ≫ 𝟙 L ≫ sdr.equiv.inv := by rw [sdr.retract]
    _ = sdr.equiv.hom ≫ sdr.equiv.inv := by rw [Category.id_comp]

/-- Strict von Neumann regularity for the projection `hom` of an SDR. -/
theorem vonNeumann_hom {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    sdr.equiv.hom ≫ sdr.equiv.inv ≫ sdr.equiv.hom = sdr.equiv.hom := by
  rw [sdr.retract, Category.comp_id]

/-- Strict von Neumann regularity for the inclusion `inv` of an SDR. -/
theorem vonNeumann_inv {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    sdr.equiv.inv ≫ sdr.equiv.hom ≫ sdr.equiv.inv = sdr.equiv.inv := by
  rw [← Category.assoc, sdr.retract, Category.id_comp]

/-- The contracting homotopy commutes with the complementary idempotent `𝟙 K - hom ≫ inv`
by annihilating `hom ≫ inv` on both sides. -/
theorem homotopy_comp_projector {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    sdr.homotopy.h ≫ (sdr.equiv.hom ≫ sdr.equiv.inv).f = 0 := by
  rw [Cx.comp_f, ← Category.assoc, sdr.homotopy_hom, Limits.zero_comp]

/-- The projector `hom ≫ inv` annihilates the contracting homotopy on the left. -/
theorem projector_comp_homotopy {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    (sdr.equiv.hom ≫ sdr.equiv.inv).f ≫ sdr.homotopy.h = 0 := by
  rw [Cx.comp_f, Category.assoc, sdr.inv_homotopy, Limits.comp_zero]

/-- In any SDR, `h ≫ d ≫ h = -h` (the contracting homotopy is a negative generalized inverse
of the differential). -/
theorem homotopy_d_homotopy {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    sdr.homotopy.h ≫ K.d ≫ sdr.homotopy.h = -sdr.homotopy.h := by
  have h2 := congrArg (fun m => sdr.homotopy.h ≫ m) sdr.homotopy.eq
  simp only [Preadditive.comp_add, sdr.homotopy_comp_projector, Cx.id_f, Category.comp_id] at h2
  rw [← Category.assoc sdr.homotopy.h sdr.homotopy.h, sdr.homotopy_sq, Limits.zero_comp,
    add_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

/-- Every chain isomorphism is canonically a strong deformation retract with zero homotopy. -/
def ofIso {K L : Cx A} (e : K ≅ L) : StrongDeformationRetract K L where
  equiv := Cx.HEquiv.ofIso e
  retract := e.inv_hom_id
  homotopy :=
    { h := 0
      deg := IsHomog.zero
      eq := by
        rw [Limits.comp_zero, Limits.zero_comp, zero_add, zero_add]
        exact congrArg Cx.Hom.f e.hom_inv_id }
  homotopy_sq := Limits.zero_comp
  homotopy_hom := Limits.zero_comp
  inv_homotopy := Limits.comp_zero

/-- Post-composing an SDR with a chain isomorphism `L ≅ L'` preserves all five SDR axioms. -/
def compIso {K L L' : Cx A} (sdr : StrongDeformationRetract K L) (e : L ≅ L') :
    StrongDeformationRetract K L' where
  equiv := sdr.equiv.trans (Cx.HEquiv.ofIso e)
  retract := by
    change (e.inv ≫ sdr.equiv.inv) ≫ (sdr.equiv.hom ≫ e.hom) = 𝟙 L'
    rw [Category.assoc, ← Category.assoc sdr.equiv.inv, sdr.retract, Category.id_comp,
      e.inv_hom_id]
  homotopy :=
    { h := sdr.homotopy.h
      deg := sdr.homotopy.deg
      eq := by
        have hcomp : (sdr.equiv.hom ≫ e.hom) ≫ (e.inv ≫ sdr.equiv.inv) =
            sdr.equiv.hom ≫ sdr.equiv.inv := by
          rw [Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
        simpa only [Cx.HEquiv.trans, Cx.HEquiv.ofIso, hcomp] using sdr.homotopy.eq }
  homotopy_sq := sdr.homotopy_sq
  homotopy_hom := by
    change sdr.homotopy.h ≫ (sdr.equiv.hom.f ≫ e.hom.f) = 0
    rw [← Category.assoc, sdr.homotopy_hom, Limits.zero_comp]
  inv_homotopy := by
    change (e.inv.f ≫ sdr.equiv.inv.f) ≫ sdr.homotopy.h = 0
    rw [Category.assoc, sdr.inv_homotopy, Limits.comp_zero]

/-- Pre-composing an SDR with a chain isomorphism `K' ≅ K` transports the homotopy by conjugation
and preserves all five SDR axioms. -/
def isoComp {K' K L : Cx A} (e : K' ≅ K) (sdr : StrongDeformationRetract K L) :
    StrongDeformationRetract K' L where
  equiv := (Cx.HEquiv.ofIso e).trans sdr.equiv
  retract := by
    change (sdr.equiv.inv ≫ e.inv) ≫ (e.hom ≫ sdr.equiv.hom) = 𝟙 L
    rw [Category.assoc, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp, sdr.retract]
  homotopy :=
    { h := e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f
      deg := (e.hom.deg.comp (sdr.homotopy.deg.comp e.inv.deg)).of_eq (by omega)
      eq := by
        have hid : e.hom.f ≫ e.inv.f = 𝟙 K'.X := by
          rw [← Cx.comp_f, e.hom_inv_id, Cx.id_f]
        calc
          ((e.hom ≫ sdr.equiv.hom) ≫ (sdr.equiv.inv ≫ e.inv)).f
              = e.hom.f ≫ (sdr.equiv.hom ≫ sdr.equiv.inv).f ≫ e.inv.f := by
                simp only [Cx.comp_f, Category.assoc]
          _ = e.hom.f ≫ (K.d ≫ sdr.homotopy.h + sdr.homotopy.h ≫ K.d + 𝟙 K.X) ≫ e.inv.f := by
                rw [sdr.homotopy.eq, Cx.id_f]
          _ = (e.hom.f ≫ K.d) ≫ sdr.homotopy.h ≫ e.inv.f +
                e.hom.f ≫ sdr.homotopy.h ≫ (K.d ≫ e.inv.f) + e.hom.f ≫ e.inv.f := by
                simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
                  Category.id_comp]
          _ = K'.d ≫ (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) +
                (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) ≫ K'.d + (𝟙 K' : K' ⟶ K').f := by
                rw [← e.hom.comm, e.inv.comm, hid, Cx.id_f]
                simp only [Category.assoc] }
  homotopy_sq := by
    have hki : e.inv.f ≫ e.hom.f = 𝟙 K.X := by
      rw [← Cx.comp_f, e.inv_hom_id, Cx.id_f]
    change (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) ≫ (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) = 0
    calc
      (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) ≫ (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f)
          = e.hom.f ≫ sdr.homotopy.h ≫ (e.inv.f ≫ e.hom.f) ≫ sdr.homotopy.h ≫ e.inv.f := by
            simp only [Category.assoc]
      _ = e.hom.f ≫ (sdr.homotopy.h ≫ sdr.homotopy.h) ≫ e.inv.f := by
            rw [hki, Category.id_comp, Category.assoc]
      _ = 0 := by rw [sdr.homotopy_sq, Limits.zero_comp, Limits.comp_zero]
  homotopy_hom := by
    have hki : e.inv.f ≫ e.hom.f = 𝟙 K.X := by
      rw [← Cx.comp_f, e.inv_hom_id, Cx.id_f]
    change (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) ≫ (e.hom.f ≫ sdr.equiv.hom.f) = 0
    calc
      (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) ≫ (e.hom.f ≫ sdr.equiv.hom.f)
          = e.hom.f ≫ sdr.homotopy.h ≫ (e.inv.f ≫ e.hom.f) ≫ sdr.equiv.hom.f := by
            simp only [Category.assoc]
      _ = e.hom.f ≫ (sdr.homotopy.h ≫ sdr.equiv.hom.f) := by
            rw [hki, Category.id_comp]
      _ = 0 := by rw [sdr.homotopy_hom, Limits.comp_zero]
  inv_homotopy := by
    have hki : e.inv.f ≫ e.hom.f = 𝟙 K.X := by
      rw [← Cx.comp_f, e.inv_hom_id, Cx.id_f]
    change (sdr.equiv.inv.f ≫ e.inv.f) ≫ (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f) = 0
    calc
      (sdr.equiv.inv.f ≫ e.inv.f) ≫ (e.hom.f ≫ sdr.homotopy.h ≫ e.inv.f)
          = sdr.equiv.inv.f ≫ (e.inv.f ≫ e.hom.f) ≫ sdr.homotopy.h ≫ e.inv.f := by
            simp only [Category.assoc]
      _ = (sdr.equiv.inv.f ≫ sdr.homotopy.h) ≫ e.inv.f := by
            rw [hki, Category.id_comp, Category.assoc]
      _ = 0 := by rw [sdr.inv_homotopy, Limits.zero_comp]

/-- Every additive functor `F : A ⥤ B` sends strong deformation retracts in `Cx A` to strong
deformation retracts in `Cx B`. -/
def map {B : Type*} [Category B] [Preadditive B] (F : A ⥤ B) [F.Additive]
    {K L : Cx A} (sdr : StrongDeformationRetract K L) :
    StrongDeformationRetract ((Cx.map F).obj K) ((Cx.map F).obj L) where
  equiv := sdr.equiv.map F
  retract := by
    change (Cx.map F).map sdr.equiv.inv ≫ (Cx.map F).map sdr.equiv.hom = 𝟙 _
    rw [← (Cx.map F).map_comp, sdr.retract, (Cx.map F).map_id]
  homotopy :=
    { h := F.mapMat_.map sdr.homotopy.h
      deg := Cx.isHomog_map F sdr.homotopy.deg
      eq := by
        change F.mapMat_.map sdr.equiv.hom.f ≫ F.mapMat_.map sdr.equiv.inv.f = _
        rw [← F.mapMat_.map_comp]
        have h := congrArg F.mapMat_.map sdr.homotopy.eq
        refine h.trans ?_
        rw [Cx.mapMat_map_add, Cx.mapMat_map_add, F.mapMat_.map_comp, F.mapMat_.map_comp,
          Cx.id_f, F.mapMat_.map_id]
        rfl }
  homotopy_sq := by
    change F.mapMat_.map sdr.homotopy.h ≫ F.mapMat_.map sdr.homotopy.h = 0
    rw [← F.mapMat_.map_comp, sdr.homotopy_sq, Cx.mapMat_map_zero]
  homotopy_hom := by
    change F.mapMat_.map sdr.homotopy.h ≫ F.mapMat_.map sdr.equiv.hom.f = 0
    rw [← F.mapMat_.map_comp, sdr.homotopy_hom, Cx.mapMat_map_zero]
  inv_homotopy := by
    change F.mapMat_.map sdr.equiv.inv.f ≫ F.mapMat_.map sdr.homotopy.h = 0
    rw [← F.mapMat_.map_comp, sdr.inv_homotopy, Cx.mapMat_map_zero]

end StrongDeformationRetract

end AbstractSDR

section DiamondAlgebra

variable {A : Type*} [Category A] [Preadditive A]

/-- The contracting homotopy of an abstract `RIIDiamond` has square zero by the sphere relation. -/
theorem riiDiamond_homotopy_sq {U B V D : A} (β : B ⟶ U) (γ : D ⟶ B) (sphere : γ ≫ β = 0) :
    Cx.RIIDiamond.homotopyMatrix (V := V) β γ ≫ Cx.RIIDiamond.homotopyMatrix (V := V) β γ = 0 := by
  apply Mat_.hom_ext
  intro p q
  change (∑ r : Bool × Bool, Cx.RIIDiamond.homotopyMatrix (V := V) β γ p r ≫
    Cx.RIIDiamond.homotopyMatrix (V := V) β γ r q) = 0
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [Cx.RIIDiamond.homotopyMatrix, Preadditive.neg_comp, Preadditive.comp_neg, sphere]

/-- The contracting homotopy of an abstract `RIIDiamond` annihilates the projection on the right
by the sphere relation. -/
theorem riiDiamond_homotopy_projection {U B V D : A} (b : U ⟶ V) (β : B ⟶ U) (γ : D ⟶ B)
    (sphere : γ ≫ β = 0) :
    Cx.RIIDiamond.homotopyMatrix (V := V) β γ ≫
      Cx.RIIDiamond.projectionMatrix (D := D) b β = 0 := by
  apply Mat_.hom_ext
  intro p q
  change (∑ r : Bool × Bool, Cx.RIIDiamond.homotopyMatrix (V := V) β γ p r ≫
    Cx.RIIDiamond.projectionMatrix (D := D) b β r q) = 0
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases q
  rcases p with ⟨(_ | _), (_ | _)⟩ <;>
    simp [Cx.RIIDiamond.homotopyMatrix, Cx.RIIDiamond.projectionMatrix, Preadditive.neg_comp,
      Preadditive.comp_neg, ← Category.assoc, sphere]

/-- The inclusion of an abstract `RIIDiamond` annihilates the contracting homotopy on the left
by the sphere relation. -/
theorem riiDiamond_inclusion_homotopy {U B V D : A} (d : V ⟶ D) (β : B ⟶ U) (γ : D ⟶ B)
    (sphere : γ ≫ β = 0) :
    Cx.RIIDiamond.inclusionMatrix (U := U) d γ ≫ Cx.RIIDiamond.homotopyMatrix (V := V) β γ = 0 := by
  apply Mat_.hom_ext
  intro p q
  change (∑ r : Bool × Bool, Cx.RIIDiamond.inclusionMatrix (U := U) d γ p r ≫
    Cx.RIIDiamond.homotopyMatrix (V := V) β γ r q) = 0
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases p
  rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [Cx.RIIDiamond.inclusionMatrix, Cx.RIIDiamond.homotopyMatrix, Preadditive.neg_comp,
      Preadditive.comp_neg, Category.assoc, sphere]

/-- Every abstract `Cx.RIIDiamond` contraction is a full five-axiom `StrongDeformationRetract`. -/
def riiDiamondSDR {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D) (d : V ⟶ D)
    (sq : a ≫ c + b ≫ d = 0) (β : B ⟶ U) (γ : D ⟶ B)
    (ha : a ≫ β = 𝟙 U) (hc : γ ≫ c = 𝟙 D) (sphere : γ ≫ β = 0)
    (neck : β ≫ a + c ≫ γ + (β ≫ b) ≫ d ≫ γ = 𝟙 B) :
    StrongDeformationRetract (Cx.RIIDiamond.complex a b c d sq) (Cx.single V 0) where
  equiv := Cx.RIIDiamond.equiv a b c d sq β γ ha hc sphere neck
  retract := Cx.hom_ext (Cx.RIIDiamond.inclusion_projection b d β γ sphere)
  homotopy :=
    { h := Cx.RIIDiamond.homotopyMatrix β γ
      deg := by
        rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
          first | rfl | exact (h rfl).elim
      eq := Cx.RIIDiamond.projection_inclusion a b c d β γ ha hc neck }
  homotopy_sq := riiDiamond_homotopy_sq β γ sphere
  homotopy_hom := riiDiamond_homotopy_projection b β γ sphere
  inv_homotopy := riiDiamond_inclusion_homotopy d β γ sphere

omit [Preadditive A] in
/-- In any RII diamond, the left cancellation endomorphism `β ≫ a` is idempotent. -/
theorem riiDiamond_left_idempotent {U B : A} (a : U ⟶ B) (β : B ⟶ U) (ha : a ≫ β = 𝟙 U) :
    (β ≫ a) ≫ (β ≫ a) = β ≫ a := by
  rw [Category.assoc, ← Category.assoc a, ha, Category.id_comp]

omit [Preadditive A] in
/-- In any RII diamond, the right cancellation endomorphism `c ≫ γ` is idempotent. -/
theorem riiDiamond_right_idempotent {B D : A} (c : B ⟶ D) (γ : D ⟶ B) (hc : γ ≫ c = 𝟙 D) :
    (c ≫ γ) ≫ (c ≫ γ) = c ≫ γ := by
  rw [Category.assoc, ← Category.assoc γ, hc, Category.id_comp]

/-- In any RII diamond, `(c ≫ γ) ≫ (β ≫ a) = 0` by the sphere relation. -/
theorem riiDiamond_right_left_zero {U B D : A} (a : U ⟶ B) (c : B ⟶ D) (β : B ⟶ U) (γ : D ⟶ B)
    (sphere : γ ≫ β = 0) : (c ≫ γ) ≫ (β ≫ a) = 0 := by
  rw [Category.assoc, ← Category.assoc γ, sphere, Limits.zero_comp, Limits.comp_zero]

/-- In any RII diamond, `(β ≫ a) ≫ (c ≫ γ)` is minus the matching correction `(β ≫ b) ≫ d ≫ γ`,
by the signed square relation `a ≫ c + b ≫ d = 0`. -/
theorem riiDiamond_left_right_eq_neg_correction {U B V D : A} (a : U ⟶ B) (b : U ⟶ V)
    (c : B ⟶ D) (d : V ⟶ D) (sq : a ≫ c + b ≫ d = 0) (β : B ⟶ U) (γ : D ⟶ B) :
    (β ≫ a) ≫ (c ≫ γ) = -((β ≫ b) ≫ d ≫ γ) := by
  have hac : a ≫ c = -(b ≫ d) := eq_neg_of_add_eq_zero_left sq
  calc
    (β ≫ a) ≫ (c ≫ γ) = β ≫ (a ≫ c) ≫ γ := by simp only [Category.assoc]
    _ = β ≫ (-(b ≫ d)) ≫ γ := by rw [hac]
    _ = -((β ≫ b) ≫ d ≫ γ) := by
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]

/-- The matching correction term `(β ≫ b) ≫ d ≫ γ` in any RII diamond is square-zero (nilpotent)
by the sphere relation. -/
theorem riiDiamond_correction_sq_zero {U B V D : A} (b : U ⟶ V) (d : V ⟶ D)
    (β : B ⟶ U) (γ : D ⟶ B) (sphere : γ ≫ β = 0) :
    ((β ≫ b) ≫ d ≫ γ) ≫ ((β ≫ b) ≫ d ≫ γ) = 0 := by
  calc
    ((β ≫ b) ≫ d ≫ γ) ≫ ((β ≫ b) ≫ d ≫ γ)
        = β ≫ b ≫ d ≫ (γ ≫ β) ≫ b ≫ d ≫ γ := by simp only [Category.assoc]
    _ = 0 := by rw [sphere, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

omit [Preadditive A] in
/-- Left absorption of the matching correction by `β ≫ a`. -/
theorem riiDiamond_left_comp_correction {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (d : V ⟶ D)
    (β : B ⟶ U) (γ : D ⟶ B) (ha : a ≫ β = 𝟙 U) :
    (β ≫ a) ≫ ((β ≫ b) ≫ d ≫ γ) = (β ≫ b) ≫ d ≫ γ := by
  calc
    (β ≫ a) ≫ ((β ≫ b) ≫ d ≫ γ) = β ≫ (a ≫ β) ≫ b ≫ d ≫ γ := by simp only [Category.assoc]
    _ = (β ≫ b) ≫ d ≫ γ := by rw [ha, Category.id_comp, Category.assoc]

omit [Preadditive A] in
/-- Right absorption of the matching correction by `c ≫ γ`. -/
theorem riiDiamond_correction_comp_right {U B V D : A} (b : U ⟶ V) (c : B ⟶ D) (d : V ⟶ D)
    (β : B ⟶ U) (γ : D ⟶ B) (hc : γ ≫ c = 𝟙 D) :
    ((β ≫ b) ≫ d ≫ γ) ≫ (c ≫ γ) = (β ≫ b) ≫ d ≫ γ := by
  calc
    ((β ≫ b) ≫ d ≫ γ) ≫ (c ≫ γ) = β ≫ b ≫ d ≫ (γ ≫ c) ≫ γ := by simp only [Category.assoc]
    _ = (β ≫ b) ≫ d ≫ γ := by rw [hc, Category.id_comp, Category.assoc]

/-- **Orthogonal Idempotent Splitting of the RII Middle Vertex (Left Pairing):**
`P₁ := β ≫ a + (β ≫ b) ≫ d ≫ γ` and `P₂ := c ≫ γ` are complementary orthogonal idempotents on
`B` (`P₁ + P₂ = 𝟙 B`, `P₁² = P₁`, `P₂² = P₂`, `P₁ ≫ P₂ = 0`, `P₂ ≫ P₁ = 0`). -/
theorem riiDiamond_orthogonal_splitting_left {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D)
    (d : V ⟶ D) (sq : a ≫ c + b ≫ d = 0) (β : B ⟶ U) (γ : D ⟶ B)
    (ha : a ≫ β = 𝟙 U) (hc : γ ≫ c = 𝟙 D) (sphere : γ ≫ β = 0)
    (neck : β ≫ a + c ≫ γ + (β ≫ b) ≫ d ≫ γ = 𝟙 B) :
    let P₁ : B ⟶ B := β ≫ a + (β ≫ b) ≫ d ≫ γ
    let P₂ : B ⟶ B := c ≫ γ
    P₁ + P₂ = 𝟙 B ∧ P₁ ≫ P₁ = P₁ ∧ P₂ ≫ P₂ = P₂ ∧ P₁ ≫ P₂ = 0 ∧ P₂ ≫ P₁ = 0 := by
  intro P₁ P₂
  have h12 : (β ≫ a) ≫ (c ≫ γ) = -((β ≫ b) ≫ d ≫ γ) :=
    riiDiamond_left_right_eq_neg_correction a b c d sq β γ
  have hcorr_left : ((β ≫ b) ≫ d ≫ γ) ≫ (β ≫ a) = 0 := by
    calc
      ((β ≫ b) ≫ d ≫ γ) ≫ (β ≫ a) = β ≫ b ≫ d ≫ (γ ≫ β) ≫ a := by simp only [Category.assoc]
      _ = 0 := by
        rw [sphere, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
  have hright_corr : (c ≫ γ) ≫ ((β ≫ b) ≫ d ≫ γ) = 0 := by
    calc
      (c ≫ γ) ≫ ((β ≫ b) ≫ d ≫ γ) = c ≫ (γ ≫ β) ≫ b ≫ d ≫ γ := by simp only [Category.assoc]
      _ = 0 := by rw [sphere, Limits.zero_comp, Limits.comp_zero]
  refine ⟨?_, ?_, riiDiamond_right_idempotent c γ hc, ?_, ?_⟩
  · dsimp only [P₁, P₂]
    rw [← neck]
    abel
  · dsimp only [P₁]
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      riiDiamond_left_idempotent a β ha, riiDiamond_left_comp_correction a b d β γ ha,
      hcorr_left, riiDiamond_correction_sq_zero b d β γ sphere, add_zero, add_zero]
  · dsimp only [P₁, P₂]
    rw [Preadditive.add_comp, h12, riiDiamond_correction_comp_right b c d β γ hc, neg_add_cancel]
  · dsimp only [P₁, P₂]
    rw [Preadditive.comp_add, riiDiamond_right_left_zero a c β γ sphere, hright_corr, add_zero]

/-- **Orthogonal Idempotent Splitting of the RII Middle Vertex (Right Pairing):**
`Q₁ := β ≫ a` and `Q₂ := c ≫ γ + (β ≫ b) ≫ d ≫ γ` are likewise complementary orthogonal
idempotents on `B`. -/
theorem riiDiamond_orthogonal_splitting_right {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D)
    (d : V ⟶ D) (sq : a ≫ c + b ≫ d = 0) (β : B ⟶ U) (γ : D ⟶ B)
    (ha : a ≫ β = 𝟙 U) (hc : γ ≫ c = 𝟙 D) (sphere : γ ≫ β = 0)
    (neck : β ≫ a + c ≫ γ + (β ≫ b) ≫ d ≫ γ = 𝟙 B) :
    let Q₁ : B ⟶ B := β ≫ a
    let Q₂ : B ⟶ B := c ≫ γ + (β ≫ b) ≫ d ≫ γ
    Q₁ + Q₂ = 𝟙 B ∧ Q₁ ≫ Q₁ = Q₁ ∧ Q₂ ≫ Q₂ = Q₂ ∧ Q₁ ≫ Q₂ = 0 ∧ Q₂ ≫ Q₁ = 0 := by
  intro Q₁ Q₂
  have h12 : (β ≫ a) ≫ (c ≫ γ) = -((β ≫ b) ≫ d ≫ γ) :=
    riiDiamond_left_right_eq_neg_correction a b c d sq β γ
  have hcorr_left : ((β ≫ b) ≫ d ≫ γ) ≫ (β ≫ a) = 0 := by
    calc
      ((β ≫ b) ≫ d ≫ γ) ≫ (β ≫ a) = β ≫ b ≫ d ≫ (γ ≫ β) ≫ a := by simp only [Category.assoc]
      _ = 0 := by
        rw [sphere, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
  have hright_corr : (c ≫ γ) ≫ ((β ≫ b) ≫ d ≫ γ) = 0 := by
    calc
      (c ≫ γ) ≫ ((β ≫ b) ≫ d ≫ γ) = c ≫ (γ ≫ β) ≫ b ≫ d ≫ γ := by simp only [Category.assoc]
      _ = 0 := by rw [sphere, Limits.zero_comp, Limits.comp_zero]
  refine ⟨?_, riiDiamond_left_idempotent a β ha, ?_, ?_, ?_⟩
  · dsimp only [Q₁, Q₂]
    rw [← neck]
    abel
  · dsimp only [Q₂]
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      riiDiamond_right_idempotent c γ hc, hright_corr,
      riiDiamond_correction_comp_right b c d β γ hc,
      riiDiamond_correction_sq_zero b d β γ sphere, add_zero, add_zero]
  · dsimp only [Q₁, Q₂]
    rw [Preadditive.comp_add, h12, riiDiamond_left_comp_correction a b d β γ ha, neg_add_cancel]
  · dsimp only [Q₁, Q₂]
    rw [Preadditive.add_comp, riiDiamond_right_left_zero a c β γ sphere, hcorr_left, add_zero]

end DiamondAlgebra

section BigonCombinatorics

/-- Explicit action of `FoamCat.bigonPerm` on all four incoming ends: a 3-cycle
`inl false ↦ inr false ↦ inl true ↦ inl false` fixing `inr true`. -/
theorem bigonPerm_apply (p : Bool ⊕ Bool) :
    FoamCat.bigonPerm p = match p with
      | .inl false => .inr false
      | .inr false => .inl true
      | .inl true => .inl false
      | .inr true => .inr true := by
  rcases p with ((_ | _) | (_ | _)) <;>
    simp [FoamCat.bigonPerm, swap_apply_def]

/-- `FoamCat.bigonPerm` has order dividing 3 (`bigonPerm ^ 3 = 1`). -/
theorem bigonPerm_cube : FoamCat.bigonPerm ^ 3 = 1 := by
  ext p
  rcases p with ((_ | _) | (_ | _)) <;>
    simp [pow_succ, pow_zero, bigonPerm_apply]

/-- Explicit action of the inverse `FoamCat.bigonPerm⁻¹`. -/
theorem bigonPerm_symm_apply (p : Bool ⊕ Bool) :
    FoamCat.bigonPerm.symm p = match p with
      | .inl false => .inl true
      | .inr false => .inl false
      | .inl true => .inr false
      | .inr true => .inr true := by
  apply FoamCat.bigonPerm.injective
  rw [Equiv.apply_symm_apply]
  rcases p with ((_ | _) | (_ | _)) <;> simp [bigonPerm_apply]

/-- The image of `FoamCat.bigonEmb` consists precisely of the two `true` arcs. -/
theorem mem_range_bigonEmb (p : Bool ⊕ Bool) :
    p ∈ Set.range FoamCat.bigonEmb ↔ p = .inl true ∨ p = .inr true := by
  constructor
  · rintro ⟨(_ | _), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- The image of `FoamCat.curlEmb` is precisely `{false}`. -/
theorem mem_range_curlEmb (b : Bool) :
    b ∈ Set.range FoamCat.curlEmb ↔ b = false := by
  constructor
  · rintro ⟨⟨⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨(), rfl⟩

/-- Every colouring of `Web.smoothing s` is admissible (both smoothings have no internal arcs). -/
theorem smoothing_adm (s : Bool) (σ : Bool → Bool) : (Web.smoothing s).Adm σ := by
  intro p hp
  exact (hp ⟨p, rfl⟩).elim

/-- The external boundary readout of any bigon resolution `Web.bigonResolution s t` is
`RII.boundary`. -/
theorem bigonResolution_bdOut (s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    (Web.bigonResolution s t).bdOut σ = RII.boundary σ := by
  funext b
  cases b <;> rfl

/-- The exchanged-matching subdivision expansion `RII.expandC` preserves boundary colours. -/
theorem boundary_expandC (σ : Bool → Bool) : RII.boundary (RII.expandC σ) = σ := by
  funext b
  cases b <;> rfl

/-- Admissible colourings of the surviving matching vertex `bigonResolution false true` are
precisely the extended colourings `RII.expandC (RII.boundary σ)`. -/
theorem eq_expandC_boundary (σ : Bool ⊕ Bool → Bool) :
    σ = RII.expandC (RII.boundary σ) ↔ (Web.bigonResolution false true).Adm σ := by
  simp only [funext_iff, Sum.forall, Bool.forall_bool, RII.expandC, RII.boundary,
    Web.bigonResolution_adm, Bool.not_false]
  aesop

/-- Every extended state `expandA σ` is admissible for `bigonResolution false false`. -/
theorem adm_expandA (σ : Bool → Bool) :
    (Web.bigonResolution false false).Adm (RII.expandA σ) :=
  (RII.eq_expandA_boundary (RII.expandA σ)).mp (by rw [RII.boundary_expandA])

/-- Every extended state `expandB σ` is admissible for `bigonResolution true false`. -/
theorem adm_expandB (σ : Option Bool → Bool) :
    (Web.bigonResolution true false).Adm (RII.expandB σ) :=
  (RII.eq_expandB_decodeB (RII.expandB σ)).mp (by rw [RII.decodeB_expandB])

/-- Every extended state `expandC σ` is admissible for `bigonResolution false true`. -/
theorem adm_expandC (σ : Bool → Bool) :
    (Web.bigonResolution false true).Adm (RII.expandC σ) :=
  (eq_expandC_boundary (RII.expandC σ)).mp (by rw [boundary_expandC])

/-- Every extended state `expandD σ` is admissible for `bigonResolution true true`. -/
theorem adm_expandD (σ : Bool → Bool) :
    (Web.bigonResolution true true).Adm (RII.expandD σ) :=
  (RII.eq_expandD_boundary (RII.expandD σ)).mp (by rw [RII.boundary_expandD])

/-- Bijection between `Bool → Bool` and admissible states of `bigonResolution false false`. -/
def admEquivA : (Bool → Bool) ≃ {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution false false).Adm σ}
    where
  toFun σ := ⟨RII.expandA σ, adm_expandA σ⟩
  invFun s := RII.boundary s.val
  left_inv := RII.boundary_expandA
  right_inv s := Subtype.ext ((RII.eq_expandA_boundary s.val).mpr s.property).symm

/-- Bijection between `Option Bool → Bool` and admissible states of
`bigonResolution true false`. -/
def admEquivB :
    (Option Bool → Bool) ≃ {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true false).Adm σ} where
  toFun σ := ⟨RII.expandB σ, adm_expandB σ⟩
  invFun s := RII.decodeB s.val
  left_inv := RII.decodeB_expandB
  right_inv s := Subtype.ext ((RII.eq_expandB_decodeB s.val).mpr s.property).symm

/-- Bijection between `Bool → Bool` and admissible states of `bigonResolution false true`. -/
def admEquivC : (Bool → Bool) ≃ {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution false true).Adm σ}
    where
  toFun σ := ⟨RII.expandC σ, adm_expandC σ⟩
  invFun s := RII.boundary s.val
  left_inv := boundary_expandC
  right_inv s := Subtype.ext ((eq_expandC_boundary s.val).mpr s.property).symm

/-- Bijection between `Bool → Bool` and admissible states of `bigonResolution true true`. -/
def admEquivD : (Bool → Bool) ≃ {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true true).Adm σ}
    where
  toFun σ := ⟨RII.expandD σ, adm_expandD σ⟩
  invFun s := RII.boundary s.val
  left_inv := RII.boundary_expandD
  right_inv s := Subtype.ext ((RII.eq_expandD_boundary s.val).mpr s.property).symm

/-- Exact admissible-state cardinalities of the four bigon resolutions: `(4, 8, 4, 4)`
(the circle resolution `(true, false)` doubles the state count from `4` to `8`). -/
theorem bigonResolution_adm_cards :
    Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution false false).Adm σ} = 4 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true false).Adm σ} = 8 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution false true).Adm σ} = 4 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true true).Adm σ} = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr admEquivA, Nat.card_eq_fintype_card]; decide
  · rw [← Nat.card_congr admEquivB, Nat.card_eq_fintype_card]; decide
  · rw [← Nat.card_congr admEquivC, Nat.card_eq_fintype_card]; decide
  · rw [← Nat.card_congr admEquivD, Nat.card_eq_fintype_card]; decide

/-- `expandA σ` embeds inside the circle-vertex encoding `expandB` with circle colour `σ false`. -/
theorem expandA_eq_expandB (σ : Bool → Bool) :
    RII.expandA σ = RII.expandB (Web.extend (σ false) σ) := by
  funext p
  rcases p with ((_ | _) | (_ | _)) <;> rfl

/-- `expandD σ` embeds inside the circle-vertex encoding `expandB` with circle colour `σ true`. -/
theorem expandD_eq_expandB (σ : Bool → Bool) :
    RII.expandD σ = RII.expandB (Web.extend (σ true) σ) := by
  funext p
  rcases p with ((_ | _) | (_ | _)) <;> rfl

/-- `expandA σ = expandC τ` holds iff `σ` is monochromatic and `τ = σ`. -/
theorem expandA_eq_expandC_iff (σ τ : Bool → Bool) :
    RII.expandA σ = RII.expandC τ ↔ σ false = σ true ∧ τ = σ := by
  constructor
  · intro h
    have h1 := congrFun h (.inl true)
    have h2 := congrFun h (.inr true)
    have h3 := congrFun h (.inl false)
    dsimp [RII.expandA, RII.expandC] at h1 h2 h3
    refine ⟨h3.trans h2.symm, ?_⟩
    funext b
    cases b
    · exact h1.symm
    · exact h2.symm
  · rintro ⟨hm, rfl⟩
    funext p
    rcases p with ((_ | _) | (_ | _)) <;> simp [RII.expandA, RII.expandC, hm]

/-- `expandC σ = expandD τ` holds iff `σ` is monochromatic and `τ = σ`. -/
theorem expandC_eq_expandD_iff (σ τ : Bool → Bool) :
    RII.expandC σ = RII.expandD τ ↔ σ false = σ true ∧ τ = σ := by
  constructor
  · intro h
    have h1 := congrFun h (.inl true)
    have h2 := congrFun h (.inr true)
    have h3 := congrFun h (.inr false)
    dsimp [RII.expandC, RII.expandD] at h1 h2 h3
    refine ⟨h3.trans h2.symm, ?_⟩
    funext b
    cases b
    · exact h1.symm
    · exact h2.symm
  · rintro ⟨hm, rfl⟩
    funext p
    rcases p with ((_ | _) | (_ | _)) <;> simp [RII.expandC, RII.expandD, hm]

/-- The homological degree function `RIIDiamond.degree` equals `RII.cubeDegree` at every vertex. -/
theorem diamond_degree_eq_cubeDegree (p : Bool × Bool) :
    Cx.RIIDiamond.degree p = RII.cubeDegree p := by
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- `RII.cubeDegree` and `RII.Parallel.cubeDegree` are identical at every cube vertex. -/
theorem anti_cubeDegree_eq_parallel (p : Bool × Bool) :
    RII.cubeDegree p = RII.Parallel.cubeDegree p := rfl

end BigonCombinatorics

section ConcreteFoamsAndPackage

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Both `antiCx` and `parallelCx` have homological degree equal to `RIIDiamond.degree` at every
vertex, and quantum shifts equal to `RIIDiamond.degree`, with opposite bigon-resolution indices. -/
theorem anti_parallel_vertex_table (i j : Bool) :
    (RII.antiCx (P := P) (k := k)).deg (i, j) = Cx.RIIDiamond.degree (i, j) ∧
      (RII.parallelCx (P := P) (k := k)).deg (i, j) = Cx.RIIDiamond.degree (i, j) ∧
      (RII.antiCx (P := P) (k := k)).X.X (i, j) =
        RII.resolution i j (Cx.RIIDiamond.degree (i, j)) ∧
      (RII.parallelCx (P := P) (k := k)).X.X (i, j) =
        RII.resolution (!i) (!j) (Cx.RIIDiamond.degree (i, j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> rfl
  · simpa only [diamond_degree_eq_cubeDegree, RII.cubeDegree] using
      antiparallel_resolution_obj (P := P) (k := k) i j
  · simpa only [diamond_degree_eq_cubeDegree, RII.cubeDegree] using
      parallel_resolution_obj (P := P) (k := k) i j

/-- Transporting `RII.beta` back along the cylinders `isoB` and `isoA` recovers `RII.cap`. -/
theorem isoB_beta_isoA_eq_cap :
    (RII.isoB (P := P) (k := k)).hom ≫ RII.beta ≫ RII.isoA.inv = RII.cap := by
  simp [RII.beta, Category.assoc]

/-- Transporting `RII.gamma` back along the cylinders `isoD` and `isoB` recovers `RII.cup`. -/
theorem isoD_gamma_isoB_eq_cup :
    (RII.isoD (P := P) (k := k)).hom ≫ RII.gamma ≫ RII.isoB.inv = RII.cup := by
  simp [RII.gamma, Category.assoc]

/-- Encoded-state evaluation of `RII.beta`: it removes the circle with pigment factor
`(P.r (σ none))⁻¹` and preserves the boundary colours `σ ∘ some`. -/
theorem beta_encoded (σ : Option Bool → Bool) (τ : Bool → Bool) :
    (RII.beta (P := P) (k := k)).val (RII.expandB σ) (RII.expandA τ) =
      (((P.r (σ none))⁻¹ : Rˣ) : R) * Web.chi (τ = σ ∘ some) := by
  rw [RII.beta_apply, Web.chi_pos (adm_expandB σ), one_mul]
  have hb : RII.boundary (RII.expandB σ) = σ ∘ some := by
    funext b; cases b <;> rfl
  rw [hb]
  change (((P.r (σ none))⁻¹ : Rˣ) : R) * Web.chi (RII.expandA τ = RII.expandA (σ ∘ some)) = _
  congr 1
  apply Web.chi_congr
  exact ⟨fun h => by simpa [RII.boundary_expandA] using congrArg RII.boundary h,
    fun h => congrArg RII.expandA h⟩

/-- Encoded-state evaluation of `RII.gamma`: it creates the circle with pigment factor
`(P.r (τ none))⁻¹` and preserves the boundary colours `τ ∘ some = σ`. -/
theorem gamma_encoded (σ : Bool → Bool) (τ : Option Bool → Bool) :
    (RII.gamma (P := P) (k := k)).val (RII.expandD σ) (RII.expandB τ) =
      (((P.r (τ none))⁻¹ : Rˣ) : R) * Web.chi (τ ∘ some = σ) := by
  rw [RII.gamma_apply, Web.chi_pos (adm_expandD σ), Web.chi_pos (adm_expandB τ),
    one_mul, one_mul, RII.boundary_expandD]
  have hb : RII.boundary (RII.expandB τ) = τ ∘ some := by
    funext b; cases b <;> rfl
  rw [hb]
  rfl

/-- Encoded-state evaluation of the first split saddle `RII.edgeA`: it injects `expandA σ` into
the circle state with circle pigment `σ false` and coefficient `P.r (σ false)`. -/
theorem edgeA_encoded (σ : Bool → Bool) (τ : Option Bool → Bool) :
    (RII.edgeA (P := P) (k := k)).val (RII.expandA σ) (RII.expandB τ) =
      Web.chi (τ = Web.extend (σ false) σ) * (P.r (σ false) : R) := by
  rw [RII.edgeA_val, Matrix.diagonal_apply]
  have hiff : RII.expandA σ = RII.expandB τ ↔ τ = Web.extend (σ false) σ := by
    rw [expandA_eq_expandB]
    exact ⟨fun h => by simpa [RII.decodeB_expandB] using (congrArg RII.decodeB h).symm,
      fun h => congrArg RII.expandB h.symm⟩
  by_cases h : τ = Web.extend (σ false) σ
  · have heq : RII.expandA σ = RII.expandB τ := hiff.mpr h
    simp only [← heq, ite_true, Web.chi_pos (adm_expandA σ), Web.chi_pos h, one_mul]
    rfl
  · simp only [mt hiff.mp h, ite_false, Web.chi_neg h, zero_mul]

/-- Encoded-state evaluation of the last merge saddle `RII.edgeC`: it collapses circle states with
circle pigment `τ true` onto `expandD τ` with coefficient `P.r (τ true)`. -/
theorem edgeC_encoded (σ : Option Bool → Bool) (τ : Bool → Bool) :
    (RII.edgeC (P := P) (k := k)).val (RII.expandB σ) (RII.expandD τ) =
      Web.chi (σ = Web.extend (τ true) τ) * (P.r (τ true) : R) := by
  rw [RII.edgeC_val, Matrix.diagonal_apply]
  have hiff : RII.expandB σ = RII.expandD τ ↔ σ = Web.extend (τ true) τ := by
    rw [expandD_eq_expandB]
    exact ⟨fun h => by simpa [RII.decodeB_expandB] using congrArg RII.decodeB h,
      fun h => congrArg RII.expandB h⟩
  by_cases h : σ = Web.extend (τ true) τ
  · simp only [hiff.mpr h, ite_true, Web.chi_pos (adm_expandD τ), Web.chi_pos h, one_mul]
    rfl
  · simp only [mt hiff.mp h, ite_false, Web.chi_neg h, zero_mul]

/-- The concrete cap/saddle partial isometry `beta ≫ edgeA` is idempotent on
`resolution true false 0`. -/
theorem beta_edgeA_idempotent :
    (RII.beta (P := P) (k := k) ≫ RII.edgeA) ≫ (RII.beta ≫ RII.edgeA) =
      RII.beta ≫ RII.edgeA :=
  riiDiamond_left_idempotent RII.edgeA RII.beta RII.edgeA_beta

/-- The concrete saddle/cup partial isometry `edgeC ≫ gamma` is idempotent on
`resolution true false 0`. -/
theorem edgeC_gamma_idempotent :
    (RII.edgeC (P := P) (k := k) ≫ RII.gamma) ≫ (RII.edgeC ≫ RII.gamma) =
      RII.edgeC ≫ RII.gamma :=
  riiDiamond_right_idempotent RII.edgeC RII.gamma RII.gamma_edgeC

/-- The right-then-left partial-isometry product `(edgeC ≫ gamma) ≫ (beta ≫ edgeA)` vanishes by
the concrete sphere relation `gamma_beta`. -/
theorem edgeC_gamma_beta_edgeA_zero :
    (RII.edgeC (P := P) (k := k) ≫ RII.gamma) ≫ (RII.beta ≫ RII.edgeA) = 0 :=
  riiDiamond_right_left_zero RII.edgeA RII.edgeC RII.beta RII.gamma RII.gamma_beta

/-- **Section 1 Package:** Unifies `Basic`, `Resolution`, `TwoFoams`, and `Contraction` —
combinatorics of `bigonPerm`/`bigonResolution`, admissible-state cardinalities `(4, 8, 4, 4)`,
encoded-state foam evaluations, and the concrete cap/cup cancellation and sphere identities. -/
structure LocalR1R2FoamDiamondPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Subdivision-relabeling cylinder isomorphism at the first bigon vertex. -/
  cylinderA : RII.base (P := P) (k := k) (-1) ≅ RII.resolution false false (-1)
  /-- Subdivision-relabeling cylinder isomorphism at the circle bigon vertex. -/
  cylinderB : RII.circle (P := P) (k := k) 0 ≅ RII.resolution true false 0
  /-- Subdivision-relabeling cylinder isomorphism at the surviving bigon vertex. -/
  cylinderC : RII.exchanged (P := P) (k := k) 0 ≅ RII.resolution false true 0
  /-- Subdivision-relabeling cylinder isomorphism at the last bigon vertex. -/
  cylinderD : RII.base (P := P) (k := k) 1 ≅ RII.resolution true true 1
  /-- `bigonPerm` is a 3-cycle (`bigonPerm ^ 3 = 1`). -/
  permCube : FoamCat.bigonPerm ^ 3 = 1
  /-- Exact admissible-state cardinalities `(4, 8, 4, 4)` for all four bigon resolutions. -/
  admCards :
    Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution false false).Adm σ} = 4 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true false).Adm σ} = 8 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution false true).Adm σ} = 4 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true true).Adm σ} = 4
  /-- Complete vertex/degree/shift correspondence between `antiCx` and `parallelCx`. -/
  vertexTable : ∀ i j : Bool,
    (RII.antiCx (P := P) (k := k)).deg (i, j) = Cx.RIIDiamond.degree (i, j) ∧
      (RII.parallelCx (P := P) (k := k)).deg (i, j) = Cx.RIIDiamond.degree (i, j) ∧
      (RII.antiCx (P := P) (k := k)).X.X (i, j) =
        RII.resolution i j (Cx.RIIDiamond.degree (i, j)) ∧
      (RII.parallelCx (P := P) (k := k)).X.X (i, j) =
        RII.resolution (!i) (!j) (Cx.RIIDiamond.degree (i, j))
  /-- Concrete saddle-cap, cup-saddle, and sphere cancellations. -/
  foamCancellations :
    (RII.edgeA (P := P) (k := k) ≫ RII.beta = 𝟙 _) ∧
      (RII.gamma (P := P) (k := k) ≫ RII.edgeC = 𝟙 _) ∧
      (RII.gamma (P := P) (k := k) ≫ RII.beta = 0)
  /-- Transport of `beta` and `gamma` back to `circleCap` and `circleCup`. -/
  capCupTransport :
    ((RII.isoB (P := P) (k := k)).hom ≫ RII.beta ≫ RII.isoA.inv = RII.cap) ∧
      ((RII.isoD (P := P) (k := k)).hom ≫ RII.gamma ≫ RII.isoB.inv = RII.cup)
  /-- Partial-isometry idempotence and orthogonality on `resolution true false 0`. -/
  partialIsometries :
    ((RII.beta (P := P) (k := k) ≫ RII.edgeA) ≫ (RII.beta ≫ RII.edgeA) = RII.beta ≫ RII.edgeA) ∧
      ((RII.edgeC (P := P) (k := k) ≫ RII.gamma) ≫ (RII.edgeC ≫ RII.gamma) =
        RII.edgeC ≫ RII.gamma) ∧
      ((RII.edgeC (P := P) (k := k) ≫ RII.gamma) ≫ (RII.beta ≫ RII.edgeA) = 0)

/-- Canonical instance of `LocalR1R2FoamDiamondPackage`. -/
def localR1R2FoamDiamondPackage : LocalR1R2FoamDiamondPackage P k where
  cylinderA := RII.isoA
  cylinderB := RII.isoB
  cylinderC := RII.isoC
  cylinderD := RII.isoD
  permCube := bigonPerm_cube
  admCards := bigonResolution_adm_cards
  vertexTable := anti_parallel_vertex_table
  foamCancellations := ⟨RII.edgeA_beta, RII.gamma_edgeC, RII.gamma_beta⟩
  capCupTransport := ⟨isoB_beta_isoA_eq_cap, isoD_gamma_isoB_eq_cup⟩
  partialIsometries :=
    ⟨beta_edgeA_idempotent, edgeC_gamma_idempotent, edgeC_gamma_beta_edgeA_zero⟩

end ConcreteFoamsAndPackage

/-! ## Section 2: Antiparallel & Parallel R2 Chain Maps and Relations -/

section AntiparallelParallelR2

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- All vertices of `RII.antiCx` have homological degree equal to `Cx.RIIDiamond.degree`. -/
theorem antiCx_deg (p : Bool × Bool) :
    (RII.antiCx (P := P) (k := k)).deg p = Cx.RIIDiamond.degree p := by
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- All vertices of `RII.parallelCx` have homological degree equal to `Cx.RIIDiamond.degree`. -/
theorem parallelCx_deg (p : Bool × Bool) :
    (RII.parallelCx (P := P) (k := k)).deg p = Cx.RIIDiamond.degree p := by
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- The signed square relation `edgeA ≫ edgeC + edgeB ≫ edgeD = 0` on `antiCx`. -/
theorem antiCx_square :
    RII.edgeA (P := P) (k := k) ≫ RII.edgeC + RII.edgeB ≫ RII.edgeD = 0 :=
  Cx.FourCube.square (RII.antiCx (P := P) (k := k)).d_deg RII.antiCx.d_comp_d antiCx_deg

/-- The signed square relation `edgePA ≫ edgePC + edgePB ≫ edgePD = 0` on `parallelCx`. -/
theorem parallelCx_square :
    RII.edgePA (P := P) (k := k) ≫ RII.edgePC + RII.edgePB ≫ RII.edgePD = 0 :=
  Cx.FourCubeSwap.square (RII.parallelCx (P := P) (k := k)).d_deg RII.parallelCx.d_comp_d
    parallelCx_deg

/-- Encoded-state evaluation of `RII.edgeB`: supported strictly on monochromatic states
`σ false = σ true` with Koszul sign `-P.r (σ false)`. -/
theorem edgeB_encoded (σ τ : Bool → Bool) :
    (RII.edgeB (P := P) (k := k)).val (RII.expandA σ) (RII.expandC τ) =
      -(Web.chi (σ false = σ true ∧ τ = σ) * (P.r (σ false) : R)) := by
  rw [RII.edgeB_val, Matrix.neg_apply, Matrix.diagonal_apply]
  by_cases h : σ false = σ true ∧ τ = σ
  · have heq : RII.expandA σ = RII.expandC τ := (expandA_eq_expandC_iff σ τ).mpr h
    have hcond : (Web.bigonResolution false false).Adm (RII.expandA σ) ∧
        RII.expandA σ (.inr false) = RII.expandA σ (.inr true) :=
      ⟨adm_expandA σ, h.1⟩
    simp only [← heq, ite_true, Web.chi_pos h, Web.chi_pos hcond, one_mul]
    rfl
  · have hne : RII.expandA σ ≠ RII.expandC τ := fun heq => h ((expandA_eq_expandC_iff σ τ).mp heq)
    simp only [hne, ite_false, Web.chi_neg h, zero_mul, neg_zero]

/-- Encoded-state evaluation of `RII.edgeD`: supported strictly on monochromatic states
`σ false = σ true` with positive coefficient `P.r (σ false)`. -/
theorem edgeD_encoded (σ τ : Bool → Bool) :
    (RII.edgeD (P := P) (k := k)).val (RII.expandC σ) (RII.expandD τ) =
      Web.chi (σ false = σ true ∧ τ = σ) * (P.r (σ false) : R) := by
  rw [RII.edgeD_val, Matrix.diagonal_apply]
  by_cases h : σ false = σ true ∧ τ = σ
  · have heq : RII.expandC σ = RII.expandD τ := (expandC_eq_expandD_iff σ τ).mpr h
    have hcond : (Web.bigonResolution false true).Adm (RII.expandC σ) ∧
        RII.expandC σ (.inl false) = RII.expandC σ (.inl true) :=
      ⟨adm_expandC σ, h.1.symm⟩
    simp only [← heq, ite_true, Web.chi_pos h, Web.chi_pos hcond, one_mul]
    change (P.r (σ true) : R) = (P.r (σ false) : R)
    rw [h.1]
  · have hne : RII.expandC σ ≠ RII.expandD τ := fun heq => h ((expandC_eq_expandD_iff σ τ).mp heq)
    simp only [hne, ite_false, Web.chi_neg h, zero_mul]

/-- The matching-correction endomorphism `beta ≫ edgeB ≫ edgeD ≫ gamma` on
`resolution true false 0` is square-zero (nilpotent). -/
theorem anti_correction_sq_zero :
    (RII.beta (P := P) (k := k) ≫ RII.edgeB ≫ RII.edgeD ≫ RII.gamma) ≫
        (RII.beta ≫ RII.edgeB ≫ RII.edgeD ≫ RII.gamma) = 0 := by
  simpa only [Category.assoc] using
    riiDiamond_correction_sq_zero RII.edgeB RII.edgeD RII.beta RII.gamma RII.gamma_beta

/-- Both orthogonal idempotent splittings of the antiparallel circle vertex
`resolution true false 0`, derived from `RII.neck_id`, `antiCx_square`, and `RII.gamma_beta`. -/
theorem anti_circle_orthogonal_splittings :
    (let P₁ := RII.beta (P := P) (k := k) ≫ RII.edgeA +
        RII.beta ≫ RII.edgeB ≫ RII.edgeD ≫ RII.gamma
      let P₂ := RII.edgeC (P := P) (k := k) ≫ RII.gamma
      P₁ + P₂ = 𝟙 _ ∧ P₁ ≫ P₁ = P₁ ∧ P₂ ≫ P₂ = P₂ ∧ P₁ ≫ P₂ = 0 ∧ P₂ ≫ P₁ = 0) ∧
    (let Q₁ := RII.beta (P := P) (k := k) ≫ RII.edgeA
      let Q₂ := RII.edgeC (P := P) (k := k) ≫ RII.gamma +
        RII.beta ≫ RII.edgeB ≫ RII.edgeD ≫ RII.gamma
      Q₁ + Q₂ = 𝟙 _ ∧ Q₁ ≫ Q₁ = Q₁ ∧ Q₂ ≫ Q₂ = Q₂ ∧ Q₁ ≫ Q₂ = 0 ∧ Q₂ ≫ Q₁ = 0) := by
  have hneck : RII.beta (P := P) (k := k) ≫ RII.edgeA + RII.edgeC ≫ RII.gamma +
      (RII.beta ≫ RII.edgeB) ≫ RII.edgeD ≫ RII.gamma = 𝟙 _ := by
    simpa only [RII.neck, Category.assoc] using RII.neck_id (P := P) (k := k)
  constructor
  · simpa only [Category.assoc] using
      riiDiamond_orthogonal_splitting_left RII.edgeA RII.edgeB RII.edgeC RII.edgeD
        antiCx_square RII.beta RII.gamma RII.edgeA_beta RII.gamma_edgeC RII.gamma_beta hneck
  · simpa only [Category.assoc] using
      riiDiamond_orthogonal_splitting_right RII.edgeA RII.edgeB RII.edgeC RII.edgeD
        antiCx_square RII.beta RII.gamma RII.edgeA_beta RII.gamma_edgeC RII.gamma_beta hneck

/-- Both orthogonal idempotent splittings of the parallel circle vertex
`parallelCx.X.X (false, true)`, derived from `RII.middleActual` and `parallelCx_square`. -/
theorem parallel_circle_orthogonal_splittings :
    (let P₁ := RII.betaActual (P := P) (k := k) ≫ RII.edgePA +
        (RII.betaActual ≫ RII.edgePB) ≫ RII.edgePD ≫ RII.gammaActual
      let P₂ := RII.edgePC (P := P) (k := k) ≫ RII.gammaActual
      P₁ + P₂ = 𝟙 _ ∧ P₁ ≫ P₁ = P₁ ∧ P₂ ≫ P₂ = P₂ ∧ P₁ ≫ P₂ = 0 ∧ P₂ ≫ P₁ = 0) ∧
    (let Q₁ := RII.betaActual (P := P) (k := k) ≫ RII.edgePA
      let Q₂ := RII.edgePC (P := P) (k := k) ≫ RII.gammaActual +
        (RII.betaActual ≫ RII.edgePB) ≫ RII.edgePD ≫ RII.gammaActual
      Q₁ + Q₂ = 𝟙 _ ∧ Q₁ ≫ Q₁ = Q₁ ∧ Q₂ ≫ Q₂ = Q₂ ∧ Q₁ ≫ Q₂ = 0 ∧ Q₂ ≫ Q₁ = 0) :=
  ⟨riiDiamond_orthogonal_splitting_left RII.edgePA RII.edgePB RII.edgePC RII.edgePD
      parallelCx_square RII.betaActual RII.gammaActual RII.edgePA_betaActual
      RII.gammaActual_edgePC RII.gammaActual_betaActual RII.middleActual,
   riiDiamond_orthogonal_splitting_right RII.edgePA RII.edgePB RII.edgePC RII.edgePD
      parallelCx_square RII.betaActual RII.gammaActual RII.edgePA_betaActual
      RII.gammaActual_edgePC RII.gammaActual_betaActual RII.middleActual⟩

/-- The antiparallel RII contraction built via `FourCube.extractIso` + `RIIDiamond.equiv` +
`singleIso isoC.symm 0`, constructed directly from the 12 pure leaves. -/
def antiparallelDiamondSDR :
    StrongDeformationRetract (RII.antiCx (P := P) (k := k)) (Cx.single swapArcs 0) := by
  let K := RII.antiCx (P := P) (k := k)
  let e : K ≅ Cx.FourCube.target K.d_deg K.d_comp_d antiCx_deg :=
    Cx.FourCube.extractIso K.X.X K.deg K.d K.d_deg K.d_comp_d antiCx_deg
  have hneck : RII.beta (P := P) (k := k) ≫ RII.edgeA + RII.edgeC ≫ RII.gamma +
      (RII.beta ≫ RII.edgeB) ≫ RII.edgeD ≫ RII.gamma = 𝟙 _ := by
    simpa only [RII.neck, Category.assoc] using RII.neck_id (P := P) (k := k)
  let r := riiDiamondSDR RII.edgeA RII.edgeB RII.edgeC RII.edgeD
    (Cx.FourCube.square K.d_deg K.d_comp_d antiCx_deg) RII.beta RII.gamma
    RII.edgeA_beta RII.gamma_edgeC RII.gamma_beta hneck
  exact (r.isoComp e).compIso (Cx.singleIso RII.isoC.symm 0)

/-- The named projection `RII.antiparallelProjection` from `TwoMaps` agrees strictly with the
forward map of `antiparallelDiamondSDR`. -/
theorem antiparallelProjection_eq_diamond :
    RII.antiparallelProjection (P := P) (k := k) =
      (antiparallelDiamondSDR (P := P) (k := k)).equiv.hom := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (_ : Unit) => ?_
  rcases p with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [RII.antiparallelProjection, antiparallelDiamondSDR,
    StrongDeformationRetract.compIso, StrongDeformationRetract.isoComp, riiDiamondSDR,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.FourCube.extractIso, Cx.FourCube.toHom,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.projection, Cx.singleIso, Cx.singleMap,
    Iso.symm_hom, Cx.comp_f, Mat_.comp_apply, Cx.FourCube.toMatrix,
    Cx.RIIDiamond.projectionMatrix, Cx.single, Cx.FourCube.target, Cx.RIIDiamond.complex,
    Cx.RIIDiamond.obj, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Limits.zero_comp, zero_add, Preadditive.neg_comp, Preadditive.comp_neg, neg_zero,
    Limits.comp_zero, add_zero, Category.id_comp, Category.assoc]
  erw [Category.id_comp]

/-- The named inclusion `RII.antiparallelInclusion` from `TwoMaps` agrees strictly with the
backward map of `antiparallelDiamondSDR`. -/
theorem antiparallelInclusion_eq_diamond :
    RII.antiparallelInclusion (P := P) (k := k) =
      (antiparallelDiamondSDR (P := P) (k := k)).equiv.inv := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (_ : Unit) (p : Bool × Bool) => ?_
  rcases p with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [RII.antiparallelInclusion, antiparallelDiamondSDR,
    StrongDeformationRetract.compIso, StrongDeformationRetract.isoComp, riiDiamondSDR,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.FourCube.extractIso, Cx.FourCube.fromHom,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.inclusion, Cx.singleIso, Cx.singleMap,
    Iso.symm_inv, Cx.comp_f, Mat_.comp_apply, Cx.FourCube.fromMatrix,
    Cx.RIIDiamond.inclusionMatrix, Cx.single, Cx.FourCube.target, Cx.RIIDiamond.complex,
    Cx.RIIDiamond.obj, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Limits.zero_comp, zero_add, Preadditive.neg_comp, Preadditive.comp_neg,
    Limits.comp_zero, add_zero, Category.id_comp, Category.assoc]
  · erw [Category.comp_id]
  · erw [Category.comp_id]

/-- Explicit contracting homotopy matrix on `RII.antiCx`: `-beta` at
`(true, false) → (false, false)` and `-gamma` at `(true, true) → (true, false)`. -/
def antiparallelHomotopyMatrix :
    (RII.antiCx (P := P) (k := k)).X ⟶ (RII.antiCx (P := P) (k := k)).X :=
  fun p => match p with
    | (true, false) => fun | (false, false) => -RII.beta | _ => 0
    | (true, true) => fun | (true, false) => -RII.gamma | _ => 0
    | _ => fun _ => 0

/-- The explicit homotopy matrix on `RII.antiCx` agrees entrywise with the transported homotopy
of `antiparallelDiamondSDR`. -/
theorem antiparallelHomotopyMatrix_eq_diamond :
    antiparallelHomotopyMatrix (P := P) (k := k) =
      (antiparallelDiamondSDR (P := P) (k := k)).homotopy.h := by
  apply Mat_.hom_ext
  intro p q
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [antiparallelHomotopyMatrix, antiparallelDiamondSDR,
    StrongDeformationRetract.compIso, StrongDeformationRetract.isoComp, riiDiamondSDR,
    Cx.FourCube.extractIso, Cx.FourCube.toHom, Cx.FourCube.fromHom, Cx.FourCube.toMatrix,
    Cx.FourCube.fromMatrix, Cx.RIIDiamond.homotopyMatrix, Cx.FourCube.target,
    Cx.RIIDiamond.complex, Cx.RIIDiamond.obj, Mat_.comp_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, Limits.zero_comp, Limits.comp_zero, zero_add, add_zero,
    Category.id_comp]
  all_goals erw [Category.comp_id]

/-- **Antiparallel RII Strong Deformation Retract:** upgrades `RII.antiparallelProjection` and
`RII.antiparallelInclusion` to a full five-axiom `StrongDeformationRetract` with explicit
homotopy `antiparallelHomotopyMatrix`. -/
def antiparallelR2SDR :
    StrongDeformationRetract (RII.antiCx (P := P) (k := k)) (Cx.single swapArcs 0) where
  equiv :=
    { hom := RII.antiparallelProjection
      inv := RII.antiparallelInclusion
      hom_inv := by
        rw [antiparallelProjection_eq_diamond, antiparallelInclusion_eq_diamond]
        exact (antiparallelDiamondSDR (P := P) (k := k)).equiv.hom_inv
      inv_hom := Cx.Homotopic.of_eq RII.antiparallelInclusion_projection }
  retract := RII.antiparallelInclusion_projection
  homotopy :=
    { h := antiparallelHomotopyMatrix
      deg := by
        rw [antiparallelHomotopyMatrix_eq_diamond]
        exact (antiparallelDiamondSDR (P := P) (k := k)).homotopy.deg
      eq := by
        change (RII.antiparallelProjection ≫ RII.antiparallelInclusion).f =
          RII.antiCx.d ≫ antiparallelHomotopyMatrix +
            antiparallelHomotopyMatrix ≫ RII.antiCx.d + (𝟙 RII.antiCx : _ ⟶ _).f
        rw [antiparallelProjection_eq_diamond, antiparallelInclusion_eq_diamond,
          antiparallelHomotopyMatrix_eq_diamond]
        exact (antiparallelDiamondSDR (P := P) (k := k)).homotopy.eq }
  homotopy_sq := by
    change antiparallelHomotopyMatrix ≫ antiparallelHomotopyMatrix = 0
    rw [antiparallelHomotopyMatrix_eq_diamond]
    exact (antiparallelDiamondSDR (P := P) (k := k)).homotopy_sq
  homotopy_hom := by
    change antiparallelHomotopyMatrix ≫ RII.antiparallelProjection.f = 0
    rw [antiparallelProjection_eq_diamond, antiparallelHomotopyMatrix_eq_diamond]
    exact (antiparallelDiamondSDR (P := P) (k := k)).homotopy_hom
  inv_homotopy := by
    change RII.antiparallelInclusion.f ≫ antiparallelHomotopyMatrix = 0
    rw [antiparallelInclusion_eq_diamond, antiparallelHomotopyMatrix_eq_diamond]
    exact (antiparallelDiamondSDR (P := P) (k := k)).inv_homotopy

/-- The parallel RII contraction built via `FourCubeSwap.extractIso` + `RIIDiamond.equiv` +
`singleIso (normV ≪≫ isoC.symm) 0` as a full five-axiom `StrongDeformationRetract`. -/
def parallelDiamondSDR :
    StrongDeformationRetract (RII.parallelCx (P := P) (k := k)) (Cx.single swapArcs 0) := by
  let K := RII.parallelCx (P := P) (k := k)
  let e : K ≅ Cx.FourCubeSwap.target K.d_deg K.d_comp_d parallelCx_deg :=
    Cx.FourCubeSwap.extractIso K.X.X K.deg K.d K.d_deg K.d_comp_d parallelCx_deg
  let r := riiDiamondSDR RII.edgePA RII.edgePB RII.edgePC RII.edgePD
    (Cx.FourCubeSwap.square K.d_deg K.d_comp_d parallelCx_deg) RII.betaActual RII.gammaActual
    RII.edgePA_betaActual RII.gammaActual_edgePC RII.gammaActual_betaActual RII.middleActual
  exact (r.isoComp e).compIso (Cx.singleIso (RII.normV ≪≫ RII.isoC.symm) 0)

/-- The forward map of `parallelDiamondSDR` equals `RII.Parallel.projection` on the nose. -/
theorem parallelProjection_eq_diamond :
    RII.Parallel.projection (P := P) (k := k) =
      (parallelDiamondSDR (P := P) (k := k)).equiv.hom :=
  RII.Parallel.projection_eq_contraction

/-- The backward map of `parallelDiamondSDR` equals `RII.Parallel.inclusion` on the nose. -/
theorem parallelInclusion_eq_diamond :
    RII.Parallel.inclusion (P := P) (k := k) =
      (parallelDiamondSDR (P := P) (k := k)).equiv.inv :=
  RII.Parallel.inclusion_eq_contraction

/-- Explicit contracting homotopy matrix on `RII.parallelCx`: `-betaActual` at
`(false, true) → (false, false)` and `-gammaActual` at `(true, true) → (false, true)`. -/
def parallelHomotopyMatrix :
    (RII.parallelCx (P := P) (k := k)).X ⟶ (RII.parallelCx (P := P) (k := k)).X :=
  fun p => match p with
    | (false, true) => fun | (false, false) => -RII.betaActual | _ => 0
    | (true, true) => fun | (false, true) => -RII.gammaActual | _ => 0
    | _ => fun _ => 0

/-- The explicit homotopy matrix on `RII.parallelCx` agrees entrywise with the transported
homotopy of `parallelDiamondSDR`. -/
theorem parallelHomotopyMatrix_eq_diamond :
    parallelHomotopyMatrix (P := P) (k := k) =
      (parallelDiamondSDR (P := P) (k := k)).homotopy.h := by
  apply Mat_.hom_ext
  intro p q
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [parallelHomotopyMatrix, parallelDiamondSDR,
    StrongDeformationRetract.compIso, StrongDeformationRetract.isoComp, riiDiamondSDR,
    Cx.FourCubeSwap.extractIso, Cx.FourCubeSwap.toHom, Cx.FourCubeSwap.fromHom,
    Cx.FourCubeSwap.toMatrix, Cx.FourCubeSwap.fromMatrix, Cx.RIIDiamond.homotopyMatrix,
    Cx.FourCubeSwap.target, Cx.RIIDiamond.complex, Cx.RIIDiamond.obj, Mat_.comp_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Limits.zero_comp, Limits.comp_zero, zero_add,
    add_zero, Category.id_comp]
  all_goals erw [Category.comp_id]

/-- **Parallel RII Strong Deformation Retract:** upgrades `RII.Parallel.equiv` to a full
five-axiom `StrongDeformationRetract` with explicit homotopy `parallelHomotopyMatrix`. -/
def parallelR2SDR :
    StrongDeformationRetract (RII.parallelCx (P := P) (k := k)) (Cx.single swapArcs 0) where
  equiv := RII.Parallel.equiv
  retract := RII.Parallel.inclusion_projection
  homotopy :=
    { h := parallelHomotopyMatrix
      deg := by
        rw [parallelHomotopyMatrix_eq_diamond]
        exact (parallelDiamondSDR (P := P) (k := k)).homotopy.deg
      eq := by
        change (RII.Parallel.projection ≫ RII.Parallel.inclusion).f =
          RII.parallelCx.d ≫ parallelHomotopyMatrix +
            parallelHomotopyMatrix ≫ RII.parallelCx.d + (𝟙 RII.parallelCx : _ ⟶ _).f
        rw [parallelProjection_eq_diamond, parallelInclusion_eq_diamond,
          parallelHomotopyMatrix_eq_diamond]
        exact (parallelDiamondSDR (P := P) (k := k)).homotopy.eq }
  homotopy_sq := by
    change parallelHomotopyMatrix ≫ parallelHomotopyMatrix = 0
    rw [parallelHomotopyMatrix_eq_diamond]
    exact (parallelDiamondSDR (P := P) (k := k)).homotopy_sq
  homotopy_hom := by
    change parallelHomotopyMatrix ≫ RII.Parallel.projection.f = 0
    rw [parallelProjection_eq_diamond, parallelHomotopyMatrix_eq_diamond]
    exact (parallelDiamondSDR (P := P) (k := k)).homotopy_hom
  inv_homotopy := by
    change RII.Parallel.inclusion.f ≫ parallelHomotopyMatrix = 0
    rw [parallelInclusion_eq_diamond, parallelHomotopyMatrix_eq_diamond]
    exact (parallelDiamondSDR (P := P) (k := k)).inv_homotopy

/-- Matrix formula for `Parallel.survivorIso.inv`: it equals `isoC.inv` on colourings
(since `normV` acts by the admissible-state projector). -/
theorem parallel_survivorIso_inv_val :
    (RII.Parallel.survivorIso (P := P) (k := k)).inv.val =
      (RII.isoC (P := P) (k := k)).inv.val := by
  change ((RII.normV (P := P) (k := k)).hom.val ⬝ (RII.isoC (P := P) (k := k)).inv.val) = _
  rw [show (RII.normV (P := P) (k := k)).hom.val = (Web.bigonResolution false true).proj by
    exact (RII.webIso_hom_val 0 RII.par_webV).trans (congrArg
      (fun W : Web Bool (Bool ⊕ Bool) => (W.proj : Matrix _ _ R)) RII.par_webV)]
  exact congrArg Subtype.val (Category.id_comp (RII.isoC (P := P) (k := k)).inv)

/-- Matrix formula for `Parallel.survivorIso.hom`: it equals `isoC.hom` on colourings. -/
theorem parallel_survivorIso_hom_val :
    (RII.Parallel.survivorIso (P := P) (k := k)).hom.val =
      (RII.isoC (P := P) (k := k)).hom.val := by
  change ((RII.isoC (P := P) (k := k)).hom.val ⬝ (RII.normV (P := P) (k := k)).inv.val) = _
  rw [show (RII.normV (P := P) (k := k)).inv.val = (Web.bigonResolution false true).proj by
    exact RII.webIso_inv_val 0 RII.par_webV]
  exact congrArg Subtype.val (Category.comp_id (RII.isoC (P := P) (k := k)).hom)

/-- **Antiparallel–Parallel Surviving-Vertex Transpose Duality:**
on the surviving matching vertex, `Parallel.projection` is the matrix transpose of
`antiparallelInclusion`, and `Parallel.inclusion` is the matrix transpose of
`antiparallelProjection`. -/
theorem r2_survivor_transpose_duality :
    ((RII.Parallel.projection (P := P) (k := k)).f (true, false) ()).val =
        ((RII.antiparallelInclusion (P := P) (k := k)).f () (false, true)).val.transpose ∧
      ((RII.Parallel.inclusion (P := P) (k := k)).f () (true, false)).val =
        ((RII.antiparallelProjection (P := P) (k := k)).f (false, true) ()).val.transpose := by
  constructor
  · change (RII.Parallel.survivorIso (P := P) (k := k)).inv.val =
      (RII.isoC (P := P) (k := k)).hom.val.transpose
    rw [parallel_survivorIso_inv_val, RII.isoC_inv_val]
  · change (RII.Parallel.survivorIso (P := P) (k := k)).hom.val =
      (RII.isoC (P := P) (k := k)).inv.val.transpose
    rw [parallel_survivorIso_hom_val, RII.isoC_inv_val, Matrix.transpose_transpose]

/-- **Antiparallel–Parallel Circle-Vertex Signed-Transpose Duality:**
on the circle vertex, `Parallel.projection` is minus the transpose of `antiparallelInclusion`,
and `Parallel.inclusion` is minus the transpose of `antiparallelProjection`. -/
theorem r2_circle_transpose_duality :
    ((RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val =
        -(((RII.antiparallelInclusion (P := P) (k := k)).f () (true, false)).val.transpose) ∧
      ((RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val =
        -(((RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val.transpose) := by
  constructor
  · change (-(RII.betaActual (P := P) (k := k) ≫ RII.edgePB) ≫ RII.Parallel.survivorIso.inv).val =
      -((RII.isoC (P := P) (k := k)).hom ≫ (-(RII.edgeD ≫ RII.gamma))).val.transpose
    simp only [comp_val, neg_val, Preadditive.comp_neg, RII.betaActual_val, RII.edgePB_val,
      parallel_survivorIso_inv_val, RII.isoC_inv_val, Matrix.neg_mul, neg_neg,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]
  · change ((RII.Parallel.survivorIso (P := P) (k := k)).hom ≫
        (-(RII.edgePD ≫ RII.gammaActual))).val =
      -((-(RII.beta (P := P) (k := k) ≫ RII.edgeB) ≫ RII.isoC.inv)).val.transpose
    simp only [comp_val, neg_val, Preadditive.comp_neg, RII.edgePD_val, RII.gammaActual_val,
      parallel_survivorIso_hom_val, RII.isoC_inv_val, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Antiparallel–Parallel Contracting-Homotopy Transpose Duality:**
the two nonzero entries of `parallelHomotopyMatrix` are signed transposes of the two nonzero
entries of `antiparallelHomotopyMatrix` (with `(true, false) ↔ (true, true)` swapped). -/
theorem r2_homotopy_transpose_duality :
    (parallelHomotopyMatrix (P := P) (k := k) (false, true) (false, false)).val =
        -((antiparallelHomotopyMatrix (P := P) (k := k) (true, true) (true, false)).val.transpose) ∧
      (parallelHomotopyMatrix (P := P) (k := k) (true, true) (false, true)).val =
        (antiparallelHomotopyMatrix (P := P) (k := k) (true, false) (false, false)).val.transpose :=
  by
  constructor
  · change (-RII.betaActual (P := P) (k := k)).val = -((-RII.gamma).val.transpose)
    rw [neg_val, neg_val, RII.betaActual_val, neg_neg, Matrix.transpose_neg, neg_neg]
  · change (-RII.gammaActual (P := P) (k := k)).val = (-RII.beta).val.transpose
    rw [neg_val, neg_val, RII.gammaActual_val, Matrix.transpose_neg]

/-- The direct homotopy equivalence `antiCx ≃ parallelCx` factoring through the common surviving
single-term complex `Cx.single swapArcs 0`. -/
def antiToParallelEquiv :
    Cx.HEquiv (RII.antiCx (P := P) (k := k)) (RII.parallelCx (P := P) (k := k)) :=
  (antiparallelR2SDR (P := P) (k := k)).equiv.trans (parallelR2SDR (P := P) (k := k)).equiv.symm

/-- Strict intertwining and algebraic coherence laws for `antiToParallelEquiv`:
it intertwines both projections and inclusions on the nose, its round-trip composites coincide
with the two R2 chain projectors, and both maps are strictly von Neumann regular. -/
theorem antiToParallelEquiv_coherence :
    ((antiToParallelEquiv (P := P) (k := k)).hom ≫ RII.Parallel.projection =
        RII.antiparallelProjection) ∧
      ((antiToParallelEquiv (P := P) (k := k)).inv ≫ RII.antiparallelProjection =
        RII.Parallel.projection) ∧
      (RII.antiparallelInclusion ≫ (antiToParallelEquiv (P := P) (k := k)).hom =
        RII.Parallel.inclusion) ∧
      (RII.Parallel.inclusion ≫ (antiToParallelEquiv (P := P) (k := k)).inv =
        RII.antiparallelInclusion) ∧
      ((antiToParallelEquiv (P := P) (k := k)).hom ≫ (antiToParallelEquiv (P := P) (k := k)).inv =
        RII.antiparallelProjection ≫ RII.antiparallelInclusion) ∧
      ((antiToParallelEquiv (P := P) (k := k)).inv ≫ (antiToParallelEquiv (P := P) (k := k)).hom =
        RII.Parallel.projection ≫ RII.Parallel.inclusion) ∧
      ((antiToParallelEquiv (P := P) (k := k)).hom ≫ (antiToParallelEquiv (P := P) (k := k)).inv ≫
        (antiToParallelEquiv (P := P) (k := k)).hom =
          (antiToParallelEquiv (P := P) (k := k)).hom) ∧
      ((antiToParallelEquiv (P := P) (k := k)).inv ≫ (antiToParallelEquiv (P := P) (k := k)).hom ≫
        (antiToParallelEquiv (P := P) (k := k)).inv =
          (antiToParallelEquiv (P := P) (k := k)).inv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (RII.antiparallelProjection ≫ RII.Parallel.inclusion) ≫ RII.Parallel.projection = _
    rw [Category.assoc, RII.Parallel.inclusion_projection, Category.comp_id]
  · change (RII.Parallel.projection ≫ RII.antiparallelInclusion) ≫ RII.antiparallelProjection = _
    rw [Category.assoc, RII.antiparallelInclusion_projection, Category.comp_id]
  · change RII.antiparallelInclusion ≫ (RII.antiparallelProjection ≫ RII.Parallel.inclusion) = _
    rw [← Category.assoc, RII.antiparallelInclusion_projection, Category.id_comp]
  · change RII.Parallel.inclusion ≫ (RII.Parallel.projection ≫ RII.antiparallelInclusion) = _
    rw [← Category.assoc, RII.Parallel.inclusion_projection, Category.id_comp]
  · change (RII.antiparallelProjection ≫ RII.Parallel.inclusion) ≫
      (RII.Parallel.projection ≫ RII.antiparallelInclusion) = _
    rw [Category.assoc, ← Category.assoc RII.Parallel.inclusion, RII.Parallel.inclusion_projection,
      Category.id_comp]
  · change (RII.Parallel.projection ≫ RII.antiparallelInclusion) ≫
      (RII.antiparallelProjection ≫ RII.Parallel.inclusion) = _
    rw [Category.assoc, ← Category.assoc RII.antiparallelInclusion,
      RII.antiparallelInclusion_projection, Category.id_comp]
  · change (RII.antiparallelProjection ≫ RII.Parallel.inclusion) ≫
      (RII.Parallel.projection ≫ RII.antiparallelInclusion) ≫
      (RII.antiparallelProjection ≫ RII.Parallel.inclusion) =
      RII.antiparallelProjection ≫ RII.Parallel.inclusion
    calc
      (RII.antiparallelProjection ≫ RII.Parallel.inclusion) ≫
          (RII.Parallel.projection ≫ RII.antiparallelInclusion) ≫
          (RII.antiparallelProjection ≫ RII.Parallel.inclusion)
          = RII.antiparallelProjection ≫ (RII.Parallel.inclusion ≫ RII.Parallel.projection) ≫
              (RII.antiparallelInclusion ≫ RII.antiparallelProjection) ≫
              RII.Parallel.inclusion := by simp only [Category.assoc]
      _ = RII.antiparallelProjection ≫ RII.Parallel.inclusion := by
            rw [RII.Parallel.inclusion_projection, RII.antiparallelInclusion_projection,
              Category.id_comp, Category.id_comp]
  · change (RII.Parallel.projection ≫ RII.antiparallelInclusion) ≫
      (RII.antiparallelProjection ≫ RII.Parallel.inclusion) ≫
      (RII.Parallel.projection ≫ RII.antiparallelInclusion) =
      RII.Parallel.projection ≫ RII.antiparallelInclusion
    calc
      (RII.Parallel.projection ≫ RII.antiparallelInclusion) ≫
          (RII.antiparallelProjection ≫ RII.Parallel.inclusion) ≫
          (RII.Parallel.projection ≫ RII.antiparallelInclusion)
          = RII.Parallel.projection ≫ (RII.antiparallelInclusion ≫ RII.antiparallelProjection) ≫
              (RII.Parallel.inclusion ≫ RII.Parallel.projection) ≫
              RII.antiparallelInclusion := by simp only [Category.assoc]
      _ = RII.Parallel.projection ≫ RII.antiparallelInclusion := by
            rw [RII.antiparallelInclusion_projection, RII.Parallel.inclusion_projection,
              Category.id_comp, Category.id_comp]

/-- `RII.qshift n` acts by the identity on underlying foam matrices. -/
theorem qshift_map_val (n : ℤ) {X Y : FoamCat P k Bool} (f : X ⟶ Y) :
    ((RII.qshift (P := P) (k := k) n).map f).val = f.val := rfl

/-- `RII.qshift 0` is the identity functor on objects. -/
theorem qshift_zero_obj (X : FoamCat P k Bool) :
    (RII.qshift (P := P) (k := k) 0).obj X = X := by
  cases X
  simp [RII.qshift]

/-- Composing `RII.qshift m` and `RII.qshift n` adds the quantum shifts. -/
theorem qshift_comp_obj (m n : ℤ) (X : FoamCat P k Bool) :
    (RII.qshift (P := P) (k := k) n).obj ((RII.qshift m).obj X) =
      (RII.qshift (m + n)).obj X := by
  cases X
  simp [RII.qshift, add_assoc]

/-- **Section 2 Package:** Unifies `TwoMaps`, `TwoRelations`, `ParallelMaps`, and `TwoParallel` —
full five-axiom SDRs for both antiparallel and parallel R2 moves, orthogonal idempotent
splittings of both circle vertices, complete signed-transpose duality across edges/foams/maps/
homotopies, and the direct `antiCx ≃ parallelCx` equivalence. -/
structure AntiparallelParallelR2Package (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Full five-axiom SDR for antiparallel Reidemeister II. -/
  antiSDR : StrongDeformationRetract (RII.antiCx (P := P) (k := k)) (Cx.single swapArcs 0)
  /-- Full five-axiom SDR for parallel Reidemeister II. -/
  parallelSDR : StrongDeformationRetract (RII.parallelCx (P := P) (k := k)) (Cx.single swapArcs 0)
  /-- Direct homotopy equivalence `antiCx ≃ parallelCx` factoring through `Cx.single swapArcs 0`. -/
  antiToParallel :
    Cx.HEquiv (RII.antiCx (P := P) (k := k)) (RII.parallelCx (P := P) (k := k))
  /-- Signed square relations for both antiparallel and parallel cubes. -/
  squareRelations :
    (RII.edgeA (P := P) (k := k) ≫ RII.edgeC + RII.edgeB ≫ RII.edgeD = 0) ∧
      (RII.edgePA (P := P) (k := k) ≫ RII.edgePC + RII.edgePB ≫ RII.edgePD = 0)
  /-- Neck-cutting identities on both circle vertices. -/
  neckIdentities :
    (RII.neck (P := P) (k := k) = 𝟙 _) ∧
      (RII.betaActual (P := P) (k := k) ≫ RII.edgePA + RII.edgePC ≫ RII.gammaActual +
        (RII.betaActual ≫ RII.edgePB) ≫ RII.edgePD ≫ RII.gammaActual = 𝟙 _)
  /-- Complete signed-transpose duality on all four edges and both cap/cup foams. -/
  edgeFoamTransposeDuality :
    ((RII.edgePA (P := P) (k := k)).val = -(RII.edgeC (P := P) (k := k)).val.transpose) ∧
      ((RII.edgePB (P := P) (k := k)).val = (RII.edgeD (P := P) (k := k)).val.transpose) ∧
      ((RII.edgePC (P := P) (k := k)).val = (RII.edgeA (P := P) (k := k)).val.transpose) ∧
      ((RII.edgePD (P := P) (k := k)).val = -(RII.edgeB (P := P) (k := k)).val.transpose) ∧
      ((RII.betaActual (P := P) (k := k)).val = -(RII.gamma (P := P) (k := k)).val.transpose) ∧
      ((RII.gammaActual (P := P) (k := k)).val = (RII.beta (P := P) (k := k)).val.transpose)
  /-- Complete signed-transpose duality on both surviving and circle chain-map entries. -/
  chainMapTransposeDuality :
    (((RII.Parallel.projection (P := P) (k := k)).f (true, false) ()).val =
        ((RII.antiparallelInclusion (P := P) (k := k)).f () (false, true)).val.transpose) ∧
      (((RII.Parallel.inclusion (P := P) (k := k)).f () (true, false)).val =
        ((RII.antiparallelProjection (P := P) (k := k)).f (false, true) ()).val.transpose) ∧
      (((RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val =
        -(((RII.antiparallelInclusion (P := P) (k := k)).f () (true, false)).val.transpose)) ∧
      (((RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val =
        -(((RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val.transpose))
  /-- Signed-transpose duality on the two explicit contracting homotopies. -/
  homotopyTransposeDuality :
    ((parallelHomotopyMatrix (P := P) (k := k) (false, true) (false, false)).val =
        -((antiparallelHomotopyMatrix (P := P) (k := k) (true, true)
          (true, false)).val.transpose)) ∧
      ((parallelHomotopyMatrix (P := P) (k := k) (true, true) (false, true)).val =
        (antiparallelHomotopyMatrix (P := P) (k := k) (true, false)
          (false, false)).val.transpose)

/-- Canonical instance of `AntiparallelParallelR2Package`. -/
def antiparallelParallelR2Package : AntiparallelParallelR2Package P k where
  antiSDR := antiparallelR2SDR
  parallelSDR := parallelR2SDR
  antiToParallel := antiToParallelEquiv
  squareRelations := ⟨antiCx_square, parallelCx_square⟩
  neckIdentities := ⟨RII.neck_id, RII.middleActual⟩
  edgeFoamTransposeDuality :=
    ⟨RII.edgePA_val, RII.edgePB_val, RII.edgePC_val, RII.edgePD_val,
     RII.betaActual_val, RII.gammaActual_val⟩
  chainMapTransposeDuality :=
    ⟨r2_survivor_transpose_duality.left, r2_survivor_transpose_duality.right,
     r2_circle_transpose_duality.left, r2_circle_transpose_duality.right⟩
  homotopyTransposeDuality := r2_homotopy_transpose_duality

end AntiparallelParallelR2

/-! ## Section 3: Four-Term & Four-Term Swap Cube Models Package -/

section FourTermCubeModels

variable {A : Type*} [Category A] [Preadditive A]

/-- Exact characterization of the 4 active forward edges of the two-crossing diamond cube:
out of all 16 pairs `(p, q)`, precisely `(ff→tf)`, `(ff→ft)`, `(tf→tt)`, and `(ft→tt)` raise
`RIIDiamond.degree` by `1`. -/
theorem diamond_active_edge_iff (p q : Bool × Bool) :
    Cx.RIIDiamond.degree q = Cx.RIIDiamond.degree p + 1 ↔
      (p = (false, false) ∧ q = (true, false)) ∨
        (p = (false, false) ∧ q = (false, true)) ∨
        (p = (true, false) ∧ q = (true, true)) ∨
        (p = (false, true) ∧ q = (true, true)) := by
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;> decide

/-- Given `hd : IsHomog n n 1 δ` and `hdeg : ∀ p, n p = Cx.RIIDiamond.degree p`, all 12
non-edge differential entries of the two-crossing complex vanish. -/
theorem fourCube_d_zero_of_not_edge {W : Bool × Bool → A} {n : Bool × Bool → ℤ}
    {δ : Cx.FourCube.obj W ⟶ Cx.FourCube.obj W} (hd : IsHomog n n 1 δ)
    (hdeg : ∀ p, n p = Cx.RIIDiamond.degree p) (p q : Bool × Bool)
    (hnot : ¬((p = (false, false) ∧ q = (true, false)) ∨
      (p = (false, false) ∧ q = (false, true)) ∨
      (p = (true, false) ∧ q = (true, true)) ∨
      (p = (false, true) ∧ q = (true, true)))) : δ p q = 0 :=
  Cx.FourCube.d_zero hd hdeg p q (mt (diamond_active_edge_iff p q).mp hnot)

/-- The canonical middle-vertex swap isomorphism intertwining `FourCube.target` and
`FourCubeSwap.target` for any two-crossing complex. -/
def diamondSwapIso (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : Cx.FourCube.obj W ⟶ Cx.FourCube.obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = Cx.RIIDiamond.degree p) :
    Cx.FourCube.target hd hsq hdeg ≅ Cx.FourCubeSwap.target hd hsq hdeg :=
  (Cx.FourCube.extractIso W n δ hd hsq hdeg).symm ≪≫
    Cx.FourCubeSwap.extractIso W n δ hd hsq hdeg

/-- Strict commuting triangle: `FourCube.extractIso` followed by `diamondSwapIso` equals
`FourCubeSwap.extractIso` on the nose. -/
theorem fourCube_comp_diamondSwapIso (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : Cx.FourCube.obj W ⟶ Cx.FourCube.obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = Cx.RIIDiamond.degree p) :
    (Cx.FourCube.extractIso W n δ hd hsq hdeg).hom ≫
        (diamondSwapIso W n δ hd hsq hdeg).hom =
      (Cx.FourCubeSwap.extractIso W n δ hd hsq hdeg).hom := by
  simp only [diamondSwapIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]

/-- Strict reverse commuting triangle: `FourCubeSwap.extractIso` followed by `diamondSwapIso.inv`
equals `FourCube.extractIso` on the nose. -/
theorem fourCubeSwap_comp_diamondSwapIso_inv (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : Cx.FourCube.obj W ⟶ Cx.FourCube.obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = Cx.RIIDiamond.degree p) :
    (Cx.FourCubeSwap.extractIso W n δ hd hsq hdeg).hom ≫
        (diamondSwapIso W n δ hd hsq hdeg).inv =
      (Cx.FourCube.extractIso W n δ hd hsq hdeg).hom := by
  simp only [diamondSwapIso, Iso.trans_inv, Iso.symm_inv, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]

/-- Explicit matrix evaluation of `FourCube.fromMatrix W ≫ FourCubeSwap.toMatrix W`:
it fixes `(false, false)` and `(true, true)`, swaps `(true, false) ↔ (false, true)`, and vanishes
elsewhere. -/
theorem fourCube_from_comp_swap_to (W : Bool × Bool → A) (p q : Bool × Bool) :
    (Cx.FourCube.fromMatrix W ≫ Cx.FourCubeSwap.toMatrix W) p q =
      match p with
      | (false, false) => match q with | (false, false) => 𝟙 _ | _ => 0
      | (true, false) => match q with | (false, true) => 𝟙 _ | _ => 0
      | (false, true) => match q with | (true, false) => 𝟙 _ | _ => 0
      | (true, true) => match q with | (true, true) => 𝟙 _ | _ => 0 := by
  change (∑ r : Bool × Bool, Cx.FourCube.fromMatrix W p r ≫ Cx.FourCubeSwap.toMatrix W r q) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [Cx.FourCube.fromMatrix, Cx.FourCubeSwap.toMatrix]

/-- Explicit matrix evaluation of `FourCubeSwap.fromMatrix W ≫ FourCube.toMatrix W`:
it is the inverse involution swapping `(true, false) ↔ (false, true)`. -/
theorem fourCubeSwap_from_comp_to (W : Bool × Bool → A) (p q : Bool × Bool) :
    (Cx.FourCubeSwap.fromMatrix W ≫ Cx.FourCube.toMatrix W) p q =
      match p with
      | (false, false) => match q with | (false, false) => 𝟙 _ | _ => 0
      | (true, false) => match q with | (false, true) => 𝟙 _ | _ => 0
      | (false, true) => match q with | (true, false) => 𝟙 _ | _ => 0
      | (true, true) => match q with | (true, true) => 𝟙 _ | _ => 0 := by
  change (∑ r : Bool × Bool, Cx.FourCubeSwap.fromMatrix W p r ≫ Cx.FourCube.toMatrix W r q) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [Cx.FourCubeSwap.fromMatrix, Cx.FourCube.toMatrix]

/-- `Cx.singleMap` preserves identity morphisms. -/
theorem singleMap_id (X : A) (n : ℤ) : Cx.singleMap (𝟙 X) n = 𝟙 (Cx.single X n) := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  cases i; cases j
  change 𝟙 X = (𝟙 (Cx.single X n).X : _ ⟶ _) () ()
  erw [Mat_.id_apply_self]
  rfl

/-- `Cx.singleMap` preserves composition of morphisms. -/
theorem singleMap_comp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    Cx.singleMap (f ≫ g) n = Cx.singleMap f n ≫ Cx.singleMap g n := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  cases i; cases j
  change f ≫ g = ∑ _ : Unit, f ≫ g
  simp only [Fintype.sum_unique]

/-- `Cx.singleMap` maps zero morphisms to zero matrices. -/
theorem singleMap_zero (X Y : A) (n : ℤ) : (Cx.singleMap (0 : X ⟶ Y) n).f = 0 := by
  apply Mat_.hom_ext
  intro i j
  cases i; cases j
  rfl

/-- `Cx.singleMap` is additive on underlying chain-map matrices. -/
theorem singleMap_add {X Y : A} (f g : X ⟶ Y) (n : ℤ) :
    (Cx.singleMap (f + g) n).f = (Cx.singleMap f n).f + (Cx.singleMap g n).f := by
  apply Mat_.hom_ext
  intro i j
  cases i; cases j
  rfl

/-- `Cx.singleIso` preserves identity isomorphisms. -/
theorem singleIso_refl (X : A) (n : ℤ) :
    Cx.singleIso (Iso.refl X) n = Iso.refl (Cx.single X n) := by
  ext : 1
  exact singleMap_id X n

/-- `Cx.singleIso` commutes with `Iso.symm`. -/
theorem singleIso_symm {X Y : A} (e : X ≅ Y) (n : ℤ) :
    Cx.singleIso e.symm n = (Cx.singleIso e n).symm := by
  ext : 1
  rfl

/-- `Cx.singleIso` preserves composition of isomorphisms. -/
theorem singleIso_trans {X Y Z : A} (e : X ≅ Y) (f : Y ≅ Z) (n : ℤ) :
    Cx.singleIso (e ≪≫ f) n = Cx.singleIso e n ≪≫ Cx.singleIso f n := by
  ext : 1
  exact singleMap_comp e.hom f.hom n

/-- **Universal First-Middle Two-Crossing Contraction:**
given any two-crossing complex `(W, n, δ, hd, hsq)` with diamond degrees `hdeg` and cap/cup
morphisms `(β, γ)` cancelling the first middle vertex `(true, false)`, produces a full
five-axiom `StrongDeformationRetract` onto `Cx.single (W (false, true)) 0` via
`Cx.FourCube.extractIso` and `riiDiamondSDR`. -/
def contractFirstMiddle (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : Cx.FourCube.obj W ⟶ Cx.FourCube.obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = Cx.RIIDiamond.degree p)
    (β : W (true, false) ⟶ W (false, false)) (γ : W (true, true) ⟶ W (true, false))
    (ha : δ (false, false) (true, false) ≫ β = 𝟙 (W (false, false)))
    (hc : γ ≫ δ (true, false) (true, true) = 𝟙 (W (true, true)))
    (sphere : γ ≫ β = 0)
    (neck : β ≫ δ (false, false) (true, false) + δ (true, false) (true, true) ≫ γ +
      (β ≫ δ (false, false) (false, true)) ≫ δ (false, true) (true, true) ≫ γ =
      𝟙 (W (true, false))) :
    StrongDeformationRetract (Cx.FourCube.source W n δ hd hsq) (Cx.single (W (false, true)) 0) :=
  (riiDiamondSDR (δ (false, false) (true, false)) (δ (false, false) (false, true))
    (δ (true, false) (true, true)) (δ (false, true) (true, true))
    (Cx.FourCube.square hd hsq hdeg) β γ ha hc sphere neck).isoComp
    (Cx.FourCube.extractIso W n δ hd hsq hdeg)

/-- **Universal Second-Middle Two-Crossing Contraction:**
given any two-crossing complex `(W, n, δ, hd, hsq)` with diamond degrees `hdeg` and cap/cup
morphisms `(β, γ)` cancelling the second middle vertex `(false, true)`, produces a full
five-axiom `StrongDeformationRetract` onto `Cx.single (W (true, false)) 0` via
`Cx.FourCubeSwap.extractIso` and `riiDiamondSDR`. -/
def contractSecondMiddle (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : Cx.FourCubeSwap.obj W ⟶ Cx.FourCubeSwap.obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = Cx.RIIDiamond.degree p)
    (β : W (false, true) ⟶ W (false, false)) (γ : W (true, true) ⟶ W (false, true))
    (ha : δ (false, false) (false, true) ≫ β = 𝟙 (W (false, false)))
    (hc : γ ≫ δ (false, true) (true, true) = 𝟙 (W (true, true)))
    (sphere : γ ≫ β = 0)
    (neck : β ≫ δ (false, false) (false, true) + δ (false, true) (true, true) ≫ γ +
      (β ≫ δ (false, false) (true, false)) ≫ δ (true, false) (true, true) ≫ γ =
      𝟙 (W (false, true))) :
    StrongDeformationRetract (Cx.FourCubeSwap.source W n δ hd hsq)
      (Cx.single (W (true, false)) 0) :=
  (riiDiamondSDR (δ (false, false) (false, true)) (δ (false, false) (true, false))
    (δ (false, true) (true, true)) (δ (true, false) (true, true))
    (Cx.FourCubeSwap.square hd hsq hdeg) β γ ha hc sphere neck).isoComp
    (Cx.FourCubeSwap.extractIso W n δ hd hsq hdeg)

end FourTermCubeModels

section FourTermConcreteBridge

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Instantiating `contractFirstMiddle` on `antiCx` and post-composing with `singleIso isoC.symm 0`
recovers `antiparallelProjection` and `antiparallelInclusion` on the nose. -/
theorem contractFirstMiddle_antiCx_eq :
    let K := RII.antiCx (P := P) (k := k)
    let hneck : RII.beta (P := P) (k := k) ≫ RII.edgeA + RII.edgeC ≫ RII.gamma +
        (RII.beta ≫ RII.edgeB) ≫ RII.edgeD ≫ RII.gamma = 𝟙 _ := by
      simpa only [RII.neck, Category.assoc] using RII.neck_id (P := P) (k := k)
    let sdr := (contractFirstMiddle K.X.X K.deg K.d K.d_deg K.d_comp_d antiCx_deg
      RII.beta RII.gamma RII.edgeA_beta RII.gamma_edgeC RII.gamma_beta hneck).compIso
      (Cx.singleIso RII.isoC.symm 0)
    sdr.equiv.hom = RII.antiparallelProjection ∧
      sdr.equiv.inv = RII.antiparallelInclusion :=
  ⟨antiparallelProjection_eq_diamond.symm, antiparallelInclusion_eq_diamond.symm⟩

/-- Instantiating `contractSecondMiddle` on `parallelCx` and post-composing with
`singleIso (normV ≪≫ isoC.symm) 0` recovers `Parallel.projection` and `Parallel.inclusion`
on the nose. -/
theorem contractSecondMiddle_parallelCx_eq :
    let K := RII.parallelCx (P := P) (k := k)
    let sdr := (contractSecondMiddle K.X.X K.deg K.d K.d_deg K.d_comp_d parallelCx_deg
      RII.betaActual RII.gammaActual RII.edgePA_betaActual RII.gammaActual_edgePC
      RII.gammaActual_betaActual RII.middleActual).compIso
      (Cx.singleIso (RII.normV ≪≫ RII.isoC.symm) 0)
    sdr.equiv.hom = RII.Parallel.projection ∧
      sdr.equiv.inv = RII.Parallel.inclusion :=
  ⟨parallelProjection_eq_diamond.symm, parallelInclusion_eq_diamond.symm⟩

/-- **Section 3 Package:** Unifies `FourTerm` and `FourTermSwap` — exact 4-edge / 12-zero
classification, involutive middle-vertex swap isomorphism `diamondSwapIso` on both `antiCx` and
`parallelCx`, strict commuting triangles, and universal recovery of both R2 contractions. -/
structure FourTermCubeModelsPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Middle-vertex swap isomorphism between `FourCube.target` and `FourCubeSwap.target`
  for `antiCx`. -/
  antiSwapIso :
    Cx.FourCube.target (RII.antiCx (P := P) (k := k)).d_deg RII.antiCx.d_comp_d antiCx_deg ≅
      Cx.FourCubeSwap.target (RII.antiCx (P := P) (k := k)).d_deg RII.antiCx.d_comp_d antiCx_deg
  /-- Middle-vertex swap isomorphism between `FourCube.target` and `FourCubeSwap.target`
  for `parallelCx`. -/
  parallelSwapIso :
    Cx.FourCube.target (RII.parallelCx (P := P) (k := k)).d_deg RII.parallelCx.d_comp_d
        parallelCx_deg ≅
      Cx.FourCubeSwap.target (RII.parallelCx (P := P) (k := k)).d_deg RII.parallelCx.d_comp_d
        parallelCx_deg
  /-- Exact 4-edge classification of diamond degree transitions. -/
  edgeClassification : ∀ p q : Bool × Bool,
    Cx.RIIDiamond.degree q = Cx.RIIDiamond.degree p + 1 ↔
      (p = (false, false) ∧ q = (true, false)) ∨
        (p = (false, false) ∧ q = (false, true)) ∨
        (p = (true, false) ∧ q = (true, true)) ∨
        (p = (false, true) ∧ q = (true, true))
  /-- Commuting triangle on `antiCx`: `FourCube.extractIso ≫ antiSwapIso = FourCubeSwap.extractIso`.
  -/
  antiTriangle :
    (Cx.FourCube.extractIso (RII.antiCx (P := P) (k := k)).X.X RII.antiCx.deg RII.antiCx.d
        RII.antiCx.d_deg RII.antiCx.d_comp_d antiCx_deg).hom ≫ antiSwapIso.hom =
      (Cx.FourCubeSwap.extractIso (RII.antiCx (P := P) (k := k)).X.X RII.antiCx.deg RII.antiCx.d
        RII.antiCx.d_deg RII.antiCx.d_comp_d antiCx_deg).hom
  /-- Commuting triangle on `parallelCx`:
  `FourCube.extractIso ≫ parallelSwapIso = FourCubeSwap.extractIso`. -/
  parallelTriangle :
    (Cx.FourCube.extractIso (RII.parallelCx (P := P) (k := k)).X.X RII.parallelCx.deg
        RII.parallelCx.d RII.parallelCx.d_deg RII.parallelCx.d_comp_d parallelCx_deg).hom ≫
        parallelSwapIso.hom =
      (Cx.FourCubeSwap.extractIso (RII.parallelCx (P := P) (k := k)).X.X RII.parallelCx.deg
        RII.parallelCx.d RII.parallelCx.d_deg RII.parallelCx.d_comp_d parallelCx_deg).hom
  /-- Universal first-middle / second-middle contractions recover both named R2 chain-map pairs. -/
  universalRecovery :
    (RII.antiparallelProjection (P := P) (k := k) =
        (antiparallelDiamondSDR (P := P) (k := k)).equiv.hom) ∧
      (RII.antiparallelInclusion (P := P) (k := k) =
        (antiparallelDiamondSDR (P := P) (k := k)).equiv.inv) ∧
      (RII.Parallel.projection (P := P) (k := k) =
        (parallelDiamondSDR (P := P) (k := k)).equiv.hom) ∧
      (RII.Parallel.inclusion (P := P) (k := k) =
        (parallelDiamondSDR (P := P) (k := k)).equiv.inv)

/-- Canonical instance of `FourTermCubeModelsPackage`. -/
def fourTermCubeModelsPackage : FourTermCubeModelsPackage P k where
  antiSwapIso := diamondSwapIso (RII.antiCx (P := P) (k := k)).X.X RII.antiCx.deg RII.antiCx.d
    RII.antiCx.d_deg RII.antiCx.d_comp_d antiCx_deg
  parallelSwapIso := diamondSwapIso (RII.parallelCx (P := P) (k := k)).X.X RII.parallelCx.deg
    RII.parallelCx.d RII.parallelCx.d_deg RII.parallelCx.d_comp_d parallelCx_deg
  edgeClassification := diamond_active_edge_iff
  antiTriangle := fourCube_comp_diamondSwapIso (RII.antiCx (P := P) (k := k)).X.X RII.antiCx.deg
    RII.antiCx.d RII.antiCx.d_deg RII.antiCx.d_comp_d antiCx_deg
  parallelTriangle := fourCube_comp_diamondSwapIso (RII.parallelCx (P := P) (k := k)).X.X
    RII.parallelCx.deg RII.parallelCx.d RII.parallelCx.d_deg RII.parallelCx.d_comp_d parallelCx_deg
  universalRecovery :=
    ⟨antiparallelProjection_eq_diamond, antiparallelInclusion_eq_diamond,
     parallelProjection_eq_diamond, parallelInclusion_eq_diamond⟩

end FourTermConcreteBridge

/-! ## Section 4: Reidemeister I Curl Maps & Bare-Circle Coefficients Package -/

section ReidemeisterOneAndCoefficients

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Homological degree table for both local Reidemeister I curl complexes:
`posCurl` sits in degrees `-1, 0` and `negCurl` sits in degrees `0, 1`. -/
theorem curl_degree_table :
    ((posCurl (P := P) (k := k)).deg false = -1 ∧ (posCurl (P := P) (k := k)).deg true = 0) ∧
      ((negCurl (P := P) (k := k)).deg false = 0 ∧ (negCurl (P := P) (k := k)).deg true = 1) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Admissible states of `curlStrand` are in bijection with `Bool` (monochromatic states). -/
def curlStrandAdmEquiv :
    Bool ≃ {σ : Bool → Bool // (curlStrand (P := P) (k := k)).web.Adm σ} where
  toFun s := ⟨fun _ => s, (curlStrand_adm (fun _ => s)).mpr rfl⟩
  invFun s := s.val false
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext b
    cases b
    · rfl
    · exact (curlStrand_adm s.val).mp s.property

/-- Admissible states of `curlCircle` are in bijection with `Bool → Bool` (all 4 states). -/
def curlCircleAdmEquiv :
    (Bool → Bool) ≃ {σ : Bool → Bool // (curlCircle (P := P) (k := k)).web.Adm σ} where
  toFun σ := ⟨σ, curlCircle_adm σ⟩
  invFun s := s.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Exact admissible-state cardinalities of `curlStrand` (`2`) and `curlCircle` (`4`). -/
theorem curl_adm_cards :
    Nat.card {σ : Bool → Bool // (curlStrand (P := P) (k := k)).web.Adm σ} = 2 ∧
      Nat.card {σ : Bool → Bool // (curlCircle (P := P) (k := k)).web.Adm σ} = 4 := by
  constructor
  · rw [← Nat.card_congr (curlStrandAdmEquiv (P := P) (k := k)), Nat.card_eq_fintype_card]
    decide
  · rw [← Nat.card_congr (curlCircleAdmEquiv (P := P) (k := k)), Nat.card_eq_fintype_card]
    decide

/-- **Sphere-Relation Side Condition for Positive R1:**
`positiveCurlInclusionFoam ≫ positiveCurlContractionFoam = 0`, because the undotted cup followed
by the undotted cap vanishes by `circleCup_cap`. -/
theorem positiveCurlInclusionFoam_comp_contraction :
    positiveCurlInclusionFoam (P := P) (k := k) ≫ positiveCurlContractionFoam = 0 := by
  simp only [positiveCurlInclusionFoam, positiveCurlContractionFoam, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (curlCore (P := P) (k := k)).circleCup, circleCup_cap,
    Limits.zero_comp, Limits.comp_zero]

/-- **Sphere-Relation Side Condition for Negative R1:**
`negativeCurlContractionFoam ≫ negativeCurlProjectionFoam = 0`, likewise by `circleCup_cap`. -/
theorem negativeCurlContractionFoam_comp_projection :
    negativeCurlContractionFoam (P := P) (k := k) ≫ negativeCurlProjectionFoam = 0 := by
  simp only [negativeCurlContractionFoam, negativeCurlProjectionFoam, Category.assoc,
    eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (curlCore (P := P) (k := k)).circleCup, circleCup_cap,
    Limits.zero_comp, Limits.comp_zero]

/-- Explicit degree `-1` contracting homotopy matrix for the positive curl `posCurl`. -/
def posCurlHomotopyMatrix :
    (posCurl (P := P) (k := k)).X ⟶ (posCurl (P := P) (k := k)).X :=
  fun a b => match a, b with
    | true, false => -positiveCurlContractionFoam
    | _, _ => 0

/-- Explicit degree `-1` contracting homotopy matrix for the negative curl `negCurl`. -/
def negCurlHomotopyMatrix :
    (negCurl (P := P) (k := k)).X ⟶ (negCurl (P := P) (k := k)).X :=
  fun a b => match a, b with
    | true, false => -negativeCurlContractionFoam
    | _, _ => 0

private theorem posCurl_d_zero_of_ne (a b : Bool) (h : a ≠ false ∨ b ≠ true) :
    (posCurl (P := P) (k := k)).d a b = 0 := by
  cases a <;> cases b <;> first
    | exact (reindex curlEmb).map_zero _ _
    | exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim

private theorem negCurl_d_zero_of_ne (a b : Bool) (h : a ≠ false ∨ b ≠ true) :
    (negCurl (P := P) (k := k)).d a b = 0 := by
  cases a <;> cases b <;> first
    | exact (reindex curlEmb).map_zero _ _
    | exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim

/-- **Positive Reidemeister I Strong Deformation Retract:**
upgrades `reidemeisterOnePos` (`positiveCurlProjection`, `positiveCurlInclusion`) to a full
five-axiom `StrongDeformationRetract` with explicit homotopy `posCurlHomotopyMatrix`. -/
def posCurlSDR :
    StrongDeformationRetract (posCurl (P := P) (k := k))
      (Cx.single (curlStrand.shiftBy 1) 0) where
  equiv := reidemeisterOnePos
  retract := positiveCurlInclusion_projection
  homotopy :=
    { h := posCurlHomotopyMatrix
      deg := by rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
      eq := by
        refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
        simp only [reidemeisterOnePos, Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.add_apply]
        change (∑ j : Unit, _) = (∑ j : Bool, _) + (∑ j : Bool, _) + _
        rw [Fintype.sum_bool, Fintype.sum_bool]
        cases a <;> cases b
        all_goals simp [posCurlHomotopyMatrix, positiveCurlProjection, positiveCurlInclusion,
          Cx.single, posCurl_d_zero_of_ne, Preadditive.comp_neg, Preadditive.neg_comp,
          positiveCurl_contraction]
        simpa only [Preadditive.neg_comp, sub_eq_add_neg, add_comm] using
          (eq_sub_iff_add_eq.mpr (positiveCurl_resolution (P := P) (k := k))) }
  homotopy_sq := by
    apply Mat_.hom_ext
    intro a b
    change (∑ j : Bool, posCurlHomotopyMatrix a j ≫ posCurlHomotopyMatrix j b) = 0
    rw [Fintype.sum_bool]
    cases a <;> cases b <;> simp [posCurlHomotopyMatrix]
  homotopy_hom := by
    apply Mat_.hom_ext
    intro a b
    cases b
    change (∑ j : Bool, posCurlHomotopyMatrix a j ≫ positiveCurlProjection.f j ()) = 0
    rw [Fintype.sum_bool]
    cases a <;> simp [posCurlHomotopyMatrix, positiveCurlProjection]
  inv_homotopy := by
    apply Mat_.hom_ext
    intro a b
    cases a
    change (∑ j : Bool, positiveCurlInclusion.f () j ≫ posCurlHomotopyMatrix j b) = 0
    rw [Fintype.sum_bool]
    cases b <;>
      simp [posCurlHomotopyMatrix, positiveCurlInclusion, Preadditive.comp_neg,
        positiveCurlInclusionFoam_comp_contraction]

/-- **Negative Reidemeister I Strong Deformation Retract:**
upgrades `reidemeisterOneNeg` (`negativeCurlProjection`, `negativeCurlInclusion`) to a full
five-axiom `StrongDeformationRetract` with explicit homotopy `negCurlHomotopyMatrix`. -/
def negCurlSDR :
    StrongDeformationRetract (negCurl (P := P) (k := k))
      (Cx.single (curlStrand.shiftBy (-1)) 0) where
  equiv := reidemeisterOneNeg
  retract := negativeCurlInclusion_projection
  homotopy :=
    { h := negCurlHomotopyMatrix
      deg := by rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
      eq := by
        refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
        simp only [reidemeisterOneNeg, Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.add_apply]
        change (∑ j : Unit, _) = (∑ j : Bool, _) + (∑ j : Bool, _) + _
        rw [Fintype.sum_bool, Fintype.sum_bool]
        cases a <;> cases b
        all_goals simp [negCurlHomotopyMatrix, negativeCurlProjection, negativeCurlInclusion,
          Cx.single, negCurl_d_zero_of_ne, Preadditive.comp_neg, Preadditive.neg_comp,
          negativeCurl_contraction]
        simpa only [Preadditive.neg_comp, Preadditive.comp_neg, sub_eq_add_neg, add_comm] using
          (eq_sub_iff_add_eq.mpr (negativeCurl_resolution (P := P) (k := k))) }
  homotopy_sq := by
    apply Mat_.hom_ext
    intro a b
    change (∑ j : Bool, negCurlHomotopyMatrix a j ≫ negCurlHomotopyMatrix j b) = 0
    rw [Fintype.sum_bool]
    cases a <;> cases b <;> simp [negCurlHomotopyMatrix]
  homotopy_hom := by
    apply Mat_.hom_ext
    intro a b
    cases b
    change (∑ j : Bool, negCurlHomotopyMatrix a j ≫ negativeCurlProjection.f j ()) = 0
    rw [Fintype.sum_bool]
    cases a <;>
      simp [negCurlHomotopyMatrix, negativeCurlProjection, Preadditive.neg_comp,
        negativeCurlContractionFoam_comp_projection]
  inv_homotopy := by
    apply Mat_.hom_ext
    intro a b
    cases a
    change (∑ j : Bool, negativeCurlInclusion.f () j ≫ negCurlHomotopyMatrix j b) = 0
    rw [Fintype.sum_bool]
    cases b <;> simp [negCurlHomotopyMatrix, negativeCurlInclusion]

/-- Positive curl SDR transported to the core single-arc strand `curlCore.shiftBy 1`. -/
def posCurlCoreSDR :
    StrongDeformationRetract (posCurl (P := P) (k := k))
      (Cx.single (curlCore.shiftBy 1) 0) :=
  posCurlSDR.compIso (Cx.singleIso (curlStrandIso 1).symm 0)

/-- Negative curl SDR transported to the core single-arc strand `curlCore.shiftBy (-1)`. -/
def negCurlCoreSDR :
    StrongDeformationRetract (negCurl (P := P) (k := k))
      (Cx.single (curlCore.shiftBy (-1)) 0) :=
  negCurlSDR.compIso (Cx.singleIso (curlStrandIso (-1)).symm 0)

/-- **Orthogonal Idempotent Splitting on `posCurl.X.X true`:**
the survivor projector `P := positiveCurlProjectionFoam ≫ positiveCurlInclusionFoam` and the
contractible projector `Q := positiveCurlContractionFoam ≫ posCurl.d false true` are
complementary orthogonal idempotents. -/
theorem posCurl_orthogonal_splitting :
    let P_pos := positiveCurlProjectionFoam (P := P) (k := k) ≫ positiveCurlInclusionFoam
    let Q_pos := positiveCurlContractionFoam (P := P) (k := k) ≫ posCurl.d false true
    P_pos + Q_pos = 𝟙 _ ∧ P_pos ≫ P_pos = P_pos ∧ Q_pos ≫ Q_pos = Q_pos ∧
      P_pos ≫ Q_pos = 0 ∧ Q_pos ≫ P_pos = 0 := by
  refine ⟨positiveCurl_resolution, ?_, ?_, ?_, ?_⟩
  · calc
      (positiveCurlProjectionFoam ≫ positiveCurlInclusionFoam) ≫
          (positiveCurlProjectionFoam ≫ positiveCurlInclusionFoam)
          = positiveCurlProjectionFoam ≫
              (positiveCurlInclusionFoam ≫ positiveCurlProjectionFoam) ≫
              positiveCurlInclusionFoam := by simp only [Category.assoc]
      _ = positiveCurlProjectionFoam ≫ positiveCurlInclusionFoam := by
            rw [positiveCurl_survivor, Category.id_comp]
  · calc
      (positiveCurlContractionFoam ≫ posCurl.d false true) ≫
          (positiveCurlContractionFoam ≫ posCurl.d false true)
          = positiveCurlContractionFoam ≫
              (posCurl.d false true ≫ positiveCurlContractionFoam) ≫
              posCurl.d false true := by simp only [Category.assoc]
      _ = positiveCurlContractionFoam ≫ posCurl.d false true := by
            rw [positiveCurl_contraction, Category.id_comp]
  · calc
      (positiveCurlProjectionFoam ≫ positiveCurlInclusionFoam) ≫
          (positiveCurlContractionFoam ≫ posCurl.d false true)
          = positiveCurlProjectionFoam ≫
              (positiveCurlInclusionFoam ≫ positiveCurlContractionFoam) ≫
              posCurl.d false true := by simp only [Category.assoc]
      _ = 0 := by
            rw [positiveCurlInclusionFoam_comp_contraction, Limits.zero_comp, Limits.comp_zero]
  · calc
      (positiveCurlContractionFoam ≫ posCurl.d false true) ≫
          (positiveCurlProjectionFoam ≫ positiveCurlInclusionFoam)
          = positiveCurlContractionFoam ≫
              (posCurl.d false true ≫ positiveCurlProjectionFoam) ≫
              positiveCurlInclusionFoam := by simp only [Category.assoc]
      _ = 0 := by rw [positiveCurl_projection, Limits.zero_comp, Limits.comp_zero]

/-- **Orthogonal Idempotent Splitting on `negCurl.X.X false`:**
the survivor projector `P := negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam` and the
contractible projector `Q := negCurl.d false true ≫ negativeCurlContractionFoam` are
complementary orthogonal idempotents. -/
theorem negCurl_orthogonal_splitting :
    let P_neg := negativeCurlProjectionFoam (P := P) (k := k) ≫ negativeCurlInclusionFoam
    let Q_neg := (negCurl (P := P) (k := k)).d false true ≫ negativeCurlContractionFoam
    P_neg + Q_neg = 𝟙 _ ∧ P_neg ≫ P_neg = P_neg ∧ Q_neg ≫ Q_neg = Q_neg ∧
      P_neg ≫ Q_neg = 0 ∧ Q_neg ≫ P_neg = 0 := by
  refine ⟨negativeCurl_resolution, ?_, ?_, ?_, ?_⟩
  · calc
      (negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam) ≫
          (negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam)
          = negativeCurlProjectionFoam ≫
              (negativeCurlInclusionFoam ≫ negativeCurlProjectionFoam) ≫
              negativeCurlInclusionFoam := by simp only [Category.assoc]
      _ = negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam := by
            rw [negativeCurl_survivor, Category.id_comp]
  · calc
      (negCurl.d false true ≫ negativeCurlContractionFoam) ≫
          (negCurl.d false true ≫ negativeCurlContractionFoam)
          = negCurl.d false true ≫
              (negativeCurlContractionFoam ≫ negCurl.d false true) ≫
              negativeCurlContractionFoam := by simp only [Category.assoc]
      _ = negCurl.d false true ≫ negativeCurlContractionFoam := by
            rw [negativeCurl_contraction, Category.id_comp]
  · calc
      (negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam) ≫
          (negCurl.d false true ≫ negativeCurlContractionFoam)
          = negativeCurlProjectionFoam ≫
              (negativeCurlInclusionFoam ≫ negCurl.d false true) ≫
              negativeCurlContractionFoam := by simp only [Category.assoc]
      _ = 0 := by rw [negativeCurl_inclusion_d, Limits.zero_comp, Limits.comp_zero]
  · calc
      (negCurl.d false true ≫ negativeCurlContractionFoam) ≫
          (negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam)
          = negCurl.d false true ≫
              (negativeCurlContractionFoam ≫ negativeCurlProjectionFoam) ≫
              negativeCurlInclusionFoam := by simp only [Category.assoc]
      _ = 0 := by
            rw [negativeCurlContractionFoam_comp_projection, Limits.zero_comp, Limits.comp_zero]

/-- **Complete Positive–Negative R1 Transpose Duality:**
all four concrete curl foams (differential, projection, inclusion, contraction) of the negative
curl are exact matrix transposes of their positive-curl counterparts. -/
theorem r1_complete_transpose_duality :
    ((negCurl (P := P) (k := k)).d false true).val =
        ((posCurl (P := P) (k := k)).d false true).val.transpose ∧
      (negativeCurlProjectionFoam (P := P) (k := k)).val =
        (positiveCurlInclusionFoam (P := P) (k := k)).val.transpose ∧
      (negativeCurlInclusionFoam (P := P) (k := k)).val =
        (positiveCurlProjectionFoam (P := P) (k := k)).val.transpose ∧
      (negativeCurlContractionFoam (P := P) (k := k)).val =
        (positiveCurlContractionFoam (P := P) (k := k)).val.transpose := by
  refine ⟨?_, negativeCurlProjectionFoam_val, negativeCurlInclusionFoam_val,
    negativeCurlContractionFoam_val⟩
  rw [negCurl_d_val, posCurl_d_val, Web.saddleMat, Matrix.diagonal_transpose]

omit [CommRing k] [Algebra k R] in
/-- ETW's singleton two-root factor is antisymmetric under colour inversion:
`P.singletonFactor (!s) = -P.singletonFactor s`. -/
theorem singletonFactor_not (s : Bool) : P.singletonFactor (!s) = -P.singletonFactor s := by
  rw [P.singletonFactor_eq, P.singletonFactor_eq, P.sq_not]

omit [CommRing k] [Algebra k R] in
/-- The two ETW singleton factors sum to zero: `P.singletonFactor s + P.singletonFactor (!s) = 0`.
-/
theorem singletonFactor_add_not (s : Bool) :
    P.singletonFactor s + P.singletonFactor (!s) = 0 := by
  rw [singletonFactor_not, add_neg_cancel]

omit [CommRing k] [Algebra k R] in
/-- Dividing `P.singletonFactor s` by `P.r s` recovers `P.r s`. -/
theorem singletonFactor_mul_inv (s : Bool) :
    P.singletonFactor s * ((P.r s)⁻¹ : Rˣ) = (P.r s : R) := by
  rw [P.singletonFactor_eq, pow_two, mul_assoc, Units.mul_inv, mul_one]

/-- Reflection exchanges the undotted bare-circle maps as well:
`RI.negativeRemoval.val = RI.positiveInsertion.val.transpose`. -/
theorem negativeRemoval_val :
    (RI.negativeRemoval (P := P) (k := k)).val =
      (RI.positiveInsertion (P := P) (k := k)).val.transpose := by
  rw [RI.negativeRemoval_eq, RI.positiveInsertion_eq]
  rfl

/-- Exact round-trip identity in bare-circle coordinates for the positive curl:
`RI.positiveInsertion ≫ RI.positiveRemoval = 𝟙 (curlCore.shiftBy 1)`. -/
theorem positiveInsertion_comp_removal :
    RI.positiveInsertion (P := P) (k := k) ≫ RI.positiveRemoval = 𝟙 (curlCore.shiftBy 1) := by
  rw [RI.positiveInsertion_eq, RI.positiveRemoval_eq, Preadditive.comp_sub,
    circleCup_dotCap, ← Category.assoc, circleCup_cap, Limits.zero_comp, sub_zero]

/-- Exact round-trip identity in bare-circle coordinates for the negative curl:
`RI.negativeInsertion ≫ RI.negativeRemoval = 𝟙 (curlCore.shiftBy (-1))`. -/
theorem negativeInsertion_comp_removal :
    RI.negativeInsertion (P := P) (k := k) ≫ RI.negativeRemoval =
      𝟙 (curlCore.shiftBy (-1)) := by
  rw [RI.negativeInsertion_eq, RI.negativeRemoval_eq, Preadditive.sub_comp,
    circleDotCup_cap, Category.assoc, circleCup_cap, Limits.comp_zero, sub_zero]

/-- Off-strand vanishing for all four bare-circle R1 maps whenever `s ≠ s'`. -/
theorem bareCircle_off_strand_zero {s s' : Bool} (h : s ≠ s') (t : Bool) :
    (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s' t) = 0 ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s' t) (RI.strandState s) = 0 ∧
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s' t) = 0 ∧
      (RI.negativeRemoval (P := P) (k := k)).val (RI.circleState s' t) (RI.strandState s) = 0 := by
  have hne : RI.circleState s' t ∘ some ≠ RI.strandState s := fun heq =>
    h (congrFun heq ()).symm
  have h1 : (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s)
      (RI.circleState s' t) = 0 := by
    simp only [RI.positiveInsertion_eq, circleCup, homMk_val, Web.birthMat]
    rw [Web.chi_neg (fun hc => hne hc.right), zero_mul]
  have h2 : (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s' t)
      (RI.strandState s) = 0 := by
    simp only [RI.positiveRemoval_eq, sub_eq_add_neg, add_val, neg_val, circleDotCap, circleCap,
      curlCoreDot, homMk_val, comp_val, Matrix.add_apply, Matrix.neg_apply, Web.dotMat,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Web.deathMat]
    rw [Web.chi_neg (p := (curlCore (P := P) (k := k)).web.Adm (RI.strandState s) ∧
      RI.circleState s' t ∘ some = RI.strandState s) (fun hc => hne hc.right)]
    ring
  refine ⟨h1, h2, ?_, ?_⟩
  · simpa only [RI.negativeInsertion_val, Matrix.transpose_apply] using h2
  · simpa only [negativeRemoval_val, Matrix.transpose_apply] using h1

/-- **Unit Survivor Trace Identities (ETW Lemma 3.18):**
for both positive and negative curls, the product of insertion and removal coefficients on the
opposite-pigment surviving state equals `1`, and summing over both circle pigments `t : Bool`
yields `1`. -/
theorem r1_unit_survivor_trace (s : Bool) :
    ((RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) *
        (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        1) ∧
      (∑ t : Bool, (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s)
          (RI.circleState s t) *
        (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s t) (RI.strandState s) = 1) ∧
      ((RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) *
        (RI.negativeRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        1) ∧
      (∑ t : Bool, (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s)
          (RI.circleState s t) *
        (RI.negativeRemoval (P := P) (k := k)).val (RI.circleState s t) (RI.strandState s) = 1) :=
  by
  have hpos : (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s)
      (RI.circleState s (!s)) *
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) = 1 :=
    by
    rw [RI.positiveInsertion_entry, RI.positiveRemoval_entry, Units.inv_mul]
  have hneg : (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s)
      (RI.circleState s (!s)) *
      (RI.negativeRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) = 1 :=
    by
    rw [RI.negativeInsertion_entry, RI.negativeRemoval_entry, Units.mul_inv]
  refine ⟨hpos, ?_, hneg, ?_⟩
  · rw [Fintype.sum_bool]
    cases s
    · simpa only [Bool.not_false, RI.positiveRemoval_equal_zero, mul_zero, add_zero] using hpos
    · simpa only [Bool.not_true, RI.positiveRemoval_equal_zero, mul_zero, zero_add] using hpos
  · rw [Fintype.sum_bool]
    cases s
    · simpa only [Bool.not_false, RI.negativeInsertion_equal_zero, zero_mul, add_zero] using hneg
    · simpa only [Bool.not_true, RI.negativeInsertion_equal_zero, zero_mul, zero_add] using hneg

/-- The positive curl saddle transported to bare-circle coordinates:
`curlCore.circleDotCup + curlCoreDot ≫ curlCore.circleCup`. -/
def positiveSaddleCore :
    (curlCore (P := P) (k := k)).shiftBy (-1) ⟶ curlCore.circleObject :=
  curlCore.circleDotCup + curlCoreDot ≫ curlCore.circleCup

/-- The negative curl saddle in bare-circle coordinates (transpose of `positiveSaddleCore`):
`curlCore.circleDotCap + curlCore.circleCap ≫ curlCoreDot`. -/
def negativeSaddleCore :
    (curlCore (P := P) (k := k)).circleObject ⟶ curlCore.shiftBy 1 :=
  curlCore.circleDotCap + curlCore.circleCap ≫ curlCoreDot

/-- Transporting `(posCurl.d false true)` along `curlStrandIso (-1)` and `curlCircleIso 0`
recovers `positiveSaddleCore`. -/
theorem positiveSaddleCore_eq_transport :
    (curlStrandIso (P := P) (k := k) (-1)).hom ≫ eqToHom posCurl_first.symm ≫
        posCurl.d false true ≫ eqToHom posCurl_last ≫ (curlCircleIso 0).inv =
      positiveSaddleCore := by
  calc
    (curlStrandIso (P := P) (k := k) (-1)).hom ≫ eqToHom posCurl_first.symm ≫
        posCurl.d false true ≫ eqToHom posCurl_last ≫ (curlCircleIso 0).inv
        = ((curlStrandIso (-1)).hom ≫ eqToHom posCurl_first.symm ≫
            posCurl.d false true ≫ eqToHom posCurl_last) ≫ (curlCircleIso 0).inv := by
          simp only [Category.assoc]
    _ = ((curlCore.circleDotCup + curlCoreDot ≫ curlCore.circleCup) ≫
          (curlCircleIso 0).hom) ≫ (curlCircleIso 0).inv := by
          rw [positiveCurl_saddle_fromCore]
    _ = positiveSaddleCore := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl

/-- `negativeSaddleCore` is the exact matrix transpose of `positiveSaddleCore`. -/
theorem negativeSaddleCore_val :
    (negativeSaddleCore (P := P) (k := k)).val =
      (positiveSaddleCore (P := P) (k := k)).val.transpose := by
  simp only [negativeSaddleCore, positiveSaddleCore, add_val, comp_val, circleDotCap, circleDotCup,
    circleCap, circleCup, curlCoreDot, homMk_val, Matrix.transpose_add, Matrix.transpose_mul,
    Web.dotMat, Matrix.diagonal_transpose]
  rfl

/-- Bare-circle raw matrix entry of `positiveSaddleCore` on `(strandState s, circleState s t)`. -/
theorem positiveSaddleCore_raw (s t : Bool) :
    (positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s t) =
      (⅟2 * (P.r t : R) ^ 2 + ⅟2 * (P.r s : R) ^ 2) * ((P.r t)⁻¹ : Rˣ) := by
  simp only [positiveSaddleCore, add_val, comp_val, circleDotCup, circleCup, curlCoreDot,
    homMk_val, Matrix.add_apply, Web.dotMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Web.birthMat,
    Web.chi_pos (show (curlCore (P := P) (k := k)).web.addCircle.Adm (RI.circleState s t)
      from Web.addCircle_adm.mpr (fun _ _ => rfl)),
    Web.chi_pos (show (curlCore (P := P) (k := k)).web.Adm (RI.strandState s)
      from fun _ _ => rfl),
    Web.chi_pos (show (curlCore (P := P) (k := k)).web.Adm (RI.strandState s) ∧
      RI.circleState s t ∘ some = RI.strandState s from ⟨fun _ _ => rfl, rfl⟩),
    one_mul, Pigments.dot, show RI.circleState s t none = t from rfl,
    show RI.strandState s () = s from rfl]
  ring

/-- **Monochromatic / Bichromatic State-Support Dichotomy for Reidemeister I:**
for every strand pigment `s : Bool`:
1. On the monochromatic state `(s, s)`, both bare-circle saddles evaluate to `P.r s`, while both
   decorated survivor maps (`positiveRemoval`, `negativeInsertion`) vanish;
2. On the bichromatic state `(s, !s)`, both bare-circle saddles vanish, while both decorated
   survivor maps evaluate to `P.r (!s) = P.singletonFactor (!s) * (P.r (!s))⁻¹`. -/
theorem r1_monochromatic_bichromatic_dichotomy (s : Bool) :
    ((positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s s) =
        (P.r s : R) ∧
      (negativeSaddleCore (P := P) (k := k)).val (RI.circleState s s) (RI.strandState s) =
        (P.r s : R) ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s s) (RI.strandState s) = 0 ∧
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s s) = 0) ∧
    ((positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) = 0 ∧
      (negativeSaddleCore (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) = 0 ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        (P.r (!s) : R) ∧
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) =
        (P.r (!s) : R)) := by
  have hsame : (positiveSaddleCore (P := P) (k := k)).val (RI.strandState s)
      (RI.circleState s s) = (P.r s : R) := by
    rw [positiveSaddleCore_raw]
    calc
      (⅟2 * (P.r s : R) ^ 2 + ⅟2 * (P.r s : R) ^ 2) * ((P.r s)⁻¹ : Rˣ)
          = (2 * ⅟2) * ((P.r s : R) * ((P.r s : R) * ((P.r s)⁻¹ : Rˣ))) := by ring
      _ = (P.r s : R) := by rw [mul_invOf_self, one_mul, Units.mul_inv, mul_one]
  have hopp : (positiveSaddleCore (P := P) (k := k)).val (RI.strandState s)
      (RI.circleState s (!s)) = 0 := by
    rw [positiveSaddleCore_raw, P.sq_not]
    ring
  refine ⟨⟨hsame, ?_, RI.positiveRemoval_equal_zero s, RI.negativeInsertion_equal_zero s⟩,
    ⟨hopp, ?_, RI.positiveRemoval_entry s, RI.negativeInsertion_entry s⟩⟩
  · simpa only [negativeSaddleCore_val, Matrix.transpose_apply] using hsame
  · simpa only [negativeSaddleCore_val, Matrix.transpose_apply] using hopp

/-- Bare-circle resolution of the identity on `curlCore.circleObject` for both curl signs. -/
theorem bareCircle_resolution_of_identity :
    (RI.positiveRemoval (P := P) (k := k) ≫ RI.positiveInsertion +
        curlCore.circleCap ≫ positiveSaddleCore = 𝟙 curlCore.circleObject) ∧
      (RI.negativeRemoval (P := P) (k := k) ≫ RI.negativeInsertion +
        negativeSaddleCore ≫ curlCore.circleCup = 𝟙 curlCore.circleObject) := by
  constructor
  · rw [RI.positiveRemoval_eq, RI.positiveInsertion_eq, positiveSaddleCore,
      Preadditive.sub_comp, Preadditive.comp_add, Category.assoc]
    calc
      (curlCore (P := P) (k := k)).circleDotCap ≫ curlCore.circleCup -
          curlCore.circleCap ≫ curlCoreDot ≫ curlCore.circleCup +
          (curlCore.circleCap ≫ curlCore.circleDotCup +
            curlCore.circleCap ≫ curlCoreDot ≫ curlCore.circleCup)
          = curlCore.circleDotCap ≫ curlCore.circleCup +
              curlCore.circleCap ≫ curlCore.circleDotCup := by abel
      _ = 𝟙 curlCore.circleObject := circle_resolution curlCore
  · rw [RI.negativeRemoval_eq, RI.negativeInsertion_eq, negativeSaddleCore,
      Preadditive.comp_sub, Preadditive.add_comp, Category.assoc]
    calc
      (curlCore (P := P) (k := k)).circleCap ≫ curlCore.circleDotCup -
          curlCore.circleCap ≫ curlCoreDot ≫ curlCore.circleCup +
          (curlCore.circleDotCap ≫ curlCore.circleCup +
            curlCore.circleCap ≫ curlCoreDot ≫ curlCore.circleCup)
          = curlCore.circleDotCap ≫ curlCore.circleCup +
              curlCore.circleCap ≫ curlCore.circleDotCup := by abel
      _ = 𝟙 curlCore.circleObject := circle_resolution curlCore

/-- **Section 4 Package:** Unifies `Basic`, `CurlMaps`/`One`, and `OneCoefficients` —
full five-axiom SDRs for positive and negative curls (both on `curlStrand` and `curlCore`),
complete positive–negative transpose duality, ETW singleton factor identities, unit survivor
traces, and the monochromatic/bichromatic state-support dichotomy. -/
structure ReidemeisterOneCurlCoefficientsPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Full five-axiom SDR for the positive Reidemeister I curl. -/
  posSDR :
    StrongDeformationRetract (posCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy 1) 0)
  /-- Full five-axiom SDR for the negative Reidemeister I curl. -/
  negSDR :
    StrongDeformationRetract (negCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy (-1)) 0)
  /-- Positive curl SDR transported onto the core strand `curlCore.shiftBy 1`. -/
  posCoreSDR :
    StrongDeformationRetract (posCurl (P := P) (k := k)) (Cx.single (curlCore.shiftBy 1) 0)
  /-- Negative curl SDR transported onto the core strand `curlCore.shiftBy (-1)`. -/
  negCoreSDR :
    StrongDeformationRetract (negCurl (P := P) (k := k)) (Cx.single (curlCore.shiftBy (-1)) 0)
  /-- Admissible-state cardinalities `2` (`curlStrand`) and `4` (`curlCircle`). -/
  admCards :
    Nat.card {σ : Bool → Bool // (curlStrand (P := P) (k := k)).web.Adm σ} = 2 ∧
      Nat.card {σ : Bool → Bool // (curlCircle (P := P) (k := k)).web.Adm σ} = 4
  /-- Complete positive–negative transpose duality across all four curl foams. -/
  transposeDuality :
    ((negCurl (P := P) (k := k)).d false true).val =
        ((posCurl (P := P) (k := k)).d false true).val.transpose ∧
      (negativeCurlProjectionFoam (P := P) (k := k)).val =
        (positiveCurlInclusionFoam (P := P) (k := k)).val.transpose ∧
      (negativeCurlInclusionFoam (P := P) (k := k)).val =
        (positiveCurlProjectionFoam (P := P) (k := k)).val.transpose ∧
      (negativeCurlContractionFoam (P := P) (k := k)).val =
        (positiveCurlContractionFoam (P := P) (k := k)).val.transpose
  /-- Bare-circle round-trip identities and transpose dualities. -/
  bareCircleIdentities :
    (RI.positiveInsertion (P := P) (k := k) ≫ RI.positiveRemoval = 𝟙 (curlCore.shiftBy 1)) ∧
      (RI.negativeInsertion (P := P) (k := k) ≫ RI.negativeRemoval = 𝟙 (curlCore.shiftBy (-1))) ∧
      ((RI.negativeInsertion (P := P) (k := k)).val =
        (RI.positiveRemoval (P := P) (k := k)).val.transpose) ∧
      ((RI.negativeRemoval (P := P) (k := k)).val =
        (RI.positiveInsertion (P := P) (k := k)).val.transpose)
  /-- ETW singleton factor law and unit survivor traces for every strand pigment `s`. -/
  etwCoefficients : ∀ s : Bool,
    P.singletonFactor s = (P.r s : R) ^ 2 ∧
      P.singletonFactor (!s) = -P.singletonFactor s ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        P.singletonFactor (!s) * ((P.r (!s))⁻¹ : Rˣ) ∧
      (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) *
        (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) = 1
  /-- Monochromatic/bichromatic state-support dichotomy between saddles and decorated maps. -/
  stateDichotomy : ∀ s : Bool,
    ((positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s s) =
        (P.r s : R) ∧
      (negativeSaddleCore (P := P) (k := k)).val (RI.circleState s s) (RI.strandState s) =
        (P.r s : R) ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s s) (RI.strandState s) = 0 ∧
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s s) = 0) ∧
    ((positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) = 0 ∧
      (negativeSaddleCore (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) = 0 ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        (P.r (!s) : R) ∧
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) =
        (P.r (!s) : R))

/-- Canonical instance of `ReidemeisterOneCurlCoefficientsPackage`. -/
def reidemeisterOneCurlCoefficientsPackage : ReidemeisterOneCurlCoefficientsPackage P k where
  posSDR := posCurlSDR
  negSDR := negCurlSDR
  posCoreSDR := posCurlCoreSDR
  negCoreSDR := negCurlCoreSDR
  admCards := curl_adm_cards
  transposeDuality := r1_complete_transpose_duality
  bareCircleIdentities :=
    ⟨positiveInsertion_comp_removal, negativeInsertion_comp_removal,
     RI.negativeInsertion_val, negativeRemoval_val⟩
  etwCoefficients s :=
    ⟨P.singletonFactor_eq s, singletonFactor_not s, RI.positiveRemoval_factor s,
     (r1_unit_survivor_trace s).left⟩
  stateDichotomy := r1_monochromatic_bichromatic_dichotomy

end ReidemeisterOneAndCoefficients

/-! ## Section 5: Master Reidemeister I & II Contraction Unifying Assembly -/

section MasterAssembly

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- **Top-Level Unified Reidemeister I & II Master Assembly:**
bridges all 12 pure-library Reidemeister I & II leaf modules (`Basic`, `Resolution`, `TwoFoams`,
`Contraction`, `TwoMaps`, `TwoRelations`, `ParallelMaps`, `TwoParallel`, `FourTerm`,
`FourTermSwap`, `CurlMaps`, `OneCoefficients`) together with cross-package coherence laws. -/
structure ReidemeisterOneTwoContractionMaster (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Package 1: Local R1/R2 diagrams, resolutions, concrete foams, and diamond contraction. -/
  localFoams : LocalR1R2FoamDiamondPackage P k
  /-- Package 2: Antiparallel & parallel R2 SDRs, neck identities, and transpose duality. -/
  r2Maps : AntiparallelParallelR2Package P k
  /-- Package 3: Four-term and four-term-swap cube models and universal contractions. -/
  fourTerm : FourTermCubeModelsPackage P k
  /-- Package 4: Reidemeister I curl SDRs, transpose duality, and bare-circle coefficients. -/
  r1Curls : ReidemeisterOneCurlCoefficientsPackage P k
  /-- Cross-package coherence 1: all four local R1/R2 moves satisfy strict idempotency and
  von Neumann regularity of their chain projections/inclusions. -/
  allMovesRegular :
    (r1Curls.posSDR.equiv.hom ≫ r1Curls.posSDR.equiv.inv ≫ r1Curls.posSDR.equiv.hom =
        r1Curls.posSDR.equiv.hom) ∧
      (r1Curls.negSDR.equiv.hom ≫ r1Curls.negSDR.equiv.inv ≫ r1Curls.negSDR.equiv.hom =
        r1Curls.negSDR.equiv.hom) ∧
      (r2Maps.antiSDR.equiv.hom ≫ r2Maps.antiSDR.equiv.inv ≫ r2Maps.antiSDR.equiv.hom =
        r2Maps.antiSDR.equiv.hom) ∧
      (r2Maps.parallelSDR.equiv.hom ≫ r2Maps.parallelSDR.equiv.inv ≫ r2Maps.parallelSDR.equiv.hom =
        r2Maps.parallelSDR.equiv.hom)
  /-- Cross-package coherence 2: `antiToParallel` intertwines both R2 projections and inclusions
  on the nose. -/
  r2Intertwining :
    (r2Maps.antiToParallel.hom ≫ r2Maps.parallelSDR.equiv.hom = r2Maps.antiSDR.equiv.hom) ∧
      (r2Maps.antiToParallel.inv ≫ r2Maps.antiSDR.equiv.hom = r2Maps.parallelSDR.equiv.hom) ∧
      (r2Maps.antiSDR.equiv.inv ≫ r2Maps.antiToParallel.hom = r2Maps.parallelSDR.equiv.inv) ∧
      (r2Maps.parallelSDR.equiv.inv ≫ r2Maps.antiToParallel.inv = r2Maps.antiSDR.equiv.inv)

/-- Canonical instance of `ReidemeisterOneTwoContractionMaster`. -/
def reidemeisterOneTwoContractionMaster : ReidemeisterOneTwoContractionMaster P k where
  localFoams := localR1R2FoamDiamondPackage
  r2Maps := antiparallelParallelR2Package
  fourTerm := fourTermCubeModelsPackage
  r1Curls := reidemeisterOneCurlCoefficientsPackage
  allMovesRegular :=
    ⟨posCurlSDR.vonNeumann_hom, negCurlSDR.vonNeumann_hom,
     antiparallelR2SDR.vonNeumann_hom, parallelR2SDR.vonNeumann_hom⟩
  r2Intertwining :=
    ⟨antiToParallelEquiv_coherence.left,
     antiToParallelEquiv_coherence.right.left,
     antiToParallelEquiv_coherence.right.right.left,
     antiToParallelEquiv_coherence.right.right.right.left⟩

/-- **Combined Reidemeister I & II Contraction Theorem (Paper F l.1272–1283; ETW Lemma 3.18):**
given an equivariant pigment ring `(R, P)` with `2` invertible and any base ring `k → R`:
1. The bigon regluing permutation has order 3 and its four resolutions have exact admissible
   state counts `(4, 8, 4, 4)`, while the curl strand and curl circle have state counts `(2, 4)`;
2. Both antiparallel and parallel R2 complexes strictly deformation-retract onto
   `Cx.single swapArcs 0` via full five-axiom SDRs matching the universal `FourCube` and
   `FourCubeSwap` contractions on the nose, with complete signed-transpose duality across edges,
   cap/cup foams, chain maps, and contracting homotopies;
3. Both positive and negative R1 curl complexes strictly deformation-retract onto
   `Cx.single (curlStrand.shiftBy (±1)) 0` via full five-axiom SDRs whose side conditions follow
   from `circleCup_cap`;
4. In bare-circle coordinates, the R1 saddles and decorated survivor maps have complementary
   monochromatic/bichromatic state support, governed by ETW's antisymmetric singleton factor
   `P.singletonFactor s = (P.r s)^2` with unit survivor trace `1`. -/
theorem reidemeister_one_two_contraction_master_theorem :
    (FoamCat.bigonPerm ^ 3 = 1 ∧
      Nat.card {σ : Bool ⊕ Bool → Bool // (Web.bigonResolution true false).Adm σ} = 8 ∧
      Nat.card {σ : Bool → Bool // (curlStrand (P := P) (k := k)).web.Adm σ} = 2 ∧
      Nat.card {σ : Bool → Bool // (curlCircle (P := P) (k := k)).web.Adm σ} = 4) ∧
    (RII.antiparallelInclusion (P := P) (k := k) ≫ RII.antiparallelProjection =
        𝟙 (Cx.single swapArcs 0) ∧
      RII.Parallel.inclusion (P := P) (k := k) ≫ RII.Parallel.projection =
        𝟙 (Cx.single swapArcs 0) ∧
      Cx.Homotopic (RII.antiparallelProjection (P := P) (k := k) ≫ RII.antiparallelInclusion)
        (𝟙 RII.antiCx) ∧
      Cx.Homotopic (RII.Parallel.projection (P := P) (k := k) ≫ RII.Parallel.inclusion)
        (𝟙 RII.parallelCx)) ∧
    (RII.antiparallelProjection (P := P) (k := k) =
        (antiparallelDiamondSDR (P := P) (k := k)).equiv.hom ∧
      RII.Parallel.projection (P := P) (k := k) =
        (parallelDiamondSDR (P := P) (k := k)).equiv.hom ∧
      ((RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val =
        -(((RII.antiparallelInclusion (P := P) (k := k)).f () (true, false)).val.transpose) ∧
      ((RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val =
        -(((RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val.transpose)) ∧
    (positiveCurlInclusion (P := P) (k := k) ≫ positiveCurlProjection =
        𝟙 (Cx.single (curlStrand.shiftBy 1) 0) ∧
      negativeCurlInclusion (P := P) (k := k) ≫ negativeCurlProjection =
        𝟙 (Cx.single (curlStrand.shiftBy (-1)) 0) ∧
      Cx.Homotopic (positiveCurlProjection (P := P) (k := k) ≫ positiveCurlInclusion)
        (𝟙 posCurl) ∧
      Cx.Homotopic (negativeCurlProjection (P := P) (k := k) ≫ negativeCurlInclusion)
        (𝟙 negCurl)) ∧
    (∀ s : Bool,
      P.singletonFactor s = (P.r s : R) ^ 2 ∧
      P.singletonFactor (!s) = -P.singletonFactor s ∧
      (positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s s) =
        (P.r s : R) ∧
      (positiveSaddleCore (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) = 0 ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s s) (RI.strandState s) = 0 ∧
      (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        (P.r (!s) : R) ∧
      (RI.positiveInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s (!s)) *
        (RI.positiveRemoval (P := P) (k := k)).val (RI.circleState s (!s)) (RI.strandState s) =
        1) := by
  refine ⟨⟨bigonPerm_cube, bigonResolution_adm_cards.right.left, curl_adm_cards.left,
      curl_adm_cards.right⟩,
    ⟨RII.antiparallelInclusion_projection, RII.Parallel.inclusion_projection,
      (antiparallelR2SDR (P := P) (k := k)).equiv.hom_inv,
      (parallelR2SDR (P := P) (k := k)).equiv.hom_inv⟩,
    ⟨antiparallelProjection_eq_diamond, parallelProjection_eq_diamond,
      r2_circle_transpose_duality.left, r2_circle_transpose_duality.right⟩,
    ⟨positiveCurlInclusion_projection, negativeCurlInclusion_projection,
      positiveCurl_hom_inv, negativeCurl_hom_inv⟩,
    fun s => ⟨P.singletonFactor_eq s, singletonFactor_not s,
      (r1_monochromatic_bichromatic_dichotomy s).left.left,
      (r1_monochromatic_bichromatic_dichotomy s).right.left,
      RI.positiveRemoval_equal_zero s, RI.positiveRemoval_entry s,
      (r1_unit_survivor_trace s).left⟩⟩

/-- **Functorial Reidemeister I & II Strong-Deformation-Retract Invariance:**
for any additive functors `F₁ : FoamCat P k Unit ⥤ B₁` and `F₂ : FoamCat P k Bool ⥤ B₂` into
arbitrary preadditive categories `B₁`, `B₂`, all four local Reidemeister I & II moves map to
full five-axiom `StrongDeformationRetract`s, and `antiToParallelEquiv` maps to an explicit
chain-homotopy equivalence `(Cx.map F₂).obj antiCx ≃ (Cx.map F₂).obj parallelCx` satisfying
strict von Neumann regularity. -/
theorem reidemeister_one_two_functorial_invariance
    {B₁ B₂ : Type*} [Category B₁] [Preadditive B₁] [Category B₂] [Preadditive B₂]
    (F₁ : FoamCat P k Unit ⥤ B₁) [F₁.Additive]
    (F₂ : FoamCat P k Bool ⥤ B₂) [F₂.Additive] :
    Nonempty (StrongDeformationRetract ((Cx.map F₁).obj (posCurl (P := P) (k := k)))
        ((Cx.map F₁).obj (Cx.single (curlStrand.shiftBy 1) 0))) ∧
      Nonempty (StrongDeformationRetract ((Cx.map F₁).obj (negCurl (P := P) (k := k)))
        ((Cx.map F₁).obj (Cx.single (curlStrand.shiftBy (-1)) 0))) ∧
      Nonempty (StrongDeformationRetract ((Cx.map F₂).obj (RII.antiCx (P := P) (k := k)))
        ((Cx.map F₂).obj (Cx.single swapArcs 0))) ∧
      Nonempty (StrongDeformationRetract ((Cx.map F₂).obj (RII.parallelCx (P := P) (k := k)))
        ((Cx.map F₂).obj (Cx.single swapArcs 0))) ∧
      ((antiToParallelEquiv (P := P) (k := k)).map F₂).hom ≫
          ((antiToParallelEquiv (P := P) (k := k)).map F₂).inv ≫
          ((antiToParallelEquiv (P := P) (k := k)).map F₂).hom =
        ((antiToParallelEquiv (P := P) (k := k)).map F₂).hom := by
  refine ⟨⟨posCurlSDR.map F₁⟩, ⟨negCurlSDR.map F₁⟩, ⟨antiparallelR2SDR.map F₂⟩,
    ⟨parallelR2SDR.map F₂⟩, ?_⟩
  change (Cx.map F₂).map (antiToParallelEquiv (P := P) (k := k)).hom ≫
      (Cx.map F₂).map (antiToParallelEquiv (P := P) (k := k)).inv ≫
      (Cx.map F₂).map (antiToParallelEquiv (P := P) (k := k)).hom =
    (Cx.map F₂).map (antiToParallelEquiv (P := P) (k := k)).hom
  rw [← (Cx.map F₂).map_comp, ← (Cx.map F₂).map_comp,
    antiToParallelEquiv_coherence.right.right.right.right.right.right.left]

end MasterAssembly

end ExoticS4.Gl2.Tangle.Reidemeister.ReidemeisterOneTwoContractionAssembly

/-
Geometric multi-input bridge from `MultiInputDiskMovies` (#1591) into `KhovanovSplitStates`
(#1555), `SmallDiskMovieLaws` (#1539), `KhovanovLasagnaAssembly` (#1580), and
`DerivedGluingTheory` (MWW Theorem 5.2; F Theorem 1.1, l.199–210, 237–287, 1272–1302; C3, C5a).
-/
module

public import ExoticS4.Lib.Gluing.KhovanovLasagnaAssembly
public import ExoticS4.Lib.Gluing.MultiInputDiskMovies

/-!
# Multi-input geometric Khovanov bridge (`MultiInputDiskMovies` → `DerivedGluingTheory`)

This module bridges the geometric multi-input split-ball movies of
`ExoticS4.Lib.Gluing.MultiInputDiskMovies` (`splitInputs`, `splitInner`, `splitInner_presents_self`,
`splitInner_presents_reindexed`, `presentsBall_of_ambientDiffeo`, `presentsBall_of_isotopic`,
`splitPermCobordism`, `splitGraftFilling`, `splitGraftCobordism`) directly into
`ExoticS4.Lib.Lasagna.KhovanovSplitStates`, `ExoticS4.Lib.Gluing.SmallDiskMovieLaws`,
`ExoticS4.Lib.Gluing.KhovanovLasagnaAssembly`, and `DerivedGluingTheory`:

1. **Geometric split-ball presentations & `SplitPresentationFamily`**:
   `GeometricSplitPresentationFamily` packages `SplitLinkPresentation`s for
   `ClosedDiskMovies.splitInputs` together with geometric exterior cobordisms presenting every ball
   filling from `ClosedDiskMovies.splitInner`. It induces a `SplitPresentationFamily` satisfying
   self-presentation on `splitInner`, radial-collar and ambient-diffeomorphism presentation laws,
   and unconditional `n = 0, 1` normalization from `SmallDiskMovieLaws`.
2. **Equatorial `S_n` permutation & nested grafting via `splitPermCobordism` and
   `splitGraftCobordism`**:
   `splitGraftIsoMap` / `splitGraftIsoMapInv` and `insertShellMap` factor
   `SplitLinkPresentation.substHomologyMap` cleanly into `permIsoMap`, `splitGraftIsoMapInv`, and
   `insertShellMap`. Wiring `splitPermCobordism` and `splitGraftCobordism` with
   `SphericalFunctoriality` and `KhovanovSplitStates` proves the exact equatorial `S_n` and
   nested-grafting Koszul sign laws and discharges `SplitPresentationCoherence`.
3. **End-to-end `GeometricSplitMovieData` → `DerivedGluingTheory` assembly**:
   `GeometricSplitMovieData` constructs `SplitPresentationCoherence`, `KhovanovLasagnaLaws`,
   `khovanovLasagnaTheory`, `ClosedDiskMovies`, `KhovanovGluingInputs`, and
   `DerivedGluingTheory.ofDiskEvaluatorSplitPresentations`, and proves exact agreement with
   `ClosedDiskMovies.splitInner_eval_lasagnaAlgebra`, `splitPermCobordism_eval_lasagnaAlgebra`,
   and `splitGraft_eval_lasagnaAlgebra` on the assembled `khovanovLasagnaAlgebra`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory Gl2.Tangle Movie FunctorialGl2Theory ClosedDiskMovies
open scoped TensorProduct Manifold ContDiff BigOperators Topology

/-! ### Auxiliary lemmas: grading extensionality, permutation inverses, and graft factorization -/

section AlgebraicBridge

variable {k : Type} [Field k] {T : FunctorialGl2Theory k}

/-- Two `k`-linear maps out of an `n`-fold tensor product of `T.linkHomology` agree everywhere
as soon as they agree on every pure tensor of homologically homogeneous classes. -/
theorem piTensor_ext_linkGrade {n : ℕ} {links : Fin n → FramedLink} {V : Type*}
    [AddCommGroup V] [Module k V]
    {f g : (⨂[k] i : Fin n, T.linkHomology (links i)) →ₗ[k] V}
    (h : ∀ (degree : Fin n → ℤ) (x : ∀ i, T.linkHomology (links i)),
      (∀ i, x i ∈ T.linkGrade (links i) (degree i)) →
      f (PiTensorProduct.tprod k x) = g (PiTensorProduct.tprod k x)) :
    f = g := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  let s : Fin n → Finset (ℤ × ℤ) :=
    fun i => ((T.linkComplex (links i)).exists_sum_HProj (x i)).choose
  have hs : ∀ i, x i = ∑ p ∈ s i, (T.linkComplex (links i)).HProj p (x i) :=
    fun i => ((T.linkComplex (links i)).exists_sum_HProj (x i)).choose_spec
  have hxeq : x = fun i => ∑ p ∈ s i, (T.linkComplex (links i)).HProj p (x i) := funext hs
  change f (PiTensorProduct.tprod k x) = g (PiTensorProduct.tprod k x)
  rw [hxeq, MultilinearMap.map_sum_finset, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact h (fun i => (d i).1) (fun i => (T.linkComplex (links i)).HProj (d i) (x i)) fun i =>
    le_iSup ((T.linkComplex (links i)).Hdeg (d i).1) (d i).2
      ((T.linkComplex (links i)).HProj_mem (d i) (x i))

namespace FunctorialGl2Theory.SplitLinkPresentation

private theorem mapFrom_hequiv_hom_inv {A B : Cx (FoamCat T.pigments k Empty)}
    (e : Cx.HEquiv A B) (u : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum e.inv
        (FoamCat.Reduced.mapFrom Diagram.vacuum e.hom u) = u := by
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum e.hom_inv,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

private theorem mapFrom_hequiv_inv_hom {A B : Cx (FoamCat T.pigments k Empty)}
    (e : Cx.HEquiv A B) (u : (FoamCat.Reduced.homComplex Diagram.vacuum B).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum e.hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum e.inv u) = u := by
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum e.inv_hom,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

private theorem mapFrom_iso_hom_inv {A B : Cx (FoamCat T.pigments k Empty)}
    (e : A ≅ B) (u : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum e.inv
        (FoamCat.Reduced.mapFrom Diagram.vacuum e.hom u) = u := by
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp, e.hom_inv_id,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

private theorem mapFrom_iso_inv_hom {A B : Cx (FoamCat T.pigments k Empty)}
    (e : A ≅ B) (u : (FoamCat.Reduced.homComplex Diagram.vacuum B).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum e.hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum e.inv u) = u := by
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp, e.inv_hom_id,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

/-- `permIsoMapInv` is a left inverse to `permIsoMap` on `T.linkHomology`. -/
theorem permIsoMapInv_comp_permIsoMap {m n : ℕ} {links : Fin n → FramedLink}
    {links' : Fin m → FramedLink} {incoming incoming' : FramedLink}
    (e : Fin m ≃ Fin n) (hlink : ∀ j : Fin m, links' j = links (e j))
    (p' : T.SplitLinkPresentation links' incoming')
    (p : T.SplitLinkPresentation links incoming) :
    (permIsoMapInv e hlink p p').comp (permIsoMap e hlink p' p) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, permIsoMapInv, permIsoMap,
    FoamCat.Reduced.mapFrom_comp]
  rw [mapFrom_hequiv_hom_inv p.equiv, mapFrom_iso_hom_inv (disjointUnionPermIso _ e),
    mapFrom_iso_hom_inv (eqToIso _), mapFrom_hequiv_inv_hom p'.equiv]

/-- `permIsoMapInv` is a right inverse to `permIsoMap` on `T.linkHomology`. -/
theorem permIsoMap_comp_permIsoMapInv {m n : ℕ} {links : Fin n → FramedLink}
    {links' : Fin m → FramedLink} {incoming incoming' : FramedLink}
    (e : Fin m ≃ Fin n) (hlink : ∀ j : Fin m, links' j = links (e j))
    (p' : T.SplitLinkPresentation links' incoming')
    (p : T.SplitLinkPresentation links incoming) :
    (permIsoMap e hlink p' p).comp (permIsoMapInv e hlink p p') = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, permIsoMapInv, permIsoMap,
    FoamCat.Reduced.mapFrom_comp]
  rw [mapFrom_hequiv_hom_inv p'.equiv, mapFrom_iso_inv_hom (eqToIso _),
    mapFrom_iso_inv_hom (disjointUnionPermIso _ e), mapFrom_hequiv_inv_hom p.equiv]

/-- Componentwise forward chain map at slot `j` for `graftSlotChainFwd`. -/
def graftSlotMapFwd {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pInner : T.SplitLinkPresentation inner (splitInputs inner)) (j : Fin n) :
    Function.update
        (fun j => (T.spherical.diagram (outer j)).diagram.complex) i
        (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex)) j ⟶
      (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex :=
  if h : j = i then
    (eqToIso (by simp [h])).hom ≫ pInner.equiv.hom ≫ (eqToIso (by simp [h])).hom
  else
    (eqToIso (by simp [h])).hom

/-- Componentwise inverse chain map at slot `j` for `graftSlotChainInv`. -/
def graftSlotMapInv {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pInner : T.SplitLinkPresentation inner (splitInputs inner)) (j : Fin n) :
    (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex ⟶
      Function.update
        (fun j => (T.spherical.diagram (outer j)).diagram.complex) i
        (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex)) j :=
  if h : j = i then
    (eqToIso (by simp [h])).hom ≫ pInner.equiv.inv ≫ (eqToIso (by simp [h])).hom
  else
    (eqToIso (by simp [h])).hom

/-- Forward chain map inserting `pInner.equiv.hom` at slot `i` of an `n`-fold disjoint union
and the identity on all other slots. -/
def graftSlotChainFwd {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pInner : T.SplitLinkPresentation inner (splitInputs inner)) :
    disjointUnion (Function.update
        (fun j => (T.spherical.diagram (outer j)).diagram.complex) i
        (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex))) ⟶
      disjointUnion (fun j =>
        (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex) :=
  disjointUnionMap (graftSlotMapFwd outer i inner pInner)

/-- Inverse chain map inserting `pInner.equiv.inv` at slot `i` of an `n`-fold disjoint union
and the identity on all other slots. -/
def graftSlotChainInv {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pInner : T.SplitLinkPresentation inner (splitInputs inner)) :
    disjointUnion (fun j =>
        (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex) ⟶
      disjointUnion (Function.update
        (fun j => (T.spherical.diagram (outer j)).diagram.complex) i
        (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex))) :=
  disjointUnionMap (graftSlotMapInv outer i inner pInner)

private theorem graftSlotChain_inv_fwd {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pInner : T.SplitLinkPresentation inner (splitInputs inner)) :
    (FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotChainInv outer i inner pInner)).comp
        (FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotChainFwd outer i inner pInner)) =
      LinearMap.id := by
  let Kupd := Function.update
    (fun j => (T.spherical.diagram (outer j)).diagram.complex) i
    (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex))
  let K' := fun j =>
    (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex
  let eKup := closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental Kupd
  refine LinearMap.ext fun v => ?_
  have hv : eKup (eKup.symm v) = v := eKup.apply_symm_apply v
  rw [← hv]
  refine PiTensorProduct.induction_on (eKup.symm v) ?_ (fun a b ha hb => by
    simp only [map_add, ha, hb])
  intro r x
  simp only [map_smul]
  congr 1
  simp only [LinearMap.comp_apply, LinearMap.id_apply, graftSlotChainFwd, graftSlotChainInv]
  have h1 := LinearMap.congr_fun
    (closedSplitKunnethN_natural (R := T.R) (P := T.pigments) T.tee_transcendental
      (K := Kupd) (L := K') (graftSlotMapFwd outer i inner pInner))
    (PiTensorProduct.tprod k x)
  have h2 := LinearMap.congr_fun
    (closedSplitKunnethN_natural (R := T.R) (P := T.pigments) T.tee_transcendental
      (K := K') (L := Kupd) (graftSlotMapInv outer i inner pInner))
    (PiTensorProduct.map (fun j =>
        FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotMapFwd outer i inner pInner j))
      (PiTensorProduct.tprod k x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod] at h1 h2
  change FoamCat.Reduced.mapFrom Diagram.vacuum
      (disjointUnionMap (graftSlotMapInv outer i inner pInner))
      (FoamCat.Reduced.mapFrom Diagram.vacuum
        (disjointUnionMap (graftSlotMapFwd outer i inner pInner))
        (eKup (PiTensorProduct.tprod k x))) = eKup (PiTensorProduct.tprod k x)
  rw [h1, h2]
  refine congrArg eKup (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_))
  by_cases h : j = i
  · subst h
    simp only [graftSlotMapFwd, graftSlotMapInv, ↓reduceDIte, FoamCat.Reduced.mapFrom_comp,
      LinearMap.comp_apply]
    have hmid :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (by simp [K'] :
              K' j = (T.spherical.diagram (splitInputs inner)).diagram.complex)).hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (eqToIso (by simp [K'] :
                (T.spherical.diagram (splitInputs inner)).diagram.complex = K' j)).hom
              (FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.hom
                (FoamCat.Reduced.mapFrom Diagram.vacuum
                  (eqToIso (by simp [Kupd] :
                    Kupd j = disjointUnion
                      (fun a => (T.spherical.diagram (inner a)).diagram.complex))).hom (x j)))) =
          FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (eqToIso (by simp [Kupd] :
                Kupd j = disjointUnion
                  (fun a => (T.spherical.diagram (inner a)).diagram.complex))).hom (x j)) := by
      rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp]
      have hcomp :
          (eqToIso (by simp [K'] :
              (T.spherical.diagram (splitInputs inner)).diagram.complex = K' j)).hom ≫
            (eqToIso (by simp [K'] :
              K' j = (T.spherical.diagram (splitInputs inner)).diagram.complex)).hom =
          𝟙 ((T.spherical.diagram (splitInputs inner)).diagram.complex) := by
        simp
      rw [hcomp, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
    rw [hmid, mapFrom_hequiv_hom_inv pInner.equiv]
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp]
    have hcomp2 :
        (eqToIso (by simp [Kupd] :
            Kupd j = disjointUnion
              (fun a => (T.spherical.diagram (inner a)).diagram.complex))).hom ≫
          (eqToIso (by simp [Kupd] :
            disjointUnion
              (fun a => (T.spherical.diagram (inner a)).diagram.complex) = Kupd j)).hom =
        𝟙 (Kupd j) := by
      simp
    rw [hcomp2, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  · simp only [graftSlotMapFwd, graftSlotMapInv, h, ↓reduceDIte]
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp]
    have hcomp :
        (eqToIso (by simp [Kupd, K', h] : Kupd j = K' j)).hom ≫
          (eqToIso (by simp [Kupd, K', h] : K' j = Kupd j)).hom =
        𝟙 (Kupd j) := by
      simp
    rw [hcomp, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

private theorem graftSlotChain_fwd_inv {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pInner : T.SplitLinkPresentation inner (splitInputs inner)) :
    (FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotChainFwd outer i inner pInner)).comp
        (FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotChainInv outer i inner pInner)) =
      LinearMap.id := by
  let Kupd := Function.update
    (fun j => (T.spherical.diagram (outer j)).diagram.complex) i
    (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex))
  let K' := fun j =>
    (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex
  let eK' := closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental K'
  refine LinearMap.ext fun v => ?_
  have hv : eK' (eK'.symm v) = v := eK'.apply_symm_apply v
  rw [← hv]
  refine PiTensorProduct.induction_on (eK'.symm v) ?_ (fun a b ha hb => by
    simp only [map_add, ha, hb])
  intro r x
  simp only [map_smul]
  congr 1
  simp only [LinearMap.comp_apply, LinearMap.id_apply, graftSlotChainFwd, graftSlotChainInv]
  have h1 := LinearMap.congr_fun
    (closedSplitKunnethN_natural (R := T.R) (P := T.pigments) T.tee_transcendental
      (K := K') (L := Kupd) (graftSlotMapInv outer i inner pInner))
    (PiTensorProduct.tprod k x)
  have h2 := LinearMap.congr_fun
    (closedSplitKunnethN_natural (R := T.R) (P := T.pigments) T.tee_transcendental
      (K := Kupd) (L := K') (graftSlotMapFwd outer i inner pInner))
    (PiTensorProduct.map (fun j =>
        FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotMapInv outer i inner pInner j))
      (PiTensorProduct.tprod k x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod] at h1 h2
  change FoamCat.Reduced.mapFrom Diagram.vacuum
      (disjointUnionMap (graftSlotMapFwd outer i inner pInner))
      (FoamCat.Reduced.mapFrom Diagram.vacuum
        (disjointUnionMap (graftSlotMapInv outer i inner pInner))
        (eK' (PiTensorProduct.tprod k x))) = eK' (PiTensorProduct.tprod k x)
  rw [h1, h2]
  refine congrArg eK' (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_))
  by_cases h : j = i
  · subst h
    simp only [graftSlotMapFwd, graftSlotMapInv, ↓reduceDIte, FoamCat.Reduced.mapFrom_comp,
      LinearMap.comp_apply]
    have hmid :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (by simp [Kupd] :
              Kupd j = disjointUnion
                (fun a => (T.spherical.diagram (inner a)).diagram.complex))).hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (eqToIso (by simp [Kupd] :
                disjointUnion
                  (fun a => (T.spherical.diagram (inner a)).diagram.complex) = Kupd j)).hom
              (FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.inv
                (FoamCat.Reduced.mapFrom Diagram.vacuum
                  (eqToIso (by simp [K'] :
                    K' j = (T.spherical.diagram (splitInputs inner)).diagram.complex)).hom
                  (x j)))) =
          FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.inv
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (eqToIso (by simp [K'] :
                K' j = (T.spherical.diagram (splitInputs inner)).diagram.complex)).hom (x j)) := by
      rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp]
      have hcomp :
          (eqToIso (by simp [Kupd] :
              disjointUnion
                (fun a => (T.spherical.diagram (inner a)).diagram.complex) = Kupd j)).hom ≫
            (eqToIso (by simp [Kupd] :
              Kupd j = disjointUnion
                (fun a => (T.spherical.diagram (inner a)).diagram.complex))).hom =
          𝟙 (disjointUnion (fun a => (T.spherical.diagram (inner a)).diagram.complex)) := by
        simp
      rw [hcomp, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
    rw [hmid, mapFrom_hequiv_inv_hom pInner.equiv]
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp]
    have hcomp2 :
        (eqToIso (by simp [K'] :
            K' j = (T.spherical.diagram (splitInputs inner)).diagram.complex)).hom ≫
          (eqToIso (by simp [K'] :
            (T.spherical.diagram (splitInputs inner)).diagram.complex = K' j)).hom =
        𝟙 (K' j) := by
      simp
    rw [hcomp2, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  · simp only [graftSlotMapFwd, graftSlotMapInv, h, ↓reduceDIte]
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp]
    have hcomp :
        (eqToIso (by simp [Kupd, K', h] : K' j = Kupd j)).hom ≫
          (eqToIso (by simp [Kupd, K', h] : Kupd j = K' j)).hom =
        𝟙 (K' j) := by
      simp
    rw [hcomp, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

/-- The algebraic nested-grafting homology isomorphism from the nested split link
`splitInputs (Function.update outer i (splitInputs inner))` to the flattened split link
`splitInputs (graftLinks outer i inner)`, matching the direction of
`ClosedDiskMovies.splitGraftCobordism` (MWW Theorem 5.2; F l.207–210, 1294–1302). -/
def splitGraftIsoMap {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner))) :
    T.linkHomology (splitInputs (Function.update outer i (splitInputs inner))) →ₗ[k]
      T.linkHomology (splitInputs (graftLinks outer i inner)) :=
  let K := fun j => (T.spherical.diagram (outer j)).diagram.complex
  let G := fun a => (T.spherical.diagram (inner a)).diagram.complex
  have hdisj :
      disjointUnion (fun q => (T.spherical.diagram (graftLinks outer i inner q)).diagram.complex) =
        disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘
          ClosedDiskMovies.graftEquiv i m) := by
    congr 1
    funext q
    change (T.spherical.diagram ((ClosedDiskMovies.graftEquiv i m q).elim
      (fun j => outer j.val) inner)).diagram.complex = _
    cases hq : ClosedDiskMovies.graftEquiv i m q <;> simp [hq, K, G]
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (pOuter'.equiv.inv ≫
      graftSlotChainInv outer i inner pInner ≫
      (disjointUnionSubstReindexIso K i G (ClosedDiskMovies.graftEquiv i m)).inv ≫
      (eqToIso hdisj).inv ≫
      pGrafted.equiv.hom)

/-- The inverse algebraic nested-grafting homology isomorphism from the flattened split link
`splitInputs (graftLinks outer i inner)` to the nested split link
`splitInputs (Function.update outer i (splitInputs inner))`. -/
def splitGraftIsoMapInv {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner))) :
    T.linkHomology (splitInputs (graftLinks outer i inner)) →ₗ[k]
      T.linkHomology (splitInputs (Function.update outer i (splitInputs inner))) :=
  let K := fun j => (T.spherical.diagram (outer j)).diagram.complex
  let G := fun a => (T.spherical.diagram (inner a)).diagram.complex
  have hdisj :
      disjointUnion (fun q => (T.spherical.diagram (graftLinks outer i inner q)).diagram.complex) =
        disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘
          ClosedDiskMovies.graftEquiv i m) := by
    congr 1
    funext q
    change (T.spherical.diagram ((ClosedDiskMovies.graftEquiv i m q).elim
      (fun j => outer j.val) inner)).diagram.complex = _
    cases hq : ClosedDiskMovies.graftEquiv i m q <;> simp [hq, K, G]
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (pGrafted.equiv.inv ≫
      (eqToIso hdisj).hom ≫
      (disjointUnionSubstReindexIso K i G (ClosedDiskMovies.graftEquiv i m)).hom ≫
      graftSlotChainFwd outer i inner pInner ≫
      pOuter'.equiv.hom)

/-- `splitGraftIsoMapInv` is a left inverse to `splitGraftIsoMap`. -/
theorem splitGraftIsoMapInv_comp_splitGraftIsoMap {n m : ℕ} (outer : Fin n → FramedLink)
    (i : Fin n) (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner))) :
    (splitGraftIsoMapInv outer i inner pOuter' pInner pGrafted).comp
        (splitGraftIsoMap outer i inner pOuter' pInner pGrafted) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, splitGraftIsoMapInv, splitGraftIsoMap,
    FoamCat.Reduced.mapFrom_comp]
  rw [mapFrom_hequiv_hom_inv pGrafted.equiv, mapFrom_iso_inv_hom (eqToIso _),
    mapFrom_iso_inv_hom (disjointUnionSubstReindexIso _ i _ (ClosedDiskMovies.graftEquiv i m))]
  have hslot := LinearMap.congr_fun (graftSlotChain_fwd_inv outer i inner pInner)
    (FoamCat.Reduced.mapFrom Diagram.vacuum pOuter'.equiv.inv v)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hslot
  rw [hslot, mapFrom_hequiv_inv_hom pOuter'.equiv]

/-- `splitGraftIsoMapInv` is a right inverse to `splitGraftIsoMap`. -/
theorem splitGraftIsoMap_comp_splitGraftIsoMapInv {n m : ℕ} (outer : Fin n → FramedLink)
    (i : Fin n) (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner))) :
    (splitGraftIsoMap outer i inner pOuter' pInner pGrafted).comp
        (splitGraftIsoMapInv outer i inner pOuter' pInner pGrafted) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, splitGraftIsoMapInv, splitGraftIsoMap,
    FoamCat.Reduced.mapFrom_comp]
  have hslot : ∀ u,
      FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotChainInv outer i inner pInner)
        (FoamCat.Reduced.mapFrom Diagram.vacuum (graftSlotChainFwd outer i inner pInner) u) = u :=
    fun u => by
      rw [← LinearMap.comp_apply, graftSlotChain_inv_fwd outer i inner pInner, LinearMap.id_apply]
  rw [mapFrom_hequiv_hom_inv pOuter'.equiv, hslot,
    mapFrom_iso_hom_inv (disjointUnionSubstReindexIso _ i _ _),
    mapFrom_iso_hom_inv (eqToIso _), mapFrom_hequiv_inv_hom pGrafted.equiv]

/-- Exact unsigned action of `splitGraftIsoMapInv` on pure tensors in graft order
(MWW Theorem 5.2; F l.207–210, 1294–1302). -/
theorem splitGraftIsoMapInv_states {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner)))
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (outer j.val))
    (y : ∀ a : Fin m, T.linkHomology (inner a))
    (z : ∀ q : Fin ((n - 1) + m), T.linkHomology (graftLinks outer i inner q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i},
      HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m, HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inr a))) (y a)) :
    splitGraftIsoMapInv outer i inner pOuter' pInner pGrafted
        (pGrafted.states (PiTensorProduct.tprod k z)) =
      pOuter'.states (PiTensorProduct.tprod k
        (insertAt T.linkHomology (K := Function.update outer i (splitInputs inner)) i
          (fun j => (Function.update_of_ne j.property (splitInputs inner) outer).symm ▸ x j)
          ((Function.update_self i (splitInputs inner) outer).symm ▸
            pInner.states (PiTensorProduct.tprod k y)))) := by
  let K := fun j => (T.spherical.diagram (outer j)).diagram.complex
  let G := fun a => (T.spherical.diagram (inner a)).diagram.complex
  let Kupd := Function.update K i (disjointUnion G)
  let K' := fun j =>
    (T.spherical.diagram (Function.update outer i (splitInputs inner) j)).diagram.complex
  let p := ClosedDiskMovies.graftEquiv i m
  have hdisj :
      disjointUnion (fun q => (T.spherical.diagram (graftLinks outer i inner q)).diagram.complex) =
        disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p) := by
    congr 1
    funext q
    change (T.spherical.diagram ((p q).elim (fun j => outer j.val) inner)).diagram.complex = _
    cases hq : p q <;> simp [hq, K, G]
  simp only [splitGraftIsoMapInv, states_apply, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  rw [mapFrom_hequiv_hom_inv pGrafted.equiv]
  have heq :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hdisj).hom
          (closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental
            (fun q => (T.spherical.diagram (graftLinks outer i inner q)).diagram.complex)
            (PiTensorProduct.tprod k z)) =
        closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
          (PiTensorProduct.tprod k (fun q =>
            sumDep (γ := fun s =>
              (FoamCat.Reduced.homComplex Diagram.vacuum
                (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p q))) :=
    closedSplitKunnethN_eqToIso_of_eq T.tee_transcendental rfl
      (fun q => (T.spherical.diagram (graftLinks outer i inner q)).diagram.complex)
      (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
      (fun q => by
        simp only [Fin.cast_refl]
        change (T.spherical.diagram ((p q).elim (fun j => outer j.val) inner)).diagram.complex = _
        cases hq : p q <;> simp [hq, K, G])
      hdisj z _ (fun q => by
        cases hq : p q with
        | inl j =>
          have hidx : p.symm (.inl j) = q := by rw [← hq, p.symm_apply_apply]
          have h := hzLeft j
          rw [hidx] at h
          exact h.trans (congr_arg_heq
            (sumDep (γ := fun s => (FoamCat.Reduced.homComplex Diagram.vacuum
              (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y) hq.symm)
        | inr a =>
          have hidx : p.symm (.inr a) = q := by rw [← hq, p.symm_apply_apply]
          have h := hzRight a
          rw [hidx] at h
          exact h.trans (congr_arg_heq
            (sumDep (γ := fun s => (FoamCat.Reduced.homComplex Diagram.vacuum
              (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y) hq.symm))
  have hp : StrictMono (graftKey i ∘ p) := fun a b hab => by
    have h := ClosedDiskMovies.strictMono_graftPosition_comp_graftEquiv i m hab
    change graftKey i (p a) < graftKey i (p b)
    change Filling.graftPosition i (p a) < Filling.graftPosition i (p b) at h
    cases hpa : p a <;> cases hpb : p b <;>
      simpa only [hpa, hpb, Filling.graftPosition, graftKey] using h
  rw [heq,
    closedSplitKunnethN_subst_of_strictMono_unsigned T.tee_transcendental K i G p hp x y]
  have hnat := LinearMap.congr_fun
    (closedSplitKunnethN_natural (R := T.R) (P := T.pigments) T.tee_transcendental
      (K := Kupd) (L := K') (graftSlotMapFwd outer i inner pInner))
    (PiTensorProduct.tprod k
      (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
        (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod] at hnat
  change FoamCat.Reduced.mapFrom Diagram.vacuum pOuter'.equiv.hom
      (FoamCat.Reduced.mapFrom Diagram.vacuum
        (disjointUnionMap (graftSlotMapFwd outer i inner pInner))
        (closedSplitKunnethN T.tee_transcendental Kupd
          (PiTensorProduct.tprod k _))) = _
  rw [hnat]
  refine congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum pOuter'.equiv.hom)
    (congrArg (closedSplitKunnethN T.tee_transcendental K')
      (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_)))
  have hcast_eqToIso_heq : ∀ {A B : Cx (FoamCat T.pigments k Empty)} (hAB : A = B)
      (u : (FoamCat.Reduced.homComplex Diagram.vacuum A).H),
      HEq (FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hAB).hom u) u := by
    rintro A B rfl u
    exact heq_of_eq (LinearMap.congr_fun (FoamCat.Reduced.mapFrom_id Diagram.vacuum A) u)
  have hrec_heq : ∀ {ℓ₁ ℓ₂ : FramedLink} (hl : ℓ₁ = ℓ₂) (w : T.linkHomology ℓ₁),
      HEq (hl ▸ w : T.linkHomology ℓ₂) w := by
    rintro ℓ₁ ℓ₂ rfl w
    rfl
  by_cases h : j = i
  · subst h
    simp only [graftSlotMapFwd, ↓reduceDIte, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply,
      insertAt_self]
    refine eq_of_heq ((hcast_eqToIso_heq _ _).trans ?_)
    refine (heq_of_eq (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.hom)
      (eq_of_heq ((hcast_eqToIso_heq _ _).trans
        (updateDep_self_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) (K := K) j x
          (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))))))).trans ?_
    exact (hrec_heq _ _).symm
  · simp only [graftSlotMapFwd, h, ↓reduceDIte, insertAt_of_ne _ _ _ _ h]
    exact eq_of_heq (((hcast_eqToIso_heq _ _).trans
      (updateDep_of_ne_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) (K := K) i x
        (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y)) h)).trans
      (hrec_heq _ _).symm)

/-- Exact unsigned action of `splitGraftIsoMap` on pure tensors in the forward direction
(matching `ClosedDiskMovies.splitGraftCobordism`). -/
theorem splitGraftIsoMap_states {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner)))
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (outer j.val))
    (y : ∀ a : Fin m, T.linkHomology (inner a))
    (z : ∀ q : Fin ((n - 1) + m), T.linkHomology (graftLinks outer i inner q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i},
      HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m, HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inr a))) (y a)) :
    splitGraftIsoMap outer i inner pOuter' pInner pGrafted
        (pOuter'.states (PiTensorProduct.tprod k
          (insertAt T.linkHomology (K := Function.update outer i (splitInputs inner)) i
            (fun j => (Function.update_of_ne j.property (splitInputs inner) outer).symm ▸ x j)
            ((Function.update_self i (splitInputs inner) outer).symm ▸
              pInner.states (PiTensorProduct.tprod k y))))) =
      pGrafted.states (PiTensorProduct.tprod k z) := by
  rw [← splitGraftIsoMapInv_states outer i inner pOuter' pInner pGrafted x y z hzLeft hzRight,
    ← LinearMap.comp_apply,
    splitGraftIsoMap_comp_splitGraftIsoMapInv outer i inner pOuter' pInner pGrafted,
    LinearMap.id_apply]

/-- Transport linear isomorphism on `T.linkHomology` along an equality of framed links. -/
def linkHomologyCast {a b : FramedLink} (h : a = b) :
    T.linkHomology a →ₗ[k] T.linkHomology b :=
  h ▸ (LinearMap.id : T.linkHomology a →ₗ[k] T.linkHomology a)

/-- Single-slot homology map inserting `T.cobordismMap shellInner` into slot `i` of the split
link `splitInputs (Function.update outer i (splitInputs inner))` and acting by the identity on
all remaining slots (MWW Theorem 5.2; F l.207–210, 1294–1302). -/
def insertShellMap {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pOuter : T.SplitLinkPresentation outer (splitInputs outer))
    (shellInner : SphericalCobordism (splitInputs inner) (outer i)) :
    T.linkHomology (splitInputs (Function.update outer i (splitInputs inner))) →ₗ[k]
      T.linkHomology (splitInputs outer) :=
  let slot : ∀ j : Fin n,
      T.linkHomology (Function.update outer i (splitInputs inner) j) →ₗ[k]
        T.linkHomology (outer j) := fun j =>
    if h : j = i then
      have hsrc : Function.update outer i (splitInputs inner) j = splitInputs inner := by
        rw [h, Function.update_self]
      have hdst : outer i = outer j := congrArg outer h.symm
      linkHomologyCast hdst ∘ₗ T.cobordismMap shellInner ∘ₗ linkHomologyCast hsrc
    else
      linkHomologyCast (Function.update_of_ne h (splitInputs inner) outer)
  pOuter.states.toLinearMap ∘ₗ PiTensorProduct.map slot ∘ₗ pOuter'.states.symm.toLinearMap

/-- Action of `insertShellMap` on pure split states. -/
theorem insertShellMap_states {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pOuter : T.SplitLinkPresentation outer (splitInputs outer))
    (shellInner : SphericalCobordism (splitInputs inner) (outer i))
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (outer j.val))
    (v : T.linkHomology (splitInputs inner)) :
    insertShellMap outer i inner pOuter' pOuter shellInner
        (pOuter'.states (PiTensorProduct.tprod k
          (insertAt T.linkHomology (K := Function.update outer i (splitInputs inner)) i
            (fun j => (Function.update_of_ne j.property (splitInputs inner) outer).symm ▸ x j)
            ((Function.update_self i (splitInputs inner) outer).symm ▸ v)))) =
      pOuter.states (PiTensorProduct.tprod k
        (insertAt T.linkHomology i x (T.cobordismMap shellInner v))) := by
  simp only [insertShellMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, PiTensorProduct.map_tprod]
  refine congrArg pOuter.states (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_))
  have haux : ∀ {a b : FramedLink} (hab : a = b) (w : T.linkHomology b),
      linkHomologyCast hab (hab.symm ▸ w) = w := by
    rintro a b rfl w; rfl
  by_cases h : j = i
  · subst h
    simp only [↓reduceDIte, insertAt_self, LinearMap.comp_apply]
    exact congrArg (T.cobordismMap shellInner) (haux _ v)
  · simp only [h, ↓reduceDIte, insertAt_of_ne _ _ _ _ h]
    exact haux _ _

/-- **Master factorization of `substHomologyMap` through `permIsoMap`, `splitGraftIsoMapInv`, and
`insertShellMap`** (MWW Theorem 5.2; F l.207–210, 1294–1302): every general ball-substitution
homology map factors identically into (1) permuting the grafted inputs into graft order,
(2) undoing the nested split-ball graft via `splitGraftIsoMapInv`, and (3) applying the inner
shell cobordism in slot `i` via `insertShellMap`. -/
theorem substHomologyMap_eq_comp_splitGraft {n m m' : ℕ}
    {links : Fin n → FramedLink} (i : Fin n)
    {innerLinks : Fin m → FramedLink} {graftedLinks : Fin m' → FramedLink}
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hlink : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (pOuter : T.SplitLinkPresentation links (splitInputs links))
    (pOuter' : T.SplitLinkPresentation (Function.update links i (splitInputs innerLinks))
      (splitInputs (Function.update links i (splitInputs innerLinks))))
    (pInner : T.SplitLinkPresentation innerLinks (splitInputs innerLinks))
    (shellInner : SphericalCobordism (splitInputs innerLinks) (links i))
    (pFlat : T.SplitLinkPresentation (graftLinks links i innerLinks)
      (splitInputs (graftLinks links i innerLinks)))
    (pGrafted : T.SplitLinkPresentation graftedLinks (splitInputs graftedLinks)) :
    let e : Fin m' ≃ Fin ((n - 1) + m) := p.trans (ClosedDiskMovies.graftEquiv i m).symm
    have hlink_e : ∀ q : Fin m', graftedLinks q = graftLinks links i innerLinks (e q) := fun q => by
      rw [hlink q]
      change _ = ((ClosedDiskMovies.graftEquiv i m) (e q)).elim (fun j => links j.val) innerLinks
      simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    substHomologyMap i p hlink pOuter pInner shellInner pGrafted =
      (insertShellMap links i innerLinks pOuter' pOuter shellInner).comp
        ((splitGraftIsoMapInv links i innerLinks pOuter' pInner pFlat).comp
          (permIsoMap e hlink_e pGrafted pFlat)) := by
  intro e hlink_e
  refine LinearMap.ext fun w => ?_
  have hw : pGrafted.states (pGrafted.states.symm w) = w := pGrafted.states.apply_symm_apply w
  rw [← hw]
  suffices hlin :
      (substHomologyMap i p hlink pOuter pInner shellInner pGrafted).comp
          pGrafted.states.toLinearMap =
        ((insertShellMap links i innerLinks pOuter' pOuter shellInner).comp
          ((splitGraftIsoMapInv links i innerLinks pOuter' pInner pFlat).comp
            (permIsoMap e hlink_e pGrafted pFlat))).comp pGrafted.states.toLinearMap by
    exact LinearMap.congr_fun hlin (pGrafted.states.symm w)
  refine piTensor_ext_linkGrade fun degG z hz => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let outerDeg : Fin n → ℤ := fun j =>
    if h : j = i then 0 else degG (p.symm (.inl ⟨j, h⟩))
  let innerDeg : Fin m → ℤ := fun a => degG (p.symm (.inr a))
  have hlink_left : ∀ j : {j : Fin n // j ≠ i},
      graftedLinks (p.symm (.inl j)) = links j.val := fun j => by
    rw [hlink, Equiv.apply_symm_apply]; rfl
  have hlink_right : ∀ a : Fin m,
      graftedLinks (p.symm (.inr a)) = innerLinks a := fun a => by
    rw [hlink, Equiv.apply_symm_apply]; rfl
  let x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (links j.val) :=
    fun j => hlink_left j ▸ z (p.symm (.inl j))
  let y : ∀ a : Fin m, T.linkHomology (innerLinks a) :=
    fun a => hlink_right a ▸ z (p.symm (.inr a))
  have hzLeft : ∀ j : {j : Fin n // j ≠ i}, HEq (z (p.symm (.inl j))) (x j) := fun j =>
    (eqRec_heq _ _).symm
  have hzRight : ∀ a : Fin m, HEq (z (p.symm (.inr a))) (y a) := fun a =>
    (eqRec_heq _ _).symm
  have hmem_cast : ∀ {a b : FramedLink} (hab : a = b) {d : ℤ} {u : T.linkHomology a},
      u ∈ T.linkGrade a d → (hab ▸ u : T.linkHomology b) ∈ T.linkGrade b d := by
    rintro a b rfl d u hu; exact hu
  have hx : ∀ j : {j : Fin n // j ≠ i}, x j ∈ T.linkGrade (links j.val) (outerDeg j.val) :=
    fun j => by
      simp only [outerDeg, j.property, ↓reduceDIte]
      exact hmem_cast (hlink_left j) (hz (p.symm (.inl j)))
  have hy : ∀ a : Fin m, y a ∈ T.linkGrade (innerLinks a) (innerDeg a) := fun a =>
    hmem_cast (hlink_right a) (hz (p.symm (.inr a)))
  rw [states_subst i p hlink pOuter pInner shellInner pGrafted outerDeg innerDeg x y z
    hzLeft hzRight hx hy]
  have hlink_esymm : ∀ r : Fin ((n - 1) + m),
      graftedLinks (e.symm r) = graftLinks links i innerLinks r := fun r => by
    rw [hlink_e (e.symm r), e.apply_symm_apply]
  let zF : ∀ r : Fin ((n - 1) + m), T.linkHomology (graftLinks links i innerLinks r) :=
    fun r => hlink_esymm r ▸ z (e.symm r)
  have hzeq : ∀ q : Fin m', HEq (z q) (zF (e q)) := fun q => by
    have h1 : HEq (z q) (z (e.symm (e q))) := congr_arg_heq z (e.symm_apply_apply q).symm
    exact h1.trans (eqRec_heq _ _).symm
  have hdegF : ∀ q : Fin m',
      zF (e q) ∈ T.linkGrade (graftLinks links i innerLinks (e q)) (degG q) :=
    fun q => by
      have htr : ∀ {a b : FramedLink} (hab : a = b) {u : T.linkHomology a} {v : T.linkHomology b}
          (_ : HEq u v), u ∈ T.linkGrade a (degG q) → v ∈ T.linkGrade b (degG q) := by
        rintro a b rfl u v huv hu; cases eq_of_heq huv; exact hu
      exact htr (hlink_e q) (hzeq q) (hz q)
  rw [permIsoMap_states_perm e hlink_e pGrafted pFlat degG z zF hzeq hdegF, map_smul, map_smul]
  have hzFLeft : ∀ j : {j : Fin n // j ≠ i},
      HEq (zF ((ClosedDiskMovies.graftEquiv i m).symm (.inl j))) (x j) := fun j => by
    have hidx : e.symm ((ClosedDiskMovies.graftEquiv i m).symm (.inl j)) = p.symm (.inl j) := by
      simp [e]
    have h1 : HEq (zF ((ClosedDiskMovies.graftEquiv i m).symm (.inl j)))
        (z (e.symm ((ClosedDiskMovies.graftEquiv i m).symm (.inl j)))) := eqRec_heq _ _
    have h2 : HEq (z (e.symm ((ClosedDiskMovies.graftEquiv i m).symm (.inl j))))
        (z (p.symm (.inl j))) := congr_arg_heq z hidx
    exact (h1.trans h2).trans (hzLeft j)
  have hzFRight : ∀ a : Fin m,
      HEq (zF ((ClosedDiskMovies.graftEquiv i m).symm (.inr a))) (y a) := fun a => by
    have hidx : e.symm ((ClosedDiskMovies.graftEquiv i m).symm (.inr a)) = p.symm (.inr a) := by
      simp [e]
    have h1 : HEq (zF ((ClosedDiskMovies.graftEquiv i m).symm (.inr a)))
        (z (e.symm ((ClosedDiskMovies.graftEquiv i m).symm (.inr a)))) := eqRec_heq _ _
    have h2 : HEq (z (e.symm ((ClosedDiskMovies.graftEquiv i m).symm (.inr a))))
        (z (p.symm (.inr a))) := congr_arg_heq z hidx
    exact (h1.trans h2).trans (hzRight a)
  rw [splitGraftIsoMapInv_states links i innerLinks pOuter' pInner pFlat x y zF hzFLeft hzFRight,
    insertShellMap_states links i innerLinks pOuter' pOuter shellInner x _]
  congr 1
  refine congrArg (fun ε : ℤˣ => ((ε : ℤ) : k)) ?_
  have hdeg_eq : Sum.elim (fun j : {j : Fin n // j ≠ i} => outerDeg j.val) innerDeg =
      degG ∘ p.symm := by
    funext s
    cases s with
    | inl j => simp [outerDeg, j.property]
    | inr a => rfl
  rw [hdeg_eq,
    ← signOfPositions_equiv p.symm degG Fin.val (Fin.val ∘ e),
    signOfPositions_symm (degG ∘ p.symm)]
  refine signOfPositions_congr_order (degG ∘ p.symm) (fun _ _ => Iff.rfl) (fun u v => ?_)
  have hmono := ClosedDiskMovies.strictMono_graftPosition_comp_graftEquiv i m
  have heu : e (p.symm u) = (ClosedDiskMovies.graftEquiv i m).symm u := by simp [e]
  have hev : e (p.symm v) = (ClosedDiskMovies.graftEquiv i m).symm v := by simp [e]
  change Filling.graftPosition i u < Filling.graftPosition i v ↔
    (e (p.symm u)).val < (e (p.symm v)).val
  rw [heu, hev]
  have hlt := hmono.lt_iff_lt (a := (ClosedDiskMovies.graftEquiv i m).symm u)
    (b := (ClosedDiskMovies.graftEquiv i m).symm v)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hlt
  exact hlt.trans Fin.lt_def

end FunctorialGl2Theory.SplitLinkPresentation

end AlgebraicBridge

/-! ### Part 1: Geometric split-ball presentations & `SplitPresentationFamily` -/

section GeometricSplitFamily

variable {k : Type} [Field k]

/-- Construct `SplitLinkPresentation`s for `ClosedDiskMovies.splitInputs` at all arities `n : ℕ`
from `emptyDiagram` (`n = 0`), `unaryPresentation` (`n = 1`), and multi-input (`n ≥ 2`)
presentations (MWW Theorem 5.2; F l.1272–1302). -/
def splitLinkPresentationOfMulti {T : FunctorialGl2Theory k}
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (presMulti : ∀ {n : ℕ}, 2 ≤ n → ∀ links : Fin n → FramedLink,
      T.SplitLinkPresentation links (splitInputs links)) :
    ∀ {n : ℕ} (links : Fin n → FramedLink),
      T.SplitLinkPresentation links (splitInputs links)
  | 0, links => T.nullaryPresentationOf rfl links emptyDiagram
  | 1, links => T.unaryPresentation links
  | n + 2, links => presMulti (by omega) links

/-- At `n = 0`, `splitLinkPresentationOfMulti` sends the empty pure tensor to the reduced vacuum
class (MWW l.1024–1027). -/
theorem splitLinkPresentationOfMulti_zero_states {T : FunctorialGl2Theory k}
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (presMulti : ∀ {n : ℕ}, 2 ≤ n → ∀ links : Fin n → FramedLink,
      T.SplitLinkPresentation links (splitInputs links))
    {n : ℕ} (hn : n = 0) (links : Fin n → FramedLink)
    (x : ∀ i : Fin n, T.linkHomology (links i)) :
    HEq ((splitLinkPresentationOfMulti emptyDiagram presMulti links).states
        (PiTensorProduct.tprod k x))
      ((T.emptyLinkEquivVacuum emptyDiagram).symm T.vacuumClass) := by
  subst hn
  have hl : links = Fin.elim0 := funext fun i => i.elim0
  subst hl
  exact heq_of_eq (T.nullaryPresentation_states_tprod emptyDiagram x)

/-- At `n = 1`, `splitLinkPresentationOfMulti` extracts the sole input homology class. -/
theorem splitLinkPresentationOfMulti_one_states {T : FunctorialGl2Theory k}
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (presMulti : ∀ {n : ℕ}, 2 ≤ n → ∀ links : Fin n → FramedLink,
      T.SplitLinkPresentation links (splitInputs links))
    {n : ℕ} (hn : n = 1) (links : Fin n → FramedLink)
    (x : ∀ i : Fin n, T.linkHomology (links i)) :
    HEq ((splitLinkPresentationOfMulti emptyDiagram presMulti links).states
        (PiTensorProduct.tprod k x))
      (x ⟨0, by omega⟩) := by
  subst hn
  exact heq_of_eq (T.unaryPresentation_states_tprod links x)

/-- Geometric split-ball presentation family backed directly by `ClosedDiskMovies.splitInputs`
and `ClosedDiskMovies.splitInner` (MWW Theorem 5.2; F l.1272–1302). -/
structure GeometricSplitPresentationFamily (T : FunctorialGl2Theory k) where
  /-- Split-link diagram presentations for the geometric split union `splitInputs links`. -/
  pres : ∀ {n : ℕ} (links : Fin n → FramedLink),
    T.SplitLinkPresentation links (splitInputs links)
  /-- Exterior spherical cobordism from `splitInputs B.link` to `ℓ` for every ball filling `B`. -/
  exterior : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    SphericalCobordism (splitInputs B.link) ℓ
  /-- Geometric presentation witness: gluing `splitInner B.link` into `exterior B` recovers `B`. -/
  presents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    (exterior B).presentsBall (splitInner B.link) { B with label := fun i => some i }

namespace GeometricSplitPresentationFamily

variable {T : FunctorialGl2Theory k} (G : GeometricSplitPresentationFamily T)

/-- The `SplitPresentationFamily` whose incoming link is `ClosedDiskMovies.splitInputs B.link`. -/
def toSplitPresentationFamily : SplitPresentationFamily T where
  incoming B := splitInputs B.link
  pres B := G.pres B.link
  shell B := G.exterior B

/-- The `KhovanovBallReadings` induced by `G`. -/
abbrev toBallReadings : KhovanovBallReadings T :=
  G.toSplitPresentationFamily.toBallReadings

@[simp] theorem toSplitPresentationFamily_incoming {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) :
    G.toSplitPresentationFamily.incoming B = splitInputs B.link :=
  rfl

@[simp] theorem toSplitPresentationFamily_shell {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) :
    G.toSplitPresentationFamily.shell B = G.exterior B :=
  rfl

theorem toBallReadings_eval {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) :
    G.toBallReadings.eval B =
      T.cobordismMap (G.exterior B.geometry)
        ((G.pres B.link).states (PiTensorProduct.tprod k B.label)) :=
  G.toSplitPresentationFamily.toBallReadings_eval B

/-- Self-presentation of `splitInner links` via the radial collar
(`ClosedDiskMovies.splitInner_presents_self`). -/
theorem radial_presents_splitInner_self {n : ℕ} (links : Fin n → FramedLink) :
    (SphericalCobordism.radial (splitInputs links)).presentsBall
      (splitInner links) (splitInner links) :=
  ClosedDiskMovies.splitInner_presents_self links

/-- Reindexed self-presentation of `splitInner links` carrying literal `some i` tags
(`ClosedDiskMovies.splitInner_presents_reindexed`). -/
theorem radial_presents_splitInner_reindexed {n : ℕ} (links : Fin n → FramedLink) :
    (SphericalCobordism.radial (splitInputs links)).presentsBall (splitInner links)
      { (splitInner links).reindex (splitOrder links).symm with label := fun i => some i } :=
  ClosedDiskMovies.splitInner_presents_reindexed links

/-- The radial reading on
`BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)`. -/
def radialSplitReading {n : ℕ} (links : Fin n → FramedLink) :
    KhovanovBallReading T
      (BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)) :=
  have hlink :
      (BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)).link = links := by
    funext (i : Fin n)
    change (splitInner links).link ((splitOrder links).symm i) = links i
    rw [splitInner_link, Equiv.apply_symm_apply]
  (hlink.symm ▸ G.pres links :
      T.SplitLinkPresentation
        (BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)).link
        (splitInputs links)).toReading
    (SphericalCobordism.radial (splitInputs links))

/-- Under `SphericalFunctoriality`, evaluating `radialSplitReading` reduces to
`(G.pres links).states` with no exterior distortion (MWW l.1045–1076; F l.1294–1302). -/
theorem radialSplitReading_evaluate (F : SphericalFunctoriality T) {n : ℕ}
    (links : Fin n → FramedLink)
    (v : ∀ i : Fin (BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)).n,
      T.linkHomology
        ((BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)).link i)) :
    let hlink :
        (BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)).link =
          links := by
      funext (i : Fin n)
      change (splitInner links).link ((splitOrder links).symm i) = links i
      rw [splitInner_link, Equiv.apply_symm_apply]
    (G.radialSplitReading links).evaluate (PiTensorProduct.tprod k v) =
      (G.pres links).states (PiTensorProduct.tprod k (fun i => hlink ▸ v i)) := by
  intro hlink
  change T.cobordismMap (SphericalCobordism.radial (splitInputs links))
      ((hlink.symm ▸ G.pres links :
          T.SplitLinkPresentation
            (BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)).link
            (splitInputs links)).states (PiTensorProduct.tprod k v)) = _
  rw [F.radial_id, LinearMap.id_apply]
  have haux : ∀ (f g : Fin n → FramedLink) (hfg : f = g)
      (p : T.SplitLinkPresentation g (splitInputs g))
      (u : ∀ i, T.linkHomology (f i)),
      (hfg.symm ▸ p : T.SplitLinkPresentation f (splitInputs g)).states
          (PiTensorProduct.tprod k u) =
        p.states (PiTensorProduct.tprod k (fun i => hfg ▸ u i)) := by
    rintro f g rfl p u; rfl
  exact haux _ links hlink (G.pres links) v

/-- Any unit-ball filling of `splitInputs links` is presented by the radial collar
(`ClosedDiskMovies.radial_presentsBall_of_isInUnitBall`). -/
theorem radial_presents_of_isInUnitBall {n : ℕ} {ℓ : FramedLink}
    (B : BallFilling (fun _ => Option (Fin n)) ℓ) (hB : B.IsInUnitBall) :
    (SphericalCobordism.radial ℓ).presentsBall B B :=
  ClosedDiskMovies.radial_presentsBall_of_isInUnitBall B hB

/-- Transporting `G.presents` along an ambient isotopy of tagged ball fillings
(`ClosedDiskMovies.presentsBall_of_isotopic`). -/
theorem presents_of_isotopic {ℓ : FramedLink} {B B' : BallFilling (fun _ => Unit) ℓ}
    {e : Fin B.n ≃ Fin B'.n}
    (hiso : ({ B with label := fun i => some i } :
        BallFilling (fun _ => Option (Fin B.n)) ℓ).Isotopic
      ({ B' with label := fun j => some (e.symm j) } :
        BallFilling (fun _ => Option (Fin B.n)) ℓ)) :
    (G.exterior B).presentsBall (splitInner B.link)
      { B' with label := fun j => some (e.symm j) } :=
  ClosedDiskMovies.presentsBall_of_isotopic (G.exterior B) (G.presents B) hiso

/-- The `KhovanovBallReading` of a ball filling `B` induced by an ambient diffeomorphism
`cobordismOfAmbientDiffeo` (`ClosedDiskMovies.presentsBall_of_ambientDiffeo`). -/
def readingOfAmbientDiffeo {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (Φ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4)
    (hΦ_op : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      stdOrientation stdOrientation Φ x)
    (hΦ_in : ∀ᶠ y in 𝓝ˢ (Metric.closedBall (0 : E4) (1 / 2)), Φ y = y)
    {r : ℝ} (hr : r < 1)
    (hΦ_out : ∀ y : E4, r ≤ ‖y‖ →
      ℓ.f y = (splitInputs B.link).f (Φ.symm y) ∧
        (y ∈ ℓ.cone ↔ Φ.symm y ∈ (splitInputs B.link).cone))
    (hΦ_norm : ∀ y : E4, r ≤ ‖y‖ → 1 / 2 ≤ ‖Φ.symm y‖) :
    KhovanovBallReading T B :=
  (G.pres B.link).toReading
    (ClosedDiskMovies.cobordismOfAmbientDiffeo Φ hΦ_op hΦ_in hr hΦ_out hΦ_norm)

/-- The shell of `readingOfAmbientDiffeo` geometrically presents `B` from `splitInner B.link`
whenever `B` is ambiently isotopic to `Φ ((splitInner B.link).scale (1/2))`
(`ClosedDiskMovies.presentsBall_of_ambientDiffeo`). -/
theorem readingOfAmbientDiffeo_presents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (Φ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4)
    (hΦ_op : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      stdOrientation stdOrientation Φ x)
    (hΦ_in : ∀ᶠ y in 𝓝ˢ (Metric.closedBall (0 : E4) (1 / 2)), Φ y = y)
    {r : ℝ} (hr : r < 1)
    (hΦ_out : ∀ y : E4, r ≤ ‖y‖ →
      ℓ.f y = (splitInputs B.link).f (Φ.symm y) ∧
        (y ∈ ℓ.cone ↔ Φ.symm y ∈ (splitInputs B.link).cone))
    (hΦ_norm : ∀ y : E4, r ≤ ‖y‖ → 1 / 2 ≤ ‖Φ.symm y‖)
    (hmap : ℓ.toSurfaceData.IsMapOf Φ.toEquiv (splitInputs B.link).toSurfaceData)
    (hiso : (((splitInner B.link).scale (1 / 2) (by norm_num)).map Φ hΦ_op hmap).Isotopic
      { B with label := fun i => some i }) :
    (G.readingOfAmbientDiffeo B Φ hΦ_op hΦ_in hr hΦ_out hΦ_norm).shell.presentsBall
      (splitInner B.link) { B with label := fun i => some i } :=
  ClosedDiskMovies.presentsBall_of_ambientDiffeo B Φ hΦ_op hΦ_in hr hΦ_out hΦ_norm hmap hiso

/-- At `n = 0`, `splitInputs B.link = FramedLink.empty`. -/
theorem nullary_incoming {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 0) :
    splitInputs B.link = FramedLink.empty := by
  rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn ⊢
  subst hn
  rfl

/-- At `n = 1`, `splitInputs B.link = B.link ⟨0, _⟩`. -/
theorem unary_incoming {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) :
    splitInputs B.link = B.link ⟨0, by omega⟩ := by
  rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn ⊢
  subst hn
  rfl

private theorem presentsBall_cast_src_local {n : ℕ} {src src' dst : FramedLink}
    (h : src = src') (c : SphericalCobordism src dst)
    {inner : BallFilling (fun _ => Option (Fin n)) src}
    {inner' : BallFilling (fun _ => Option (Fin n)) src'}
    (hinner : HEq inner inner')
    {target : BallFilling (fun _ => Option (Fin n)) dst}
    (hp : c.presentsBall inner target) :
    (h ▸ c).presentsBall inner' target := by
  subst h
  cases eq_of_heq hinner
  exact hp

/-- Automatic nullary presentation witness discharged directly from `G.presents` and
`splitInner_zero`. -/
theorem nullary_presents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 0) :
    (nullary_incoming B hn ▸ G.exterior B).presentsBall
      (Filling.emptyBall (fun _ => Option (Fin B.n))) { B with label := fun i => some i } := by
  rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn ⊢
  subst hn
  let B₀ : BallFilling (fun _ => Unit) ℓ :=
    ⟨0, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  exact presentsBall_cast_src_local (nullary_incoming B₀ rfl) (G.exterior B₀)
    (heq_of_eq (splitInner_zero link)) (G.presents B₀)

/-- Automatic unary presentation witness discharged directly from `G.presents` and
`splitInner_one`. -/
theorem unary_presents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) :
    (unary_incoming B hn ▸ G.exterior B).presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i } := by
  rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn ⊢
  subst hn
  let B₁ : BallFilling (fun _ => Unit) ℓ :=
    ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  exact presentsBall_cast_src_local (unary_incoming B₁ rfl) (G.exterior B₁)
    (heq_of_eq (splitInner_one link)) (G.presents B₁)

private theorem cobordismMap_cast_apply_local {src src' dst : FramedLink}
    (h : src = src') (S : SphericalCobordism src dst)
    (v : T.linkHomology src) (w : T.linkHomology src') (hvw : HEq v w) :
    T.cobordismMap S v = T.cobordismMap (h ▸ S) w := by
  subst h
  cases eq_of_heq hvw
  rfl

/-- Unconditional `n = 0` normalization: whenever nullary states match the reduced vacuum class,
`G.toBallReadings.eval` equals `SmallDiskMovieLaws`'s `nullaryEval`. -/
theorem eval_eq_nullaryEval (F : SphericalFunctoriality T)
    (hnull : ∀ {n : ℕ}, n = 0 → ∀ (links : Fin n → FramedLink)
      (x : ∀ i : Fin n, T.linkHomology (links i)),
      HEq ((G.pres links).states (PiTensorProduct.tprod k x))
        ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass))
    {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) (hn : B.n = 0) :
    G.toBallReadings.eval B = KhovanovBallReading.nullaryEval T F.emptyDiagram B hn := by
  rw [G.toBallReadings_eval B]
  let hinc := nullary_incoming B.geometry hn
  let S : SphericalCobordism FramedLink.empty ℓ := hinc ▸ G.exterior B.geometry
  have hcast :
      T.cobordismMap (G.exterior B.geometry)
          ((G.pres B.link).states (PiTensorProduct.tprod k B.label)) =
        T.cobordismMap S ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass) :=
    cobordismMap_cast_apply_local hinc (G.exterior B.geometry) _ _ (hnull hn B.link B.label)
  have heq := F.ofNullaryShell_evaluate_eq (B := B.geometry) hn
    (G.nullary_presents B.geometry hn)
    (ClosedDiskMovies.nullaryExteriorUnnormalized_presents B.geometry hn)
  exact hcast.trans
    ((KhovanovBallReading.ofNullaryShell_evaluate_tprod T hn S F.emptyDiagram B.label).symm.trans
      (LinearMap.congr_fun heq (PiTensorProduct.tprod k B.label)))

/-- Unconditional `n = 1` normalization: whenever unary states extract the sole input label,
`G.toBallReadings.eval` equals `SmallDiskMovieLaws`'s `oneInputEval`. -/
theorem eval_eq_oneInputEval (F : SphericalFunctoriality T)
    (hunary : ∀ {n : ℕ} (hn : n = 1) (links : Fin n → FramedLink)
      (x : ∀ i : Fin n, T.linkHomology (links i)),
      HEq ((G.pres links).states (PiTensorProduct.tprod k x)) (x ⟨0, by omega⟩))
    {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) (hn : B.n = 1) :
    G.toBallReadings.eval B = KhovanovBallReading.oneInputEval T B hn := by
  rw [G.toBallReadings_eval B]
  have hgn : B.geometry.n = 1 := hn
  let hinc := unary_incoming B.geometry hgn
  let S : SphericalCobordism (B.geometry.link ⟨0, by omega⟩) ℓ := hinc ▸ G.exterior B.geometry
  have hcast :
      T.cobordismMap (G.exterior B.geometry)
          ((G.pres B.link).states (PiTensorProduct.tprod k B.label)) =
        T.cobordismMap S (B.label ⟨0, by omega⟩) :=
    cobordismMap_cast_apply_local hinc (G.exterior B.geometry) _ _ (hunary hn B.link B.label)
  have heq := F.ofOneInputShell_evaluate_eq (B := B.geometry) hgn
    (G.unary_presents B.geometry hgn)
    (ClosedDiskMovies.oneInputExterior_presents B.geometry hgn)
  exact hcast.trans
    ((KhovanovBallReading.ofOneInputShell_evaluate_tprod T hgn S B.label).symm.trans
      (LinearMap.congr_fun heq (PiTensorProduct.tprod k B.label)))

/-- Direct evaluation of `splitInnerLabelled` at `n = 0` gives the reduced vacuum class. -/
theorem eval_splitInnerLabelled_zero (F : SphericalFunctoriality T)
    (hnull : ∀ {n : ℕ}, n = 0 → ∀ (links : Fin n → FramedLink)
      (x : ∀ i : Fin n, T.linkHomology (links i)),
      HEq ((G.pres links).states (PiTensorProduct.tprod k x))
        ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass))
    (links : Fin 0 → FramedLink) (v : ∀ i : Fin 0, T.linkHomology (links i)) :
    G.toBallReadings.eval (splitInnerLabelled links v) =
      (T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass := by
  have h : splitInnerLabelled links v = Filling.emptyBall T.linkHomology := by
    unfold splitInnerLabelled
    simp only [splitInner_zero, nullaryInner, Filling.emptyBall, Filling.empty]
    congr 1
    funext i
    exact i.elim0
  change G.toBallReadings.eval (ℓ := FramedLink.empty) (splitInnerLabelled links v) = _
  rw [h, G.eval_eq_nullaryEval F hnull _ rfl]
  exact F.nullaryEval_emptyBall

/-- Direct evaluation of `splitInnerLabelled` at `n = 1` recovers the sole label `v 0`. -/
theorem eval_splitInnerLabelled_one (F : SphericalFunctoriality T)
    (hunary : ∀ {n : ℕ} (hn : n = 1) (links : Fin n → FramedLink)
      (x : ∀ i : Fin n, T.linkHomology (links i)),
      HEq ((G.pres links).states (PiTensorProduct.tprod k x)) (x ⟨0, by omega⟩))
    (links : Fin 1 → FramedLink) (v : ∀ i : Fin 1, T.linkHomology (links i)) :
    G.toBallReadings.eval (splitInnerLabelled links v) = v 0 := by
  have hrad : (splitInnerLabelled links v).IsRadial (v 0) :=
    ⟨rfl, 1 / 2, by norm_num, rfl, Filter.Eventually.of_forall fun _ => rfl, rfl,
      Filter.Eventually.of_forall fun _ => rfl⟩
  rw [G.eval_eq_oneInputEval F hunary _ rfl]
  exact F.oneInputEval_of_isRadial _ (v 0) hrad

end GeometricSplitPresentationFamily

end GeometricSplitFamily

/-! ### Part 2: Equatorial `S_n` permutation & nested grafting via `splitPermCobordism` and
`splitGraftCobordism` -/

section PermAndGraftBridge

variable {k : Type} [Field k] {T : FunctorialGl2Theory k}

/-- **Equatorial `S_n` Koszul sign law from `splitPermCobordism`** (MWW Theorem 5.2;
F l.203–209, 1294–1302): whenever `T.cobordismMap (splitPermCobordism links e)` realizes
`permIsoMapInv e`, it acts on homogeneous split states by the exact Koszul sign
`Lasagna.SignedInputs.sign degree (Equiv.refl _) e`. -/
theorem states_splitPermCobordism {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n))
    (p : T.SplitLinkPresentation links (splitInputs links))
    (p' : T.SplitLinkPresentation (links ∘ e) (splitInputs (links ∘ e)))
    (hperm : T.cobordismMap (splitPermCobordism links e) =
      SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) p p')
    (degree : Fin n → ℤ) (x : ∀ i : Fin n, T.linkHomology (links i))
    (hx : ∀ i : Fin n, x i ∈ T.linkGrade (links i) (degree i)) :
    T.cobordismMap (splitPermCobordism links e) (p.states (PiTensorProduct.tprod k x)) =
      ((Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e : ℤ) : k) •
        p'.states (PiTensorProduct.tprod k (fun j => x (e j))) := by
  rw [← Lasagna.SignedInputs.signOfPositions_comp_perm degree e]
  exact SplitLinkPresentation.states_perm_inv e p p' (splitPermCobordism links e) hperm
    (degree ∘ e) x (fun j => hx (e j))

/-- Forward-direction `S_n` Koszul sign law using `KhovanovSplitStates.states_perm` on the inverse
equatorial permutation cobordism. -/
theorem states_splitPermCobordism_forward {n : ℕ} (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n))
    (p : T.SplitLinkPresentation links (splitInputs links))
    (p' : T.SplitLinkPresentation (links ∘ e) (splitInputs (links ∘ e)))
    (hcast : splitInputs ((links ∘ e) ∘ e.symm) = splitInputs links)
    (hperm : T.cobordismMap (hcast ▸ splitPermCobordism (links ∘ e) e.symm) =
      SplitLinkPresentation.permIsoMap e (fun _ => rfl) p' p)
    (degree : Fin n → ℤ) (x : ∀ i : Fin n, T.linkHomology (links i))
    (hx : ∀ j : Fin n, x (e j) ∈ T.linkGrade (links (e j)) (degree j)) :
    T.cobordismMap (hcast ▸ splitPermCobordism (links ∘ e) e.symm)
        (p'.states (PiTensorProduct.tprod k (fun j => x (e j)))) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        p.states (PiTensorProduct.tprod k x) :=
  SplitLinkPresentation.states_perm e p' p (hcast ▸ splitPermCobordism (links ∘ e) e.symm)
    hperm degree x hx

/-- Geometric presentation of the permuted split ball by `splitPermCobordism`
(`ClosedDiskMovies.splitPermCobordism_presentsBall` and
`splitPermCobordism_presentsBall_reindexed`). -/
theorem splitPermCobordism_presents {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)) :
    (splitPermCobordism links e).presentsBall (splitInner links)
        ((splitInner (links ∘ e)).mapLabels (fun _ o => o.map e)) ∧
      (splitPermCobordism links e).presentsBall (splitInner links)
        (((splitInner (links ∘ e)).mapLabels (fun _ o => o.map e)).reindex
          (((splitOrder (links ∘ e)).trans e.symm).trans (splitOrder (links ∘ e)).symm)) :=
  ⟨ClosedDiskMovies.splitPermCobordism_presentsBall links e,
    ClosedDiskMovies.splitPermCobordism_presentsBall_reindexed links e⟩

/-- **Nested grafting law from `splitGraftCobordism`**: whenever
`T.cobordismMap (splitGraftCobordism outer i inner)` realizes `splitGraftIsoMap`, it carries
nested split states into flattened graft-ordered split states without sign
(MWW Theorem 5.2; F l.207–210, 1294–1302). -/
theorem states_splitGraftCobordism {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pGrafted : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner)))
    (hgraft : T.cobordismMap (splitGraftCobordism outer i inner) =
      SplitLinkPresentation.splitGraftIsoMap outer i inner pOuter' pInner pGrafted)
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (outer j.val))
    (y : ∀ a : Fin m, T.linkHomology (inner a))
    (z : ∀ q : Fin ((n - 1) + m), T.linkHomology (graftLinks outer i inner q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i},
      HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m,
      HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inr a))) (y a)) :
    T.cobordismMap (splitGraftCobordism outer i inner)
        (pOuter'.states (PiTensorProduct.tprod k
          (insertAt T.linkHomology (K := Function.update outer i (splitInputs inner)) i
            (fun j => (Function.update_of_ne j.property (splitInputs inner) outer).symm ▸ x j)
            ((Function.update_self i (splitInputs inner) outer).symm ▸
              pInner.states (PiTensorProduct.tprod k y))))) =
      pGrafted.states (PiTensorProduct.tprod k z) := by
  rw [hgraft]
  exact SplitLinkPresentation.splitGraftIsoMap_states outer i inner pOuter' pInner pGrafted
    x y z hzLeft hzRight

/-- **Composed `splitGraftCobordism` + `splitPermCobordism` Koszul grafting law**
(MWW Theorem 5.2; F l.207–210, 1294–1302): composing the geometric grafting cobordism
`splitGraftCobordism outer i inner` with the equatorial permutation cobordism
`splitPermCobordism (graftLinks outer i inner) e` multiplies the permuted grafted state by the
exact `Filling.graftPosition i` Koszul sign. -/
theorem states_splitGraft_comp_splitPerm (F : SphericalFunctoriality T)
    {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n) (inner : Fin m → FramedLink)
    (e : Equiv.Perm (Fin ((n - 1) + m)))
    (pOuter' : T.SplitLinkPresentation (Function.update outer i (splitInputs inner))
      (splitInputs (Function.update outer i (splitInputs inner))))
    (pInner : T.SplitLinkPresentation inner (splitInputs inner))
    (pFlat : T.SplitLinkPresentation (graftLinks outer i inner)
      (splitInputs (graftLinks outer i inner)))
    (pPerm : T.SplitLinkPresentation (graftLinks outer i inner ∘ e)
      (splitInputs (graftLinks outer i inner ∘ e)))
    (hgraft : T.cobordismMap (splitGraftCobordism outer i inner) =
      SplitLinkPresentation.splitGraftIsoMap outer i inner pOuter' pInner pFlat)
    (hperm : T.cobordismMap (splitPermCobordism (graftLinks outer i inner) e) =
      SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) pFlat pPerm)
    (outerDeg : Fin n → ℤ) (innerDeg : Fin m → ℤ)
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (outer j.val))
    (y : ∀ a : Fin m, T.linkHomology (inner a))
    (z : ∀ q : Fin ((n - 1) + m), T.linkHomology (graftLinks outer i inner q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i},
      HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m,
      HEq (z ((ClosedDiskMovies.graftEquiv i m).symm (.inr a))) (y a))
    (hx : ∀ j : {j : Fin n // j ≠ i}, x j ∈ T.linkGrade (outer j.val) (outerDeg j.val))
    (hy : ∀ a : Fin m, y a ∈ T.linkGrade (inner a) (innerDeg a)) :
    let p : Fin ((n - 1) + m) ≃ {j : Fin n // j ≠ i} ⊕ Fin m :=
      e.trans (ClosedDiskMovies.graftEquiv i m)
    T.cobordismMap ((splitGraftCobordism outer i inner).comp
          (splitPermCobordism (graftLinks outer i inner) e))
        (pOuter'.states (PiTensorProduct.tprod k
          (insertAt T.linkHomology (K := Function.update outer i (splitInputs inner)) i
            (fun j => (Function.update_of_ne j.property (splitInputs inner) outer).symm ▸ x j)
            ((Function.update_self i (splitInputs inner) outer).symm ▸
              pInner.states (PiTensorProduct.tprod k y))))) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => outerDeg j.val) innerDeg)
          (Filling.graftPosition i) (Fin.val ∘ p.symm) : ℤ) : k) •
        pPerm.states (PiTensorProduct.tprod k (fun q => z (e q))) := by
  intro p
  rw [F.comp_map, LinearMap.comp_apply,
    states_splitGraftCobordism outer i inner pOuter' pInner pFlat hgraft x y z hzLeft hzRight]
  let degFlat : Fin ((n - 1) + m) → ℤ :=
    fun q => Sum.elim (fun j : {j : Fin n // j ≠ i} => outerDeg j.val) innerDeg
      (ClosedDiskMovies.graftEquiv i m q)
  have hmem : ∀ q, z q ∈ T.linkGrade (graftLinks outer i inner q) (degFlat q) := fun q => by
    have htr : ∀ {a b : FramedLink} (hab : a = b) {d : ℤ} {u : T.linkHomology a}
        {v : T.linkHomology b} (_ : HEq u v), u ∈ T.linkGrade a d → v ∈ T.linkGrade b d := by
      rintro a b rfl d u v huv hu; cases eq_of_heq huv; exact hu
    cases hq : ClosedDiskMovies.graftEquiv i m q with
    | inl j =>
      have hidx : (ClosedDiskMovies.graftEquiv i m).symm (.inl j) = q := by
        rw [← hq, Equiv.symm_apply_apply]
      have hlink : outer j.val = graftLinks outer i inner q := by
        change outer j.val = ((ClosedDiskMovies.graftEquiv i m q).elim _ inner)
        rw [hq]; rfl
      have hheq : HEq (x j) (z q) := hidx ▸ (hzLeft j).symm
      simpa only [degFlat, hq, Sum.elim_inl] using htr hlink hheq (hx j)
    | inr a =>
      have hidx : (ClosedDiskMovies.graftEquiv i m).symm (.inr a) = q := by
        rw [← hq, Equiv.symm_apply_apply]
      have hlink : inner a = graftLinks outer i inner q := by
        change inner a = ((ClosedDiskMovies.graftEquiv i m q).elim _ inner)
        rw [hq]; rfl
      have hheq : HEq (y a) (z q) := hidx ▸ (hzRight a).symm
      simpa only [degFlat, hq, Sum.elim_inr] using htr hlink hheq (hy a)
  rw [states_splitPermCobordism (graftLinks outer i inner) e pFlat pPerm hperm degFlat z hmem]
  congr 1
  refine congrArg (fun ε : ℤˣ => ((ε : ℤ) : k)) ?_
  change Lasagna.SignedInputs.signOfPositions degFlat (Fin.val ∘ (Equiv.refl _).symm)
      (Fin.val ∘ e.symm) =
    Lasagna.SignedInputs.signOfPositions
      (Sum.elim (fun j : {j : Fin n // j ≠ i} => outerDeg j.val) innerDeg)
      (Filling.graftPosition i) (Fin.val ∘ p.symm)
  have hdeg' : degFlat ∘ (ClosedDiskMovies.graftEquiv i m).symm =
      Sum.elim (fun j : {j : Fin n // j ≠ i} => outerDeg j.val) innerDeg := by
    funext s
    simp [degFlat]
  rw [← signOfPositions_equiv (ClosedDiskMovies.graftEquiv i m).symm degFlat
      (Fin.val ∘ (Equiv.refl _).symm) (Fin.val ∘ e.symm), hdeg']
  refine signOfPositions_congr_order _ (fun u v => ?_) (fun u v => ?_)
  · have hmono := ClosedDiskMovies.strictMono_graftPosition_comp_graftEquiv i m
    have hlt := hmono.lt_iff_lt (a := (ClosedDiskMovies.graftEquiv i m).symm u)
      (b := (ClosedDiskMovies.graftEquiv i m).symm v)
    simpa only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.apply_symm_apply,
      Fin.lt_def] using hlt.symm
  · simp [p]

private theorem cobordismMap_cast_src_eq {a b dst : FramedLink} (h : a = b)
    (S : SphericalCobordism a dst) (f : T.linkHomology a →ₗ[k] T.linkHomology dst)
    (g : T.linkHomology b →ₗ[k] T.linkHomology dst)
    (hS : T.cobordismMap S = f) (hfg : HEq f g) :
    T.cobordismMap (h ▸ S) = g := by
  subst h
  cases eq_of_heq hfg
  exact hS

private theorem cobordismMap_comp_cast_eq {a b c d : FramedLink}
    (hb : b = c) (S₁ : SphericalCobordism a b) (S₁' : SphericalCobordism a c)
    (hS₁ : HEq S₁ S₁') (S₂ : SphericalCobordism c d) :
    T.cobordismMap (S₁.comp (hb.symm ▸ S₂)) = T.cobordismMap (S₁'.comp S₂) := by
  subst hb
  cases eq_of_heq hS₁
  rfl

private theorem isotopy_compat_of_splitPermFactor_core (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    {n n' : ℕ} {ℓ : FramedLink}
    (link : Fin n → FramedLink) (link' : Fin n' → FramedLink)
    (e : Fin n ≃ Fin n') (hlink_eq : ∀ j : Fin n, link j = link' (e j))
    (S_B : SphericalCobordism (splitInputs link) ℓ)
    (S_B' : SphericalCobordism (splitInputs link') ℓ)
    (hfactor :
      let hnEq : n = n' := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin n') := (finCongr hnEq).symm.trans e
      let hlink : link ∘ (finCongr hnEq).symm = link' ∘ e' :=
        funext fun j => hlink_eq ((finCongr hnEq).symm j)
      let hinc : splitInputs (link' ∘ e') = splitInputs link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap ((splitPermCobordism link' e').comp (hinc.symm ▸ S_B)) =
        T.cobordismMap S_B') :
    T.cobordismMap S_B =
      (T.cobordismMap S_B').comp
        (SplitLinkPresentation.permIsoMap e hlink_eq (G.pres link) (G.pres link')) := by
  have hnEq : n = n' := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
  subst hnEq
  have hlink_fun : link = link' ∘ e := funext fun j => hlink_eq j
  subst hlink_fun
  let hnEq0 : n = n := rfl
  let e' : Equiv.Perm (Fin n) := (finCongr hnEq0).symm.trans e
  have he' : e' = e := by ext x; rfl
  have hinc : splitInputs (link' ∘ e') = splitInputs (link' ∘ e) :=
    congrArg (fun σ : Equiv.Perm (Fin n) => splitInputs (link' ∘ σ)) he'
  have hfac' : T.cobordismMap ((splitPermCobordism link' e).comp S_B) = T.cobordismMap S_B' :=
    (cobordismMap_comp_cast_eq hinc (splitPermCobordism link' e') (splitPermCobordism link' e)
      (congr_arg_heq (splitPermCobordism link') he') S_B).symm.trans hfactor
  rw [F.comp_map, perm_cobordism link' e] at hfac'
  have hright := congrArg
    (fun f : T.linkHomology (splitInputs link') →ₗ[k] T.linkHomology ℓ =>
      f.comp (SplitLinkPresentation.permIsoMap e (fun _ => rfl)
        (G.pres (link' ∘ e)) (G.pres link'))) hfac'
  rw [LinearMap.comp_assoc,
    SplitLinkPresentation.permIsoMapInv_comp_permIsoMap e (fun _ => rfl)
      (G.pres (link' ∘ e)) (G.pres link'),
    LinearMap.comp_id] at hright
  exact hright

/-- **Discharging `SplitPresentationCoherence.isotopy_compat` from `splitPermCobordism`**:
if the exterior cobordism of an isotopic pair `B.IsotopicAlong B' Φ e` factors through
`ClosedDiskMovies.splitPermCobordism` via `SphericalCobordism.comp`, then `SphericalFunctoriality`
and `perm_cobordism` prove the exact `permIsoMap` compatibility law. -/
theorem isotopy_compat_of_splitPermFactor (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ)
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
    (h : B.IsotopicAlong B' Φ e)
    (hfactor :
      let hnEq : B.n = B'.n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin B'.n) := (finCongr hnEq).symm.trans e
      let hlink : B.link ∘ (finCongr hnEq).symm = B'.link ∘ e' :=
        funext fun j => h.link_eq ((finCongr hnEq).symm j)
      let hinc : splitInputs (B'.link ∘ e') = splitInputs B.link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap ((splitPermCobordism B'.link e').comp (hinc.symm ▸ G.exterior B)) =
        T.cobordismMap (G.exterior B')) :
    T.cobordismMap (G.exterior B) =
      (T.cobordismMap (G.exterior B')).comp
        (SplitLinkPresentation.permIsoMap e h.link_eq (G.pres B.link) (G.pres B'.link)) :=
  isotopy_compat_of_splitPermFactor_core F G perm_cobordism B.link B'.link e h.link_eq
    (G.exterior B) (G.exterior B') hfactor

/-- Geometric-isotopy form of `isotopy_compat_of_splitPermFactor`: if
`((splitPermCobordism B'.link e').comp (hinc.symm ▸ G.exterior B)).filling` is ambiently isotopic
to `(G.exterior B').filling`, then `SphericalFunctoriality.filling_isotopic` discharges
`isotopy_compat`. -/
theorem isotopy_compat_of_splitPermIsotopic (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ)
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
    (h : B.IsotopicAlong B' Φ e)
    (hiso :
      let hnEq : B.n = B'.n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin B'.n) := (finCongr hnEq).symm.trans e
      let hlink : B.link ∘ (finCongr hnEq).symm = B'.link ∘ e' :=
        funext fun j => h.link_eq ((finCongr hnEq).symm j)
      let hinc : splitInputs (B'.link ∘ e') = splitInputs B.link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      ((splitPermCobordism B'.link e').comp (hinc.symm ▸ G.exterior B)).filling.Isotopic
        (G.exterior B').filling) :
    T.cobordismMap (G.exterior B) =
      (T.cobordismMap (G.exterior B')).comp
        (SplitLinkPresentation.permIsoMap e h.link_eq (G.pres B.link) (G.pres B'.link)) :=
  isotopy_compat_of_splitPermFactor F G perm_cobordism B B' h (F.filling_isotopic hiso)

private theorem graft_compat_of_splitGraftFactor_core (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    (graft_cobordism : ∀ {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
      (inner : Fin m → FramedLink),
      T.cobordismMap (splitGraftCobordism outer i inner) =
        SplitLinkPresentation.splitGraftIsoMap outer i inner
          (G.pres (Function.update outer i (splitInputs inner)))
          (G.pres inner) (G.pres (graftLinks outer i inner)))
    {n m m' : ℕ} {ℓ : FramedLink}
    (links : Fin n → FramedLink) (i : Fin n) (innerLinks : Fin m → FramedLink)
    (graftedLinks : Fin m' → FramedLink)
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hlink_eq : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (S_B : SphericalCobordism (splitInputs links) ℓ)
    (S_S : SphericalCobordism (splitInputs innerLinks) (links i))
    (S_B' : SphericalCobordism (splitInputs graftedLinks) ℓ)
    (hfactor :
      let e : Fin m' ≃ Fin ((n - 1) + m) := p.trans (ClosedDiskMovies.graftEquiv i m).symm
      let hnEq : m' = (n - 1) + m := by
        simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin ((n - 1) + m)) := (finCongr hnEq).symm.trans e
      let hlink : graftedLinks ∘ (finCongr hnEq).symm = graftLinks links i innerLinks ∘ e' :=
        funext fun q => by
          rw [Function.comp_apply, hlink_eq]
          change _ = ((ClosedDiskMovies.graftEquiv i m) (e' q)).elim
            (fun j => links j.val) innerLinks
          simp only [e', e, Equiv.trans_apply, Equiv.apply_symm_apply]
      let hinc : splitInputs (graftLinks links i innerLinks ∘ e') = splitInputs graftedLinks :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap
        (((splitGraftCobordism links i innerLinks).comp
            (splitPermCobordism (graftLinks links i innerLinks) e')).comp
          (hinc.symm ▸ S_B')) =
        (T.cobordismMap S_B).comp
          (SplitLinkPresentation.insertShellMap links i innerLinks
            (G.pres (Function.update links i (splitInputs innerLinks)))
            (G.pres links) S_S)) :
    T.cobordismMap S_B' =
      (T.cobordismMap S_B).comp
        (SplitLinkPresentation.substHomologyMap i p hlink_eq
          (G.pres links) (G.pres innerLinks) S_S (G.pres graftedLinks)) := by
  let e : Fin m' ≃ Fin ((n - 1) + m) := p.trans (ClosedDiskMovies.graftEquiv i m).symm
  have hnEq : m' = (n - 1) + m := by
    simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
  subst hnEq
  have hlink_fun : graftedLinks = graftLinks links i innerLinks ∘ e := funext fun q => by
    rw [hlink_eq q]
    change _ = ((ClosedDiskMovies.graftEquiv i m) (e q)).elim (fun j => links j.val) innerLinks
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
  subst hlink_fun
  let hnEq0 : (n - 1) + m = (n - 1) + m := rfl
  let e' : Equiv.Perm (Fin ((n - 1) + m)) := (finCongr hnEq0).symm.trans e
  have he' : e' = e := by ext x; rfl
  have hinc :
      splitInputs (graftLinks links i innerLinks ∘ e') =
        splitInputs (graftLinks links i innerLinks ∘ e) :=
    congrArg (fun σ : Equiv.Perm (Fin ((n - 1) + m)) =>
      splitInputs (graftLinks links i innerLinks ∘ σ)) he'
  have hfac' :
      T.cobordismMap (((splitGraftCobordism links i innerLinks).comp
          (splitPermCobordism (graftLinks links i innerLinks) e)).comp S_B') =
        (T.cobordismMap S_B).comp
          (SplitLinkPresentation.insertShellMap links i innerLinks
            (G.pres (Function.update links i (splitInputs innerLinks)))
            (G.pres links) S_S) :=
    (cobordismMap_comp_cast_eq hinc
      ((splitGraftCobordism links i innerLinks).comp
        (splitPermCobordism (graftLinks links i innerLinks) e'))
      ((splitGraftCobordism links i innerLinks).comp
        (splitPermCobordism (graftLinks links i innerLinks) e))
      (congr_arg_heq
        (fun σ => (splitGraftCobordism links i innerLinks).comp
          (splitPermCobordism (graftLinks links i innerLinks) σ)) he')
      S_B').symm.trans hfactor
  rw [F.comp_map, F.comp_map, perm_cobordism (graftLinks links i innerLinks) e,
    graft_cobordism links i innerLinks] at hfac'
  let invMap :=
    (SplitLinkPresentation.splitGraftIsoMapInv links i innerLinks
      (G.pres (Function.update links i (splitInputs innerLinks)))
      (G.pres innerLinks) (G.pres (graftLinks links i innerLinks))).comp
    (SplitLinkPresentation.permIsoMap e (fun _ => rfl)
      (G.pres (graftLinks links i innerLinks ∘ e)) (G.pres (graftLinks links i innerLinks)))
  have hright := congrArg
    (fun f : T.linkHomology (splitInputs (Function.update links i (splitInputs innerLinks))) →ₗ[k]
        T.linkHomology ℓ => f.comp invMap) hfac'
  dsimp only [invMap] at hright
  have hcancel :
      (((SplitLinkPresentation.permIsoMapInv e (fun _ => rfl)
          (G.pres (graftLinks links i innerLinks))
          (G.pres (graftLinks links i innerLinks ∘ e))).comp
        (SplitLinkPresentation.splitGraftIsoMap links i innerLinks
          (G.pres (Function.update links i (splitInputs innerLinks)))
          (G.pres innerLinks) (G.pres (graftLinks links i innerLinks)))).comp
        ((SplitLinkPresentation.splitGraftIsoMapInv links i innerLinks
          (G.pres (Function.update links i (splitInputs innerLinks)))
          (G.pres innerLinks) (G.pres (graftLinks links i innerLinks))).comp
        (SplitLinkPresentation.permIsoMap e (fun _ => rfl)
          (G.pres (graftLinks links i innerLinks ∘ e))
          (G.pres (graftLinks links i innerLinks))))) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h1 := LinearMap.congr_fun
      (SplitLinkPresentation.splitGraftIsoMap_comp_splitGraftIsoMapInv links i innerLinks
        (G.pres (Function.update links i (splitInputs innerLinks)))
        (G.pres innerLinks) (G.pres (graftLinks links i innerLinks)))
      (SplitLinkPresentation.permIsoMap e (fun _ => rfl)
        (G.pres (graftLinks links i innerLinks ∘ e))
        (G.pres (graftLinks links i innerLinks)) v)
    have h2 := LinearMap.congr_fun
      (SplitLinkPresentation.permIsoMapInv_comp_permIsoMap e (fun _ => rfl)
        (G.pres (graftLinks links i innerLinks ∘ e))
        (G.pres (graftLinks links i innerLinks))) v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [h1, h2]
  rw [LinearMap.comp_assoc, hcancel, LinearMap.comp_id] at hright
  rw [SplitLinkPresentation.substHomologyMap_eq_comp_splitGraft i p hlink_eq
    (G.pres links) (G.pres (Function.update links i (splitInputs innerLinks)))
    (G.pres innerLinks) S_S (G.pres (graftLinks links i innerLinks))
    (G.pres (graftLinks links i innerLinks ∘ e))]
  rw [← LinearMap.comp_assoc, ← hright]

/-- **Discharging `SplitPresentationCoherence.graft_compat` from `splitGraftCobordism` and
`splitPermCobordism`**: if the exterior cobordism of a ball substitution `B.IsSubstAlong i S B' p`
factors through `(splitGraftCobordism B.link i S.link).comp (splitPermCobordism _ e')`, then
`SphericalFunctoriality`, `perm_cobordism`, `graft_cobordism`, and
`substHomologyMap_eq_comp_splitGraft` prove the exact `substHomologyMap` compatibility law. -/
theorem graft_compat_of_splitGraftFactor (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    (graft_cobordism : ∀ {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
      (inner : Fin m → FramedLink),
      T.cobordismMap (splitGraftCobordism outer i inner) =
        SplitLinkPresentation.splitGraftIsoMap outer i inner
          (G.pres (Function.update outer i (splitInputs inner)))
          (G.pres inner) (G.pres (graftLinks outer i inner)))
    {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
    (S : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ)
    {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin S.n}
    (hs : B.IsSubstAlong i S B' p)
    (hfactor :
      let e : Fin B'.n ≃ Fin ((B.n - 1) + S.n) := p.trans (ClosedDiskMovies.graftEquiv i S.n).symm
      let hnEq : B'.n = (B.n - 1) + S.n := by
        simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin ((B.n - 1) + S.n)) := (finCongr hnEq).symm.trans e
      let hlink : B'.link ∘ (finCongr hnEq).symm = graftLinks B.link i S.link ∘ e' :=
        funext fun q => by
          rw [Function.comp_apply, hs.link_eq]
          change _ = ((ClosedDiskMovies.graftEquiv i S.n) (e' q)).elim
            (fun j => B.link j.val) S.link
          simp only [e', e, Equiv.trans_apply, Equiv.apply_symm_apply]
      let hinc : splitInputs (graftLinks B.link i S.link ∘ e') = splitInputs B'.link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap
        (((splitGraftCobordism B.link i S.link).comp
            (splitPermCobordism (graftLinks B.link i S.link) e')).comp
          (hinc.symm ▸ G.exterior B')) =
        (T.cobordismMap (G.exterior B)).comp
          (SplitLinkPresentation.insertShellMap B.link i S.link
            (G.pres (Function.update B.link i (splitInputs S.link)))
            (G.pres B.link) (G.exterior S))) :
    T.cobordismMap (G.exterior B') =
      (T.cobordismMap (G.exterior B)).comp
        (SplitLinkPresentation.substHomologyMap i p hs.link_eq
          (G.pres B.link) (G.pres S.link) (G.exterior S) (G.pres B'.link)) :=
  graft_compat_of_splitGraftFactor_core F G perm_cobordism graft_cobordism
    B.link i S.link B'.link p hs.link_eq (G.exterior B) (G.exterior S) (G.exterior B') hfactor

/-- Direct signed-isotopy law on `KhovanovBallReading` discharged from `splitPermCobordism`
factorization (MWW Theorem 5.2; F l.203–209, 1294–1302). -/
theorem reading_signedIsotopy_of_splitPerm (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    {ℓ : FramedLink} (B B' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hiso : B.SignedIsotopy T.linkGrade B' ε)
    (hfactor : ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.geometry.n ≃ Fin B'.geometry.n}
      (h : B.geometry.IsotopicAlong B'.geometry Φ e),
      let hnEq : B.geometry.n = B'.geometry.n := by
        simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin B'.geometry.n) := (finCongr hnEq).symm.trans e
      let hlink : B.geometry.link ∘ (finCongr hnEq).symm = B'.geometry.link ∘ e' :=
        funext fun j => h.link_eq ((finCongr hnEq).symm j)
      let hinc : splitInputs (B'.geometry.link ∘ e') = splitInputs B.geometry.link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap ((splitPermCobordism B'.geometry.link e').comp
          (hinc.symm ▸ G.exterior B.geometry)) =
        T.cobordismMap (G.exterior B'.geometry)) :
    G.toBallReadings.eval B = ((ε : ℤ) : k) • G.toBallReadings.eval B' := by
  rw [G.toSplitPresentationFamily.toBallReadings_eval_eq_evalFilling B,
    G.toSplitPresentationFamily.toBallReadings_eval_eq_evalFilling B']
  exact KhovanovBallReading.evaluate_signedIsotopy_along B B' hiso
    (G.pres B.link) (G.exterior B.geometry) (G.pres B'.link) (G.exterior B'.geometry)
    (fun h => isotopy_compat_of_splitPermFactor F G perm_cobordism B.geometry B'.geometry h
      (hfactor h))

/-- Direct signed-grafting law on `KhovanovBallReading` discharged from `splitGraftCobordism` and
`splitPermCobordism` factorization (MWW Theorem 5.2; F l.207–210, 1294–1302). -/
theorem reading_signedSubst_of_splitGraft (F : SphericalFunctoriality T)
    (G : GeometricSplitPresentationFamily T)
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    (graft_cobordism : ∀ {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
      (inner : Fin m → FramedLink),
      T.cobordismMap (splitGraftCobordism outer i inner) =
        SplitLinkPresentation.splitGraftIsoMap outer i inner
          (G.pres (Function.update outer i (splitInputs inner)))
          (G.pres inner) (G.pres (graftLinks outer i inner)))
    {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) (i : Fin B.n)
    (S : BallFilling T.linkHomology (B.link i)) (B' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hsubst : B.SignedSubst T.linkGrade i S B' ε)
    (hv : G.toBallReadings.eval S = B.label i)
    (hfactor :
      let i' : Fin B.geometry.n := i
      ∀ {p : Fin B'.geometry.n ≃ {j : Fin B.geometry.n // j ≠ i'} ⊕ Fin S.geometry.n}
        (hs : B.geometry.IsSubstAlong i' S.geometry B'.geometry p),
        let e : Fin B'.geometry.n ≃ Fin ((B.geometry.n - 1) + S.geometry.n) :=
          p.trans (ClosedDiskMovies.graftEquiv i' S.geometry.n).symm
        let hnEq : B'.geometry.n = (B.geometry.n - 1) + S.geometry.n := by
          simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
        let e' : Equiv.Perm (Fin ((B.geometry.n - 1) + S.geometry.n)) :=
          (finCongr hnEq).symm.trans e
        let hlink : B'.geometry.link ∘ (finCongr hnEq).symm =
            graftLinks B.geometry.link i' S.geometry.link ∘ e' :=
          funext fun q => by
            rw [Function.comp_apply, hs.link_eq]
            change _ = ((ClosedDiskMovies.graftEquiv i' S.geometry.n) (e' q)).elim
              (fun j => B.geometry.link j.val) S.geometry.link
            simp only [e', e, Equiv.trans_apply, Equiv.apply_symm_apply]
        let hinc : splitInputs (graftLinks B.geometry.link i' S.geometry.link ∘ e') =
            splitInputs B'.geometry.link :=
          (congrArg splitInputs hlink.symm).trans
            (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
        T.cobordismMap
          (((splitGraftCobordism B.geometry.link i' S.geometry.link).comp
              (splitPermCobordism (graftLinks B.geometry.link i' S.geometry.link) e')).comp
            (hinc.symm ▸ G.exterior B'.geometry)) =
          (T.cobordismMap (G.exterior B.geometry)).comp
            (SplitLinkPresentation.insertShellMap B.geometry.link i' S.geometry.link
              (G.pres (Function.update B.geometry.link i' (splitInputs S.geometry.link)))
              (G.pres B.geometry.link) (G.exterior S.geometry))) :
    G.toBallReadings.eval B = ((ε : ℤ) : k) • G.toBallReadings.eval B' := by
  rw [G.toSplitPresentationFamily.toBallReadings_eval_eq_evalFilling B,
    G.toSplitPresentationFamily.toBallReadings_eval_eq_evalFilling B']
  rw [G.toSplitPresentationFamily.toBallReadings_eval_eq_evalFilling S] at hv
  exact KhovanovBallReading.evaluate_signedSubst_along B i S B' hsubst
    (G.pres B.link) (G.exterior B.geometry) (G.pres S.link) (G.exterior S.geometry)
    (G.pres B'.link) (G.exterior B'.geometry) hv
    (fun hs => graft_compat_of_splitGraftFactor F G perm_cobordism graft_cobordism
      B.geometry i S.geometry B'.geometry hs (hfactor hs))

/-- **Discharging `SplitPresentationCoherence`** directly from `GeometricSplitPresentationFamily`,
`SphericalFunctoriality`, and exterior factorization through `splitPermCobordism` and
`splitGraftCobordism` (MWW Theorem 5.2; F l.199–210, 1287–1302). -/
theorem GeometricSplitPresentationFamily.toSplitPresentationCoherence
    (G : GeometricSplitPresentationFamily T) (F : SphericalFunctoriality T)
    (nullary_states : ∀ {n : ℕ}, n = 0 → ∀ (links : Fin n → FramedLink)
      (x : ∀ i : Fin n, T.linkHomology (links i)),
      HEq ((G.pres links).states (PiTensorProduct.tprod k x))
        ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass))
    (unary_states : ∀ {n : ℕ} (hn : n = 1) (links : Fin n → FramedLink)
      (x : ∀ i : Fin n, T.linkHomology (links i)),
      HEq ((G.pres links).states (PiTensorProduct.tprod k x)) (x ⟨0, by omega⟩))
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (G.pres links) (G.pres (links ∘ e)))
    (graft_cobordism : ∀ {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
      (inner : Fin m → FramedLink),
      T.cobordismMap (splitGraftCobordism outer i inner) =
        SplitLinkPresentation.splitGraftIsoMap outer i inner
          (G.pres (Function.update outer i (splitInputs inner)))
          (G.pres inner) (G.pres (graftLinks outer i inner)))
    (isotopy_factor : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
      ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
        (h : B.IsotopicAlong B' Φ e),
        let hnEq : B.n = B'.n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
        let e' : Equiv.Perm (Fin B'.n) := (finCongr hnEq).symm.trans e
        let hlink : B.link ∘ (finCongr hnEq).symm = B'.link ∘ e' :=
          funext fun j => h.link_eq ((finCongr hnEq).symm j)
        let hinc : splitInputs (B'.link ∘ e') = splitInputs B.link :=
          (congrArg splitInputs hlink.symm).trans
            (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
        T.cobordismMap ((splitPermCobordism B'.link e').comp (hinc.symm ▸ G.exterior B)) =
          T.cobordismMap (G.exterior B'))
    (graft_factor : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
      (S : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
      (2 ≤ B.n ∨ 2 ≤ S.n) → S.IsInUnitBall →
      ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin S.n}
        (hs : B.IsSubstAlong i S B' p),
        let e : Fin B'.n ≃ Fin ((B.n - 1) + S.n) := p.trans (ClosedDiskMovies.graftEquiv i S.n).symm
        let hnEq : B'.n = (B.n - 1) + S.n := by
          simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
        let e' : Equiv.Perm (Fin ((B.n - 1) + S.n)) := (finCongr hnEq).symm.trans e
        let hlink : B'.link ∘ (finCongr hnEq).symm = graftLinks B.link i S.link ∘ e' :=
          funext fun q => by
            rw [Function.comp_apply, hs.link_eq]
            change _ = ((ClosedDiskMovies.graftEquiv i S.n) (e' q)).elim
              (fun j => B.link j.val) S.link
            simp only [e', e, Equiv.trans_apply, Equiv.apply_symm_apply]
        let hinc : splitInputs (graftLinks B.link i S.link ∘ e') = splitInputs B'.link :=
          (congrArg splitInputs hlink.symm).trans
            (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
        T.cobordismMap
          (((splitGraftCobordism B.link i S.link).comp
              (splitPermCobordism (graftLinks B.link i S.link) e')).comp
            (hinc.symm ▸ G.exterior B')) =
          (T.cobordismMap (G.exterior B)).comp
            (SplitLinkPresentation.insertShellMap B.link i S.link
              (G.pres (Function.update B.link i (splitInputs S.link)))
              (G.pres B.link) (G.exterior S))) :
    SplitPresentationCoherence F G.toSplitPresentationFamily where
  nullary_incoming B hn := nullary_incoming B hn
  nullary_states B hn x := nullary_states hn B.link x
  nullary_presents B hn := G.nullary_presents B hn
  unary_incoming B hn := unary_incoming B hn
  unary_states B hn x := unary_states hn B.link x
  unary_presents B hn := G.unary_presents B hn
  isotopy_compat B B' h2 := fun {_ _} h =>
    isotopy_compat_of_splitPermFactor F G perm_cobordism B B' h (isotopy_factor B B' h2 h)
  graft_compat B i S B' hmulti hS := fun {_} hs =>
    graft_compat_of_splitGraftFactor F G perm_cobordism graft_cobordism B i S B' hs
      (graft_factor B i S B' hmulti hS hs)

end PermAndGraftBridge

/-! ### Part 3: End-to-end `GeometricSplitMovieData` → `DerivedGluingTheory` assembly -/

section GeometricAssembly

variable {k : Type} [Field k]

/-- Complete geometric multi-input movie package over a `FunctorialGl2Theory k`, combining
`SphericalFunctoriality`, `SplitLinkPresentation`s for `ClosedDiskMovies.splitInputs`, geometric
`splitInner` exterior cobordisms, and compatibility with `splitPermCobordism` and
`splitGraftCobordism` (MWW Theorem 5.2; F Theorem 1.1, l.199–210, 237–287, 1272–1302; C3, C5a). -/
structure GeometricSplitMovieData (T : FunctorialGl2Theory k) extends
    GeometricSplitPresentationFamily T where
  /-- Functorial spherical cobordism laws (vacuum diagram, radial identity, composition,
  isotopy). -/
  functoriality : SphericalFunctoriality T
  /-- Nullary split states map the empty pure tensor to the reduced vacuum class. -/
  nullary_states : ∀ {n : ℕ}, n = 0 → ∀ (links : Fin n → FramedLink)
    (x : ∀ i : Fin n, T.linkHomology (links i)),
    HEq ((pres links).states (PiTensorProduct.tprod k x))
      ((T.emptyLinkEquivVacuum functoriality.emptyDiagram).symm T.vacuumClass)
  /-- Unary split states extract the sole input label. -/
  unary_states : ∀ {n : ℕ} (hn : n = 1) (links : Fin n → FramedLink)
    (x : ∀ i : Fin n, T.linkHomology (links i)),
    HEq ((pres links).states (PiTensorProduct.tprod k x)) (x ⟨0, by omega⟩)
  /-- `splitPermCobordism` realizes `permIsoMapInv` on `T.linkHomology`. -/
  perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
    T.cobordismMap (splitPermCobordism links e) =
      SplitLinkPresentation.permIsoMapInv e (fun _ => rfl) (pres links) (pres (links ∘ e))
  /-- `splitGraftCobordism` realizes `splitGraftIsoMap` on `T.linkHomology`. -/
  graft_cobordism : ∀ {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink),
    T.cobordismMap (splitGraftCobordism outer i inner) =
      SplitLinkPresentation.splitGraftIsoMap outer i inner
        (pres (Function.update outer i (splitInputs inner)))
        (pres inner) (pres (graftLinks outer i inner))
  /-- Multi-input (`2 ≤ B.n`) exterior shell factorization through `splitPermCobordism`. -/
  isotopy_factor : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
    ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
      (h : B.IsotopicAlong B' Φ e),
      let hnEq : B.n = B'.n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin B'.n) := (finCongr hnEq).symm.trans e
      let hlink : B.link ∘ (finCongr hnEq).symm = B'.link ∘ e' :=
        funext fun j => h.link_eq ((finCongr hnEq).symm j)
      let hinc : splitInputs (B'.link ∘ e') = splitInputs B.link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap ((splitPermCobordism B'.link e').comp (hinc.symm ▸ exterior B)) =
        T.cobordismMap (exterior B')
  /-- Multi-input (`2 ≤ B.n ∨ 2 ≤ S.n`) exterior shell factorization through
  `splitGraftCobordism` and `splitPermCobordism`. -/
  graft_factor : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
    (S : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
    (2 ≤ B.n ∨ 2 ≤ S.n) → S.IsInUnitBall →
    ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin S.n}
      (hs : B.IsSubstAlong i S B' p),
      let e : Fin B'.n ≃ Fin ((B.n - 1) + S.n) := p.trans (ClosedDiskMovies.graftEquiv i S.n).symm
      let hnEq : B'.n = (B.n - 1) + S.n := by
        simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
      let e' : Equiv.Perm (Fin ((B.n - 1) + S.n)) := (finCongr hnEq).symm.trans e
      let hlink : B'.link ∘ (finCongr hnEq).symm = graftLinks B.link i S.link ∘ e' :=
        funext fun q => by
          rw [Function.comp_apply, hs.link_eq]
          change _ = ((ClosedDiskMovies.graftEquiv i S.n) (e' q)).elim
            (fun j => B.link j.val) S.link
          simp only [e', e, Equiv.trans_apply, Equiv.apply_symm_apply]
      let hinc : splitInputs (graftLinks B.link i S.link ∘ e') = splitInputs B'.link :=
        (congrArg splitInputs hlink.symm).trans
          (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
      T.cobordismMap
        (((splitGraftCobordism B.link i S.link).comp
            (splitPermCobordism (graftLinks B.link i S.link) e')).comp
          (hinc.symm ▸ exterior B')) =
        (T.cobordismMap (exterior B)).comp
          (SplitLinkPresentation.insertShellMap B.link i S.link
            (pres (Function.update B.link i (splitInputs S.link)))
            (pres B.link) (exterior S))

namespace GeometricSplitMovieData

/-- Construct `GeometricSplitMovieData` supplying `SplitLinkPresentation`s only for `n ≥ 2`,
with `n = 0` and `n = 1` automatically handled by `nullaryPresentationOf` and
`unaryPresentation`. -/
def ofMulti {T : FunctorialGl2Theory k} (F : SphericalFunctoriality T)
    (presMulti : ∀ {n : ℕ}, 2 ≤ n → ∀ links : Fin n → FramedLink,
      T.SplitLinkPresentation links (splitInputs links))
    (exterior : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
      SphericalCobordism (splitInputs B.link) ℓ)
    (presents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
      (exterior B).presentsBall (splitInner B.link) { B with label := fun i => some i })
    (perm_cobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      T.cobordismMap (splitPermCobordism links e) =
        SplitLinkPresentation.permIsoMapInv e (fun _ => rfl)
          (splitLinkPresentationOfMulti F.emptyDiagram presMulti links)
          (splitLinkPresentationOfMulti F.emptyDiagram presMulti (links ∘ e)))
    (graft_cobordism : ∀ {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
      (inner : Fin m → FramedLink),
      T.cobordismMap (splitGraftCobordism outer i inner) =
        SplitLinkPresentation.splitGraftIsoMap outer i inner
          (splitLinkPresentationOfMulti F.emptyDiagram presMulti
            (Function.update outer i (splitInputs inner)))
          (splitLinkPresentationOfMulti F.emptyDiagram presMulti inner)
          (splitLinkPresentationOfMulti F.emptyDiagram presMulti (graftLinks outer i inner)))
    (isotopy_factor : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
      ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
        (h : B.IsotopicAlong B' Φ e),
        let hnEq : B.n = B'.n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
        let e' : Equiv.Perm (Fin B'.n) := (finCongr hnEq).symm.trans e
        let hlink : B.link ∘ (finCongr hnEq).symm = B'.link ∘ e' :=
          funext fun j => h.link_eq ((finCongr hnEq).symm j)
        let hinc : splitInputs (B'.link ∘ e') = splitInputs B.link :=
          (congrArg splitInputs hlink.symm).trans
            (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
        T.cobordismMap ((splitPermCobordism B'.link e').comp (hinc.symm ▸ exterior B)) =
          T.cobordismMap (exterior B'))
    (graft_factor : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
      (S : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
      (2 ≤ B.n ∨ 2 ≤ S.n) → S.IsInUnitBall →
      ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin S.n}
        (hs : B.IsSubstAlong i S B' p),
        let e : Fin B'.n ≃ Fin ((B.n - 1) + S.n) := p.trans (ClosedDiskMovies.graftEquiv i S.n).symm
        let hnEq : B'.n = (B.n - 1) + S.n := by
          simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
        let e' : Equiv.Perm (Fin ((B.n - 1) + S.n)) := (finCongr hnEq).symm.trans e
        let hlink : B'.link ∘ (finCongr hnEq).symm = graftLinks B.link i S.link ∘ e' :=
          funext fun q => by
            rw [Function.comp_apply, hs.link_eq]
            change _ = ((ClosedDiskMovies.graftEquiv i S.n) (e' q)).elim
              (fun j => B.link j.val) S.link
            simp only [e', e, Equiv.trans_apply, Equiv.apply_symm_apply]
        let hinc : splitInputs (graftLinks B.link i S.link ∘ e') = splitInputs B'.link :=
          (congrArg splitInputs hlink.symm).trans
            (ClosedDiskMovies.splitInputs_congr hnEq.symm _ _ (fun _ => rfl))
        T.cobordismMap
          (((splitGraftCobordism B.link i S.link).comp
              (splitPermCobordism (graftLinks B.link i S.link) e')).comp
            (hinc.symm ▸ exterior B')) =
          (T.cobordismMap (exterior B)).comp
            (SplitLinkPresentation.insertShellMap B.link i S.link
              (splitLinkPresentationOfMulti F.emptyDiagram presMulti
                (Function.update B.link i (splitInputs S.link)))
              (splitLinkPresentationOfMulti F.emptyDiagram presMulti B.link)
              (exterior S))) :
    GeometricSplitMovieData T where
  pres := splitLinkPresentationOfMulti F.emptyDiagram presMulti
  exterior := exterior
  presents := presents
  functoriality := F
  nullary_states hn links x :=
    splitLinkPresentationOfMulti_zero_states F.emptyDiagram presMulti hn links x
  unary_states hn links x :=
    splitLinkPresentationOfMulti_one_states F.emptyDiagram presMulti hn links x
  perm_cobordism := perm_cobordism
  graft_cobordism := graft_cobordism
  isotopy_factor := isotopy_factor
  graft_factor := graft_factor

section GeneralTheory

variable {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T)

/-- `SplitPresentationCoherence` discharged by `D`. -/
theorem toSplitPresentationCoherence :
    SplitPresentationCoherence D.functoriality D.toSplitPresentationFamily :=
  D.toGeometricSplitPresentationFamily.toSplitPresentationCoherence D.functoriality
    D.nullary_states D.unary_states D.perm_cobordism D.graft_cobordism
    D.isotopy_factor D.graft_factor

/-- All five `KhovanovLasagnaLaws` discharged by `D`. -/
theorem toKhovanovLasagnaLaws : KhovanovLasagnaLaws D.toBallReadings :=
  KhovanovLasagnaLaws.ofSplitPresentations D.functoriality D.toSplitPresentationCoherence

/-- The assembled signed Khovanov `LasagnaTheory k` from `D`. -/
def toLasagnaTheory : LasagnaTheory k :=
  khovanovLasagnaTheoryOfSplitPresentations D.functoriality D.toSplitPresentationCoherence

/-- The assembled `khovanovLasagnaAlgebra` from `D`. -/
abbrev toLasagnaAlgebra : LasagnaAlgebra k :=
  D.toLasagnaTheory.algebra

@[simp] theorem toLasagnaAlgebra_shell {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') :
    S.eval D.toLasagnaAlgebra = T.cobordismMap S :=
  khovanovLasagnaTheoryOfSplitPresentations_shell D.functoriality D.toSplitPresentationCoherence S

theorem toLasagnaAlgebra_ev {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) :
    D.toLasagnaAlgebra.ev B =
      T.cobordismMap (D.exterior B.geometry)
        ((D.pres B.link).states (PiTensorProduct.tprod k B.label)) :=
  khovanovLasagnaTheoryOfSplitPresentations_ev D.functoriality D.toSplitPresentationCoherence B

/-- **Exact agreement with `MultiInputDiskMovies.splitInner_eval_lasagnaAlgebra`**: for every
labelled ball filling `B` and every presenting spherical cobordism `S`, `T.cobordismMap S` applied
to `D.toLasagnaAlgebra.ev (splitInnerLabelled B.link B.label)` equals `D.toLasagnaAlgebra.ev B`
(MWW l.1045–1076; F l.1294–1302). -/
theorem splitInner_eval_agreement {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ)
    (S : SphericalCobordism (splitInputs B.link) ℓ)
    (hS : S.presentsBall (splitInner B.link) { B.geometry with label := fun i => some i }) :
    T.cobordismMap S (D.toLasagnaAlgebra.ev (splitInnerLabelled B.link B.label)) =
      D.toLasagnaAlgebra.ev B := by
  rw [← D.toLasagnaAlgebra_shell S]
  exact ClosedDiskMovies.splitInner_eval_lasagnaAlgebra D.toLasagnaAlgebra B S hS

/-- Applying `D.exterior B.geometry` to `D.toLasagnaAlgebra.ev (splitInnerLabelled B.link B.label)`
agrees identically with applying `D.exterior B.geometry` to
`(D.pres B.link).states (⨂ₜ B.label)`. -/
theorem splitInner_eval_exterior_eq_states {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) :
    T.cobordismMap (D.exterior B.geometry)
        (D.toLasagnaAlgebra.ev (splitInnerLabelled B.link B.label)) =
      T.cobordismMap (D.exterior B.geometry)
        ((D.pres B.link).states (PiTensorProduct.tprod k B.label)) :=
  (D.splitInner_eval_agreement B (D.exterior B.geometry) (D.presents B.geometry)).trans
    (D.toLasagnaAlgebra_ev B)

/-- Whenever `D.exterior` acts by the identity on the reindexed split ball `splitInner links`
(e.g., when it equals or is isotopic to `SphericalCobordism.radial (splitInputs links)`),
evaluating `splitInnerLabelled links v` in `D.toLasagnaAlgebra` equals `(D.pres links).states` on
the pure tensor `⨂ₜ v` for arbitrary (not necessarily homogeneous) labels `v`. -/
theorem eval_splitInnerLabelled_eq_states {n : ℕ} (links : Fin n → FramedLink)
    (v : ∀ i : Fin n, T.linkHomology (links i))
    (hself :
      let B_re := BallFilling.geometry ((splitInner links).reindex (splitOrder links).symm)
      have hlink : B_re.link = links := funext fun (i : Fin n) => by
        change (splitInner links).link ((splitOrder links).symm i) = links i
        rw [splitInner_link, Equiv.apply_symm_apply]
      T.cobordismMap (congrArg splitInputs hlink ▸ D.exterior B_re) = LinearMap.id) :
    D.toLasagnaAlgebra.ev (splitInnerLabelled links v) =
      (D.pres links).states (PiTensorProduct.tprod k v) := by
  let B₀ : BallFilling T.linkHomology (splitInputs links) := splitInnerLabelled links v
  let B₁ : BallFilling T.linkHomology (splitInputs links) := B₀.reindex (splitOrder links).symm
  have hmono : StrictMono (splitOrder links).symm := fun a b hab => by
    refine (ClosedDiskMovies.strictMono_splitOrder links).lt_iff_lt.mp ?_
    simpa only [Equiv.apply_symm_apply] using hab
  have hiso : B₁.SignedIsotopy D.toLasagnaAlgebra.grade B₀ 1 :=
    .ordered (B₀.reindex_isotopicAlong (splitOrder links).symm) hmono
  have hev_eq : D.toLasagnaAlgebra.ev B₁ = D.toLasagnaAlgebra.ev B₀ := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      D.toLasagnaAlgebra.ev_isotopic B₁ B₀ hiso
  change D.toLasagnaAlgebra.ev B₀ = _
  rw [← hev_eq, D.toLasagnaAlgebra_ev B₁]
  have hlink : B₁.link = links := funext fun (i : Fin n) => by
    change (splitInner links).link ((splitOrder links).symm i) = links i
    rw [splitInner_link, Equiv.apply_symm_apply]
  have hcast_apply : ∀ {a b dst : FramedLink} (h : a = b) (S : SphericalCobordism a dst)
      (u : T.linkHomology a) (w : T.linkHomology b),
      HEq u w → T.cobordismMap S u = T.cobordismMap (h ▸ S) w := by
    rintro a b dst rfl S u w huw
    cases eq_of_heq huw
    rfl
  have hstates_heq :
      HEq ((D.pres B₁.link).states (PiTensorProduct.tprod k B₁.label))
        ((D.pres links).states (PiTensorProduct.tprod k v)) := by
    have haux : ∀ (f g : Fin n → FramedLink) (hfg : f = g)
        (u : ∀ i, T.linkHomology (f i)) (w : ∀ i, T.linkHomology (g i)),
        (∀ i, HEq (u i) (w i)) →
        HEq ((D.pres f).states (PiTensorProduct.tprod k u))
          ((D.pres g).states (PiTensorProduct.tprod k w)) := by
      rintro f g rfl u w huw
      have hu : u = w := funext fun i => eq_of_heq (huw i)
      subst hu
      rfl
    refine haux B₁.link links hlink B₁.label v fun i => ?_
    change HEq ((splitInner_link links ((splitOrder links).symm i)).symm ▸
        v (splitOrder links ((splitOrder links).symm i))) (v i)
    have h1 : HEq ((splitInner_link links ((splitOrder links).symm i)).symm ▸
        v (splitOrder links ((splitOrder links).symm i)))
        (v (splitOrder links ((splitOrder links).symm i))) := eqRec_heq _ _
    have h2 : HEq (v (splitOrder links ((splitOrder links).symm i))) (v i) :=
      congr_arg_heq v (Equiv.apply_symm_apply (splitOrder links) i)
    exact h1.trans h2
  have hlink' : B₁.geometry.link = links := hlink
  exact (hcast_apply (congrArg splitInputs hlink') (D.exterior B₁.geometry) _ _ hstates_heq).trans
    (LinearMap.congr_fun hself ((D.pres links).states (PiTensorProduct.tprod k v)))

/-- **Exact agreement with `MultiInputDiskMovies.splitPermCobordism_eval_lasagnaAlgebra`**:
on `D.toLasagnaAlgebra`, `T.cobordismMap (splitPermCobordism links e)` acts on
`D.toLasagnaAlgebra.ev (splitInnerLabelled links v)` by the exact Koszul sign
`Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e`, matching `states_splitPermCobordism`. -/
theorem splitPermCobordism_eval_agreement {n : ℕ} (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (v : ∀ i : Fin n, T.linkHomology (links i))
    (degree : Fin n → ℤ) (hv : ∀ i : Fin n, v i ∈ T.linkGrade (links i) (degree i)) :
    T.cobordismMap (splitPermCobordism links e)
        (D.toLasagnaAlgebra.ev (splitInnerLabelled links v)) =
      ((Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e : ℤ) : k) •
        D.toLasagnaAlgebra.ev (splitInnerLabelled (links ∘ e) (fun j => v (e j))) := by
  rw [← D.toLasagnaAlgebra_shell (splitPermCobordism links e)]
  exact ClosedDiskMovies.splitPermCobordism_eval_lasagnaAlgebra D.toLasagnaAlgebra
    links e v degree hv

/-- **Exact agreement with `MultiInputDiskMovies.splitGraft_eval_lasagnaAlgebra`**:
nested grafting of `splitInnerLabelled` inside `D.toLasagnaAlgebra` satisfies exact operadic
associativity. -/
theorem splitGraft_eval_agreement {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (v_out : ∀ j : Fin n, T.linkHomology (Function.update outer i (splitInputs inner) j))
    (v_in : ∀ j : Fin m, T.linkHomology (inner j))
    (hv : D.toLasagnaAlgebra.ev (splitInnerLabelled inner v_in) =
      (Function.update_self i (splitInputs inner) outer) ▸ v_out i) :
    let outer' := Function.update outer i (splitInputs inner)
    let F_out := splitInnerLabelled outer' v_out
    let i₀ : Fin F_out.n := (splitOrder outer').symm i
    have hlink : F_out.link i₀ = splitInputs inner := by
      change (splitInner outer').link i₀ = splitInputs inner
      rw [splitInner_link, Equiv.apply_symm_apply]
      exact Function.update_self i (splitInputs inner) outer
    let G_in : BallFilling T.linkHomology (F_out.link i₀) :=
      hlink.symm ▸ splitInnerLabelled inner v_in
    D.toLasagnaAlgebra.ev (substBallFilling F_out i₀ G_in
      (ballFilling_cast_isInUnitBall hlink (splitInnerLabelled inner v_in)
        (splitInnerLabelled_isInUnitBall inner v_in))) = D.toLasagnaAlgebra.ev F_out :=
  ClosedDiskMovies.splitGraft_eval_lasagnaAlgebra D.toLasagnaAlgebra outer i inner v_out v_in hv

end GeneralTheory

section UniverseZeroAssembly

variable {T : FunctorialGl2Theory.{0, 0, 0} k} (D : GeometricSplitMovieData T)

/-- Assemble `ClosedDiskMovies T.toGl2DiskTheory` directly from `GeometricSplitMovieData` using
`ClosedDiskMovies.splitInputs`, `splitInner`, and `splitOrder` (F l.1272–1302). -/
def toClosedDiskMovies : ClosedDiskMovies T.toGl2DiskTheory where
  signed := T
  disks_eq := rfl
  inputs := ClosedDiskMovies.splitInputs
  inner := ClosedDiskMovies.splitInner
  inner_unitBall := ClosedDiskMovies.splitInner_unitBall
  order := ClosedDiskMovies.splitOrder
  inner_label := ClosedDiskMovies.splitInner_label
  inner_link := ClosedDiskMovies.splitInner_link
  states links := (D.pres links).states
  exterior := D.exterior
  presents := D.presents
  empty_inputs := ClosedDiskMovies.splitInputs_elim0
  empty_reference := D.functoriality.emptyDiagram
  empty_states := D.nullary_states rfl Fin.elim0 (fun i => Fin.elim0 i)

/-- Canonical `ClosedDiskMovies.SplitPresentations` witness for `D.toClosedDiskMovies`. -/
def toSplitPresentations : D.toClosedDiskMovies.SplitPresentations where
  pres links := D.pres links
  states_eq _ := rfl

/-- `D.toSplitPresentations.toFamily` is definitionally `D.toSplitPresentationFamily`. -/
theorem toSplitPresentations_toFamily_eq :
    D.toSplitPresentations.toFamily = D.toSplitPresentationFamily :=
  rfl

/-- `SplitPresentationCoherence` for `D.toSplitPresentations.toFamily`. -/
theorem toClosedDiskMoviesCoherence :
    SplitPresentationCoherence D.functoriality D.toSplitPresentations.toFamily :=
  D.toSplitPresentationCoherence

/-- **End-to-end `KhovanovGluingInputs k` assembly** from `GeometricSplitMovieData` and matching
bends (`KhovanovGluingInputs.ofSplitPresentations`, F Theorem 1.1, l.237–287). -/
def toKhovanovGluingInputs
    (round : ∀ {m}, Matching m → Matching m → FramedLink)
    (unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
      {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0})
    (unknot_frame : ∀ᶠ x in 𝓝ˢ (round Matching.oneArc Matching.oneArc).cone,
      (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2))
    (bend : ∀ {m} (a b : Matching m),
      ((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
        (T.toGl2DiskTheory.web b)).H ≃ₗ[k] T.linkHomology (round a b))
    (roundShift : ∀ {m}, Matching m → Matching m → ℤ)
    (bend_grade : ∀ {m} (a b : Matching m) h q,
      (((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
          (T.toGl2DiskTheory.web b)).Hdeg h q).map (bend a b).toLinearMap =
        (T.linkComplex (round a b)).Hdeg h (q + roundShift a b)) :
    KhovanovGluingInputs k :=
  KhovanovGluingInputs.ofSplitPresentations T.toGl2DiskTheory D.toClosedDiskMovies
    D.toSplitPresentations D.functoriality D.toClosedDiskMoviesCoherence
    round unknot_cone unknot_frame bend roundShift bend_grade

/-- **End-to-end `DerivedGluingTheory k` assembly via
`DerivedGluingTheory.ofDiskEvaluatorSplitPresentations`** for any `DiskBallEvaluator` whose
underlying `ClosedDiskMovies` is `D.toClosedDiskMovies` (nodes C3 and C5a; F Theorem 1.1). -/
def toDerivedGluingTheoryOfEvaluator {disks : CoherentDiskAlgebra k T.toGl2DiskTheory}
    (E : DiskBallEvaluator disks) (hE : E.toClosedDiskMovies = D.toClosedDiskMovies) :
    DerivedGluingTheory k :=
  let hS : E.toClosedDiskMovies.SplitPresentations := hE.symm ▸ D.toSplitPresentations
  let hF : SphericalFunctoriality E.signed :=
    congrArg ClosedDiskMovies.signed hE.symm ▸ D.functoriality
  have hC : SplitPresentationCoherence hF hS.toFamily := by
    have haux : ∀ (M : ClosedDiskMovies T.toGl2DiskTheory)
        (hM : M = D.toClosedDiskMovies),
        SplitPresentationCoherence
          (congrArg ClosedDiskMovies.signed hM.symm ▸ D.functoriality)
          (hM.symm ▸ D.toSplitPresentations : M.SplitPresentations).toFamily := by
      rintro M rfl
      exact D.toClosedDiskMoviesCoherence
    exact haux E.toClosedDiskMovies hE
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations E hS hF hC

/-- **End-to-end `DerivedGluingTheory k` assembly** from `GeometricSplitMovieData` and matching
bends, wired through `DerivedGluingTheory.ofDiskEvaluatorSplitPresentations` (nodes C3 and C5a). -/
def toDerivedGluingTheory
    (round : ∀ {m}, Matching m → Matching m → FramedLink)
    (unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
      {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0})
    (unknot_frame : ∀ᶠ x in 𝓝ˢ (round Matching.oneArc Matching.oneArc).cone,
      (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2))
    (bend : ∀ {m} (a b : Matching m),
      ((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
        (T.toGl2DiskTheory.web b)).H ≃ₗ[k] T.linkHomology (round a b))
    (roundShift : ∀ {m}, Matching m → Matching m → ℤ)
    (bend_grade : ∀ {m} (a b : Matching m) h q,
      (((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
          (T.toGl2DiskTheory.web b)).Hdeg h q).map (bend a b).toLinearMap =
        (T.linkComplex (round a b)).Hdeg h (q + roundShift a b)) :
    DerivedGluingTheory k :=
  let I := D.toKhovanovGluingInputs round unknot_cone unknot_frame bend roundShift bend_grade
  let E : DiskBallEvaluator (CoherentDiskAlgebra.stationary T.toGl2DiskTheory) :=
    ⟨I.readingsAtStationaryTurn⟩
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations E D.toSplitPresentations
    D.functoriality D.toClosedDiskMoviesCoherence

/-- The lasagna algebra of `D.toDerivedGluingTheory` is definitionally `D.toLasagnaAlgebra`,
inheriting exact agreement with `splitInner_eval_lasagnaAlgebra`,
`splitPermCobordism_eval_lasagnaAlgebra`, and `splitGraft_eval_lasagnaAlgebra`. -/
@[simp] theorem toDerivedGluingTheory_lasagna
    (round : ∀ {m}, Matching m → Matching m → FramedLink)
    (unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
      {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0})
    (unknot_frame : ∀ᶠ x in 𝓝ˢ (round Matching.oneArc Matching.oneArc).cone,
      (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2))
    (bend : ∀ {m} (a b : Matching m),
      ((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
        (T.toGl2DiskTheory.web b)).H ≃ₗ[k] T.linkHomology (round a b))
    (roundShift : ∀ {m}, Matching m → Matching m → ℤ)
    (bend_grade : ∀ {m} (a b : Matching m) h q,
      (((T.toGl2DiskTheory.disk m).Hom (T.toGl2DiskTheory.web a)
          (T.toGl2DiskTheory.web b)).Hdeg h q).map (bend a b).toLinearMap =
        (T.linkComplex (round a b)).Hdeg h (q + roundShift a b)) :
    (D.toDerivedGluingTheory round unknot_cone unknot_frame bend roundShift bend_grade).lasagna =
      D.toLasagnaTheory :=
  rfl

end UniverseZeroAssembly

end GeometricSplitMovieData

end GeometricAssembly

end ExoticS4

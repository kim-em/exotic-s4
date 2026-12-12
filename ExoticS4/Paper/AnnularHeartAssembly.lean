/-
Unified C9 assembly bridging `Prop72AnnularPackage`, `AnnularCocenterTraceWiring`,
`MixedDefectWireJet`, `RadialWire`, and `AnnularComparisonPlacement`
(paper X, Claim 4.0, Formula (4.1), Propositions 7.2–7.3, Lemma 7.4, Theorem 7.1,
lines 1742–1961, 3883–4470, 4641–4929).
-/

import ExoticS4.Lib.Annular.MixedDefectWireJet
import ExoticS4.Paper.AnnularCocenterTraceWiring
import ExoticS4.Paper.AnnularComparisonAssembly
import ExoticS4.Paper.PlanarHom.Prop7_2Assembly

/-!
# Unified Annular Heart, Wire-Jet, Cocenter Trace, and Proposition 7.2 Assembly (C9)

This module bridges the merged C9 building blocks directly into
`ExoticS4.Paper.AnnularComparisonAssembly` (`AnnularComparisonPlacement`) and
`ExoticS4.Paper.Annular` (`AnnularCoreGeometry`, `AnnularTheory`):

1. **Strict matching-disk trace comparisons (`MatchingDiskTraceComparison`) and cocenter wiring**:
   - Canonical adjacent noncrossing matching `Matching.adjacent` and quasi-full-faithfulness of
     `Gl2.Annular.matchingDiskChangeRef`, yielding an all-arity strict matching-disk comparison
     package (`MatchingDiskTraceComparison`) with canonical instantiation for
     `Gl2DiskTheory.arc` (given `hT : Transcendental k pig.teeVal`).
   - Direct wiring of `AnnularCocenterTraceWiring` (`weightTwoEquiv`, `weightTwo_bound`,
     `adjoint_of_balanced_tests`, `AnnularCutModel`, `δ = 0` concentration, single-track and
     multi-track Catalan-product ranks) onto any `p : AnnularComparisonPlacement k` and onto any
     assembled `AnnularComparison`.
2. **Direct `MixedDefectWireJet` instantiation on `AnnularComparisonPlacement.reconstruction`**:
   - For every `p : AnnularComparisonPlacement k`, instantiates residue reduction, first-order
     dual-number jets (`wireDual k`), and all-order Artin root jets (`ArtinTrunc k N`) directly on
     `p.reconstruction` (`HeartReconstruction`) and any `RadialWireComparison p.reconstruction`
     (including the canonical `Annular.radialWireOfScalar p.reconstruction 1`).
   - Proves curved one-port non-lifting (`ObstructsOnePortLift`), bare-identity `[1_a[]]`
     non-lifting, and `residueBeadCycle` non-lifting along `p.reconstruction.upperJet`,
     `artinUpperWireJet`, `lowerWireJet`, and `artinLowerWireJet`, together with the explicit
     `DetectsWireJet` / `DetectsArtinWireJet` obstruction and non-triviality criteria.
3. **Constructing `AnnularComparisonPlacement` from `Prop72AnnularPackage`**:
   - `AnnularComparisonPlacement.ofProp72` wires `Prop72AnnularPackage.toAnnularCoreGeometry`
     (discharging `hom_h`, `hom_delta`, `end_rank`, `formula_4_1`, and `prop_7_3` from
     `CutComplexTensorModel` and `PureLabelPadding`) directly into
     `AnnularComparisonPlacement.base`.
4. **Conditional C9 assembly constructor (`AnnularHeartPackage`)**:
   - Combines `Prop72AnnularPackage`, `MatchingDiskTraceComparison` (`AnnularCocenterTraceWiring`),
     `HeartReconstruction` + `MixedDefectWireJet` obstructions, and degree-two vanishing witnesses
     (`GradedRealizationCompat`, `AnnularRadialComparison`, `AnnularProjectedRadialComparison`,
     `CharacterLiftsVanish`) to construct `AnnularComparisonPlacement`, `AnnularTheory`,
     `AnnularComparison`, and `∃ G A, Nonempty (AnnularComparison G.gl2 A)` via
     `AnnularComparisonPlacement.exists_comparison` (given `pkg` and `VanishingWitness`).
-/

noncomputable section

namespace ExoticS4

open CategoryTheory DGCat Strict TensorProduct

/-! ### Section 1: Strict matching-disk trace comparisons and cocenter wiring -/

section MatchingTraceComparison

/-- The canonical adjacent-pairs noncrossing matching of `2 * m` points, pairing `2i` with
`2i + 1`. -/
def Matching.adjacent (m : ℕ) : Matching m :=
  let f : Fin (2 * m) → Fin (2 * m) := fun i =>
    if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hf : Function.Involutive f := fun i => by
    dsimp only [f]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      have h1 : (i.val + 1) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]
      have h1 : (i.val - 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
  { σ := hf.toPerm f
    invol := fun i => hf i
    noFix := fun i => by
      change f i ≠ i
      dsimp only [f]
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceDIte, ne_eq, Fin.ext_iff]; omega
      · simp only [h, ↓reduceDIte, ne_eq, Fin.ext_iff]; omega
    noncrossing := fun i j hij hj => by
      change j < f i at hj
      dsimp only [f] at hj
      by_cases h : i.val % 2 = 0 <;> simp only [h, ↓reduceDIte, Fin.lt_def] at hj
      · exact absurd hij (by omega)
      · exact absurd hij (by omega) }

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)

private theorem dgFunctor_id_mapH {C : DGCat k} {H : DGFunctor C C}
    (hH : H = DGFunctor.id C) (a b : C.Obj) (ξ : (C.Hom a b).H) :
    HEq ((H.map a b).mapH ξ) ξ := by
  subst hH
  exact heq_of_eq (GComplex.Hom.mapH_id _ ξ)

/-- Reference-matching change-of-base `matchingDiskChangeRef hT r₁ r₂` is quasi-fully-faithful. -/
theorem Gl2.Annular.matchingDiskChangeRef_quasiFullyFaithful {m : ℕ} (r₁ r₂ : Matching m) :
    (Gl2.Annular.matchingDiskChangeRef hT r₁ r₂).IsQuasiFullyFaithful := by
  intro a b
  let F := Gl2.Annular.matchingDiskChangeRef hT r₁ r₂
  let G := Gl2.Annular.matchingDiskChangeRef hT r₂ r₁
  have hGF : G.compFunctor F = DGFunctor.id (Gl2.Annular.matchingDisk hT r₁) :=
    (Gl2.Annular.matchingDiskChangeRef_comp hT r₁ r₂ r₁).trans
      (Gl2.Annular.matchingDiskChangeRef_self hT r₁)
  have hFG : F.compFunctor G = DGFunctor.id (Gl2.Annular.matchingDisk hT r₂) :=
    (Gl2.Annular.matchingDiskChangeRef_comp hT r₂ r₁ r₂).trans
      (Gl2.Annular.matchingDiskChangeRef_self hT r₂)
  have hleft : Function.LeftInverse (G.map a b).mapH (F.map a b).mapH := fun ξ =>
    (GComplex.Hom.mapH_comp (G.map a b) (F.map a b) ξ).symm.trans
      (eq_of_heq (dgFunctor_id_mapH hGF a b ξ))
  have hright : Function.RightInverse (G.map a b).mapH (F.map a b).mapH := fun ξ =>
    (GComplex.Hom.mapH_comp (F.map a b) (G.map a b) ξ).symm.trans
      (eq_of_heq (dgFunctor_id_mapH hFG a b ξ))
  exact ⟨hleft.injective, hright.surjective⟩

/-- All-arity comparison of a local `Gl2DiskTheory k` with the strict matching-disk dg categories
`Gl2.Annular.matchingDisk hT r`, supplying `AnnularCocenterTraceWiring`'s strict diagonal trace
quasi-isomorphisms, weight-two bounds, and multi-track Catalan-product ranks across all arities
(paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130, 4442–4467). -/
structure MatchingDiskTraceComparison {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)]
    [Algebra k R] {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
    (T : Gl2DiskTheory k) where
  /-- Chosen reference crossingless matching at each arity `m`. -/
  ref : ∀ m : ℕ, Matching m
  /-- DG functor from `matchingDisk hT (ref m)` into `T.disk m`. -/
  functor : ∀ m : ℕ, DGFunctor (Gl2.Annular.matchingDisk hT (ref m)) (T.disk m)
  /-- Object bijectivity at each arity `m`. -/
  obj_bijective : ∀ m : ℕ, Function.Bijective (functor m).obj
  /-- Quasi-full-faithfulness at each arity `m`. -/
  quasiFullyFaithful : ∀ m : ℕ, (functor m).IsQuasiFullyFaithful

namespace MatchingDiskTraceComparison

variable {T : Gl2DiskTheory k} (C : MatchingDiskTraceComparison hT T)

/-- Induced dg functor `matchingDisk hT r → T.disk m` for an arbitrary reference matching
`r : Matching m`, obtained via strict change of reference `matchingDiskChangeRef`. -/
def functorAt {m : ℕ} (r : Matching m) :
    DGFunctor (Gl2.Annular.matchingDisk hT r) (T.disk m) :=
  (C.functor m).compFunctor (Gl2.Annular.matchingDiskChangeRef hT r (C.ref m))

/-- `functorAt r` is bijective on objects for every reference matching `r`. -/
theorem functorAt_obj_bijective {m : ℕ} (r : Matching m) :
    Function.Bijective (C.functorAt hT r).obj :=
  C.obj_bijective m

/-- `functorAt r` is quasi-fully-faithful for every reference matching `r`. -/
theorem functorAt_quasiFullyFaithful {m : ℕ} (r : Matching m) :
    (C.functorAt hT r).IsQuasiFullyFaithful := fun a b =>
  (C.quasiFullyFaithful m a b).comp
    (Gl2.Annular.matchingDiskChangeRef_quasiFullyFaithful hT r (C.ref m) a b)

include C in
/-- Quasi-isomorphism from `Hochschild.Unreduced.complex (foamMatchingDisk pig r)` to
`Trace.complex (Bimodule.diagonal (T.disk m))`, given `C : MatchingDiskTraceComparison hT T`
and `hT : Transcendental k pig.teeVal`. -/
theorem unreducedFoam_quasiIsomorphic {m : ℕ} (r : Matching m) :
    (Hochschild.Unreduced.complex (Gl2.Annular.foamMatchingDisk (k := k) pig r)).QuasiIsomorphic
      (Trace.complex (Bimodule.diagonal (T.disk m))) :=
  Gl2.Annular.unreducedFoam_quasiIsomorphic_of_matchingFunctor hT r (C.functorAt hT r)
    (C.functorAt_obj_bijective hT r) (C.functorAt_quasiFullyFaithful hT r)

/-- Canonical `MatchingDiskTraceComparison` for the concrete arc disk theory
`Gl2DiskTheory.arc pig hT`, given `hT : Transcendental k pig.teeVal`. -/
def arc : MatchingDiskTraceComparison hT (Gl2DiskTheory.arc pig hT) where
  ref m := Matching.adjacent m
  functor m := Gl2.Annular.matchingToArcDiskDG hT (Matching.adjacent m)
  obj_bijective _ := Function.bijective_id
  quasiFullyFaithful m :=
    Gl2.Annular.matchingDiskChangeRef_quasiFullyFaithful hT (Matching.adjacent m)
      (Classical.choice ⟨Matching.adjacent m⟩)

end MatchingDiskTraceComparison

/-! ### Direct transfer across `AnnularComparison` via `MatchingDiskTraceComparison` -/

namespace AnnularComparison

variable {T : Gl2DiskTheory k} {A : AnnularTheory k} (comp : AnnularComparison T A)
  (tc : MatchingDiskTraceComparison hT T)

include comp tc in
/-- `AnnularCutModel` for `A.Ann.Hom (A.core P) (A.core Q)` from a `MatchingDiskTraceComparison`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def annularCutModelOfTraceComparison (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    AnnularCutModel (A.Ann.Hom (A.core P) (A.core Q)) :=
  comp.annularCutModelOfMatchingFunctor hT P Q m hm hw r (tc.functorAt hT r)
    (tc.functorAt_obj_bijective hT r) (tc.functorAt_quasiFullyFaithful hT r)

include comp tc in
/-- Homological degree bound `CohHLE 0` for signed annular Homs under `AnnularComparison`. -/
theorem hom_cohHLE_of_traceComparison (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohHLE 0 :=
  comp.hom_cohHLE_of_matchingFunctor hT P Q m hm hw (Matching.adjacent m)
    (tc.functorAt hT (Matching.adjacent m))
    (tc.functorAt_obj_bijective hT (Matching.adjacent m))
    (tc.functorAt_quasiFullyFaithful hT (Matching.adjacent m))

include comp tc in
/-- Perverse degree bound `CohGE 0` for signed annular Homs under `AnnularComparison`. -/
theorem hom_cohGE_of_traceComparison (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohGE 0 :=
  comp.hom_cohGE_of_matchingFunctor hT P Q m hm hw (Matching.adjacent m)
    (tc.functorAt hT (Matching.adjacent m))
    (tc.functorAt_obj_bijective hT (Matching.adjacent m))
    (tc.functorAt_quasiFullyFaithful hT (Matching.adjacent m))

include comp tc in
/-- Concentration on `δ = 0` for signed annular Homs under `AnnularComparison`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem hom_Hdeg_eq_bot_of_traceComparison (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥ :=
  comp.hom_Hdeg_eq_bot_of_matchingFunctor hT P Q m hm hw (Matching.adjacent m)
    (tc.functorAt hT (Matching.adjacent m))
    (tc.functorAt_obj_bijective hT (Matching.adjacent m))
    (tc.functorAt_quasiFullyFaithful hT (Matching.adjacent m)) hq hh

include comp tc in
/-- Exact Catalan rank in bidegree `(0, 0)` for signed annular Homs under `AnnularComparison`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem hom_finrank_Hdeg_zero_of_traceComparison (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) :
    Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m :=
  comp.hom_finrank_Hdeg_zero_of_matchingFunctor hT P Q m hm hw (Matching.adjacent m)
    (tc.functorAt hT (Matching.adjacent m))
    (tc.functorAt_obj_bijective hT (Matching.adjacent m))
    (tc.functorAt_quasiFullyFaithful hT (Matching.adjacent m))

include comp tc in
/-- Positive-power Catalan rank `end_rank` recovered from `MatchingDiskTraceComparison`. -/
theorem end_rank_of_traceComparison (n : ℕ) :
    Module.finrank k
        ((A.Ann.Hom (A.core (List.replicate n true))
          (A.core (List.replicate n true))).Hdeg 0 0) =
      catalan n :=
  comp.hom_finrank_Hdeg_zero_of_traceComparison hT tc (List.replicate n true)
    (List.replicate n true) n (by simp [two_mul]) rfl

end AnnularComparison

end MatchingTraceComparison

/-! ### Section 1B: `AnnularComparisonPlacement` projections, C9 outputs, and trace wiring -/

namespace AnnularComparisonPlacement

section PlacementCore

variable {k : Type} [Field k] (p : AnnularComparisonPlacement k)

/-- The signed functorial `gl₂` movie theory carried by `p.disk`. -/
abbrev signedTheory : FunctorialGl2Theory.{0, 0, 0} k :=
  p.disk.marking.evaluator.signed

/-- The shaded foam pigments carried by `p.disk`. -/
abbrev pigments : Gl2.Pigments p.signedTheory.R :=
  p.signedTheory.pigments

/-- Transcendence of `T` for the pigments carried by `p.disk`. -/
abbrev teeTranscendental : Transcendental k p.pigments.teeVal :=
  p.signedTheory.tee_transcendental

/-- The ordinary represented cut heart realized from `p.heartPlacement`. -/
abbrev ordinaryHeart : Annular.RealizedCutHeart p.cut :=
  PlacedHeartData.ordinaryHeart (B := p.base) p.heartPlacement

/-- Canonical radial wire comparison on `p.reconstruction` with Weyl scalar `c`. -/
def canonicalRadialWire (c : kˣ) : Annular.RadialWireComparison p.reconstruction :=
  Annular.radialWireOfScalar p.reconstruction c

/-- Concrete `AnnularTheory k` constructed from `p` and degree-two vanishing
`p.CharacterLiftsVanish 2` (paper X, lines 4342–4353, 4755–4794, 4923–4929). -/
def toAnnularTheory [CharZero k] (vanish : p.CharacterLiftsVanish 2) : AnnularTheory k where
  toAnnularCoreGeometry := p.base
  heart := p.ordinaryHeart.heart
  heartLabels := p.ordinaryHeart.labels
  reconstruction := p.reconstruction
  radialWire := p.canonicalRadialWire 1
  realization := p.defect
  projection := p.projection
  radialBoundary := p.boundary
  thm_7_1_invariants :=
    p.boundary.invariants_of_vacuum_two
      (Annular.VacuumLiftTests.ofCharacters p.defect 2
        (p.defect.generate_of_rotationCycles 2 (p.defect.hasRotationCycles 2)) vanish).vanishes

/-- Concrete `AnnularComparison p.disk.gl2 (p.toAnnularTheory vanish)` assembled from `p.excision`.
-/
def toAnnularComparison [CharZero k] (vanish : p.CharacterLiftsVanish 2) :
    AnnularComparison p.disk.gl2 (p.toAnnularTheory vanish) :=
  SignedPowerExcision.comparisonOn (p.toAnnularTheory vanish) p.excision

end PlacementCore

section PlacementTraceWiring

variable {k : Type} [Field k] (p : AnnularComparisonPlacement k)
  (tc : MatchingDiskTraceComparison p.teeTranscendental p.disk.gl2)

include tc

/-- Identify weight-two annular cohomology on `p` with the positive arc model
(paper X, lines 4442–4464). -/
def weightTwoEquiv {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    (Gl2.Annular.complex p.teeTranscendental r).Hdeg 0 2 ≃ₗ[k]
      (p.base.Ann.Hom (p.base.core P) (p.base.core Q)).Hdeg 0 2 :=
  p.excision.toSignedPowerExcision.weightTwoEquivOfMatchingFunctor p.teeTranscendental i r
    (tc.functorAt p.teeTranscendental r)
    (tc.functorAt_obj_bijective p.teeTranscendental r)
    (tc.functorAt_quasiFullyFaithful p.teeTranscendental r)

/-- Finite-dimensionality and outer-mark upper bound on weight-two annular cohomology of `p`
(paper X, lines 4454–4464). -/
theorem weightTwo_bound {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    Module.Finite k ((p.base.Ann.Hom (p.base.core P) (p.base.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((p.base.Ann.Hom (p.base.core P) (p.base.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 :=
  p.excision.toSignedPowerExcision.weightTwo_bound_of_matchingFunctor p.teeTranscendental i r
    (tc.functorAt p.teeTranscendental r)
    (tc.functorAt_obj_bijective p.teeTranscendental r)
    (tc.functorAt_quasiFullyFaithful p.teeTranscendental r)

/-- Adjoint multiplicity isomorphism test on `p` via `MatchingDiskTraceComparison`
(paper X, lines 4459–4467, 4721–4745). -/
theorem adjoint_of_balanced_tests
    {Adj M : TauCeti.ComoduleCat.{0, 0, 0} k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ M) [Mono ι]
    (power : ℕ → TauCeti.ComoduleCat k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (p.base.Ann.Hom (p.base.core (feet e)) (p.base.core [])).Hdeg
      0 2)
    (tensorRule : ∀ e, TauCeti.halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) :
    IsIso ι :=
  p.excision.toSignedPowerExcision.adjoint_of_balanced_tests_of_matchingFunctors
    p.teeTranscendental ι power separates feet idx arity ref
    (fun e => tc.functorAt p.teeTranscendental (ref e))
    (fun e => tc.functorAt_obj_bijective p.teeTranscendental (ref e))
    (fun e => tc.functorAt_quasiFullyFaithful p.teeTranscendental (ref e))
    homIso tensorRule

/-- `AnnularCutModel` for `p.base.Ann.Hom (p.base.core P) (p.base.core Q)` from
`MatchingDiskTraceComparison` (paper X, Proposition 7.2(1), lines 3980–3993). -/
def annularCutModel {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    AnnularCutModel (p.base.Ann.Hom (p.base.core P) (p.base.core Q)) :=
  p.excision.toSignedPowerExcision.annularCutModelOfMatchingFunctor p.teeTranscendental i r
    (tc.functorAt p.teeTranscendental r)
    (tc.functorAt_obj_bijective p.teeTranscendental r)
    (tc.functorAt_quasiFullyFaithful p.teeTranscendental r)

/-- Concentration on `δ = 0` for signed annular Homs of `p`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem hom_Hdeg_eq_bot {P Q : List Bool} (i : SignedCutIndex P Q)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (p.base.Ann.Hom (p.base.core P) (p.base.core Q)).Hdeg h q = ⊥ :=
  p.excision.toSignedPowerExcision.hom_Hdeg_eq_bot_of_matchingFunctor p.teeTranscendental i
    (Matching.adjacent i.pairs) (tc.functorAt p.teeTranscendental (Matching.adjacent i.pairs))
    (tc.functorAt_obj_bijective p.teeTranscendental (Matching.adjacent i.pairs))
    (tc.functorAt_quasiFullyFaithful p.teeTranscendental (Matching.adjacent i.pairs)) hq hh

/-- Exact Catalan rank in bidegree `(0, 0)` for signed annular Homs of `p`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem hom_finrank_Hdeg_zero {P Q : List Bool} (i : SignedCutIndex P Q) :
    Module.finrank k ((p.base.Ann.Hom (p.base.core P) (p.base.core Q)).Hdeg 0 0) =
      catalan i.pairs :=
  p.excision.toSignedPowerExcision.hom_finrank_Hdeg_zero_of_matchingFunctor p.teeTranscendental i
    (Matching.adjacent i.pairs) (tc.functorAt p.teeTranscendental (Matching.adjacent i.pairs))
    (tc.functorAt_obj_bijective p.teeTranscendental (Matching.adjacent i.pairs))
    (tc.functorAt_quasiFullyFaithful p.teeTranscendental (Matching.adjacent i.pairs))

/-- Multi-track `AnnularCutModel` for `PlanarHom.trackTensor k (signedHomTracks p.base tracks)`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def trackTensorCutModel (tracks : List SignedPowerExcision.SignedCutTrack) :
    AnnularCutModel (PlanarHom.trackTensor k (SignedPowerExcision.signedHomTracks p.base tracks)) :=
  p.excision.toSignedPowerExcision.trackTensorCutModelOfMatchingFunctors p.teeTranscendental tracks
    (fun t _ => tc.functorAt p.teeTranscendental t.ref)
    (fun t _ => tc.functorAt_obj_bijective p.teeTranscendental t.ref)
    (fun t _ => tc.functorAt_quasiFullyFaithful p.teeTranscendental t.ref)

/-- Multi-track concentration on `δ = 0` for `p`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem trackTensor_Hdeg_eq_bot (tracks : List SignedPowerExcision.SignedCutTrack)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (PlanarHom.trackTensor k (SignedPowerExcision.signedHomTracks p.base tracks)).Hdeg h q = ⊥ :=
  p.excision.toSignedPowerExcision.trackTensor_Hdeg_eq_bot_of_matchingFunctors p.teeTranscendental
    tracks (fun t _ => tc.functorAt p.teeTranscendental t.ref)
    (fun t _ => tc.functorAt_obj_bijective p.teeTranscendental t.ref)
    (fun t _ => tc.functorAt_quasiFullyFaithful p.teeTranscendental t.ref) hq hh

/-- Multi-track Catalan-product rank in bidegree `(0, 0)` for `p`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem trackTensor_finrank_Hdeg_zero (tracks : List SignedPowerExcision.SignedCutTrack) :
    Module.finrank k
        ((PlanarHom.trackTensor k (SignedPowerExcision.signedHomTracks p.base tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.index.pairs).prod :=
  p.excision.toSignedPowerExcision.trackTensor_finrank_Hdeg_zero_of_matchingFunctors
    p.teeTranscendental tracks
    (fun t _ => tc.functorAt p.teeTranscendental t.ref)
    (fun t _ => tc.functorAt_obj_bijective p.teeTranscendental t.ref)
    (fun t _ => tc.functorAt_quasiFullyFaithful p.teeTranscendental t.ref)

end PlacementTraceWiring

end AnnularComparisonPlacement

/-! ### Section 2: Wiring `MixedDefectWireJet` into `AnnularComparisonPlacement.reconstruction` -/

namespace Gl2.Annular

section ReflectedReductionHelpers

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {H : Annular.AugmentedHeart C one positive}

private theorem lowerWireJet_reduce (k : Type) [Field k] (c : kˣ) :
    (ArcGroup.Jg k).map (Annular.wireResidue k) (Annular.lowerWireJet k c) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change (Annular.lowerWireJet k c).val.val.map
      (PowerSeries.map (Annular.wireResidue k).hom.toRingHom) = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Annular.lowerWireJet, Annular.wireRoot, Annular.wireResidue, Matrix.transvection]

/-- Under `RadialWireComparison.reflection`, the reflected dual-number upper flag jet reduces to
`1` over the residue field `k` (paper X, lines 4755–4794). -/
theorem reflectedUpperJet_reduce {W : Annular.HeartReconstruction H}
    (R : Annular.RadialWireComparison W) :
    W.Pi.map (Annular.wireResidue k)
        (R.reflection (Annular.wireDual k) (Annular.RadialWireComparison.upperFlagJet W)).val =
      1 := by
  apply (W.nu.app (CommAlgCat.of k k)).groupIsoToMulEquiv.injective
  have hnat := DFunLike.congr_fun
    (congrArg GrpCat.Hom.hom (W.nu.hom.naturality (Annular.wireResidue k)))
    (R.reflection (Annular.wireDual k) (Annular.RadialWireComparison.upperFlagJet W)).val
  change W.nu.hom.app (CommAlgCat.of k k)
      (W.Pi.map (Annular.wireResidue k)
        (R.reflection (Annular.wireDual k) (Annular.RadialWireComparison.upperFlagJet W)).val) =
    W.nu.hom.app (CommAlgCat.of k k) 1
  rw [map_one]
  refine hnat.trans ?_
  change (ArcGroup.Jg k).map (Annular.wireResidue k)
      (W.nu.hom.app (Annular.wireDual k)
        (R.reflection (Annular.wireDual k) (Annular.RadialWireComparison.upperFlagJet W)).val) = 1
  rw [R.reflectedUpperJet_read]
  exact lowerWireJet_reduce k R.weylConst

/-- Under `RadialWireComparison.reflection`, for `1 ≤ s`, the reflected `s`-th order Artin upper
flag jet reduces to `1` modulo `(X)` (paper X, lines 4755–4794). -/
theorem reflectedArtinUpperJet_reduce {W : Annular.HeartReconstruction H}
    (R : Annular.RadialWireComparison W) {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    W.Pi.map (wireArtinResidue k N hN)
        (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val =
      1 := by
  apply (W.nu.app (CommAlgCat.of k k)).groupIsoToMulEquiv.injective
  have hnat := DFunLike.congr_fun
    (congrArg GrpCat.Hom.hom (W.nu.hom.naturality (wireArtinResidue k N hN)))
    (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val
  change W.nu.hom.app (CommAlgCat.of k k)
      (W.Pi.map (wireArtinResidue k N hN)
        (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val) =
    W.nu.hom.app (CommAlgCat.of k k) 1
  rw [map_one]
  refine hnat.trans ?_
  change (ArcGroup.Jg k).map (wireArtinResidue k N hN)
      (W.nu.hom.app (wireArtin k N)
        (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val) = 1
  rw [reflectedArtinUpperJet_map R N s]
  exact artinLowerWireJet_reduce k hN hs R.weylConst

/-- All-order Artin analogue of `not_detectsWireJet_of_based_upperCoeff_zero`: if every based
`ArtinTrunc k N`-point has vanishing first upper wire coefficient, then `ν` cannot satisfy
`DetectsArtinWireJet ν N s` for `s < N`. -/
theorem not_detectsArtinWireJet_of_based_upperCoeff_zero
    {Pfun : CommAlgCat k ⥤ GrpCat} {ν : Pfun ⟶ ArcGroup.Jg k}
    {N s : ℕ} (hN : 1 ≤ N) (hs : s < N)
    (hconst : ∀ x : Pfun.obj (wireArtin k N), Pfun.map (wireArtinResidue k N hN) x = 1 →
      PowerSeries.coeff 1 ((ν.app (wireArtin k N) x).val.val 0 1) = 0) :
    ¬ DetectsArtinWireJet ν N s hN := by
  rintro ⟨x, hred, hval⟩
  have h0 := hconst x hred
  rw [hval, artinUpperWireJet_coeff] at h0
  exact artinGen_pow_ne_zero hs h0

end ReflectedReductionHelpers

end Gl2.Annular

namespace AnnularComparisonPlacement

section WireJetDetection

variable {k : Type} [Field k] (p : AnnularComparisonPlacement k)

/-- Every `AnnularComparisonPlacement` detects the first-order infinitesimal moving wire
`upperWireJet k` on `p.reconstruction` (paper X, Lemma 7.4, lines 4355–4470). -/
theorem detectsWireJet : Annular.DetectsWireJet p.reconstruction.nu.hom :=
  p.reconstruction.detectsWireJet

/-- Every `AnnularComparisonPlacement` detects the `s`-th order Artin root jet
`artinUpperWireJet k N s` on `p.reconstruction` for all `N ≥ 1` and `s ≥ 1`. -/
theorem detectsArtinWireJet {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    Gl2.Annular.DetectsArtinWireJet p.reconstruction.nu.hom N s hN :=
  Gl2.Annular.detectsArtinWireJet_heartReconstruction p.reconstruction hN hs

/-- First-order upper displacement extracted from `p.reconstruction.upperJet`. -/
def upperJetDisplacement : DualNumber k :=
  Gl2.Annular.upperJetDisplacement p.reconstruction

theorem upperJetDisplacement_eq : p.upperJetDisplacement = TrivSqZeroExt.inr (1 : k) :=
  Gl2.Annular.upperJetDisplacement_eq p.reconstruction

/-- `p.upperJetDisplacement` matches the off-diagonal fiber matrix entry of
`p.reconstruction.upperJet_eval` (paper X, lines 4355–4366). -/
theorem upperJetDisplacement_eq_fiberEntry :
    p.upperJetDisplacement =
      (p.reconstruction.wireBasis 1 |>.baseChange (Annular.wireDual k)).repr
        (p.ordinaryHeart.heart.actOn (Annular.wireDual k)
          (p.reconstruction.act (Annular.wireDual k) p.reconstruction.upperJet)
          (p.reconstruction.wire 1)
          ((p.reconstruction.wireBasis 1 |>.baseChange (Annular.wireDual k)) (1, 0))) (0, 1) :=
  Gl2.Annular.upperJetDisplacement_eq_fiberEntry p.reconstruction

theorem upperJetDisplacement_ne_zero : p.upperJetDisplacement ≠ 0 :=
  Gl2.Annular.upperJetDisplacement_ne_zero p.reconstruction

/-- First-order reflected lower displacement on `p.reconstruction` for any radial comparison `R`. -/
def reflectedJetDisplacement (R : Annular.RadialWireComparison p.reconstruction) : DualNumber k :=
  Gl2.Annular.reflectedJetDisplacement R

theorem reflectedJetDisplacement_eq (R : Annular.RadialWireComparison p.reconstruction) :
    p.reflectedJetDisplacement R = TrivSqZeroExt.inr (R.weylConst : k) :=
  Gl2.Annular.reflectedJetDisplacement_eq R

theorem reflectedJetDisplacement_ne_zero (R : Annular.RadialWireComparison p.reconstruction) :
    p.reflectedJetDisplacement R ≠ 0 :=
  Gl2.Annular.reflectedJetDisplacement_ne_zero R

/-- The `s`-th order Artin upper root jet on `p.reconstruction` over `ArtinTrunc k N`. -/
def artinUpperJet (N s : ℕ) : p.reconstruction.Pi.obj (Gl2.Annular.wireArtin k N) :=
  Gl2.Annular.artinUpperJet p.reconstruction N s

theorem artinUpperJet_map (N s : ℕ) :
    p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N) (p.artinUpperJet N s) =
      Gl2.Annular.artinUpperWireJet k N s :=
  Gl2.Annular.artinUpperJet_map p.reconstruction N s

theorem artinUpperJet_reduce {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    p.reconstruction.Pi.map (Gl2.Annular.wireArtinResidue k N hN) (p.artinUpperJet N s) = 1 :=
  Gl2.Annular.artinUpperJet_reduce p.reconstruction hN hs

/-- Exact off-diagonal fiber matrix entry `X^s` of `p.artinUpperJet N s` on the order-two moving
core of `p.ordinaryHeart.heart`. -/
theorem artinUpperJet_eval (N s : ℕ) :
    (p.reconstruction.wireBasis 1 |>.baseChange (Gl2.Annular.wireArtin k N)).repr
      (p.ordinaryHeart.heart.actOn (Gl2.Annular.wireArtin k N)
        (p.reconstruction.act (Gl2.Annular.wireArtin k N) (p.artinUpperJet N s))
        (p.reconstruction.wire 1)
        ((p.reconstruction.wireBasis 1 |>.baseChange (Gl2.Annular.wireArtin k N)) (1, 0)))
      (0, 1) = (Gl2.Annular.artinGen k N) ^ s :=
  Gl2.Annular.artinUpperJet_eval p.reconstruction N s

/-- The `s`-th order Artin upper displacement extracted from `p.artinUpperJet N s`. -/
def artinUpperJetDisplacement (N s : ℕ) : Gl2.Annular.ArtinTrunc k N :=
  Gl2.Annular.artinUpperJetDisplacement p.reconstruction N s

theorem artinUpperJetDisplacement_eq (N s : ℕ) :
    p.artinUpperJetDisplacement N s = (Gl2.Annular.artinGen k N) ^ s :=
  Gl2.Annular.artinUpperJetDisplacement_eq p.reconstruction N s

theorem artinUpperJetDisplacement_ne_zero {N s : ℕ} (hs : s < N) :
    p.artinUpperJetDisplacement N s ≠ 0 :=
  Gl2.Annular.artinUpperJetDisplacement_ne_zero p.reconstruction hs

/-- Reflected `s`-th order Artin lower displacement on `p.reconstruction` for any radial comparison
`R`. -/
def reflectedArtinJetDisplacement (R : Annular.RadialWireComparison p.reconstruction) (N s : ℕ) :
    Gl2.Annular.ArtinTrunc k N :=
  Gl2.Annular.reflectedArtinJetDisplacement R N s

theorem reflectedArtinUpperJet_map (R : Annular.RadialWireComparison p.reconstruction) (N s : ℕ) :
    p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N)
        (R.reflection (Gl2.Annular.wireArtin k N)
          (Gl2.Annular.artinUpperFlagJet p.reconstruction N s)).val =
      Gl2.Annular.artinLowerWireJet k N s R.weylConst :=
  Gl2.Annular.reflectedArtinUpperJet_map R N s

theorem reflectedArtinJetDisplacement_eq (R : Annular.RadialWireComparison p.reconstruction)
    (N s : ℕ) :
    p.reflectedArtinJetDisplacement R N s =
      algebraMap k (Gl2.Annular.ArtinTrunc k N) (R.weylConst : k) *
        (Gl2.Annular.artinGen k N) ^ s :=
  Gl2.Annular.reflectedArtinJetDisplacement_eq R N s

theorem reflectedArtinJetDisplacement_ne_zero (R : Annular.RadialWireComparison p.reconstruction)
    {N s : ℕ} (hs : s < N) :
    p.reflectedArtinJetDisplacement R N s ≠ 0 :=
  Gl2.Annular.reflectedArtinJetDisplacement_ne_zero R hs

/-- Non-triviality of based dual-number jets on `p.reconstruction` (derived from `DetectsWireJet`).
-/
theorem not_based_upperCoeff_zero :
    ¬ (∀ x : p.reconstruction.Pi.obj (Annular.wireDual k),
      p.reconstruction.Pi.map (Annular.wireResidue k) x = 1 →
      PowerSeries.coeff 1
        ((p.reconstruction.nu.hom.app (Annular.wireDual k) x).val.val 0 1) = 0) :=
  fun hconst =>
    Gl2.Annular.not_detectsWireJet_of_based_upperCoeff_zero hconst p.detectsWireJet

/-- All-order Artin non-triviality of based jets on `p.reconstruction` (derived from
`DetectsArtinWireJet`). -/
theorem not_based_artinUpperCoeff_zero {N s : ℕ} (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hsN : s < N) :
    ¬ (∀ x : p.reconstruction.Pi.obj (Gl2.Annular.wireArtin k N),
      p.reconstruction.Pi.map (Gl2.Annular.wireArtinResidue k N hN) x = 1 →
      PowerSeries.coeff 1
        ((p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N) x).val.val 0 1) = 0) :=
  fun hconst =>
    Gl2.Annular.not_detectsArtinWireJet_of_based_upperCoeff_zero hN hsN hconst
      (p.detectsArtinWireJet hN hs1)

end WireJetDetection

section WireJetResidueAndObstructions

variable {k : Type} [Field k] (p : AnnularComparisonPlacement k)

/-- Residue reduction on `p.pigments` sends the zero-displacement `residueBeadCycle` over any
augmented `k`-algebra `A` to `residueBeadCycle` over `k`. -/
theorem onePortReduce_residueBeadCycle {A : Type} [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) {m : ℕ} (r a : Matching m) (p₀ : Fin (2 * m)) :
    Gl2.Annular.onePortReduce (hT := p.teeTranscendental) (r := r) aug p₀ 0
        (Gl2.Annular.residueBeadCycle (A := A) (hT := p.teeTranscendental) r a p₀) =
      Gl2.Annular.residueBeadCycle (A := k) (hT := p.teeTranscendental) r a p₀ :=
  Gl2.Annular.onePortReduce_residueBeadCycle (hT := p.teeTranscendental) aug a p₀

/-- On `p.pigments`, the `T_{e,p₀}`-pairing of `residueBeadCycle` agrees with the bare identity
cycle `[1_a[]]`. -/
theorem portCocycle_residueBeadCycle_eq_bareIdentity {m : ℕ} (r a : Matching m)
    (p₀ : Fin (2 * m)) :
    Gl2.Annular.portCocycle
        (Gl2.Annular.onePortBeadFamily (A := k) p.teeTranscendental r p₀ 0)
        (a.evenFoot p₀) p₀
        (Gl2.Annular.residueBeadCycle (A := k) (hT := p.teeTranscendental) r a p₀) =
      Gl2.Annular.portCocycle
        (Gl2.Annular.bareMatchingFamily (P := p.pigments) (k := k) p.teeTranscendental r)
        (a.evenFoot p₀) p₀
        (Gl2.Annular.bareIdentityCycle (hT := p.teeTranscendental) r a) :=
  Gl2.Annular.portCocycle_residueBeadCycle_eq_bareIdentity (hT := p.teeTranscendental) a p₀

/-- Exact vanishing criterion on `p.pigments`: over an augmented `k`-algebra with nilpotent
augmentation ideal and `[Invertible (2 : A)]`, `residueBeadCycle` admits a curved cyclic bar lift
at displacement `η` if and only if `η = 0`. -/
theorem onePort_lift_residueBeadCycle_iff_eq_zero {A : Type} [CommRing A] [Algebra k A]
    [Invertible (2 : A)] (aug : A →ₐ[k] k) (hI : ∀ x : A, aug x = 0 → IsNilpotent x)
    {m : ℕ} (r a : Matching m) (p₀ : Fin (2 * m)) (η : A) :
    η = 0 ↔
      ∃ z : Gl2.Annular.CurvedChains (Gl2.Annular.onePortBeadFamily p.teeTranscendental r p₀ η),
        Gl2.Annular.dTot _ z ∈ Gl2.Annular.curvedRelations _ ∧
        Gl2.Annular.onePortReduce (hT := p.teeTranscendental) aug p₀ η z =
          Gl2.Annular.residueBeadCycle (A := k) (hT := p.teeTranscendental) r a p₀ :=
  Gl2.Annular.onePort_lift_residueBeadCycle_iff_eq_zero (hT := p.teeTranscendental) aug hI a p₀ η

variable [Invertible (2 : k)]

/-- **First-order upper-jet non-lifting on `p.reconstruction`** (paper X, Lemma 7.4,
lines 4355–4470): `p.upperJetDisplacement` obstructs curved one-port lifting of every residue cycle
with unit `T_{e,p₀}`-pairing (including `[1_a[]]`) and of `residueBeadCycle`. -/
theorem onePort_nonlifting_upperJet :
    Gl2.Annular.ObstructsOnePortLift p.teeTranscendental (Annular.wireResidue k).hom
      p.upperJetDisplacement :=
  Gl2.Annular.onePort_nonlifting_upperJet (hT := p.teeTranscendental) p.reconstruction

/-- No curved cycle along `p.reconstruction.upperJet` matches the bare identity `[1_a[]]` pairing.
-/
theorem no_bareIdentity_upperJet {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matching m) (p₀ : Fin (2 * m))
    (F : Gl2.Annular.CurvedBeadFamily (A := (Annular.wireDual k : Type)) p.teeTranscendental r
      (Gl2.Annular.onePortWeight p₀ p.upperJetDisplacement) ι)
    (z : Gl2.Annular.CurvedChains F) (hz : Gl2.Annular.dTot F z ∈ Gl2.Annular.curvedRelations F)
    (hpair : Gl2.Annular.MatchesBareIdentityPairing (hT := p.teeTranscendental)
      (Annular.wireResidue k).hom a p₀ z) : False :=
  p.onePort_nonlifting_upperJet.no_bareIdentity a p₀ F z hz hpair

/-- No curved cycle in `onePortBeadFamily` along `p.reconstruction.upperJet` lifts
`residueBeadCycle` up to homology. -/
theorem no_lift_residueBeadCycle_upperJet {m : ℕ} {r : Matching m} (a : Matching m)
    (p₀ : Fin (2 * m))
    (z : Gl2.Annular.CurvedChains
      (Gl2.Annular.onePortBeadFamily (A := (Annular.wireDual k : Type)) p.teeTranscendental r p₀
        p.upperJetDisplacement))
    (hz : Gl2.Annular.dTot _ z ∈ Gl2.Annular.curvedRelations _) :
    ¬ Gl2.Annular.LiftsResidueBeadCycle (hT := p.teeTranscendental)
        (Annular.wireResidue k).hom a p₀ z :=
  p.onePort_nonlifting_upperJet.2 a p₀ z hz

/-- **First-order reflected-jet non-lifting on `p.reconstruction`** for any radial wire comparison
`R` (paper X, lines 4755–4794). -/
theorem onePort_nonlifting_reflectedJet (R : Annular.RadialWireComparison p.reconstruction) :
    Gl2.Annular.ObstructsOnePortLift p.teeTranscendental (Annular.wireResidue k).hom
      (p.reflectedJetDisplacement R) :=
  Gl2.Annular.onePort_nonlifting_reflectedJet (hT := p.teeTranscendental) R

/-- No curved cycle along the reflected dual-number jet of `R` matches the bare identity `[1_a[]]`
pairing. -/
theorem no_bareIdentity_reflectedJet (R : Annular.RadialWireComparison p.reconstruction)
    {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matching m) (p₀ : Fin (2 * m))
    (F : Gl2.Annular.CurvedBeadFamily (A := (Annular.wireDual k : Type)) p.teeTranscendental r
      (Gl2.Annular.onePortWeight p₀ (p.reflectedJetDisplacement R)) ι)
    (z : Gl2.Annular.CurvedChains F) (hz : Gl2.Annular.dTot F z ∈ Gl2.Annular.curvedRelations F)
    (hpair : Gl2.Annular.MatchesBareIdentityPairing (hT := p.teeTranscendental)
      (Annular.wireResidue k).hom a p₀ z) : False :=
  (p.onePort_nonlifting_reflectedJet R).no_bareIdentity a p₀ F z hz hpair

/-- No curved cycle in `onePortBeadFamily` along the reflected dual-number jet of `R` lifts
`residueBeadCycle` up to homology. -/
theorem no_lift_residueBeadCycle_reflectedJet (R : Annular.RadialWireComparison p.reconstruction)
    {m : ℕ} {r : Matching m} (a : Matching m) (p₀ : Fin (2 * m))
    (z : Gl2.Annular.CurvedChains
      (Gl2.Annular.onePortBeadFamily (A := (Annular.wireDual k : Type)) p.teeTranscendental r p₀
        (p.reflectedJetDisplacement R)))
    (hz : Gl2.Annular.dTot _ z ∈ Gl2.Annular.curvedRelations _) :
    ¬ Gl2.Annular.LiftsResidueBeadCycle (hT := p.teeTranscendental)
        (Annular.wireResidue k).hom a p₀ z :=
  (p.onePort_nonlifting_reflectedJet R).2 a p₀ z hz

/-- Specialization of first-order reflected-jet non-lifting to the canonical radial wire
`Annular.radialWireOfScalar p.reconstruction c` (in particular `c = 1`, used by
`exists_comparison`). -/
theorem onePort_nonlifting_canonicalReflectedJet (c : kˣ) :
    Gl2.Annular.ObstructsOnePortLift p.teeTranscendental (Annular.wireResidue k).hom
      (p.reflectedJetDisplacement (p.canonicalRadialWire c)) :=
  p.onePort_nonlifting_reflectedJet (p.canonicalRadialWire c)

/-- **All-order Artin upper-jet non-lifting on `p.reconstruction`** (`ArtinTrunc k N`, `N ≥ 2`,
`s < N`, paper X, Lemma 7.4, lines 4355–4470). -/
theorem onePort_nonlifting_artinUpperJet {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift p.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom (p.artinUpperJetDisplacement N s) :=
  Gl2.Annular.onePort_nonlifting_artinUpperJet (hT := p.teeTranscendental) p.reconstruction hN hs

/-- No curved cycle along `artinUpperWireJet k N s` matches the bare identity `[1_a[]]` pairing. -/
theorem no_bareIdentity_artinUpperJet {N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matching m) (p₀ : Fin (2 * m))
    (F : Gl2.Annular.CurvedBeadFamily (A := Gl2.Annular.ArtinTrunc k N) p.teeTranscendental r
      (Gl2.Annular.onePortWeight p₀ (p.artinUpperJetDisplacement N s)) ι)
    (z : Gl2.Annular.CurvedChains F) (hz : Gl2.Annular.dTot F z ∈ Gl2.Annular.curvedRelations F)
    (hpair : Gl2.Annular.MatchesBareIdentityPairing (hT := p.teeTranscendental)
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom a p₀ z) : False :=
  (p.onePort_nonlifting_artinUpperJet hN hs).no_bareIdentity a p₀ F z hz hpair

/-- No curved cycle in `onePortBeadFamily` along `artinUpperWireJet k N s` lifts
`residueBeadCycle` up to homology. -/
theorem no_lift_residueBeadCycle_artinUpperJet {N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    {m : ℕ} {r : Matching m} (a : Matching m) (p₀ : Fin (2 * m))
    (z : Gl2.Annular.CurvedChains
      (Gl2.Annular.onePortBeadFamily (A := Gl2.Annular.ArtinTrunc k N) p.teeTranscendental r p₀
        (p.artinUpperJetDisplacement N s)))
    (hz : Gl2.Annular.dTot _ z ∈ Gl2.Annular.curvedRelations _) :
    ¬ Gl2.Annular.LiftsResidueBeadCycle (hT := p.teeTranscendental)
        (Gl2.Annular.wireArtinResidue k N (by omega)).hom a p₀ z :=
  (p.onePort_nonlifting_artinUpperJet hN hs).2 a p₀ z hz

/-- **All-order Artin reflected-jet non-lifting on `p.reconstruction`** (`artinLowerWireJet`,
paper X, lines 4755–4794). -/
theorem onePort_nonlifting_reflectedArtinJet (R : Annular.RadialWireComparison p.reconstruction)
    {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift p.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom (p.reflectedArtinJetDisplacement R N s) :=
  Gl2.Annular.onePort_nonlifting_reflectedArtinJet (hT := p.teeTranscendental) R hN hs

/-- No curved cycle along `artinLowerWireJet` (for any radial comparison `R`) matches the bare
identity `[1_a[]]` pairing. -/
theorem no_bareIdentity_reflectedArtinJet (R : Annular.RadialWireComparison p.reconstruction)
    {N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matching m) (p₀ : Fin (2 * m))
    (F : Gl2.Annular.CurvedBeadFamily (A := Gl2.Annular.ArtinTrunc k N) p.teeTranscendental r
      (Gl2.Annular.onePortWeight p₀ (p.reflectedArtinJetDisplacement R N s)) ι)
    (z : Gl2.Annular.CurvedChains F) (hz : Gl2.Annular.dTot F z ∈ Gl2.Annular.curvedRelations F)
    (hpair : Gl2.Annular.MatchesBareIdentityPairing (hT := p.teeTranscendental)
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom a p₀ z) : False :=
  (p.onePort_nonlifting_reflectedArtinJet R hN hs).no_bareIdentity a p₀ F z hz hpair

/-- No curved cycle in `onePortBeadFamily` along `artinLowerWireJet` lifts `residueBeadCycle` up
to homology. -/
theorem no_lift_residueBeadCycle_reflectedArtinJet
    (R : Annular.RadialWireComparison p.reconstruction) {N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    {m : ℕ} {r : Matching m} (a : Matching m) (p₀ : Fin (2 * m))
    (z : Gl2.Annular.CurvedChains
      (Gl2.Annular.onePortBeadFamily (A := Gl2.Annular.ArtinTrunc k N) p.teeTranscendental r p₀
        (p.reflectedArtinJetDisplacement R N s)))
    (hz : Gl2.Annular.dTot _ z ∈ Gl2.Annular.curvedRelations _) :
    ¬ Gl2.Annular.LiftsResidueBeadCycle (hT := p.teeTranscendental)
        (Gl2.Annular.wireArtinResidue k N (by omega)).hom a p₀ z :=
  (p.onePort_nonlifting_reflectedArtinJet R hN hs).2 a p₀ z hz

/-- Specialization of all-order Artin reflected-jet non-lifting to `p.canonicalRadialWire c`. -/
theorem onePort_nonlifting_canonicalReflectedArtinJet (c : kˣ) {N s : ℕ} (hN : 2 ≤ N)
    (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift p.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (p.reflectedArtinJetDisplacement (p.canonicalRadialWire c) N s) :=
  p.onePort_nonlifting_reflectedArtinJet (p.canonicalRadialWire c) hN hs

/-- **First-order obstruction criterion from `DetectsWireJet` on `p`**: produces a based
dual-number point of `p.reconstruction.Pi` whose first upper wire coefficient is nonzero and
obstructs curved one-port lifting. -/
theorem no_trivial_curved_lift_dual :
    ∃ x : p.reconstruction.Pi.obj (Annular.wireDual k),
      p.reconstruction.Pi.map (Annular.wireResidue k) x = 1 ∧
      PowerSeries.coeff 1
        ((p.reconstruction.nu.hom.app (Annular.wireDual k) x).val.val 0 1) ≠ 0 ∧
      Gl2.Annular.ObstructsOnePortLift p.teeTranscendental (Annular.wireResidue k).hom
        (PowerSeries.coeff 1
          ((p.reconstruction.nu.hom.app (Annular.wireDual k) x).val.val 0 1)) :=
  Gl2.Annular.no_trivial_curved_lift_of_detectsWireJet (hT := p.teeTranscendental)
    p.detectsWireJet

/-- **All-order Artin obstruction criterion from `DetectsArtinWireJet` on `p`**: for every `N ≥ 2`
and `1 ≤ s < N`, produces a based `ArtinTrunc k N`-point of `p.reconstruction.Pi` whose first upper
wire coefficient is nonzero and obstructs curved one-port lifting. -/
theorem no_trivial_curved_lift_artin {N s : ℕ} (hN : 2 ≤ N) (hs1 : 1 ≤ s) (hsN : s < N) :
    ∃ x : p.reconstruction.Pi.obj (Gl2.Annular.wireArtin k N),
      p.reconstruction.Pi.map (Gl2.Annular.wireArtinResidue k N (by omega)) x = 1 ∧
      PowerSeries.coeff 1
        ((p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N) x).val.val 0 1) ≠ 0 ∧
      Gl2.Annular.ObstructsOnePortLift p.teeTranscendental
        (Gl2.Annular.wireArtinResidue k N (by omega)).hom
        (PowerSeries.coeff 1
          ((p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N) x).val.val 0 1)) :=
  Gl2.Annular.no_trivial_curved_lift_of_detectsArtinWireJet (hT := p.teeTranscendental) hN hsN
    (p.detectsArtinWireJet (by omega) hs1)

/-- **First-order reflected-flag obstruction criterion on `p`**: for any `RadialWireComparison R`
on `p.reconstruction`, there is a based dual-number flag point whose order-two lower wire
coefficient is nonzero and obstructs curved one-port lifting (paper X, lines 4755–4794). -/
theorem no_trivial_curved_lift_reflected_dual
    (R : Annular.RadialWireComparison p.reconstruction) :
    ∃ x : p.reconstruction.Flag (Annular.wireDual k),
      p.reconstruction.Pi.map (Annular.wireResidue k) x.val = 1 ∧
      PowerSeries.coeff 2
        ((p.reconstruction.nu.hom.app (Annular.wireDual k) x.val).val.val 1 0) ≠ 0 ∧
      Gl2.Annular.ObstructsOnePortLift p.teeTranscendental (Annular.wireResidue k).hom
        (PowerSeries.coeff 2
          ((p.reconstruction.nu.hom.app (Annular.wireDual k) x.val).val.val 1 0)) :=
  ⟨R.reflection (Annular.wireDual k) (Annular.RadialWireComparison.upperFlagJet p.reconstruction),
   Gl2.Annular.reflectedUpperJet_reduce R,
   p.reflectedJetDisplacement_ne_zero R,
   p.onePort_nonlifting_reflectedJet R⟩

/-- **All-order Artin reflected-flag obstruction criterion on `p`**: for any
`RadialWireComparison R` on `p.reconstruction` and every `N ≥ 2`, `1 ≤ s < N`, there is a based
`ArtinTrunc k N` flag point whose order-two lower wire coefficient is nonzero and obstructs curved
one-port lifting. -/
theorem no_trivial_curved_lift_reflected_artin
    (R : Annular.RadialWireComparison p.reconstruction) {N s : ℕ} (hN : 2 ≤ N) (hs1 : 1 ≤ s)
    (hsN : s < N) :
    ∃ x : p.reconstruction.Flag (Gl2.Annular.wireArtin k N),
      p.reconstruction.Pi.map (Gl2.Annular.wireArtinResidue k N (by omega)) x.val = 1 ∧
      PowerSeries.coeff 2
        ((p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N) x.val).val.val 1 0) ≠ 0 ∧
      Gl2.Annular.ObstructsOnePortLift p.teeTranscendental
        (Gl2.Annular.wireArtinResidue k N (by omega)).hom
        (PowerSeries.coeff 2
          ((p.reconstruction.nu.hom.app (Gl2.Annular.wireArtin k N) x.val).val.val 1 0)) :=
  ⟨R.reflection (Gl2.Annular.wireArtin k N)
      (Gl2.Annular.artinUpperFlagJet p.reconstruction N s),
   Gl2.Annular.reflectedArtinUpperJet_reduce R (by omega) hs1,
   p.reflectedArtinJetDisplacement_ne_zero R hsN,
   p.onePort_nonlifting_reflectedArtinJet R hN hsN⟩

end WireJetResidueAndObstructions

end AnnularComparisonPlacement

/-! ### Wire-jet obstructions directly on `AnnularTheory` -/

namespace AnnularTheory

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal) (A : AnnularTheory k)

/-- Every `AnnularTheory` detects all-order Artin root jets `artinUpperWireJet k N s` on
`A.reconstruction`. -/
theorem detectsArtinWireJet {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    Gl2.Annular.DetectsArtinWireJet A.reconstruction.nu.hom N s hN :=
  Gl2.Annular.detectsArtinWireJet_heartReconstruction A.reconstruction hN hs

/-- First-order upper-jet curved one-port non-lifting on `A.reconstruction`. -/
theorem onePort_nonlifting_upperJet [Invertible (2 : k)] :
    Gl2.Annular.ObstructsOnePortLift hT (Annular.wireResidue k).hom
      (Gl2.Annular.upperJetDisplacement A.reconstruction) :=
  Gl2.Annular.onePort_nonlifting_upperJet (hT := hT) A.reconstruction

/-- First-order reflected-jet curved one-port non-lifting on `A.radialWire`. -/
theorem onePort_nonlifting_radialWire [Invertible (2 : k)] :
    Gl2.Annular.ObstructsOnePortLift hT (Annular.wireResidue k).hom
      (Gl2.Annular.reflectedJetDisplacement A.radialWire) :=
  Gl2.Annular.onePort_nonlifting_reflectedJet (hT := hT) A.radialWire

/-- All-order Artin upper-jet curved one-port non-lifting on `A.reconstruction`. -/
theorem onePort_nonlifting_artinUpperJet [Invertible (2 : k)] {N s : ℕ} (hN : 2 ≤ N)
    (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift hT (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) :=
  Gl2.Annular.onePort_nonlifting_artinUpperJet (hT := hT) A.reconstruction hN hs

/-- All-order Artin reflected-jet curved one-port non-lifting on `A.radialWire`. -/
theorem onePort_nonlifting_artinRadialWire [Invertible (2 : k)] {N s : ℕ} (hN : 2 ≤ N)
    (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift hT (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s) :=
  Gl2.Annular.onePort_nonlifting_reflectedArtinJet (hT := hT) A.radialWire hN hs

end AnnularTheory

/-! ### Section 3: Constructing `AnnularComparisonPlacement` from `Prop72AnnularPackage` -/

/-- Construct an `AnnularComparisonPlacement.{u, v} k` directly from a `Prop72AnnularPackage k`,
discharging `AnnularCoreGeometry`'s `hom_h`, `hom_delta`, `end_rank`, `formula_4_1`, and `prop_7_3`
fields via `Prop72AnnularPackage.toAnnularCoreGeometry`
(paper X, Claim 4.0, Formula (4.1), Propositions 7.2–7.3, lines 1742–1832, 3934–4293). -/
def AnnularComparisonPlacement.ofProp72.{u, v} {k : Type} [Field k]
    (P : PlanarHom.Prop72AnnularPackage k)
    (cores_generate : P.Ann.Generates (Set.range P.core))
    (seam : DGCat k) (seamVac : seam.Obj) (fibrePow : ℕ → seam.Obj)
    (lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac})
    (disk : DerivedGluingTheory k)
    (cut : Annular.GeometricLabelCut P.core P.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (operations : SignedCutOperations disk.gl2)
    (excision : SignedPowerExcision.MarkedExcision
      (B := P.toAnnularCoreGeometry cores_generate seam seamVac fibrePow lemma_4_1)
      disk placement operations cut)
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart
        (B := P.toAnnularCoreGeometry cores_generate seam seamVac fibrePow lemma_4_1)
        heartPlacement).heart)
    (defect : Annular.DefectRealization P.Ann (P.core []))
    (projection : Annular.DefectProjection defect)
    (boundary : Annular.RadialBoundary defect) :
    AnnularComparisonPlacement.{u, v} k where
  disk := disk
  base := P.toAnnularCoreGeometry cores_generate seam seamVac fibrePow lemma_4_1
  cut := cut
  placement := placement
  operations := operations
  excision := excision
  heartPlacement := heartPlacement
  reconstruction := reconstruction
  defect := defect
  projection := projection
  boundary := boundary

/-! ### Section 4: Conditional C9 assembly constructor (`AnnularHeartPackage`) -/

/-- **Unified C9 assembly package (`AnnularHeartPackage`)**: combines
1. `Prop72AnnularPackage` (discharging `AnnularCoreGeometry`'s `hom_h`, `hom_delta`, `end_rank`,
   `formula_4_1`, `prop_7_3`, `PlanarBounds`, `SimpleLabels`, and `FirstPageData` from
   `CutComplexTensorModel` + `PureLabelPadding`),
2. `MatchingDiskTraceComparison` (`AnnularCocenterTraceWiring` strict diagonal trace comparisons,
   weight-two bounds, adjoint multiplicity tests, and single/multi-track Catalan-product ranks),
3. `PlacedHeartData`, `HeartReconstruction` (carrying `MixedDefectWireJet`'s dual-number and
   all-order Artin wire-jet obstructions), and
4. `DefectRealization`, `DefectProjection`, and `RadialBoundary`
into a single interface that constructs `AnnularComparisonPlacement`, `AnnularTheory`, and
`AnnularComparison` (paper X, Sections 4 and 7, lines 1742–1961, 3883–4929). -/
structure AnnularHeartPackage.{u, v} (k : Type) [Field k] where
  /-- Proposition 7.2(1)–(2) cut-complex tensor and pure-label padding package. -/
  prop72 : PlanarHom.Prop72AnnularPackage k
  /-- Claim 4.0 generation of the annular category by parallel cores. -/
  cores_generate : prop72.Ann.Generates (Set.range prop72.core)
  /-- Localized product seam dg category. -/
  seam : DGCat k
  /-- Vacuum object of the product seam. -/
  seamVac : seam.Obj
  /-- Powers of the fibre in the product seam. -/
  fibrePow : ℕ → seam.Obj
  /-- Lemma 4.1 localization of even fibre powers at the seam vacuum. -/
  lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac}
  /-- Derived gluing theory supplying the marked disk and signed lasagna theory. -/
  disk : DerivedGluingTheory k
  /-- Signed power and pure-label geometric cut with binary-form coefficients. -/
  cut : Annular.GeometricLabelCut prop72.core prop72.pure (ordinaryLabelSpace k)
  /-- Independently specified identity and two-hole exteriors. -/
  placement : SignedCutPlacement disk
  /-- Ordered collar operations on the full signed disk traces. -/
  operations : SignedCutOperations disk.gl2
  /-- Marked excision of the signed disk with unit and sewing calibrations. -/
  excision : SignedPowerExcision.MarkedExcision
    (B := prop72.toAnnularCoreGeometry cores_generate seam seamVac fibrePow lemma_4_1)
    disk placement operations cut
  /-- All-arity strict matching-disk trace comparison (`AnnularCocenterTraceWiring`). -/
  traceComparison :
    MatchingDiskTraceComparison disk.marking.evaluator.signed.tee_transcendental disk.gl2
  /-- Placement and local tests constructing the represented symmetric heart. -/
  heartPlacement : Annular.PlacedHeartData.{u, v} cut
  /-- Tensor automorphisms of the constructed heart acting on its moving core. -/
  reconstruction : Annular.HeartReconstruction
    (PlacedHeartData.ordinaryHeart
      (B := prop72.toAnnularCoreGeometry cores_generate seam seamVac fibrePow lemma_4_1)
      heartPlacement).heart
  /-- Realization defect at the annular vacuum. -/
  defect : Annular.DefectRealization prop72.Ann (prop72.core [])
  /-- Projection formula for the realization defect. -/
  projection : Annular.DefectProjection defect
  /-- Radial connecting line in the defect cofiber. -/
  boundary : Annular.RadialBoundary defect

namespace AnnularHeartPackage

section PackageAssembly

variable {k : Type} [Field k] (pkg : AnnularHeartPackage.{u, v} k)

/-- The `AnnularCoreGeometry k` built from `pkg.prop72.toAnnularCoreGeometry`. -/
def toAnnularCoreGeometry : AnnularCoreGeometry k :=
  pkg.prop72.toAnnularCoreGeometry pkg.cores_generate pkg.seam pkg.seamVac pkg.fibrePow
    pkg.lemma_4_1

/-- The `AnnularComparisonPlacement.{u, v} k` built directly from `pkg` via
`AnnularComparisonPlacement.ofProp72`. -/
def toPlacement : AnnularComparisonPlacement.{u, v} k :=
  AnnularComparisonPlacement.ofProp72 pkg.prop72 pkg.cores_generate pkg.seam pkg.seamVac
    pkg.fibrePow pkg.lemma_4_1 pkg.disk pkg.cut pkg.placement pkg.operations pkg.excision
    pkg.heartPlacement pkg.reconstruction pkg.defect pkg.projection pkg.boundary

/-- `pkg.toPlacement.base` is definitionally `pkg.toAnnularCoreGeometry`. -/
theorem toPlacement_base : pkg.toPlacement.base = pkg.toAnnularCoreGeometry := rfl

/-- Proposition 7.2(1): `PlanarBounds` on parallel cores of `pkg`. -/
theorem corePlanarBounds : pkg.prop72.Ann.PlanarBounds pkg.prop72.core :=
  pkg.prop72.corePlanarBounds

/-- Proposition 7.2(2): `SimpleLabels` on pure annular labels of `pkg`. -/
theorem pureSimpleLabels : pkg.prop72.Ann.SimpleLabels pkg.prop72.pure :=
  pkg.prop72.pureSimpleLabels

/-- First-page trace data on pure annular labels of `pkg`. -/
def pureFirstPageData (Φ : ℕ × ℤ → pkg.prop72.Ann.Obj)
    (hΦ : ∀ ν, pkg.prop72.Ann.InHeart pkg.prop72.pure (Φ ν)) :
    PageTrace.FirstPageData k (ℕ × ℤ) :=
  pkg.prop72.pureFirstPageData Φ hΦ

/-- Weight-two cohomology equivalence on `pkg` via `AnnularCocenterTraceWiring`. -/
def weightTwoEquiv {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    (Gl2.Annular.complex pkg.toPlacement.teeTranscendental r).Hdeg 0 2 ≃ₗ[k]
      (pkg.prop72.Ann.Hom (pkg.prop72.core P) (pkg.prop72.core Q)).Hdeg 0 2 :=
  pkg.toPlacement.weightTwoEquiv pkg.traceComparison i r

/-- Weight-two outer-mark bound on `pkg` via `AnnularCocenterTraceWiring`. -/
theorem weightTwo_bound {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    Module.Finite k ((pkg.prop72.Ann.Hom (pkg.prop72.core P) (pkg.prop72.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((pkg.prop72.Ann.Hom (pkg.prop72.core P) (pkg.prop72.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 :=
  pkg.toPlacement.weightTwo_bound pkg.traceComparison i r

/-- Signed annular Hom Catalan rank in `(0, 0)` on `pkg` via `AnnularCocenterTraceWiring`. -/
theorem hom_finrank_Hdeg_zero {P Q : List Bool} (i : SignedCutIndex P Q) :
    Module.finrank k ((pkg.prop72.Ann.Hom (pkg.prop72.core P) (pkg.prop72.core Q)).Hdeg 0 0) =
      catalan i.pairs :=
  pkg.toPlacement.hom_finrank_Hdeg_zero pkg.traceComparison i

/-- Multi-track Catalan-product rank in `(0, 0)` on `pkg` via `AnnularCocenterTraceWiring`. -/
theorem trackTensor_finrank_Hdeg_zero (tracks : List SignedPowerExcision.SignedCutTrack) :
    Module.finrank k
        ((PlanarHom.trackTensor k
          (SignedPowerExcision.signedHomTracks pkg.toAnnularCoreGeometry tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.index.pairs).prod :=
  pkg.toPlacement.trackTensor_finrank_Hdeg_zero pkg.traceComparison tracks

/-- First-order moving-wire detection on `pkg.reconstruction`. -/
theorem detectsWireJet : Annular.DetectsWireJet pkg.reconstruction.nu.hom :=
  pkg.toPlacement.detectsWireJet

/-- All-order Artin moving-wire detection on `pkg.reconstruction`. -/
theorem detectsArtinWireJet {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    Gl2.Annular.DetectsArtinWireJet pkg.reconstruction.nu.hom N s hN :=
  pkg.toPlacement.detectsArtinWireJet hN hs

/-- First-order upper-jet curved one-port non-lifting obstruction on `pkg.reconstruction`. -/
theorem onePort_nonlifting_upperJet [Invertible (2 : k)] :
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental (Annular.wireResidue k).hom
      pkg.toPlacement.upperJetDisplacement :=
  pkg.toPlacement.onePort_nonlifting_upperJet

/-- First-order reflected-jet curved one-port non-lifting obstruction on `pkg.reconstruction`. -/
theorem onePort_nonlifting_reflectedJet [Invertible (2 : k)]
    (R : Annular.RadialWireComparison pkg.reconstruction) :
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental (Annular.wireResidue k).hom
      (pkg.toPlacement.reflectedJetDisplacement R) :=
  pkg.toPlacement.onePort_nonlifting_reflectedJet R

/-- All-order Artin upper-jet curved one-port non-lifting obstruction on `pkg.reconstruction`. -/
theorem onePort_nonlifting_artinUpperJet [Invertible (2 : k)] {N s : ℕ} (hN : 2 ≤ N)
    (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (pkg.toPlacement.artinUpperJetDisplacement N s) :=
  pkg.toPlacement.onePort_nonlifting_artinUpperJet hN hs

/-- All-order Artin reflected-jet curved one-port non-lifting obstruction on
`pkg.reconstruction`. -/
theorem onePort_nonlifting_reflectedArtinJet [Invertible (2 : k)]
    (R : Annular.RadialWireComparison pkg.reconstruction) {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (pkg.toPlacement.reflectedArtinJetDisplacement R N s) :=
  pkg.toPlacement.onePort_nonlifting_reflectedArtinJet R hN hs

/-- Unified degree-two character-lift vanishing witness for `pkg`: accepts direct vanishing,
`GradedRealizationCompat`, reduced `AnnularRadialComparison`, Karoubi-projected
`AnnularProjectedRadialComparison`, or bigraded shift isomorphisms. -/
inductive VanishingWitness : Type (max 1 u v) where
  /-- Direct proof of `CharacterLiftsVanish 2`. -/
  | direct (h : pkg.toPlacement.CharacterLiftsVanish 2)
  /-- Compatibility of `pkg.defect.L` with cohomological shift and rotation twist. -/
  | gradedRealization (G : Annular.GradedRealizationCompat pkg.defect)
  /-- Reduced radial foam comparison maps in degree two. -/
  | radialComparison (comp : ∀ q, Nonempty (AnnularRadialComparison pkg.toPlacement 2 q))
  /-- Karoubi-projected radial foam comparison maps in degree two. -/
  | projectedRadialComparison
      (comp : ∀ q, Nonempty (AnnularProjectedRadialComparison pkg.toPlacement 2 q))
  /-- Bigraded shift isomorphisms identifying degree-two character lifts with shifted units. -/
  | bidegShift
      (shifts : ∀ q : ℤ, Nonempty (pkg.defect.L.obj (pkg.defect.coordinates.vacuumLift 2 q) ≅
        pkg.prop72.Ann.bidegShiftedRepresentable (pkg.prop72.core []) (-(2 - 2 * q)) (-(2 * q))))

/-- Any `VanishingWitness` discharges `pkg.toPlacement.CharacterLiftsVanish 2`. -/
theorem VanishingWitness.characterLiftsVanish {pkg : AnnularHeartPackage.{u, v} k}
    (w : pkg.VanishingWitness) : pkg.toPlacement.CharacterLiftsVanish 2 := by
  cases w with
  | direct h => exact h
  | gradedRealization G =>
    exact pkg.toPlacement.characterLiftsVanish_of_gradedRealization G (by decide)
  | radialComparison comp =>
    exact pkg.toPlacement.characterLiftsVanish_of_radialComparison (by decide) comp
  | projectedRadialComparison comp =>
    exact pkg.toPlacement.characterLiftsVanish_of_projectedRadialComparison (by decide) comp
  | bidegShift shifts =>
    exact pkg.toPlacement.characterLiftsVanish_of_bidegShift (by decide) shifts

section CharacteristicZero

variable [CharZero k]

/-- Concrete `AnnularTheory k` assembled from `pkg` and a `VanishingWitness`. -/
def toAnnularTheory (w : pkg.VanishingWitness) : AnnularTheory k :=
  pkg.toPlacement.toAnnularTheory w.characterLiftsVanish

/-- Concrete `AnnularComparison pkg.disk.gl2 (pkg.toAnnularTheory w)` assembled from `pkg`. -/
def toAnnularComparison (w : pkg.VanishingWitness) :
    AnnularComparison pkg.disk.gl2 (pkg.toAnnularTheory w) :=
  pkg.toPlacement.toAnnularComparison w.characterLiftsVanish

/-- **Conditional C9 existence constructor**: given `pkg : AnnularHeartPackage k` and
`w : pkg.VanishingWitness`, produces
`∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A)`
via `AnnularComparisonPlacement.exists_comparison`. -/
theorem exists_comparison (w : pkg.VanishingWitness) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  AnnularComparisonPlacement.exists_comparison pkg.toPlacement w.characterLiftsVanish

/-- All-degree derived-sections comparison `RΓ(J, D) = End(1) = k` from `GradedRealizationCompat`.
-/
def vacuumSectionComparisonOfGradedRealization (G : Annular.GradedRealizationCompat pkg.defect) :
    Annular.VacuumSectionComparison pkg.defect :=
  pkg.toPlacement.vacuumSectionComparisonOfGradedRealization G

/-- Construct C9 from `pkg` and `GradedRealizationCompat pkg.defect`. -/
theorem exists_comparison_of_gradedRealization (G : Annular.GradedRealizationCompat pkg.defect) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  pkg.exists_comparison (.gradedRealization G)

/-- Construct C9 from `pkg` and reduced radial foam comparison maps `AnnularRadialComparison`. -/
theorem exists_comparison_of_radialComparison
    (comp : ∀ q, Nonempty (AnnularRadialComparison pkg.toPlacement 2 q)) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  pkg.exists_comparison (.radialComparison comp)

/-- Construct C9 from `pkg` and Karoubi-projected radial foam comparison maps
`AnnularProjectedRadialComparison`. -/
theorem exists_comparison_of_projectedRadialComparison
    (comp : ∀ q, Nonempty (AnnularProjectedRadialComparison pkg.toPlacement 2 q)) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  pkg.exists_comparison (.projectedRadialComparison comp)

/-- Construct C9 from `pkg` and a dg realization functor `F : DGFunctor C₀ pkg.prop72.Ann`
realizing the degree-two rotation-character lifts by derived induction. -/
theorem exists_comparison_of_dgAdjunction {C₀ : DGCat k}
    (F : DGFunctor C₀ pkg.prop72.Ann) {u₀ : C₀.Obj} (hu : F.obj u₀ = pkg.prop72.core [])
    (factor : ∀ q : ℤ, Nonempty (pkg.defect.L.obj (pkg.defect.coordinates.vacuumLift 2 q) ≅
      F.derivedInduceRight.obj
        (C₀.bidegShiftedRepresentable u₀ (-(2 - 2 * q)) (-(2 * q))))) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  pkg.toPlacement.exists_comparison_of_dgAdjunction F hu factor

/-- **Master unified C9 assembly theorem**: from `pkg` and any `VanishingWitness`, produces
`(G, A, C)` with `A.toAnnularCoreGeometry = pkg.toAnnularCoreGeometry` (discharged by
`Prop72AnnularPackage`), strict diagonal trace Catalan ranks and `δ = 0` concentration on `C`
(from `AnnularCocenterTraceWiring`), and first-order + all-order Artin moving-wire detection and
curved one-port non-lifting obstructions on `A.reconstruction` and `A.radialWire` (from
`MixedDefectWireJet` and `RadialWire`). -/
theorem exists_comparison_assembled (w : pkg.VanishingWitness) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k) (_C : AnnularComparison G.gl2 A),
      A.toAnnularCoreGeometry = pkg.toAnnularCoreGeometry ∧
      (∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
        coreWinding P = coreWinding Q →
        Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m ∧
        ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 → (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥) ∧
      Annular.DetectsWireJet A.reconstruction.nu.hom ∧
      (∀ {N s : ℕ} (hN : 1 ≤ N), 1 ≤ s →
        Gl2.Annular.DetectsArtinWireJet A.reconstruction.nu.hom N s hN) ∧
      (letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
       (∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s))) := by
  let : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  let A := pkg.toAnnularTheory w
  let C := pkg.toAnnularComparison w
  refine ⟨pkg.disk, A, C, rfl, ?_, A.detectsWireJet,
    fun hN hs => A.detectsArtinWireJet hN hs, ?_, ?_, fun hN hs => ⟨?_, ?_⟩⟩
  · intro P Q m hm hw
    exact ⟨C.hom_finrank_Hdeg_zero_of_traceComparison pkg.toPlacement.teeTranscendental
        pkg.traceComparison P Q m hm hw,
      fun hq hh => C.hom_Hdeg_eq_bot_of_traceComparison pkg.toPlacement.teeTranscendental
        pkg.traceComparison P Q m hm hw hq hh⟩
  · exact A.onePort_nonlifting_upperJet pkg.toPlacement.teeTranscendental
  · exact A.onePort_nonlifting_radialWire pkg.toPlacement.teeTranscendental
  · exact A.onePort_nonlifting_artinUpperJet pkg.toPlacement.teeTranscendental hN hs
  · exact A.onePort_nonlifting_artinRadialWire pkg.toPlacement.teeTranscendental hN hs

end CharacteristicZero

end PackageAssembly

end AnnularHeartPackage

end ExoticS4

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Standard
public import ExoticS4.Lib.ArcGroup.Reduction.Fixed
public import ExoticS4.Lib.ArcGroup.Reduction.Injective
public import ExoticS4.Lib.ArcGroup.Reduction.Hochschild
public import ExoticS4.Lib.ArcGroup.Reduction.Induced
public import ExoticS4.Lib.ArcGroup.Reduction.LinearlyReductive
public import ExoticS4.Lib.ArcGroup.Reduction.Shapiro
public import ExoticS4.Lib.ArcGroup.Reduction.Homogeneous
public import ExoticS4.Lib.ArcGroup.Reduction.SplitInduced
public import ExoticS4.Lib.ArcGroup.Reduction.CoordinateShear
public import ExoticS4.Lib.ArcGroup.Reduction.RegularShear
public import ExoticS4.Lib.ArcGroup.Reduction.RotationComparison

/-!
# Comodule Cohomology, Shapiro, and Shear Reduction Assembly

This pure-library assembly module unifies the 12 comodule-cohomology, Shapiro,
homogeneous/split-induced resolution, coordinate/regular shear, and finite rotation-comparison
leaves of `ExoticS4/Lib/ArcGroup/Reduction/` implementing the homological backbone of Paper X
Lemma 7.9 (lines 4830–4913):

1. **Standard Comodules, Fixed Points, Injective Comodules & Hochschild Acyclicity
   (`StandardFixedInjectiveHochschildPackage`)**: unifies `Standard`, `Fixed`, `Injective`, and
   `Hochschild`. Establishes explicit cochain-equivalence formulas and inverse coface/differential
   intertwining between `Cohomology.cochainComplex` and `hochschildComplex`, degree-zero cofree
   cohomology identification, transfer of acyclicity across comodule isomorphisms and split
   monomorphisms, injectivity and Hochschild acyclicity of cofree and standard resolution terms,
   homology identifications for arbitrary injective resolutions against both Hochschild models,
   and positive-degree acyclicity of fixed injective resolutions on injective coefficients.
2. **Induced Comodules, Linearly Reductive Vanishing & Shapiro's Lemma
   (`InducedLinearlyReductiveShapiroPackage`)**: unifies `Induced`, `LinearlyReductive`, and
   `Shapiro`. Proves categorical splitting of monomorphisms and short exact sequences over
   linearly reductive coalgebras, vanishing of positive Hochschild and cosimplicial
   cohomology for arbitrary and induced comodules over linearly reductive coalgebras, exactness
   and preservation of monomorphisms by
   corestriction, degree-zero and higher Shapiro homology equivalences for both Hochschild models,
   exactness transfer across cotensor induction, and exactness of the fixed-point functor on
   linearly reductive comodules.
3. **Homogeneous & Split-Induced Comodule Resolutions
   (`HomogeneousSplitInducedResolutionPackage`)**: unifies `Homogeneous` and `SplitInduced`.
   Establishes explicit homogeneous Amitsur differential formulas, homology comparisons of fixed
   homogeneous complexes with both Hochschild models, counit and algebraic identities for
   `SplitInduced.kernelProj`, fixed-point and Shapiro cohomology identifications for inflated
   kernel tensor products `(Corestrict f M) ⊗ A`, termwise Shapiro and acyclicity theorems for
   split-kernel homogeneous resolutions, and Step A cohomology reduction for general split
   commutative Hopf morphisms and arc groups.
4. **Coordinate Shear, Regular Shear & Finite Rotation Comparison
   (`CoordinateRegularShearRotationPackage` / `RegularShearPackage` /
   `FiniteRotationComparisonPackage`)**: unifies `CoordinateShear`, `RegularShear`, and
   `RotationComparison`. Proves additive closure and inverse equivariance of
   `IsEquivariantLinearMap`, explicit inverse evaluation formulas for `rightShearEquiv`,
   `revEquiv`, and `termShearEquiv`, unified equivariance of `termShearEquiv`, injectivity and
   positive Hochschild acyclicity of regular homogeneous terms, compatibility of the regular
   shear with augmentations and fixed complexes across all three models (homogeneous, standard,
   cosimplicial), exactness of the regular homogeneous complex without faithful flatness, and
   iterated/degree-zero/invariant-form eigenvalue theorems for finite jet-weight tangent
   Chevalley–Eilenberg cochains under loop rotation.
5. **Master Comodule Shapiro & Shear Reduction Unifying Assembly
   (`ComoduleShapiroShearReductionMaster` & `ArcGroupComoduleShapiroShearRotationMaster`)**:
   combines all 12 reduction modules into split-kernel and arc-group summary structures,
   reducing ambient rational cohomology to invariant kernel Hochschild cohomology, deducing
   ambient positive acyclicity from kernel acyclicity via exactness of linearly reductive fixed
   points, and instantiating these comparisons for `SL₂` and `PGL₂` over any characteristic-zero
   field.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArcGroup.Reduction.ComoduleShapiroShearReductionAssembly

open CategoryTheory CategoryTheory.Limits TauCeti WithConv
open ExoticS4.ArcGroup ExoticS4.ArcGroup.Unipotent ExoticS4.ArcGroup.Reduction
open ExoticS4.ArcGroup.Reduction.CoordinateShear
open scoped TensorProduct

/-! ## Section 1: Standard Comodules, Fixed Points, Injective Comodules & Hochschild Acyclicity -/

section StandardFixedInjectiveHochschild

/-! ### Part 1.1: Hochschild vs. cosimplicial cochains and cofree acyclicity -/

section HochschildComparison

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Bialgebra R H]

section CochainEquivEval

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- In degree zero, `cochainsEquiv` is the identity on `M`. -/
@[simp]
theorem cochainsEquiv_zero (x : M) :
    cochainsEquiv R H M 0 x = x :=
  rfl

/-- In positive degrees, `cochainsEquiv` acts factorwise on pure tensors. -/
@[simp]
theorem cochainsEquiv_succ_tmul (n : ℕ) (x : Comodule.Cohomology.cochains R H M n) (h : H) :
    cochainsEquiv R H M (n + 1) (x ⊗ₜ[R] h) =
      cochainsEquiv R H M n x ⊗ₜ[R] h :=
  rfl

/-- In degree zero, the inverse of `cochainsEquiv` is the identity on `M`. -/
@[simp]
theorem cochainsEquiv_symm_zero (x : M) :
    (cochainsEquiv R H M 0).symm x = x :=
  rfl

/-- In positive degrees, `(cochainsEquiv R H M (n + 1)).symm` acts factorwise on pure tensors. -/
@[simp]
theorem cochainsEquiv_symm_succ_tmul (n : ℕ) (x : Comodule.hochschildCochains R H M n) (h : H) :
    (cochainsEquiv R H M (n + 1)).symm (x ⊗ₜ[R] h) =
      (cochainsEquiv R H M n).symm x ⊗ₜ[R] h :=
  rfl

end CochainEquivEval

variable {M : Type v} [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M]

/-- The inverse cochain equivalence intertwines every cosimplicial coface with the cohomology
coface. -/
theorem cochainsEquiv_symm_coface (n : ℕ) (i : Fin (n + 2)) :
    (cochainsEquiv R H M (n + 1)).symm.toLinearMap ∘ₗ Comodule.hochschildCoface R H M n i =
      Comodule.Cohomology.coface R H M n i ∘ₗ (cochainsEquiv R H M n).symm.toLinearMap := by
  ext x
  apply (cochainsEquiv R H M (n + 1)).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (cochainsEquiv_coface R H M n i) ((cochainsEquiv R H M n).symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse cochain equivalence intertwines the cosimplicial Hochschild differential with
`Cohomology.d`. -/
theorem cochainsEquiv_symm_d (n : ℕ) :
    (cochainsEquiv R H M (n + 1)).symm.toLinearMap ∘ₗ Comodule.hochschildDifferential R H M n =
      Comodule.Cohomology.d R H M n ∘ₗ (cochainsEquiv R H M n).symm.toLinearMap := by
  ext x
  apply (cochainsEquiv R H M (n + 1)).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (cochainsEquiv_d R H M n) ((cochainsEquiv R H M n).symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Degree-`n` homology isomorphism between `Comodule.Cohomology.cohomology` and the homology of
Tau Ceti's cosimplicial `Comodule.hochschildComplex`. -/
def hochschildHomologyIso (n : ℕ) :
    Comodule.Cohomology.cohomology R H M n ≅ (Comodule.hochschildComplex R H M).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n).mapIso
    (hochschildIso R H M)

/-- Vanishing of `Comodule.Cohomology.cohomology` in degree `n` is equivalent to vanishing of
degree-`n` cosimplicial Hochschild homology. -/
theorem isZero_cohomology_iff_hochschildComplex (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology R H M n) ↔
      IsZero ((Comodule.hochschildComplex R H M).homology n) :=
  ⟨fun h => h.of_iso (hochschildHomologyIso (R := R) (H := H) (M := M) n).symm,
    fun h => h.of_iso (hochschildHomologyIso (R := R) (H := H) (M := M) n)⟩

/-- Exactness of `Comodule.Cohomology.cochainComplex` at degree `n` is equivalent to exactness of
`Comodule.hochschildComplex` at degree `n`. -/
theorem exactAt_cochainComplex_iff_hochschildComplex (n : ℕ) :
    (Comodule.Cohomology.cochainComplex R H M).ExactAt n ↔
      (Comodule.hochschildComplex R H M).ExactAt n :=
  ⟨fun h => h.of_iso (hochschildIso R H M), fun h => h.of_iso (hochschildIso R H M).symm⟩

/-- Acyclicity in degree `n` transfers across any isomorphism of comodules. -/
theorem isZero_cohomology_of_iso {N : Type v} [AddCommGroup N] [Module R N]
    [TauCeti.Comodule R H N]
    (e : ComoduleCat.of R H M ≅ ComoduleCat.of R H N) (n : ℕ)
    (hN : IsZero (Comodule.Cohomology.cohomology R H N n)) :
    IsZero (Comodule.Cohomology.cohomology R H M n) :=
  isZero_cohomology_of_retract R H e.hom e.inv e.hom_inv_id n hN

/-- Acyclicity in degree `n` transfers both ways across an isomorphism of comodules. -/
theorem isZero_cohomology_iff_of_iso {N : Type v} [AddCommGroup N] [Module R N]
    [TauCeti.Comodule R H N]
    (e : ComoduleCat.of R H M ≅ ComoduleCat.of R H N) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology R H M n) ↔
      IsZero (Comodule.Cohomology.cohomology R H N n) :=
  ⟨isZero_cohomology_of_iso e.symm n, isZero_cohomology_of_iso e n⟩

/-- Acyclicity in degree `n` passes to any split subcomodule in `ComoduleCat R H`. -/
theorem isZero_cohomology_of_splitMono {N : Type v} [AddCommGroup N] [Module R N]
    [TauCeti.Comodule R H N]
    (i : ComoduleCat.of R H M ⟶ ComoduleCat.of R H N) [IsSplitMono i] (n : ℕ)
    (hN : IsZero (Comodule.Cohomology.cohomology R H N n)) :
    IsZero (Comodule.Cohomology.cohomology R H M n) :=
  isZero_cohomology_of_retract R H i (retraction i) (IsSplitMono.id (f := i)) n hN

/-- Cofree coefficients yield a quasi-isomorphism from `cochainComplex R H (N ⊗ H)` to `N[0]`. -/
theorem quasiIso_cofreeHomotopyEquiv (N : Type v) [AddCommGroup N] [Module R N] :
    letI := Comodule.cofree R H N
    QuasiIso (cofreeHomotopyEquiv R H N).hom := by
  let _ := Comodule.cofree R H N
  exact Standard.quasiIso_of_homotopyEquiv (cofreeHomotopyEquiv R H N)

/-- Degree-zero Hochschild cohomology of a cofree comodule `N ⊗ H` is canonically isomorphic to
its cogenerator module `N`. -/
def cofreeCohomologyZeroIso (N : Type v) [AddCommGroup N] [Module R N] :
    letI := Comodule.cofree R H N
    Comodule.Cohomology.cohomology R H (N ⊗[R] H) 0 ≅ ModuleCat.of R N := by
  letI := Comodule.cofree R H N
  exact (Standard.homologyIsoOfHomotopyEquiv (cofreeHomotopyEquiv R H N) 0).trans
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (ModuleCat.of R N))

/-- Positive cosimplicial Hochschild homology of a cofree comodule vanishes. -/
theorem isZero_hochschildComplex_cofree (N : Type v) [AddCommGroup N] [Module R N] (n : ℕ) :
    letI := Comodule.cofree R H N
    IsZero ((Comodule.hochschildComplex R H (N ⊗[R] H)).homology (n + 1)) := by
  let _ := Comodule.cofree R H N
  exact (isZero_cohomology_iff_hochschildComplex (R := R) (H := H) (M := N ⊗[R] H) (n + 1)).mp
    (isZero_cohomology_cofree R H N n)

end HochschildComparison

/-! ### Part 1.2: Injective comodules, standard cofree resolution, and fixed complexes -/

section InjectiveAndStandard

universe u

variable {R : Type u} [CommRing R] {H : Type u} [Ring H] [Bialgebra R H]

/-- Every injective comodule has an exact Hochschild cochain complex in every positive degree. -/
theorem exactAt_cochainComplex_of_injective (M : ComoduleCat.{u, u, u} R H) [Injective M]
    (n : ℕ) :
    (Comodule.Cohomology.cochainComplex R H M).ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).mpr
    (isZero_cohomology_of_injective R H M n)

/-- Every injective comodule has vanishing positive cosimplicial Hochschild homology. -/
theorem isZero_hochschildComplex_of_injective (M : ComoduleCat.{u, u, u} R H) [Injective M]
    (n : ℕ) :
    IsZero ((Comodule.hochschildComplex R H M).homology (n + 1)) :=
  (isZero_cohomology_iff_hochschildComplex (R := R) (H := H) (M := M) (n + 1)).mp
    (isZero_cohomology_of_injective R H M n)

/-- Any comodule isomorphic to an injective comodule has vanishing positive Hochschild
cohomology. -/
theorem isZero_cohomology_of_iso_injective {M N : ComoduleCat.{u, u, u} R H}
    [Injective N] (e : M ≅ N) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology R H M (n + 1)) := by
  have _ : Injective M := Injective.of_iso e.symm inferInstance
  exact isZero_cohomology_of_injective R H M n

variable {k : Type u} [Field k] {C : Type u} [Ring C] [Bialgebra k C]

/-- Over a field, every cofree comodule `ComoduleCat.cofree k C N` is injective. -/
theorem injective_cofree (N : ModuleCat.{u} k) :
    Injective (ComoduleCat.cofree k C N) :=
  letI := Standard.moduleCat_injective k N
  Injective.injective_of_adjoint (ComoduleCat.cofreeAdjunction.{u, u, u} k C) N

/-- Every term of the standard cofree resolution has vanishing positive Hochschild cohomology. -/
theorem isZero_cohomology_standard_term (M : Type u) [AddCommGroup M] [Module k M] (n m : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k C (Standard.term k C M n) (m + 1)) :=
  isZero_cohomology_of_injective k C (Standard.term k C M n) m

/-- Every term of the standard cofree resolution has an exact Hochschild complex in positive
degrees. -/
theorem exactAt_cochainComplex_standard_term (M : Type u) [AddCommGroup M] [Module k M]
    (n m : ℕ) :
    (Comodule.Cohomology.cochainComplex k C (Standard.term k C M n)).ExactAt (m + 1) :=
  exactAt_cochainComplex_of_injective (Standard.term k C M n) m

/-- Inverse evaluation formula for `Standard.fixedTermEquiv`. -/
@[simp]
theorem fixedTermEquiv_symm_val (M : Type u) [AddCommGroup M] [Module k M]
    (n : ℕ) (x : Comodule.Cohomology.cochains k C M n) :
    ((Standard.fixedTermEquiv k C M n).symm x).val = x ⊗ₜ[k] (1 : C) :=
  rfl

/-- Any two injective resolutions of `M` have isomorphic fixed-complex homology in every degree. -/
def fixedResolutionHomologyIso {M : ComoduleCat.{u, u, u} k C}
    (I J : InjectiveResolution M) (n : ℕ) :
    (fixedComplex k C I.cocomplex).homology n ≅ (fixedComplex k C J.cocomplex).homology n :=
  Standard.homologyIsoOfHomotopyEquiv (fixedResolutionHomotopyEquiv k C I J) n

/-- The forward chain map comparing fixed complexes of two injective resolutions is a
quasi-isomorphism. -/
theorem fixedResolutionHomotopyEquiv_quasiIso {M : ComoduleCat.{u, u, u} k C}
    (I J : InjectiveResolution M) :
    QuasiIso (fixedResolutionHomotopyEquiv k C I J).hom :=
  Standard.quasiIso_of_homotopyEquiv (fixedResolutionHomotopyEquiv k C I J)

/-- The forward comparison map from the fixed complex of any injective resolution of `M` to
`Comodule.Cohomology.cochainComplex k C M` is a quasi-isomorphism. -/
theorem fixedResolutionHochschild_quasiIso (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] (I : InjectiveResolution (ComoduleCat.of k C M)) :
    QuasiIso (Standard.fixedResolutionHochschildHomotopyEquiv k C M I).hom :=
  Standard.quasiIso_of_homotopyEquiv (Standard.fixedResolutionHochschildHomotopyEquiv k C M I)

/-- Degree-`n` homology of the fixed complex of any injective resolution of `M` computes
`Comodule.Cohomology.cohomology k C M n`. -/
def fixedResolutionCohomologyIso (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] (I : InjectiveResolution (ComoduleCat.of k C M)) (n : ℕ) :
    (fixedComplex k C I.cocomplex).homology n ≅ Comodule.Cohomology.cohomology k C M n :=
  Standard.homologyIsoOfHomotopyEquiv (Standard.fixedResolutionHochschildHomotopyEquiv k C M I) n

/-- Degree-`n` homology of the fixed complex of any injective resolution of `M` also computes the
cosimplicial Hochschild homology of `M`. -/
def fixedResolutionCosimplicialIso (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] (I : InjectiveResolution (ComoduleCat.of k C M)) (n : ℕ) :
    (fixedComplex k C I.cocomplex).homology n ≅ (Comodule.hochschildComplex k C M).homology n :=
  (fixedResolutionCohomologyIso (k := k) (C := C) M I n).trans
    (hochschildHomologyIso (R := k) (H := C) (M := M) n)

/-- For an injective comodule `M`, the fixed complex of any injective resolution of `M` has
vanishing homology in every positive degree. -/
theorem isZero_fixedResolution_pos_homology_of_injective (M : ComoduleCat.{u, u, u} k C)
    [Injective M] (I : InjectiveResolution M) (n : ℕ) :
    IsZero ((fixedComplex k C I.cocomplex).homology (n + 1)) :=
  (isZero_cohomology_of_injective k C M n).of_iso
    (fixedResolutionCohomologyIso (k := k) (C := C) M I (n + 1))

/-- For an injective comodule `M`, the fixed complex of any injective resolution of `M` is exact
in every positive degree. -/
theorem exactAt_fixedResolution_of_injective (M : ComoduleCat.{u, u, u} k C)
    [Injective M] (I : InjectiveResolution M) (n : ℕ) :
    (fixedComplex k C I.cocomplex).ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).mpr
    (isZero_fixedResolution_pos_homology_of_injective M I n)

/-- The standard cofree complex has vanishing positive homology in `ComoduleCat k C`. -/
theorem isZero_standard_complex_pos_homology (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] (n : ℕ) :
    IsZero ((Standard.complex k C M).homology (n + 1)) :=
  (Standard.exactAt_succ k C M n).isZero_homology

/-- The zeroth augmentation map `Standard.augLinear k C M 0` is injective. -/
theorem injective_augLinear_zero (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] :
    Function.Injective (Standard.augLinear k C M 0) := by
  intro x y h
  have hx := LinearMap.congr_fun (Standard.cofreeCounit_comp_augLinear_zero k C M) x
  have hy := LinearMap.congr_fun (Standard.cofreeCounit_comp_augLinear_zero k C M) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  exact hx.symm.trans ((congrArg (Comodule.cofreeCounit k C M) h).trans hy)

/-- Fixed-complex homology of the standard cofree resolution matches `Cohomology.cohomology`
directly through `Standard.fixedComplexIso`. -/
def standardFixedCohomologyIso (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] (n : ℕ) :
    (fixedComplex k C (Standard.complex k C M)).homology n ≅
      Comodule.Cohomology.cohomology k C M n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (Standard.fixedComplexIso k C M)

/-- Composing `Standard.fixedComplexIso` with `hochschildIso` identifies the fixed standard
cofree resolution directly with the cosimplicial Hochschild complex. -/
def standardFixedComplexIsoHochschild (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k C M] :
    fixedComplex k C (Standard.complex k C M) ≅ Comodule.hochschildComplex k C M :=
  (Standard.fixedComplexIso k C M).trans (hochschildIso k C M)

end InjectiveAndStandard

/-! ### Part 1.3: Bundled Section 1 package -/

/-- Unified package combining the standard cofree injective resolution (`Standard`), the additive
fixed-point functor (`Fixed`), injective acyclicity (`Injective`), and the cosimplicial
Hochschild comparison (`Hochschild`) for a comodule `M` over a bialgebra `H` over a field `k`. -/
structure StandardFixedInjectiveHochschildPackage (k : Type u) [Field k]
    (H : Type u) [Ring H] [Bialgebra k H]
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] where
  /-- Standard cofree injective resolution of `M` in `ComoduleCat k H`. -/
  standardResolution : InjectiveResolution (ComoduleCat.of k H M)
  /-- Every term of the standard cofree resolution is injective. -/
  standardTermInjective : ∀ n, Injective (standardResolution.cocomplex.X n)
  /-- Every term of the standard cofree resolution is Hochschild acyclic in positive degrees. -/
  standardTermPosAcyclic : ∀ n m,
    IsZero (Comodule.Cohomology.cohomology k H (standardResolution.cocomplex.X n) (m + 1))
  /-- Isomorphism between the fixed standard cofree complex and `Cohomology.cochainComplex`. -/
  fixedStandardIso :
    fixedComplex k H standardResolution.cocomplex ≅ Comodule.Cohomology.cochainComplex k H M
  /-- Isomorphism between `Cohomology.cochainComplex` and the cosimplicial `hochschildComplex`. -/
  hochschildComparisonIso :
    Comodule.Cohomology.cochainComplex k H M ≅ Comodule.hochschildComplex k H M
  /-- Homotopy equivalence from the fixed complex of any injective resolution of `M` to
  `Cohomology.cochainComplex k H M`. -/
  anyResolutionToHochschild :
    ∀ I : InjectiveResolution (ComoduleCat.of k H M),
      HomotopyEquiv (fixedComplex k H I.cocomplex) (Comodule.Cohomology.cochainComplex k H M)

namespace StandardFixedInjectiveHochschildPackage

universe u

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Bialgebra k H]
variable {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- Canonical constructor of `StandardFixedInjectiveHochschildPackage` for any `H`-comodule `M`
over a field `k`. -/
def canonical (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] :
    StandardFixedInjectiveHochschildPackage k H M where
  standardResolution := Standard.injectiveResolution k H M
  standardTermInjective := Standard.term_injective k H M
  standardTermPosAcyclic := isZero_cohomology_standard_term (k := k) (C := H) M
  fixedStandardIso := Standard.fixedComplexIso k H M
  hochschildComparisonIso := hochschildIso k H M
  anyResolutionToHochschild := Standard.fixedResolutionHochschildHomotopyEquiv k H M

/-- Combined isomorphism from the fixed standard cofree complex directly to the cosimplicial
Hochschild complex. -/
def fixedStandardToCosimplicial (P : StandardFixedInjectiveHochschildPackage k H M) :
    fixedComplex k H P.standardResolution.cocomplex ≅ Comodule.hochschildComplex k H M :=
  P.fixedStandardIso.trans P.hochschildComparisonIso

/-- Degree-`n` homology isomorphism from the fixed complex of any injective resolution `I` to
`Comodule.Cohomology.cohomology k H M n`. -/
def resolutionCohomologyIso (P : StandardFixedInjectiveHochschildPackage k H M)
    (I : InjectiveResolution (ComoduleCat.of k H M)) (n : ℕ) :
    (fixedComplex k H I.cocomplex).homology n ≅ Comodule.Cohomology.cohomology k H M n :=
  Standard.homologyIsoOfHomotopyEquiv (P.anyResolutionToHochschild I) n

/-- Degree-`n` homology isomorphism from the fixed complex of any injective resolution `I` to
the cosimplicial Hochschild homology of `M`. -/
def resolutionCosimplicialIso (P : StandardFixedInjectiveHochschildPackage k H M)
    (I : InjectiveResolution (ComoduleCat.of k H M)) (n : ℕ) :
    (fixedComplex k H I.cocomplex).homology n ≅ (Comodule.hochschildComplex k H M).homology n :=
  (P.resolutionCohomologyIso I n).trans
    ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      P.hochschildComparisonIso)

/-- Positive-degree cohomology vanishes in both Hochschild models and for every fixed injective
resolution whenever `M` is injective. -/
theorem pos_acyclicity_of_injective (P : StandardFixedInjectiveHochschildPackage k H M)
    [Injective (ComoduleCat.of k H M)]
    (I : InjectiveResolution (ComoduleCat.of k H M)) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k H M (n + 1)) ∧
      IsZero ((Comodule.hochschildComplex k H M).homology (n + 1)) ∧
      IsZero ((fixedComplex k H I.cocomplex).homology (n + 1)) := by
  have h3 : IsZero ((fixedComplex k H I.cocomplex).homology (n + 1)) :=
    isZero_fixedResolution_pos_homology_of_injective (ComoduleCat.of k H M) I n
  have h1 : IsZero (Comodule.Cohomology.cohomology k H M (n + 1)) :=
    h3.of_iso (P.resolutionCohomologyIso I (n + 1)).symm
  have h2 : IsZero ((Comodule.hochschildComplex k H M).homology (n + 1)) :=
    h1.of_iso ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ)
      (n + 1)).mapIso P.hochschildComparisonIso).symm
  exact ⟨h1, h2, h3⟩

/-- If `M` is a retract of an injective comodule `N`, then `M` has vanishing positive cohomology
in both Hochschild models. -/
theorem pos_acyclicity_of_retract_injective (P : StandardFixedInjectiveHochschildPackage k H M)
    {N : ComoduleCat.{u, u, u} k H} [Injective N]
    (i : Comodule.Hom k H M N) (r : Comodule.Hom k H N M)
    (h : r.comp i = Comodule.Hom.id k H M) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k H M (n + 1)) ∧
      IsZero ((Comodule.hochschildComplex k H M).homology (n + 1)) := by
  have h1 : IsZero (Comodule.Cohomology.cohomology k H M (n + 1)) :=
    isZero_cohomology_of_retract k H i r h (n + 1) (isZero_cohomology_of_injective k H N n)
  have h2 : IsZero ((Comodule.hochschildComplex k H M).homology (n + 1)) :=
    h1.of_iso ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ)
      (n + 1)).mapIso P.hochschildComparisonIso).symm
  exact ⟨h1, h2⟩

end StandardFixedInjectiveHochschildPackage

end StandardFixedInjectiveHochschild

/-! ## Section 2: Induced Comodules, Linearly Reductive Vanishing & Shapiro's Lemma -/

section InducedLinearlyReductiveShapiro

/-! ### Part 2.1: Linearly reductive splitting, injectivity, and induced acyclicity -/

section LinearlyReductiveAndInduced

universe u

variable {k : Type u} [Field k] {C D : Type u}
  [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]

/-- Every monomorphism into a completely reducible comodule in `ComoduleCat k D` splits. -/
theorem splitMono_of_completelyReducible {X Y : ComoduleCat.{u, u, u} k D}
    (f : X ⟶ Y) [Mono f] (hY : Comodule.IsCompletelyReducible k D Y) :
    IsSplitMono f := by
  have hfi : Function.Injective (f : Comodule.Hom k D X Y) :=
    (ModuleCat.mono_iff_injective ((forget₂ (ComoduleCat k D) (ModuleCat k)).map f)).mp
      inferInstance
  obtain ⟨r, hr⟩ := exists_retraction_of_completelyReducible (f : Comodule.Hom k D X Y) hfi hY
  exact ⟨⟨{ retraction := r, id := hr }⟩⟩

/-- Every monomorphism in `ComoduleCat k D` splits when `D` is linearly reductive. -/
theorem splitMono_of_linearlyReductive (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    {X Y : ComoduleCat.{u, u, u} k D} (f : X ⟶ Y) [Mono f] :
    IsSplitMono f :=
  splitMono_of_completelyReducible f (hD.isCompletelyReducible_same_universe k Y)

/-- Every comodule over a linearly reductive bialgebra has vanishing positive Hochschild
cohomology. -/
theorem isZero_cohomology_of_linearlyReductive (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k D M (n + 1)) := by
  let _ := injective_of_linearlyReductive hD M
  exact isZero_cohomology_of_injective k D M n

/-- Every comodule over a linearly reductive bialgebra has vanishing positive cosimplicial
Hochschild homology. -/
theorem isZero_hochschildComplex_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    IsZero ((Comodule.hochschildComplex k D M).homology (n + 1)) :=
  (isZero_cohomology_iff_hochschildComplex (R := k) (H := D) (M := M) (n + 1)).mp
    (isZero_cohomology_of_linearlyReductive hD M n)

/-- Every comodule over a linearly reductive bialgebra has an exact Hochschild complex in every
positive degree. -/
theorem exactAt_cochainComplex_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    (Comodule.Cohomology.cochainComplex k D M).ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).mpr
    (isZero_cohomology_of_linearlyReductive hD M n)

/-- Cotensor induction from a linearly reductive bialgebra produces injective comodules for all
coefficients. -/
theorem injective_induced_of_linearlyReductive (f : C →ₗc[k] D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) :
    Injective ((ComoduleCat.inducedFunctor f).obj M) := by
  let _ := injective_of_linearlyReductive hD M
  exact injective_induced f M

/-- The Hochschild complex of an induced injective comodule is exact in every positive degree. -/
theorem exactAt_cochainComplex_induced_of_injective (f : C →ₗc[k] D)
    (M : ComoduleCat.{u, u, u} k D) [Injective M] (n : ℕ) :
    (Comodule.Cohomology.cochainComplex k C ((ComoduleCat.inducedFunctor f).obj M)).ExactAt
      (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).mpr
    (isZero_cohomology_induced_of_injective f M n)

/-- The Hochschild complex of any comodule induced from a linearly reductive bialgebra is exact
in every positive degree. -/
theorem exactAt_cochainComplex_induced_of_linearlyReductive (f : C →ₗc[k] D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    (Comodule.Cohomology.cochainComplex k C ((ComoduleCat.inducedFunctor f).obj M)).ExactAt
      (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).mpr
    (isZero_cohomology_induced_of_linearlyReductive f hD M n)

/-- Positive cosimplicial Hochschild homology vanishes for any comodule induced from a linearly
reductive bialgebra. -/
theorem isZero_hochschildComplex_induced_of_linearlyReductive (f : C →ₗc[k] D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    IsZero ((Comodule.hochschildComplex k C
      ((ComoduleCat.inducedFunctor f).obj M)).homology (n + 1)) :=
  (isZero_cohomology_iff_hochschildComplex (R := k) (H := C)
    (M := (ComoduleCat.inducedFunctor f).obj M) (n + 1)).mp
    (isZero_cohomology_induced_of_linearlyReductive f hD M n)

/-- Inducing any term of `Standard.complex k D M` yields an injective `C`-comodule with
vanishing positive Hochschild cohomology. -/
theorem injective_and_acyclic_induced_standard_term (f : C →ₗc[k] D)
    (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    Injective ((ComoduleCat.inducedFunctor f).obj (Standard.term k D M n)) ∧
      ∀ m, IsZero (Comodule.Cohomology.cohomology k C
        ((ComoduleCat.inducedFunctor f).obj (Standard.term k D M n)) (m + 1)) :=
  ⟨injective_induced f (Standard.term k D M n),
    fun m => isZero_cohomology_induced_of_injective f (Standard.term k D M n) m⟩

/-- Over a field, corestriction along a coalgebra morphism preserves and reflects monomorphisms. -/
theorem corestrict_mono_iff (f : C →ₗc[k] D) {X Y : ComoduleCat.{u, u, u} k C} (g : X ⟶ Y) :
    Mono ((ComoduleCat.corestrict.{u, u, u, u} f).map g) ↔ Mono g := by
  constructor
  · intro hg
    apply ConcreteCategory.mono_of_injective
    have hinj : Function.Injective
        ((forget₂ (ComoduleCat k D) (ModuleCat k)).map
          ((ComoduleCat.corestrict.{u, u, u, u} f).map g)).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact hinj
  · intro hg
    exact (ComoduleCat.corestrict.{u, u, u, u} f).map_mono g

/-- The fixed-point functor `fixedFunctor k D` preserves homology whenever `D` is linearly
reductive. -/
theorem fixedFunctor_preservesHomology_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    (fixedFunctor k D).PreservesHomology :=
  preservesHomology_of_linearlyReductive hD (fixedFunctor k D)

/-- For a linearly reductive bialgebra `D`, taking fixed points commutes with taking homology of
any cochain complex of `D`-comodules. -/
def fixedComplexHomologyIsoOfLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (K : CochainComplex (ComoduleCat.{u, u, u} k D) ℕ) (n : ℕ) :
    (fixedComplex k D K).homology n ≅ (fixedFunctor k D).obj (K.homology n) := by
  letI := fixedFunctor_preservesHomology_of_linearlyReductive hD
  exact ((K.sc n).mapHomologyIso (fixedFunctor k D))

/-- For a linearly reductive bialgebra `D`, exactness of a comodule cochain complex `K` at degree
`n` implies exactness of its fixed complex `fixedComplex k D K` at degree `n`. -/
theorem exactAt_fixedComplex_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (K : CochainComplex (ComoduleCat.{u, u, u} k D) ℕ) (n : ℕ) (hK : K.ExactAt n) :
    (fixedComplex k D K).ExactAt n := by
  let _ := fixedFunctor_preservesHomology_of_linearlyReductive hD
  exact hK.map (fixedFunctor k D)

/-- For a linearly reductive bialgebra `D`, vanishing of `K.homology n` implies vanishing of
`(fixedComplex k D K).homology n`. -/
theorem isZero_fixedComplex_homology_of_isZero
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (K : CochainComplex (ComoduleCat.{u, u, u} k D) ℕ) (n : ℕ)
    (hK : IsZero (K.homology n)) :
    IsZero ((fixedComplex k D K).homology n) :=
  ((fixedFunctor k D).map_isZero hK).of_iso
    (fixedComplexHomologyIsoOfLinearlyReductive hD K n)

end LinearlyReductiveAndInduced

/-! ### Part 2.2: Degree-zero and higher Shapiro's lemma -/

section ShapiroBridges

universe u

variable {k : Type u} [Field k] {C D : Type u}
  [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]
  (f : C →ₗc[k] D) (hf : f 1 = 1)

include hf

/-- Explicit evaluation of `(inducedFixedEquiv f hf M).symm` as constant tensor `x ⊗ 1`. -/
@[simp]
theorem inducedFixedEquiv_symm_val (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M]
    (x : Comodule.fixedSubcomodule k D M) :
    (((inducedFixedEquiv f hf M).symm x).val : M ⊗[k] C) = x.val ⊗ₜ[k] (1 : C) :=
  rfl

/-- Applying `inducedFixedEval` after `inducedFixedLift` is the identity on `D`-fixed vectors. -/
theorem inducedFixedEval_comp_lift (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M] :
    inducedFixedEval f hf M ∘ₗ inducedFixedLift f hf M = LinearMap.id :=
  LinearMap.ext (inducedFixedEquiv f hf M).apply_symm_apply

/-- Applying `inducedFixedLift` after `inducedFixedEval` is the identity on `C`-fixed vectors of
the induced comodule. -/
theorem inducedFixedLift_comp_eval (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M] :
    inducedFixedLift f hf M ∘ₗ inducedFixedEval f hf M = LinearMap.id :=
  LinearMap.ext (inducedFixedEquiv f hf M).symm_apply_apply

/-- Homology isomorphism between the fixed complex of an induced cochain complex and the fixed
complex of the original cochain complex (given `hf : f 1 = 1`, without requiring exactness of
induction). -/
def inducedFixedComplexHomologyIso (L : CochainComplex (ComoduleCat.{u, u, u} k D) ℕ) (n : ℕ) :
    (fixedComplex k C (((ComoduleCat.inducedFunctor f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj L)).homology n ≅ (fixedComplex k D L).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (inducedFixedComplexIso f hf L)

section ExactInductionBridges

variable [(ComoduleCat.inducedFunctor.{u, u, u, u} f).PreservesHomology]

/-- Under exact induction, fixed complexes of arbitrary injective resolutions of `Ind_f N` and
`N` have isomorphic homology in every degree. -/
def shapiroResolutionHomologyIso (N : ComoduleCat.{u, u, u} k D)
    (I : InjectiveResolution N)
    (J : InjectiveResolution ((ComoduleCat.inducedFunctor f).obj N)) (n : ℕ) :
    (fixedComplex k C J.cocomplex).homology n ≅ (fixedComplex k D I.cocomplex).homology n :=
  Standard.homologyIsoOfHomotopyEquiv (shapiroResolutionHomotopyEquiv f hf N I J) n

/-- Under exact induction, Shapiro's lemma also identifies cosimplicial Hochschild homology. -/
def shapiroCosimplicialIso (N : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    (Comodule.hochschildComplex k C ((ComoduleCat.inducedFunctor f).obj N)).homology n ≅
      (Comodule.hochschildComplex k D N).homology n :=
  (hochschildHomologyIso (R := k) (H := C)
    (M := (ComoduleCat.inducedFunctor f).obj N) n).symm.trans
    ((shapiroCohomologyIso f hf N n).trans
      (hochschildHomologyIso (R := k) (H := D) (M := N) n))

/-- Under exact induction, vanishing of `Hⁿ(C, Ind_f N)` is equivalent to vanishing of
`Hⁿ(D, N)`. -/
theorem shapiro_isZero_cohomology_iff (N : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k C ((ComoduleCat.inducedFunctor f).obj N) n) ↔
      IsZero (Comodule.Cohomology.cohomology k D N n) :=
  ⟨fun h => h.of_iso (shapiroCohomologyIso f hf N n).symm,
    fun h => h.of_iso (shapiroCohomologyIso f hf N n)⟩

/-- Under exact induction, exactness of the Hochschild complex of `Ind_f N` at degree `n` is
equivalent to exactness of the Hochschild complex of `N` at degree `n`. -/
theorem shapiro_exactAt_iff (N : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    (Comodule.Cohomology.cochainComplex k C ((ComoduleCat.inducedFunctor f).obj N)).ExactAt n ↔
      (Comodule.Cohomology.cochainComplex k D N).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff_isZero_homology]
  exact shapiro_isZero_cohomology_iff f hf N n

end ExactInductionBridges

section LinearlyReductiveShapiroBridges

omit hf in
/-- Given `hD : Coalgebra.IsLinearlyReductive k D`, cotensor induction transports any injective
resolution of `N` to an injective resolution of `Ind_f N`. -/
def inducedInjectiveResolutionOfLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (N : ComoduleCat.{u, u, u} k D)
    (I : InjectiveResolution N) :
    InjectiveResolution ((ComoduleCat.inducedFunctor f).obj N) :=
  letI := inducedFunctor_preservesHomology_of_linearlyReductive f hD
  inducedInjectiveResolution f N I

/-- The forward chain map of `shapiroCochainHomotopyEquivOfLinearlyReductive` is a
quasi-isomorphism. -/
theorem shapiroCochain_quasiIso_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (N : ComoduleCat.{u, u, u} k D) :
    QuasiIso (shapiroCochainHomotopyEquivOfLinearlyReductive f hf hD N).hom :=
  Standard.quasiIso_of_homotopyEquiv (shapiroCochainHomotopyEquivOfLinearlyReductive f hf hD N)

/-- Shapiro isomorphism on cosimplicial Hochschild homology, given `hf : f 1 = 1` and a linearly
reductive bialgebra `D`. -/
def shapiroCosimplicialIsoOfLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (N : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    (Comodule.hochschildComplex k C ((ComoduleCat.inducedFunctor f).obj N)).homology n ≅
      (Comodule.hochschildComplex k D N).homology n :=
  letI := inducedFunctor_preservesHomology_of_linearlyReductive f hD
  shapiroCosimplicialIso f hf N n

/-- Shapiro vanishing equivalence on Hochschild cohomology, given `hf : f 1 = 1` and a linearly
reductive bialgebra `D`. -/
theorem shapiro_isZero_cohomology_iff_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (N : ComoduleCat.{u, u, u} k D)
    (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k C ((ComoduleCat.inducedFunctor f).obj N) n) ↔
      IsZero (Comodule.Cohomology.cohomology k D N n) := by
  let _ := inducedFunctor_preservesHomology_of_linearlyReductive f hD
  exact shapiro_isZero_cohomology_iff f hf N n

omit hf in
/-- Retracts of comodules induced from a linearly reductive bialgebra have vanishing positive
Hochschild cohomology. -/
theorem isZero_cohomology_of_retract_induced_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    {M : ComoduleCat.{u, u, u} k C} {N : ComoduleCat.{u, u, u} k D}
    (i : Comodule.Hom k C M ((ComoduleCat.inducedFunctor f).obj N))
    (r : Comodule.Hom k C ((ComoduleCat.inducedFunctor f).obj N) M)
    (h : r.comp i = Comodule.Hom.id k C M) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k C M (n + 1)) :=
  isZero_cohomology_of_retract k C i r h (n + 1)
    (isZero_cohomology_induced_of_linearlyReductive f hD N n)

end LinearlyReductiveShapiroBridges

end ShapiroBridges

/-! ### Part 2.3: Bundled Section 2 package -/

/-- Unified package combining cotensor induction (`Induced`), linearly reductive splitting and
acyclicity (`LinearlyReductive`), and Shapiro's lemma (`Shapiro`) for a unit-preserving coalgebra
morphism `f : C →ₗc[k] D` into a linearly reductive bialgebra `D`. -/
structure InducedLinearlyReductiveShapiroPackage {k : Type u} [Field k]
    {C D : Type u} [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]
    (f : C →ₗc[k] D) (hf : f 1 = 1) (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) where
  /-- Cotensor induction preserves homology. -/
  inducedPreservesHomology : (ComoduleCat.inducedFunctor.{u, u, u, u} f).PreservesHomology
  /-- The fixed-point functor on `D`-comodules preserves homology. -/
  fixedPreservesHomology : (fixedFunctor k D).PreservesHomology
  /-- Every `D`-comodule induces an injective `C`-comodule. -/
  inducedInjective : ∀ N : ComoduleCat.{u, u, u} k D,
    Injective ((ComoduleCat.inducedFunctor f).obj N)
  /-- Positive Hochschild cohomology vanishes on every induced `C`-comodule. -/
  inducedPosAcyclic : ∀ (N : ComoduleCat.{u, u, u} k D) (n : ℕ),
    IsZero (Comodule.Cohomology.cohomology k C ((ComoduleCat.inducedFunctor f).obj N) (n + 1))
  /-- Natural isomorphism `Ind_f ⋙ (-)^C ≅ (-)^D`. -/
  fixedNatIso : ComoduleCat.inducedFunctor f ⋙ fixedFunctor k C ≅ fixedFunctor k D
  /-- Shapiro homotopy equivalence on Hochschild cochain complexes (given `hf` and `hD`). -/
  cochainHomotopyEquiv : ∀ N : ComoduleCat.{u, u, u} k D,
    HomotopyEquiv
      (Comodule.Cohomology.cochainComplex k C ((ComoduleCat.inducedFunctor f).obj N))
      (Comodule.Cohomology.cochainComplex k D N)
  /-- Shapiro isomorphism on Hochschild cohomology in every degree (given `hf` and `hD`). -/
  cohomologyIso : ∀ (N : ComoduleCat.{u, u, u} k D) (n : ℕ),
    Comodule.Cohomology.cohomology k C ((ComoduleCat.inducedFunctor f).obj N) n ≅
      Comodule.Cohomology.cohomology k D N n

namespace InducedLinearlyReductiveShapiroPackage

universe u

variable {k : Type u} [Field k] {C D : Type u}
  [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]
  {f : C →ₗc[k] D} {hf : f 1 = 1} {hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D}

/-- Canonical constructor of `InducedLinearlyReductiveShapiroPackage`, given `hf : f 1 = 1` and
`hD : Coalgebra.IsLinearlyReductive k D`. -/
def canonical (f : C →ₗc[k] D) (hf : f 1 = 1)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    InducedLinearlyReductiveShapiroPackage f hf hD where
  inducedPreservesHomology := inducedFunctor_preservesHomology_of_linearlyReductive f hD
  fixedPreservesHomology := fixedFunctor_preservesHomology_of_linearlyReductive hD
  inducedInjective := injective_induced_of_linearlyReductive f hD
  inducedPosAcyclic := isZero_cohomology_induced_of_linearlyReductive f hD
  fixedNatIso := inducedFixedIso f hf
  cochainHomotopyEquiv := shapiroCochainHomotopyEquivOfLinearlyReductive f hf hD
  cohomologyIso := shapiroCohomologyIsoOfLinearlyReductive f hf hD

/-- Degree-`n` cohomology of any `C`-comodule isomorphic to `Ind_f N` is isomorphic to
`Hⁿ(D, N)`. -/
def cohomologyIsoOfInducedIso (P : InducedLinearlyReductiveShapiroPackage f hf hD)
    {M : ComoduleCat.{u, u, u} k C} {N : ComoduleCat.{u, u, u} k D}
    (e : M ≅ (ComoduleCat.inducedFunctor f).obj N) (n : ℕ) :
    Comodule.Cohomology.cohomology k C M n ≅ Comodule.Cohomology.cohomology k D N n :=
  let hMap : Comodule.Cohomology.cochainComplex k C M ≅
      Comodule.Cohomology.cochainComplex k C ((ComoduleCat.inducedFunctor f).obj N) :=
    { hom := Comodule.Cohomology.cochainComplexMap e.hom
      inv := Comodule.Cohomology.cochainComplexMap e.inv
      hom_inv_id := by
        rw [← Comodule.Cohomology.cochainComplexMap_comp]
        have h : (e.inv : Comodule.Hom k C _ _).comp e.hom = Comodule.Hom.id k C M := e.hom_inv_id
        rw [h, Comodule.Cohomology.cochainComplexMap_id]
      inv_hom_id := by
        rw [← Comodule.Cohomology.cochainComplexMap_comp]
        have h : (e.hom : Comodule.Hom k C _ _).comp e.inv =
            Comodule.Hom.id k C ((ComoduleCat.inducedFunctor f).obj N) := e.inv_hom_id
        rw [h, Comodule.Cohomology.cochainComplexMap_id] }
  ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso hMap).trans
    (P.cohomologyIso N n)

/-- Any `C`-comodule isomorphic to `Ind_f N` is injective and has vanishing positive cohomology
in both Hochschild models. -/
theorem injective_and_pos_acyclic_of_inducedIso
    (P : InducedLinearlyReductiveShapiroPackage f hf hD)
    {M : ComoduleCat.{u, u, u} k C} {N : ComoduleCat.{u, u, u} k D}
    (e : M ≅ (ComoduleCat.inducedFunctor f).obj N) :
    Injective M ∧
      (∀ n, IsZero (Comodule.Cohomology.cohomology k C M (n + 1))) ∧
      (∀ n, IsZero ((Comodule.hochschildComplex k C M).homology (n + 1))) := by
  have hInj : Injective M := Injective.of_iso e.symm (P.inducedInjective N)
  have hPos : ∀ n, IsZero (Comodule.Cohomology.cohomology k C M (n + 1)) := fun n =>
    (P.inducedPosAcyclic N n).of_iso (P.cohomologyIsoOfInducedIso e (n + 1) ≪≫
      (P.cohomologyIso N (n + 1)).symm)
  exact ⟨hInj, hPos, fun n =>
    (isZero_cohomology_iff_hochschildComplex (R := k) (H := C) (M := M) (n + 1)).mp (hPos n)⟩

/-- Fixed vectors of any `C`-comodule isomorphic to `Ind_f N` are canonically isomorphic to
`D`-fixed vectors of `N`. -/
def fixedIsoOfInducedIso (P : InducedLinearlyReductiveShapiroPackage f hf hD)
    {M : ComoduleCat.{u, u, u} k C} {N : ComoduleCat.{u, u, u} k D}
    (e : M ≅ (ComoduleCat.inducedFunctor f).obj N) :
    (fixedFunctor k C).obj M ≅ (fixedFunctor k D).obj N :=
  ((fixedFunctor k C).mapIso e).trans (P.fixedNatIso.app N)

end InducedLinearlyReductiveShapiroPackage

end InducedLinearlyReductiveShapiro

/-! ## Section 3: Homogeneous & Split-Induced Comodule Resolutions -/

section HomogeneousSplitInduced

/-! ### Part 3.1: Equivariant homogeneous resolution comparisons -/

section HomogeneousBridges

universe u

variable {k : Type u} [Field k] {H A : Type u}
  [Ring H] [Bialgebra k H] [Ring A] [Algebra k A] [Comodule k H A]
  (hOne : Comodule.coact (R := k) (C := H) (1 : A) = 1 ⊗ₜ[k] (1 : H))

/-- Evaluation of `Homogeneous.insertUnit` on any comodule element. -/
@[simp]
theorem homogeneous_insertUnit_apply {N : Type u} [AddCommGroup N] [Module k N]
    [Comodule k H N] (x : N) :
    Homogeneous.insertUnit hOne N x = (1 : A) ⊗ₜ[k] x :=
  rfl

/-- Evaluation of `Homogeneous.augmentationMap` on a scalar. -/
theorem homogeneous_augmentationMap_apply (r : k) :
    Homogeneous.augmentationMap k H A hOne r = (1 : A) ⊗ₜ[k] r :=
  rfl

/-- The homogeneous complex has vanishing positive homology under faithful flatness. -/
theorem homogeneous_pos_homology_isZero [Module.FaithfullyFlat k A] (n : ℕ) :
    IsZero ((Homogeneous.complex k H A hOne).homology (n + 1)) :=
  (Homogeneous.exactAt_succ k H A hOne n).isZero_homology

/-- Forward comparison from the fixed homogeneous complex to the fixed complex of any injective
resolution is a quasi-isomorphism once the homogeneous terms are injective. -/
theorem homogeneous_fixedComparison_quasiIso [Module.FaithfullyFlat k A]
    (hInj : ∀ n, Injective (Homogeneous.term k H A n))
    (I : InjectiveResolution (ComoduleCat.trivial k H)) :
    QuasiIso (Homogeneous.fixedComparison k H A hOne hInj I).hom :=
  Standard.quasiIso_of_homotopyEquiv (Homogeneous.fixedComparison k H A hOne hInj I)

/-- Forward comparison from the fixed homogeneous complex to the trivial-coefficient Hochschild
cochain complex is a quasi-isomorphism once the homogeneous terms are injective. -/
theorem homogeneous_fixedHochschildComparison_quasiIso [Module.FaithfullyFlat k A]
    (hInj : ∀ n, Injective (Homogeneous.term k H A n)) :
    letI : Comodule k H k := Comodule.trivial
    QuasiIso (Homogeneous.fixedHochschildComparison k H A hOne hInj).hom := by
  let _ : Comodule k H k := Comodule.trivial
  exact Standard.quasiIso_of_homotopyEquiv (Homogeneous.fixedHochschildComparison k H A hOne hInj)

/-- Degree-`n` homology isomorphism between the fixed homogeneous complex and trivial-coefficient
Hochschild cohomology once the homogeneous terms are injective. -/
def homogeneousFixedCohomologyIso [Module.FaithfullyFlat k A]
    (hInj : ∀ n, Injective (Homogeneous.term k H A n)) (n : ℕ) :
    letI : Comodule k H k := Comodule.trivial
    (fixedComplex k H (Homogeneous.complex k H A hOne)).homology n ≅
      Comodule.Cohomology.cohomology k H k n :=
  letI : Comodule k H k := Comodule.trivial
  Standard.homologyIsoOfHomotopyEquiv (Homogeneous.fixedHochschildComparison k H A hOne hInj) n

/-- Degree-`n` homology isomorphism between the fixed homogeneous complex and the cosimplicial
Hochschild complex of `H` with trivial coefficients. -/
def homogeneousFixedCosimplicialIso [Module.FaithfullyFlat k A]
    (hInj : ∀ n, Injective (Homogeneous.term k H A n)) (n : ℕ) :
    letI : Comodule k H k := Comodule.trivial
    (fixedComplex k H (Homogeneous.complex k H A hOne)).homology n ≅
      (Comodule.hochschildComplex k H k).homology n :=
  letI : Comodule k H k := Comodule.trivial
  (homogeneousFixedCohomologyIso hOne hInj n).trans
    (hochschildHomologyIso (R := k) (H := H) (M := k) n)

/-- Vanishing of trivial-coefficient Hochschild cohomology of `H` in degree `n` is equivalent to
vanishing of degree-`n` homology of the fixed homogeneous complex. -/
theorem homogeneous_cohomology_isZero_iff [Module.FaithfullyFlat k A]
    (hInj : ∀ n, Injective (Homogeneous.term k H A n)) (n : ℕ) :
    letI : Comodule k H k := Comodule.trivial
    IsZero (Comodule.Cohomology.cohomology k H k n) ↔
      IsZero ((fixedComplex k H (Homogeneous.complex k H A hOne)).homology n) := by
  let _ : Comodule k H k := Comodule.trivial
  exact ⟨fun h => h.of_iso (homogeneousFixedCohomologyIso hOne hInj n),
    fun h => h.of_iso (homogeneousFixedCohomologyIso hOne hInj n).symm⟩

/-- Every homogeneous term identified with induction from a linearly reductive coalgebra has
vanishing positive Hochschild cohomology. -/
theorem homogeneous_term_pos_cohomology_isZero_of_induced
    {D : Type u} [Ring D] [Bialgebra k D]
    (f : H →ₗc[k] D) (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (N : ComoduleCat.{u, u, u} k D) (n m : ℕ)
    (e : Homogeneous.term k H A n ≅ (ComoduleCat.inducedFunctor f).obj N) :
    IsZero (Comodule.Cohomology.cohomology k H (Homogeneous.term k H A n) (m + 1)) := by
  let _ := Homogeneous.term_injective_of_induced k H A f hD N n e
  exact isZero_cohomology_of_injective k H (Homogeneous.term k H A n) m

/-- If every homogeneous term is induced from a linearly reductive coalgebra `D`, then the
homogeneous complex yields a genuine injective resolution of the trivial `H`-comodule. -/
def homogeneousInjectiveResolutionOfAllInduced [Module.FaithfullyFlat k A]
    {D : Type u} [Ring D] [Bialgebra k D]
    (f : H →ₗc[k] D) (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (N : ℕ → ComoduleCat.{u, u, u} k D)
    (e : ∀ n, Homogeneous.term k H A n ≅ (ComoduleCat.inducedFunctor f).obj (N n)) :
    InjectiveResolution (ComoduleCat.trivial k H) :=
  Homogeneous.injectiveResolution k H A hOne
    (fun n => Homogeneous.term_injective_of_induced k H A f hD (N n) n (e n))

end HomogeneousBridges

/-! ### Part 3.2: Split-kernel projections, inflated tensor induction, and Shapiro -/

section SplitInducedCommRing

universe u

variable {k : Type u} [CommRing k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

/-- Pointwise evaluation of `SplitInduced.quotientMap_comp_kernelProj`. -/
theorem quotientMap_kernelProj_apply (a : SplitKernel.kernel f) :
    (SplitInduced.quotientMap f).hom (SplitInduced.kernelProj f s hs a) = a :=
  AlgHom.congr_fun (SplitInduced.quotientMap_comp_kernelProj f s hs) a

/-- Pointwise evaluation of `SplitInduced.quotientMap_comp_eval`. -/
theorem quotientMap_eval_apply (d : D) :
    (SplitInduced.quotientMap f).hom (f.hom d) =
      algebraMap k (SplitKernel.kernel f) (Coalgebra.counit (R := k) d) :=
  AlgHom.congr_fun (SplitInduced.quotientMap_comp_eval f) d

/-- Pointwise evaluation of `SplitInduced.section_comp_kernelProj`. -/
@[simp]
theorem section_kernelProj_apply (a : SplitKernel.kernel f) :
    s.hom (SplitInduced.kernelProj f s hs a) =
      algebraMap k D (Coalgebra.counit (R := k) a) :=
  AlgHom.congr_fun (SplitInduced.section_comp_kernelProj f s hs) a

/-- `SplitInduced.kernelProj` preserves the counit of the split kernel. -/
@[simp]
theorem counit_kernelProj (a : SplitKernel.kernel f) :
    Coalgebra.counit (R := k) (SplitInduced.kernelProj f s hs a) =
      Coalgebra.counit (R := k) a := by
  have h1 : Coalgebra.counit (R := k) (s.hom (SplitInduced.kernelProj f s hs a)) =
      Coalgebra.counit (R := k) (SplitInduced.kernelProj f s hs a) :=
    CoalgHomClass.counit_comp_apply s.hom (SplitInduced.kernelProj f s hs a)
  rw [← h1, section_kernelProj_apply f s hs a, Algebra.algebraMap_eq_smul_one, map_smul,
    Bialgebra.counit_one, smul_eq_mul, mul_one]

/-- `SplitInduced.kernelProj` is injective, with left inverse `SplitInduced.quotientMap`. -/
theorem injective_kernelProj :
    Function.Injective (SplitInduced.kernelProj f s hs) :=
  Function.LeftInverse.injective (quotientMap_kernelProj_apply f s hs)

include hs in
/-- `SplitInduced.quotientMap` is surjective, with right inverse `SplitInduced.kernelProj`. -/
theorem surjective_quotientMap :
    Function.Surjective (SplitInduced.quotientMap f).hom :=
  Function.RightInverse.surjective (quotientMap_kernelProj_apply f s hs)

end SplitInducedCommRing

section SplitInducedField

universe u

variable {k : Type u} [Field k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

include hs

/-- Linear fixed-point equivalence `((Corestrict f M) ⊗ A)^B ≃ₗ[k] M^D`, unifying
`SplitInduced.splitInducedIso` with degree-zero `Shapiro.inducedFixedEquiv`. -/
def splitInducedFixedEquiv (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M] :
    letI := SplitInduced.inflatedKernelTensor f s hs M
    Comodule.fixedSubcomodule k B (M ⊗[k] SplitKernel.kernel f) ≃ₗ[k]
      Comodule.fixedSubcomodule k D M :=
  letI := SplitInduced.inflatedKernelTensor f s hs M
  let e1 := ((fixedFunctor k B).mapIso (SplitInduced.splitInducedIso f s hs M)).toLinearEquiv
  e1.trans (inducedFixedEquiv s.hom.toCoalgHom (map_one s.hom) M)

/-- Categorical fixed-point isomorphism `((Corestrict f M) ⊗ A)^B ≅ M^D`. -/
def splitInducedFixedIso (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M] :
    (letI := SplitInduced.inflatedKernelTensor f s hs M
     (fixedFunctor k B).obj (ComoduleCat.of k B (M ⊗[k] SplitKernel.kernel f))) ≅
      (fixedFunctor k D).obj (ComoduleCat.of k D M) :=
  letI := SplitInduced.inflatedKernelTensor f s hs M
  ((fixedFunctor k B).mapIso (SplitInduced.splitInducedIso f s hs M)).trans
    ((inducedFixedIso s.hom.toCoalgHom (map_one s.hom)).app (ComoduleCat.of k D M))

/-- If `M` is an injective `D`-comodule, then `(Corestrict f M) ⊗ A` is an injective `B`-comodule
with vanishing positive Hochschild cohomology. -/
theorem splitInduced_injective_and_acyclic_of_injective (M : ComoduleCat.{u, u, u} k D)
    [Injective M] :
    letI := SplitInduced.inflatedKernelTensor f s hs M
    Injective (ComoduleCat.of k B (M ⊗[k] SplitKernel.kernel f)) ∧
      ∀ n, IsZero (Comodule.Cohomology.cohomology k B (M ⊗[k] SplitKernel.kernel f) (n + 1)) := by
  let _ := SplitInduced.inflatedKernelTensor f s hs M
  have hInj : Injective (ComoduleCat.of k B (M ⊗[k] SplitKernel.kernel f)) :=
    Injective.of_iso (SplitInduced.splitInducedIso f s hs M).symm
      (injective_induced s.hom.toCoalgHom M)
  refine ⟨hInj, fun n => ?_⟩
  exact isZero_cohomology_of_retract k B
    (SplitInduced.splitInducedIso f s hs M).hom
    (SplitInduced.splitInducedIso f s hs M).inv
    (SplitInduced.splitInducedIso f s hs M).hom_inv_id (n + 1)
    (isZero_cohomology_induced_of_injective s.hom.toCoalgHom M n)

/-- Shapiro's lemma for the inflated kernel tensor product `(Corestrict f M) ⊗ A` when `D` is
linearly reductive: its `B`-cohomology in every degree matches `Hⁿ(D, M)`. -/
def splitInducedCohomologyIsoOfLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    letI := SplitInduced.inflatedKernelTensor f s hs M
    Comodule.Cohomology.cohomology k B (M ⊗[k] SplitKernel.kernel f) n ≅
      Comodule.Cohomology.cohomology k D M n :=
  letI := SplitInduced.inflatedKernelTensor f s hs M
  (InducedLinearlyReductiveShapiroPackage.canonical s.hom.toCoalgHom (map_one s.hom)
    hD).cohomologyIsoOfInducedIso (SplitInduced.splitInducedIso f s hs M) n

/-- When `D` is linearly reductive, `(Corestrict f M) ⊗ A` is injective in `ComoduleCat k B` and
acyclic in positive degrees for both Hochschild models. -/
theorem splitInduced_injective_and_pos_acyclic_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) :
    letI := SplitInduced.inflatedKernelTensor f s hs M
    Injective (ComoduleCat.of k B (M ⊗[k] SplitKernel.kernel f)) ∧
      (∀ n, IsZero (Comodule.Cohomology.cohomology k B (M ⊗[k] SplitKernel.kernel f) (n + 1))) ∧
      (∀ n, IsZero ((Comodule.hochschildComplex k B
        (M ⊗[k] SplitKernel.kernel f)).homology (n + 1))) := by
  let _ := SplitInduced.inflatedKernelTensor f s hs M
  exact (InducedLinearlyReductiveShapiroPackage.canonical s.hom.toCoalgHom (map_one s.hom)
    hD).injective_and_pos_acyclic_of_inducedIso (SplitInduced.splitInducedIso f s hs M)

/-- Fixed vectors of the `n`-th split-kernel homogeneous resolution term are canonically
isomorphic to `D`-fixed degree-`n` Hochschild cochains of the kernel `A = SplitKernel.kernel f`. -/
def splitKernelTermFixedIso (n : ℕ) :
    (letI := SplitKernel.comoduleAlgebra f s hs
     (fixedFunctor k B).obj (Homogeneous.term k B (SplitKernel.kernel f) n)) ≅
      (fixedFunctor k D).obj (SplitInduced.kernelCochainTerm f s hs n) :=
  letI := SplitKernel.comoduleAlgebra f s hs
  ((fixedFunctor k B).mapIso (SplitInduced.termInducedIso f s hs n)).trans
    ((inducedFixedIso s.hom.toCoalgHom (map_one s.hom)).app
      (SplitInduced.kernelCochainTerm f s hs n))

/-- Term-by-term Shapiro isomorphism for the split-kernel homogeneous resolution when `D` is
linearly reductive: `Hᵐ(B, A^{⊗(n+1)}) ≅ Hᵐ(D, Cⁿ(A, k))`. -/
def splitKernelTermShapiroCohomologyIso
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (n m : ℕ) :
    letI := SplitKernel.comoduleAlgebra f s hs
    Comodule.Cohomology.cohomology k B (Homogeneous.term k B (SplitKernel.kernel f) n) m ≅
      Comodule.Cohomology.cohomology k D (SplitInduced.kernelCochainTerm f s hs n) m :=
  letI := SplitKernel.comoduleAlgebra f s hs
  (InducedLinearlyReductiveShapiroPackage.canonical s.hom.toCoalgHom (map_one s.hom)
    hD).cohomologyIsoOfInducedIso (SplitInduced.termInducedIso f s hs n) m

/-- Every term of the split-kernel homogeneous resolution is Hochschild acyclic in positive
degrees when `D` is linearly reductive. -/
theorem splitKernel_term_pos_cohomology_isZero
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (n m : ℕ) :
    letI := SplitKernel.comoduleAlgebra f s hs
    IsZero (Comodule.Cohomology.cohomology k B
      (Homogeneous.term k B (SplitKernel.kernel f) n) (m + 1)) := by
  let _ := SplitKernel.comoduleAlgebra f s hs
  exact homogeneous_term_pos_cohomology_isZero_of_induced s.hom.toCoalgHom hD
    (SplitInduced.kernelCochainTerm f s hs n) n m (SplitInduced.termInducedIso f s hs n)

/-- Genuine injective resolution of the trivial `B`-comodule constructed from the split-kernel
homogeneous complex whenever `D` is linearly reductive. -/
def splitKernelHomogeneousInjectiveResolution
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    InjectiveResolution (ComoduleCat.trivial k B) :=
  letI := SplitKernel.comoduleAlgebra f s hs
  letI : Nontrivial (SplitKernel.kernel f) := Bialgebra.nontrivial k
  Homogeneous.injectiveResolution k B (SplitKernel.kernel f) (splitKernel_coact_one f s hs)
    (SplitInduced.term_injective_of_linearlyReductive f s hs hD)

/-- Forgetting the `D`-conjugation coaction on `kernelCochainComplex f s hs` recovers
`Cohomology.cohomology k (SplitKernel.kernel f) k n` on homology. -/
def forgetKernelCochainHomologyIso (n : ℕ) :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    ((((forget₂ (ComoduleCat.{u, u, u} k D) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (kernelCochainComplex f s hs)).homology n) ≅
      Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n :=
  letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (forgetKernelCochainComplexIso f s hs)

/-- Exactness of `kernelCochainComplex f s hs` at degree `n` is equivalent to exactness of the
ordinary Hochschild complex of `SplitKernel.kernel f` at degree `n`. -/
theorem exactAt_kernelCochainComplex_iff (n : ℕ) :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    (kernelCochainComplex f s hs).ExactAt n ↔
      (Comodule.Cohomology.cochainComplex k (SplitKernel.kernel f) k).ExactAt n := by
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  let F := forget₂ (ComoduleCat.{u, u, u} k D) (ModuleCat.{u} k)
  constructor
  · intro h
    have hF : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (kernelCochainComplex f s hs)).ExactAt n :=
      h.map F
    exact hF.of_iso (forgetKernelCochainComplexIso f s hs)
  · intro h
    have hF : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (kernelCochainComplex f s hs)).ExactAt n :=
      h.of_iso (forgetKernelCochainComplexIso f s hs).symm
    rw [HomologicalComplex.exactAt_iff] at hF ⊢
    rw [ShortComplex.comoduleCat_exact_iff_function_exact]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hF

/-- If the split kernel `SplitKernel.kernel f` has vanishing Hochschild cohomology in degree `n`
and `D` is linearly reductive, then `B` has vanishing trivial-coefficient Hochschild cohomology
in degree `n`. -/
theorem isZero_ambient_cohomology_of_kernel_isZero
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (n : ℕ)
    (hK : letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
      IsZero (Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n)) :
    letI : Comodule k B k := Comodule.trivial
    IsZero (Comodule.Cohomology.cohomology k B k n) := by
  let _ : Comodule k B k := Comodule.trivial
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  have hExKer : (Comodule.Cohomology.cochainComplex k (SplitKernel.kernel f) k).ExactAt n :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ n).mpr hK
  have hExD : (kernelCochainComplex f s hs).ExactAt n :=
    (exactAt_kernelCochainComplex_iff f s hs n).mpr hExKer
  have hExFix : (fixedComplex k D (kernelCochainComplex f s hs)).ExactAt n :=
    exactAt_fixedComplex_of_linearlyReductive hD (kernelCochainComplex f s hs) n hExD
  exact hExFix.isZero_homology.of_iso (splitStepACohomologyIso f s hs hD n)

end SplitInducedField

/-! ### Part 3.3: Bundled Section 3 package -/

/-- Unified package combining the equivariant homogeneous resolution (`Homogeneous`) and
split-kernel cotensor induction (`SplitInduced`) for a split morphism `f : D ⟶ B`, `s : B ⟶ D`
(`f ≫ s = 𝟙 D`) of commutative Hopf algebras over a field `k` with `D` linearly reductive. -/
structure HomogeneousSplitInducedResolutionPackage {k : Type u} [Field k]
    {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D) (hs : f ≫ s = 𝟙 D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) where
  /-- Complete `B`-equivariant shear isomorphism on each homogeneous term. -/
  termShearIso : ∀ n,
    (letI := SplitKernel.comoduleAlgebra f s hs
     Homogeneous.term k B (SplitKernel.kernel f) n) ≅
      (letI := SplitInduced.kernelCochainCoaction f s hs n
       letI := SplitInduced.inflatedKernelTensor f s hs
         (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)
       ComoduleCat.of k B
         (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n ⊗[k]
           SplitKernel.kernel f))
  /-- Canonical induction isomorphism identifying each homogeneous term with `Ind_s(Cⁿ(A, k))`. -/
  termInducedIso : ∀ n,
    (letI := SplitKernel.comoduleAlgebra f s hs
     Homogeneous.term k B (SplitKernel.kernel f) n) ≅
      (ComoduleCat.inducedFunctor.{u, u, u, u} s.hom.toCoalgHom).obj
        (SplitInduced.kernelCochainTerm f s hs n)
  /-- Every homogeneous term is injective in `ComoduleCat k B`. -/
  termInjective : ∀ n,
    letI := SplitKernel.comoduleAlgebra f s hs
    Injective (Homogeneous.term k B (SplitKernel.kernel f) n)
  /-- Genuine injective resolution of `ComoduleCat.trivial k B` by homogeneous terms. -/
  homogeneousResolution : InjectiveResolution (ComoduleCat.trivial k B)
  /-- Homotopy equivalence between the fixed homogeneous complex and `cochainComplex k B k`. -/
  fixedHomogeneousToHochschild :
    letI : Comodule k B k := Comodule.trivial
    letI := SplitKernel.comoduleAlgebra f s hs
    HomotopyEquiv
      (fixedComplex k B (Homogeneous.complex k B (SplitKernel.kernel f)
        (splitKernel_coact_one f s hs)))
      (Comodule.Cohomology.cochainComplex k B k)
  /-- Complex isomorphism identifying `B`-fixed homogeneous cochains with `D`-fixed kernel
  Hochschild cochains. -/
  fixedHomogeneousToKernel :
    letI := SplitKernel.comoduleAlgebra f s hs
    fixedComplex k B (Homogeneous.complex k B (SplitKernel.kernel f)
      (splitKernel_coact_one f s hs)) ≅
      fixedComplex k D (kernelCochainComplex f s hs)
  /-- Step A chain homotopy equivalence `C•(B, k) ≃ C•(A, k)^D`. -/
  stepAHomotopyEquiv :
    letI : Comodule k B k := Comodule.trivial
    HomotopyEquiv
      (Comodule.Cohomology.cochainComplex k B k)
      (fixedComplex k D (kernelCochainComplex f s hs))
  /-- Step A cohomology isomorphism `Hⁿ(B, k) ≅ Hⁿ(C•(A, k)^D)`. -/
  stepACohomologyIso : ∀ n,
    letI : Comodule k B k := Comodule.trivial
    Comodule.Cohomology.cohomology k B k n ≅
      (fixedComplex k D (kernelCochainComplex f s hs)).homology n

namespace HomogeneousSplitInducedResolutionPackage

universe u

variable {k : Type u} [Field k]
variable {D B : _root_.CommHopfAlgCat.{u} k} {f : D ⟶ B} {s : B ⟶ D} {hs : f ≫ s = 𝟙 D}
variable {hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D}

/-- Canonical constructor of `HomogeneousSplitInducedResolutionPackage`, given a splitting
`hs : f ≫ s = 𝟙 D` and `hD : Coalgebra.IsLinearlyReductive k D`. -/
def canonical (f : D ⟶ B) (s : B ⟶ D) (hs : f ≫ s = 𝟙 D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    HomogeneousSplitInducedResolutionPackage f s hs hD where
  termShearIso := SplitInduced.termShearIso f s hs
  termInducedIso := SplitInduced.termInducedIso f s hs
  termInjective := SplitInduced.term_injective_of_linearlyReductive f s hs hD
  homogeneousResolution := splitKernelHomogeneousInjectiveResolution f s hs hD
  fixedHomogeneousToHochschild :=
    letI := SplitKernel.comoduleAlgebra f s hs
    letI : Nontrivial (SplitKernel.kernel f) := Bialgebra.nontrivial k
    Homogeneous.fixedHochschildComparison k B (SplitKernel.kernel f)
      (splitKernel_coact_one f s hs)
      (SplitInduced.term_injective_of_linearlyReductive f s hs hD)
  fixedHomogeneousToKernel := fixedHomogeneousIso f s hs
  stepAHomotopyEquiv := splitStepAHomotopyEquiv f s hs hD
  stepACohomologyIso := splitStepACohomologyIso f s hs hD

/-- Specialization to the arc group `L⁺(Spec H)` with linearly reductive constant group `H`. -/
def forArcGroup (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    HomogeneousSplitInducedResolutionPackage
      (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH :=
  canonical (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH

/-- Exactness criterion: `Hⁿ(B, k)` vanishes iff the `D`-fixed kernel Hochschild complex has
vanishing degree-`n` homology. -/
theorem ambient_cohomology_isZero_iff (P : HomogeneousSplitInducedResolutionPackage f s hs hD)
    (n : ℕ) :
    letI : Comodule k B k := Comodule.trivial
    IsZero (Comodule.Cohomology.cohomology k B k n) ↔
      IsZero ((fixedComplex k D (kernelCochainComplex f s hs)).homology n) := by
  let _ : Comodule k B k := Comodule.trivial
  exact ⟨fun h => h.of_iso (P.stepACohomologyIso n).symm,
    fun h => h.of_iso (P.stepACohomologyIso n)⟩

/-- If `SplitKernel.kernel f` has vanishing Hochschild cohomology in degree `n`, then so does the
ambient Hopf algebra `B`. -/
theorem ambient_cohomology_isZero_of_kernel
    (_P : HomogeneousSplitInducedResolutionPackage f s hs hD) (n : ℕ)
    (hK : letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
      IsZero (Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n)) :
    letI : Comodule k B k := Comodule.trivial
    IsZero (Comodule.Cohomology.cohomology k B k n) :=
  isZero_ambient_cohomology_of_kernel_isZero f s hs hD n hK

/-- Every homogeneous resolution term has vanishing positive Hochschild cohomology. -/
theorem term_pos_acyclic (_P : HomogeneousSplitInducedResolutionPackage f s hs hD) (n m : ℕ) :
    letI := SplitKernel.comoduleAlgebra f s hs
    IsZero (Comodule.Cohomology.cohomology k B
      (Homogeneous.term k B (SplitKernel.kernel f) n) (m + 1)) :=
  splitKernel_term_pos_cohomology_isZero f s hs hD n m

end HomogeneousSplitInducedResolutionPackage

end HomogeneousSplitInduced

/-! ## Section 4: Coordinate Shear, Regular Shear & Finite Rotation Comparison -/

section CoordinateRegularShearRotation

/-! ### Part 4.1: Equivariant linear-coaction algebra and coordinate shear calculus -/

section CoordinateShearCalculus

universe u

section LinearCoactAlgebra

variable {k : Type u} [CommRing k] {C : Type u} [Ring C] [Bialgebra k C]
variable {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
variable {ρX : X →ₗ[k] X ⊗[k] C} {ρY : Y →ₗ[k] Y ⊗[k] C}

/-- The zero linear map is equivariant for any pair of linear coactions. -/
theorem isEquivariantLinearMap_zero :
    IsEquivariantLinearMap ρX ρY (0 : X →ₗ[k] Y) := by
  unfold IsEquivariantLinearMap
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  generalize ρX x = z
  induction z with
  | tmul u c => simp
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]

/-- The sum of two equivariant linear maps is equivariant. -/
theorem isEquivariantLinearMap_add {φ ψ : X →ₗ[k] Y}
    (hφ : IsEquivariantLinearMap ρX ρY φ) (hψ : IsEquivariantLinearMap ρX ρY ψ) :
    IsEquivariantLinearMap ρX ρY (φ + ψ) := by
  unfold IsEquivariantLinearMap at *
  ext x
  have h1 := LinearMap.congr_fun hφ x
  have h2 := LinearMap.congr_fun hψ x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  generalize ρX x = z
  induction z with
  | tmul u c => simp [TensorProduct.add_tmul]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel

/-- The negation of an equivariant linear map is equivariant. -/
theorem isEquivariantLinearMap_neg {φ : X →ₗ[k] Y}
    (hφ : IsEquivariantLinearMap ρX ρY φ) :
    IsEquivariantLinearMap ρX ρY (-φ) := by
  simpa only [neg_one_smul] using hφ.smul (-1 : k)

/-- The difference of two equivariant linear maps is equivariant. -/
theorem isEquivariantLinearMap_sub {φ ψ : X →ₗ[k] Y}
    (hφ : IsEquivariantLinearMap ρX ρY φ) (hψ : IsEquivariantLinearMap ρX ρY ψ) :
    IsEquivariantLinearMap ρX ρY (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact isEquivariantLinearMap_add hφ (isEquivariantLinearMap_neg hψ)

/-- The inverse of an equivariant linear equivalence is again equivariant. -/
theorem isEquivariantLinearMap_symm {e : X ≃ₗ[k] Y}
    (he : IsEquivariantLinearMap ρX ρY e.toLinearMap) :
    IsEquivariantLinearMap ρY ρX e.symm.toLinearMap := by
  unfold IsEquivariantLinearMap at *
  ext y
  have hcomp : TensorProduct.map e.symm.toLinearMap (LinearMap.id : C →ₗ[k] C) ∘ₗ
      TensorProduct.map e.toLinearMap (LinearMap.id : C →ₗ[k] C) = LinearMap.id := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp]
    have hinv : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    rw [hinv, TensorProduct.map_id]
  have hy := LinearMap.congr_fun he (e.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hy
  have hact := congrArg (TensorProduct.map e.symm.toLinearMap (LinearMap.id : C →ₗ[k] C)) hy
  have hleft := LinearMap.congr_fun hcomp (ρX (e.symm y))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hleft
  rw [hleft] at hact
  exact hact.symm

/-- Pointwise forward evaluation of `isoOfEquivariantLinearEquiv`. -/
theorem isoOfEquivariantLinearEquiv_hom_apply [Comodule k C X] [Comodule k C Y]
    (e : X ≃ₗ[k] Y)
    (he : IsEquivariantLinearMap
      (Comodule.coact (R := k) (C := C) (M := X))
      (Comodule.coact (R := k) (C := C) (M := Y)) e.toLinearMap) (x : X) :
    (isoOfEquivariantLinearEquiv e he).hom x = e x :=
  rfl

/-- Pointwise inverse evaluation of `isoOfEquivariantLinearEquiv`. -/
theorem isoOfEquivariantLinearEquiv_inv_apply [Comodule k C X] [Comodule k C Y]
    (e : X ≃ₗ[k] Y)
    (he : IsEquivariantLinearMap
      (Comodule.coact (R := k) (C := C) (M := X))
      (Comodule.coact (R := k) (C := C) (M := Y)) e.toLinearMap) (y : Y) :
    (isoOfEquivariantLinearEquiv e he).inv y = e.symm y :=
  rfl

/-- Evaluation of `cochainCoactLinear` in degree zero. -/
@[simp]
theorem cochainCoactLinear_zero_apply {A : Type u} [Ring A] [Bialgebra k A]
    (ρ : A →ₗ[k] A ⊗[k] C) (r : k) :
    cochainCoactLinear ρ 0 r = r ⊗ₜ[k] (1 : C) :=
  rfl

/-- Evaluation of `cochainCoactLinear` in positive degrees on pure tensors. -/
@[simp]
theorem cochainCoactLinear_succ_tmul {A : Type u} [Ring A] [Bialgebra k A]
    (ρ : A →ₗ[k] A ⊗[k] C) (n : ℕ)
    (x : Comodule.Cohomology.cochains k A k n) (a : A) :
    cochainCoactLinear ρ (n + 1) (x ⊗ₜ[k] a) =
      Comodule.tensorCombine (cochainCoactLinear ρ n x ⊗ₜ[k] ρ a) :=
  rfl

end LinearCoactAlgebra

section ShearEval

variable (k A : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- Evaluating `rightShearEquiv` on `1 ⊗ b` fixes `1 ⊗ b`. -/
theorem rightShearEquiv_one_tmul (b : A) :
    rightShearEquiv k A ((1 : A) ⊗ₜ[k] b) = (1 : A) ⊗ₜ[k] b := by
  rw [rightShearEquiv_tmul, Bialgebra.comul_one, one_mul]

/-- Evaluating `rightShearEquiv` on `a ⊗ 1` produces `Δ(a)`. -/
theorem rightShearEquiv_tmul_one (a : A) :
    rightShearEquiv k A (a ⊗ₜ[k] (1 : A)) = Coalgebra.comul (R := k) a := by
  rw [rightShearEquiv_tmul, ← Algebra.TensorProduct.one_def, mul_one]

/-- Evaluating `(rightShearEquiv k A).symm` on `1 ⊗ b` fixes `1 ⊗ b`. -/
@[simp]
theorem rightShearEquiv_symm_one_tmul (b : A) :
    (rightShearEquiv k A).symm ((1 : A) ⊗ₜ[k] b) = (1 : A) ⊗ₜ[k] b := by
  apply (rightShearEquiv k A).injective
  rw [AlgEquiv.apply_symm_apply, rightShearEquiv_one_tmul]

/-- Degree-zero inverse evaluation of `revEquiv`. -/
@[simp]
theorem revEquiv_zero_symm_tmul (r : k) (a : A) :
    (revEquiv k A 0).symm (r ⊗ₜ[k] a) = a ⊗ₜ[k] r :=
  rfl

/-- Positive-degree inverse evaluation of `revEquiv` on pure tensors. -/
@[simp]
theorem revEquiv_succ_symm_tmul (n : ℕ)
    (x : Comodule.Cohomology.cochains k A k (n + 1)) (a : A) :
    (revEquiv k A (n + 1)).symm (x ⊗ₜ[k] a) =
      (-1 : k) ^ (n + 1) • (a ⊗ₜ[k] (revEquiv k A n).symm x) := by
  simp [revEquiv]

/-- Degree-zero inverse evaluation of `shearEquiv`. -/
@[simp]
theorem shearEquiv_symm_zero (z : Comodule.Cohomology.cochains k A k 1) :
    (shearEquiv k A 0).symm z = z :=
  rfl

/-- Degree-zero evaluation of `termShearEquiv` on a pure tensor. -/
@[simp]
theorem termShearEquiv_zero_tmul (a : A) (r : k) :
    termShearEquiv k A 0 (a ⊗ₜ[k] r) = r ⊗ₜ[k] a :=
  rfl

/-- Degree-zero inverse evaluation of `termShearEquiv` on a pure tensor. -/
@[simp]
theorem termShearEquiv_symm_zero_tmul (r : k) (a : A) :
    (termShearEquiv k A 0).symm (r ⊗ₜ[k] a) = a ⊗ₜ[k] r :=
  rfl

/-- Inverse decomposition of `termShearEquiv`. -/
theorem termShearEquiv_symm_apply (n : ℕ)
    (z : Comodule.Cohomology.cochains k A k n ⊗[k] A) :
    (termShearEquiv k A n).symm z = (revEquiv k A n).symm ((shearEquiv k A n).symm z) :=
  rfl

/-- Inverse equivariance of `shearEquiv` for any intertwined pair `(ρ_conj, ρ_hom)`. -/
theorem isEquivariant_shearEquiv_symm {B : Type u} [Ring B] [Bialgebra k B]
    {ρ_conj ρ_hom : A →ₗ[k] A ⊗[k] B}
    (hShear : IsEquivariantLinearMap
      (tensorCoactOf ρ_hom ρ_hom) (tensorCoactOf ρ_conj ρ_hom)
      (rightShearEquiv k A).toLinearMap) (n : ℕ) :
    IsEquivariantLinearMap
      (tensorCoactOf (cochainCoactLinear ρ_conj n) ρ_hom)
      (cochainCoactLinear ρ_hom (n + 1))
      (shearEquiv k A n).symm.toLinearMap :=
  isEquivariantLinearMap_symm (isEquivariant_shearEquiv k A hShear n)

end ShearEval

section ShearField

variable (k B A : Type u) [Field k] [CommRing B] [Bialgebra k B]
  [CommRing A] [HopfAlgebra k A] [Comodule k B A]

/-- Unified equivariance of `termShearEquiv` from the diagonal `Homogeneous.termCoaction` to
`tensorCoactOf (cochainCoactLinear ρ_conj n) ρ_hom` for any right-shear intertwining `ρ_conj`. -/
theorem isEquivariant_termShearEquiv
    {ρ_conj : A →ₗ[k] A ⊗[k] B}
    (hShear : IsEquivariantLinearMap
      (tensorCoactOf (Comodule.coact (R := k) (C := B) (M := A))
        (Comodule.coact (R := k) (C := B) (M := A)))
      (tensorCoactOf ρ_conj (Comodule.coact (R := k) (C := B) (M := A)))
      (rightShearEquiv k A).toLinearMap) (n : ℕ) :
    letI := Homogeneous.termCoaction k B A n
    IsEquivariantLinearMap
      (Comodule.coact (R := k) (C := B) (M := Amitsur.cochain (R := k) A k n))
      (tensorCoactOf (cochainCoactLinear ρ_conj n)
        (Comodule.coact (R := k) (C := B) (M := A)))
      (termShearEquiv k A n).toLinearMap :=
  (isEquivariant_revEquiv k B A n).comp (isEquivariant_shearEquiv k A hShear n)

/-- Inverse equivariance of `termShearEquiv`. -/
theorem isEquivariant_termShearEquiv_symm
    {ρ_conj : A →ₗ[k] A ⊗[k] B}
    (hShear : IsEquivariantLinearMap
      (tensorCoactOf (Comodule.coact (R := k) (C := B) (M := A))
        (Comodule.coact (R := k) (C := B) (M := A)))
      (tensorCoactOf ρ_conj (Comodule.coact (R := k) (C := B) (M := A)))
      (rightShearEquiv k A).toLinearMap) (n : ℕ) :
    letI := Homogeneous.termCoaction k B A n
    IsEquivariantLinearMap
      (tensorCoactOf (cochainCoactLinear ρ_conj n)
        (Comodule.coact (R := k) (C := B) (M := A)))
      (Comodule.coact (R := k) (C := B) (M := Amitsur.cochain (R := k) A k n))
      (termShearEquiv k A n).symm.toLinearMap :=
  isEquivariantLinearMap_symm (isEquivariant_termShearEquiv k B A hShear n)

end ShearField

end CoordinateShearCalculus

/-! ### Part 4.2: Regular homogeneous resolution in cofree coordinates -/

section RegularShearBridges

universe u

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- Every term of the regular homogeneous resolution `Homogeneous.term k A A n` is injective in
`ComoduleCat k A` (via `RegularShear.regularTermIso` and `Standard.term_injective`). -/
theorem regular_term_injective (n : ℕ) :
    Injective (Homogeneous.term k A A n) := by
  let _ : Comodule k A k := Comodule.trivial
  exact Injective.of_iso (RegularShear.regularTermIso k A n).symm (Standard.term_injective k A k n)

/-- Every term of the regular homogeneous resolution has vanishing positive Hochschild cohomology
(bridging `RegularShear`, `Standard`, and `Injective`). -/
theorem regular_term_pos_cohomology_isZero (n m : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A (Homogeneous.term k A A n) (m + 1)) := by
  let _ := regular_term_injective k A n
  exact isZero_cohomology_of_injective k A (Homogeneous.term k A A n) m

/-- Forward evaluation of `RegularShear.regularTermIso` is `termShearEquiv`. -/
theorem regularTermIso_hom_apply (n : ℕ) (x : Amitsur.cochain (R := k) A k n) :
    letI : Comodule k A k := Comodule.trivial
    (RegularShear.regularTermIso k A n).hom x = termShearEquiv k A n x :=
  rfl

/-- Inverse evaluation of `RegularShear.regularTermIso` is `(termShearEquiv k A n).symm`. -/
theorem regularTermIso_inv_apply (n : ℕ)
    (z : Comodule.Cohomology.cochains k A k n ⊗[k] A) :
    letI : Comodule k A k := Comodule.trivial
    (RegularShear.regularTermIso k A n).inv z = (termShearEquiv k A n).symm z :=
  rfl

/-- The regular coordinate shear intertwines the homogeneous augmentation with the standard cofree
augmentation on degree zero. -/
theorem regular_augmentationMap_comm :
    letI : Comodule k A k := Comodule.trivial
    Homogeneous.augmentationMap k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one) ≫
        (RegularShear.regularTermIso k A 0).hom =
      Standard.augmentationMap k A k := by
  let _ : Comodule k A k := Comodule.trivial
  apply Comodule.Hom.toLinearMap_injective
  apply LinearMap.ext
  intro r
  rfl

/-- The regular coordinate shear intertwines the homogeneous and standard augmentations as
morphisms of cochain complexes. -/
theorem regular_augmentation_comm :
    letI : Comodule k A k := Comodule.trivial
    Homogeneous.augmentation k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one) ≫
        (RegularShear.regularComplexIso k A).hom =
      Standard.augmentation k A k := by
  let _ : Comodule k A k := Comodule.trivial
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
    rw [HomologicalComplex.comp_f]
    have h1 : (Homogeneous.augmentation k A A
        (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)).f 0 =
        Homogeneous.augmentationMap k A A
          (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one) :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    have h2 : (Standard.augmentation k A k).f 0 = Standard.augmentationMap k A k :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    exact (congrArg (· ≫ (RegularShear.regularComplexIso k A).hom.f 0) h1).trans
      ((regular_augmentationMap_comm k A).trans h2.symm)
  | succ n =>
    apply Limits.IsZero.eq_of_src
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0
      (ComoduleCat.trivial k A) (n + 1) (Nat.succ_ne_zero n)

/-- The regular homogeneous complex is exact in every positive degree without invoking
`Module.FaithfullyFlat`, directly by transport along `RegularShear.regularComplexIso` from
`Standard.exactAt_succ`. -/
theorem regular_exactAt_succ (n : ℕ) :
    (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)).ExactAt
        (n + 1) := by
  let _ : Comodule k A k := Comodule.trivial
  exact (Standard.exactAt_succ k A k n).of_iso (RegularShear.regularComplexIso k A).symm

/-- Fixed-point isomorphism between the regular homogeneous complex and the fixed standard cofree
resolution. -/
def regularFixedComplexIsoStandard :
    letI : Comodule k A k := Comodule.trivial
    fixedComplex k A (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)) ≅
      fixedComplex k A (Standard.complex k A k) :=
  letI : Comodule k A k := Comodule.trivial
  ((fixedFunctor k A).mapHomologicalComplex (ComplexShape.up ℕ)).mapIso
    (RegularShear.regularComplexIso k A)

/-- Direct complex isomorphism identifying the fixed regular homogeneous complex with the actual
Hochschild cochain complex `Comodule.Cohomology.cochainComplex k A k` (bridging `RegularShear`,
`Homogeneous`, `Fixed`, and `Standard`). -/
def regularFixedComplexIsoHochschild :
    letI : Comodule k A k := Comodule.trivial
    fixedComplex k A (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)) ≅
      Comodule.Cohomology.cochainComplex k A k :=
  letI : Comodule k A k := Comodule.trivial
  (regularFixedComplexIsoStandard k A).trans (Standard.fixedComplexIso k A k)

/-- Direct complex isomorphism identifying the fixed regular homogeneous complex with Tau Ceti's
cosimplicial `Comodule.hochschildComplex k A k` (bridging `RegularShear`, `Homogeneous`, `Fixed`,
`Standard`, and `Hochschild`). -/
def regularFixedComplexIsoCosimplicial :
    letI : Comodule k A k := Comodule.trivial
    fixedComplex k A (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)) ≅
      Comodule.hochschildComplex k A k :=
  letI : Comodule k A k := Comodule.trivial
  (regularFixedComplexIsoHochschild k A).trans (hochschildIso k A k)

/-- Degree-`n` homology isomorphism between the fixed regular homogeneous complex and
`Comodule.Cohomology.cohomology k A k n`. -/
def regularFixedCohomologyIso (n : ℕ) :
    letI : Comodule k A k := Comodule.trivial
    (fixedComplex k A (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one))).homology
        n ≅ Comodule.Cohomology.cohomology k A k n :=
  letI : Comodule k A k := Comodule.trivial
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (regularFixedComplexIsoHochschild k A)

/-- Vanishing of `Comodule.Cohomology.cohomology k A k n` is equivalent to vanishing of degree-`n`
homology of the fixed regular homogeneous complex. -/
theorem regular_cohomology_isZero_iff (n : ℕ) :
    letI : Comodule k A k := Comodule.trivial
    IsZero (Comodule.Cohomology.cohomology k A k n) ↔
      IsZero ((fixedComplex k A (Homogeneous.complex k A A
        (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from
          Bialgebra.comul_one))).homology n) := by
  let _ : Comodule k A k := Comodule.trivial
  exact ⟨fun h => h.of_iso (regularFixedCohomologyIso k A n),
    fun h => h.of_iso (regularFixedCohomologyIso k A n).symm⟩

/-- Bundled regular-shear package unifying `CoordinateShear`, `RegularShear`, `Homogeneous`,
`Standard`, `Fixed`, `Injective`, and `Hochschild` for any commutative Hopf algebra `A` over a
field `k`. -/
structure RegularShearPackage (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] where
  /-- Degreewise isomorphism `Homogeneous.term k A A n ≅ Standard.term k A k n`. -/
  termIso : ∀ n,
    letI : Comodule k A k := Comodule.trivial
    Homogeneous.term k A A n ≅ Standard.term k A k n
  /-- Cochain-complex isomorphism `Homogeneous.complex k A A ≅ Standard.complex k A k`. -/
  complexIso :
    letI : Comodule k A k := Comodule.trivial
    Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one) ≅
      Standard.complex k A k
  /-- Every regular homogeneous term is injective in `ComoduleCat k A`. -/
  termInjective : ∀ n, Injective (Homogeneous.term k A A n)
  /-- Every regular homogeneous term is Hochschild acyclic in positive degrees. -/
  termPosAcyclic : ∀ n m,
    IsZero (Comodule.Cohomology.cohomology k A (Homogeneous.term k A A n) (m + 1))
  /-- Exactness of the regular homogeneous complex in every positive degree. -/
  exactAtSucc : ∀ n,
    (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)).ExactAt
        (n + 1)
  /-- Direct isomorphism from the fixed regular homogeneous complex to `cochainComplex k A k`. -/
  fixedToHochschildIso :
    letI : Comodule k A k := Comodule.trivial
    fixedComplex k A (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)) ≅
      Comodule.Cohomology.cochainComplex k A k
  /-- Direct isomorphism from the fixed regular homogeneous complex to `hochschildComplex k A k`. -/
  fixedToCosimplicialIso :
    letI : Comodule k A k := Comodule.trivial
    fixedComplex k A (Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one)) ≅
      Comodule.hochschildComplex k A k

/-- Canonical constructor of `RegularShearPackage`. -/
def RegularShearPackage.canonical (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    RegularShearPackage k A where
  termIso := RegularShear.regularTermIso k A
  complexIso := RegularShear.regularComplexIso k A
  termInjective := regular_term_injective k A
  termPosAcyclic := regular_term_pos_cohomology_isZero k A
  exactAtSucc := regular_exactAt_succ k A
  fixedToHochschildIso := regularFixedComplexIsoHochschild k A
  fixedToCosimplicialIso := regularFixedComplexIsoCosimplicial k A

end RegularShearBridges

/-! ### Part 4.3: Finite rotation comparison and tangent eigenvalue calculus -/

section FiniteRotationComparisonBridges

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]

attribute [local instance] Comodule.trivial

local notation "ArcRotation" => fixedArcKernelCochainRescale k H 2

/-- Underlying finite-jet Hochschild cochain extracted from an element of
`fixedJetWeightComplex k H N w`. -/
def fixedJetWeightCochain (N w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    Comodule.Cohomology.cochains k (jetKernelHopfAlgebra k H N) k n :=
  (pullback.snd (rotationWeightInclusion ArcRotation w ≫ fixedArcKernelInclusion k H)
    (trivialCochainComplexMap (kernelJetPullback k H N))).f n x

/-- Tangent Chevalley–Eilenberg cochain associated to an element of
`fixedJetWeightComplex k H N w`. -/
def fixedJetWeightTangentCE (N w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    TangentLie k (jetKernelHopfAlgebra k H N) [⋀^Fin n]→ₗ[k]
      TangentScalarModule k (jetKernelHopfAlgebra k H N) :=
  (hochschildToTangentCE k (jetKernelHopfAlgebra k H N)).f n
    (fixedJetWeightCochain k H N w n x)

/-- Invariant differential form associated to an element of `fixedJetWeightComplex k H N w`. -/
def fixedJetWeightInvariantForm (N w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    (invariantFormsCochainComplex k (jetKernelHopfAlgebra k H N)).X n :=
  (hochschildToInvariantForms k (jetKernelHopfAlgebra k H N)).f n
    (fixedJetWeightCochain k H N w n x)

/-- Tangent Lie-algebra rotation endomorphism induced by `jetKernelRescale k H 2 N`. -/
abbrev jetKernelTangentRotation (N : ℕ) :=
  derivationCompLieHom (B := k) (jetKernelRescale k H 2 N)

/-- Eigenvalue equation for `fixedJetWeightTangentCE` under `jetKernelTangentRotation`. -/
theorem fixedJetWeightTangentCE_rotation (N w n : ℕ) (x : (fixedJetWeightComplex k H N w).X n)
    (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)) :
    fixedJetWeightTangentCE k H N w n x (jetKernelTangentRotation k H N ∘ v) =
      (2 : k) ^ w • fixedJetWeightTangentCE k H N w n x v :=
  fixedJetWeight_tangentCE_rotation k H N w n x v

/-- Iterating the tangent rotation `m` times scales a weight-`w` finite tangent
Chevalley–Eilenberg cochain by `((2 : k) ^ w) ^ m`. -/
theorem fixedJetWeight_tangentCE_rotation_iter (N w n m : ℕ)
    (x : (fixedJetWeightComplex k H N w).X n)
    (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)) :
    fixedJetWeightTangentCE k H N w n x ((jetKernelTangentRotation k H N)^[m] ∘ v) =
      ((2 : k) ^ w) ^ m • fixedJetWeightTangentCE k H N w n x v := by
  induction m generalizing v with
  | zero =>
    simp
  | succ m ih =>
    have hcomp : (jetKernelTangentRotation k H N)^[m + 1] ∘ v =
        jetKernelTangentRotation k H N ∘ ((jetKernelTangentRotation k H N)^[m] ∘ v) := by
      funext a
      exact Function.iterate_succ_apply' _ m (v a)
    rw [hcomp, fixedJetWeightTangentCE_rotation k H N w n x, ih v, smul_smul]
    congr 1
    exact (pow_succ' ((2 : k) ^ w) m).symm

/-- In weight zero, the tangent rotation fixes every finite tangent Chevalley–Eilenberg cochain
coming from `fixedJetWeightComplex k H N 0`. -/
theorem fixedJetWeight_tangentCE_rotation_zero (N n : ℕ)
    (x : (fixedJetWeightComplex k H N 0).X n)
    (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)) :
    fixedJetWeightTangentCE k H N 0 n x (jetKernelTangentRotation k H N ∘ v) =
      fixedJetWeightTangentCE k H N 0 n x v := by
  rw [fixedJetWeightTangentCE_rotation k H N 0 n x v, pow_zero, one_smul]

/-- Reformulation of `fixedJetWeight_tangentCE_rotation` as an alternating-map composition
identity `β.compLinearMap τ.toLinearMap = (2 : k) ^ w • β`. -/
theorem fixedJetWeight_tangentCE_compLinearMap (N w n : ℕ)
    (x : (fixedJetWeightComplex k H N w).X n) :
    (fixedJetWeightTangentCE k H N w n x).compLinearMap
        (jetKernelTangentRotation k H N).toLinearMap =
      (2 : k) ^ w • fixedJetWeightTangentCE k H N w n x := by
  ext v
  exact fixedJetWeightTangentCE_rotation k H N w n x v

/-- Scaling every tangent vector by `c : k` multiplies the rotated tangent CE evaluation by
`c ^ n * 2 ^ w`. -/
theorem fixedJetWeight_tangentCE_rotation_smul (N w n : ℕ) (c : k)
    (x : (fixedJetWeightComplex k H N w).X n)
    (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)) :
    fixedJetWeightTangentCE k H N w n x
        (fun a => c • jetKernelTangentRotation k H N (v a)) =
      (c ^ n * (2 : k) ^ w) • fixedJetWeightTangentCE k H N w n x v := by
  have hsmul := (fixedJetWeightTangentCE k H N w n x).map_smul_univ
    (fun _ => c) (jetKernelTangentRotation k H N ∘ v)
  refine hsmul.trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [fixedJetWeightTangentCE_rotation k H N w n x v, smul_smul]

/-- In characteristic zero, every positive-weight (`w ≠ 0`) degree-zero finite jet-weight cochain
maps to `0` in degree-zero tangent Chevalley–Eilenberg cochains. -/
theorem fixedJetWeight_tangentCE_degree_zero_eq_zero [CharZero k] (N w : ℕ) (hw : w ≠ 0)
    (x : (fixedJetWeightComplex k H N w).X 0) :
    fixedJetWeightTangentCE k H N w 0 x = 0 := by
  ext v
  have hv : jetKernelTangentRotation k H N ∘ v = v := Subsingleton.elim _ _
  have hrot := fixedJetWeightTangentCE_rotation k H N w 0 x v
  rw [hv] at hrot
  have hsub : ((2 : k) ^ w - 1) • fixedJetWeightTangentCE k H N w 0 x v = 0 := by
    rw [sub_smul, one_smul, ← hrot, sub_self]
  have hne : (2 : k) ^ w - 1 ≠ 0 := by
    intro h0
    have hpow : (2 : k) ^ w = 1 := sub_eq_zero.mp h0
    have hnat : ((2 ^ w : ℕ) : k) = ((1 : ℕ) : k) := by simpa using hpow
    have h2 : 2 ^ w = 1 := Nat.cast_injective hnat
    have hgt : 1 < 2 ^ w := Nat.one_lt_two_pow hw
    omega
  exact (smul_eq_zero.mp hsub).resolve_left hne

/-- The invariant differential form associated to a weight-`w` finite jet-weight cochain is an
eigenvector of eigenvalue `2 ^ w` under pullback by `jetKernelRescale k H 2 N`. -/
theorem fixedJetWeight_invariantForms_rotation (N w n : ℕ)
    (x : (fixedJetWeightComplex k H N w).X n) :
    invariantFormsMap k (jetKernelHopfAlgebra k H N) (jetKernelRescale k H 2 N) n
        (fixedJetWeightInvariantForm k H N w n x) =
      (2 : k) ^ w • fixedJetWeightInvariantForm k H N w n x := by
  let A := jetKernelHopfAlgebra k H N
  let z := fixedJetWeightCochain k H N w n x
  have hz : trivialCochainsMap (jetKernelRescale k H 2 N) n z = (2 : k) ^ w • z :=
    (Module.End.mem_eigenspace_iff
      (f := trivialCochainsMap (jetKernelRescale k H 2 N) n) (x := z)).mp
      (fixedJetWeight_rotation k H N w n x)
  have hpull := hochschildToInvariantForms_pullback (jetKernelRescale k H 2 N) n z
  rw [hz] at hpull
  change invariantFormsMap k A (jetKernelRescale k H 2 N) n
      ((hochschildToInvariantForms k A).f n z) =
    (2 : k) ^ w • ((hochschildToInvariantForms k A).f n z)
  rw [← hpull]
  exact map_smul ((hochschildToInvariantForms k A).f n).hom ((2 : k) ^ w) z

omit [Algebra.FormallySmooth k H] in
/-- Naturality of the coordinate shear `CoordinateShear.termShearEquiv` under finite jet-kernel
loop rotation `jetKernelRescale k H r N` (bridging `CoordinateShear` and `RotationComparison`). -/
theorem jetKernel_termShearEquiv_rescale (r : k) (N n : ℕ)
    (x : Amitsur.cochain (R := k) (jetKernelHopfAlgebra k H N) k n) :
    termShearEquiv k (jetKernelHopfAlgebra k H N) n
        (AmitsurToDeRham.tensorPullback k (jetKernelHopfAlgebra k H N)
          (jetKernelRescale k H r N).toAlgHom n x) =
      trivialCochainsMap (jetKernelRescale k H r N) (n + 1)
        (termShearEquiv k (jetKernelHopfAlgebra k H N) n x) :=
  termShearEquiv_pullback (jetKernelRescale k H r N) n x

/-- Combined finite rotation-weight and tangent Chevalley–Eilenberg eigenvalue theorem for every
element of `fixedJetWeightComplex k H N w`. -/
theorem fixedJetWeight_rotation_and_tangentCE (N w n : ℕ)
    (x : (fixedJetWeightComplex k H N w).X n) :
    fixedJetWeightCochain k H N w n x ∈
        rotationWeight (trivialCochainsMap (jetKernelRescale k H 2 N) n) w ∧
      (fixedJetWeightTangentCE k H N w n x).compLinearMap
          (jetKernelTangentRotation k H N).toLinearMap =
        (2 : k) ^ w • fixedJetWeightTangentCE k H N w n x ∧
      invariantFormsMap k (jetKernelHopfAlgebra k H N) (jetKernelRescale k H 2 N) n
          (fixedJetWeightInvariantForm k H N w n x) =
        (2 : k) ^ w • fixedJetWeightInvariantForm k H N w n x :=
  ⟨fixedJetWeight_rotation k H N w n x,
    fixedJetWeight_tangentCE_compLinearMap k H N w n x,
    fixedJetWeight_invariantForms_rotation k H N w n x⟩

end FiniteRotationComparisonBridges

/-- Predicate asserting the finite jet-weight rotation eigenvalue `2 ^ w` on Hochschild
cochains of every finite congruence kernel `O(K₁ / K_{N+1})`. -/
def HasJetWeightRotation (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] : Prop :=
  ∀ N w n (x : (fixedJetWeightComplex k H N w).X n),
    fixedJetWeightCochain k H N w n x ∈
      rotationWeight (trivialCochainsMap (jetKernelRescale k H 2 N) n) w

/-- Predicate asserting the tangent Chevalley–Eilenberg rotation eigenvalue `2 ^ w` on every
finite congruence kernel `O(K₁ / K_{N+1})`. -/
def HasJetWeightTangentCERotation (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] : Prop :=
  ∀ N w n (x : (fixedJetWeightComplex k H N w).X n)
      (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)),
    fixedJetWeightTangentCE k H N w n x (jetKernelTangentRotation k H N ∘ v) =
      (2 : k) ^ w • fixedJetWeightTangentCE k H N w n x v

/-- Predicate asserting the invariant differential-form rotation eigenvalue `2 ^ w` on every
finite congruence kernel `O(K₁ / K_{N+1})`. -/
def HasJetWeightInvariantFormsRotation (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :
    Prop :=
  ∀ N w n (x : (fixedJetWeightComplex k H N w).X n),
    invariantFormsMap k (jetKernelHopfAlgebra k H N) (jetKernelRescale k H 2 N) n
        (fixedJetWeightInvariantForm k H N w n x) =
      (2 : k) ^ w • fixedJetWeightInvariantForm k H N w n x

/-- Predicate asserting naturality of `CoordinateShear.termShearEquiv` under finite jet-kernel
loop rotation `jetKernelRescale k H r N`. -/
def HasJetKernelShearRescale (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] : Prop :=
  ∀ (r : k) (N n : ℕ) (x : Amitsur.cochain (R := k) (jetKernelHopfAlgebra k H N) k n),
    termShearEquiv k (jetKernelHopfAlgebra k H N) n
        (AmitsurToDeRham.tensorPullback k (jetKernelHopfAlgebra k H N)
          (jetKernelRescale k H r N).toAlgHom n x) =
      trivialCochainsMap (jetKernelRescale k H r N) (n + 1)
        (termShearEquiv k (jetKernelHopfAlgebra k H N) n x)

/-- Bundled finite rotation comparison package unifying `RotationComparison`, `CoordinateShear`,
and `RegularShear` for a commutative Hopf algebra `H` over `k`. -/
structure FiniteRotationComparisonPackage (k H : Type) [Field k] [CommRing H]
    [HopfAlgebra k H] where
  /-- Regular-shear package for every finite congruence jet kernel `O(K₁ / K_{N+1})`. -/
  jetKernelRegularShear : ∀ N, RegularShearPackage k (jetKernelHopfAlgebra k H N)
  /-- Finite jet-weight cochains lie in rotation weight `w` for `jetKernelRescale k H 2 N`. -/
  jetWeightRotation : HasJetWeightRotation k H
  /-- Tangent CE cochains of weight-`w` finite jet cochains have eigenvalue `2 ^ w`. -/
  jetWeightTangentCERotation : HasJetWeightTangentCERotation k H
  /-- Invariant differential forms of weight-`w` finite jet cochains have eigenvalue `2 ^ w`. -/
  jetWeightInvariantFormsRotation : HasJetWeightInvariantFormsRotation k H
  /-- Naturality of `CoordinateShear.termShearEquiv` under `jetKernelRescale k H r N`. -/
  jetKernelShearRescale : HasJetKernelShearRescale k H

/-- Canonical constructor of `FiniteRotationComparisonPackage` for a formally smooth commutative
Hopf algebra `H` over a field `k`. -/
def FiniteRotationComparisonPackage.canonical (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] :
    FiniteRotationComparisonPackage k H where
  jetKernelRegularShear N := RegularShearPackage.canonical k (jetKernelHopfAlgebra k H N)
  jetWeightRotation := fixedJetWeight_rotation k H
  jetWeightTangentCERotation := fixedJetWeightTangentCE_rotation k H
  jetWeightInvariantFormsRotation := fixedJetWeight_invariantForms_rotation k H
  jetKernelShearRescale := jetKernel_termShearEquiv_rescale k H

end CoordinateRegularShearRotation

/-! ## Section 5: Master Comodule Shapiro & Shear Reduction Unifying Assembly -/

section MasterAssembly

/-! ### Part 5.1: General split-kernel comodule Shapiro & shear reduction master -/

/-- Master unifying structure for a split commutative Hopf algebra morphism `f : D ⟶ B`,
`s : B ⟶ D` (`f ≫ s = 𝟙 D`) over a field `k` with `D` linearly reductive, combining:
1. Standard cofree resolution, fixed-point functor, injective acyclicity, and cosimplicial
   Hochschild comparison for both `B` and `D` (`Standard`, `Fixed`, `Injective`, `Hochschild`);
2. Cotensor induction, linearly reductive splitting, and Shapiro's lemma along `s` (given `hD`)
   (`Induced`, `LinearlyReductive`, `Shapiro`);
3. Homogeneous and split-induced resolution with Step A reduction (`Homogeneous`, `SplitInduced`);
4. Coordinate and regular shear identifications for `SplitKernel.kernel f`
   (`CoordinateShear`, `RegularShear`). -/
structure ComoduleShapiroShearReductionMaster {k : Type u} [Field k]
    {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D) (hs : f ≫ s = 𝟙 D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) where
  /-- Section 1 package for the trivial `B`-comodule. -/
  ambientStandard :
    letI : Comodule k B k := Comodule.trivial
    StandardFixedInjectiveHochschildPackage k B k
  /-- Section 1 package for the trivial `D`-comodule. -/
  baseStandard :
    letI : Comodule k D k := Comodule.trivial
    StandardFixedInjectiveHochschildPackage k D k
  /-- Section 1 package for the trivial `SplitKernel.kernel f`-comodule. -/
  kernelStandard :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    StandardFixedInjectiveHochschildPackage k (SplitKernel.kernel f) k
  /-- Section 2 package for cotensor induction along `s : B ⟶ D`. -/
  shapiro : InducedLinearlyReductiveShapiroPackage s.hom.toCoalgHom (map_one s.hom) hD
  /-- Section 3 package for the split-kernel homogeneous resolution and Step A reduction. -/
  splitResolution : HomogeneousSplitInducedResolutionPackage f s hs hD
  /-- Section 4 regular-shear package for the split kernel `SplitKernel.kernel f`. -/
  kernelRegularShear : RegularShearPackage k (SplitKernel.kernel f)

namespace ComoduleShapiroShearReductionMaster

universe u

variable {k : Type u} [Field k]
variable {D B : _root_.CommHopfAlgCat.{u} k} {f : D ⟶ B} {s : B ⟶ D} {hs : f ≫ s = 𝟙 D}
variable {hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D}

/-- Canonical constructor of `ComoduleShapiroShearReductionMaster`, given a splitting
`hs : f ≫ s = 𝟙 D` and `hD : Coalgebra.IsLinearlyReductive k D`. -/
def canonical (f : D ⟶ B) (s : B ⟶ D) (hs : f ≫ s = 𝟙 D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    ComoduleShapiroShearReductionMaster f s hs hD where
  ambientStandard :=
    letI : Comodule k B k := Comodule.trivial
    StandardFixedInjectiveHochschildPackage.canonical k B k
  baseStandard :=
    letI : Comodule k D k := Comodule.trivial
    StandardFixedInjectiveHochschildPackage.canonical k D k
  kernelStandard :=
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    StandardFixedInjectiveHochschildPackage.canonical k (SplitKernel.kernel f) k
  shapiro := InducedLinearlyReductiveShapiroPackage.canonical s.hom.toCoalgHom (map_one s.hom) hD
  splitResolution := HomogeneousSplitInducedResolutionPackage.canonical f s hs hD
  kernelRegularShear := RegularShearPackage.canonical k (SplitKernel.kernel f)

/-- Master cohomology isomorphism chain identifying ambient cosimplicial Hochschild cohomology,
ambient rational cohomology, `B`-fixed homogeneous homology, and `D`-fixed kernel Hochschild
homology. -/
def ambientCosimplicialToFixedKernelIso (M : ComoduleShapiroShearReductionMaster f s hs hD)
    (n : ℕ) :
    letI : Comodule k B k := Comodule.trivial
    (Comodule.hochschildComplex k B k).homology n ≅
      (fixedComplex k D (kernelCochainComplex f s hs)).homology n :=
  letI : Comodule k B k := Comodule.trivial
  ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    M.ambientStandard.hochschildComparisonIso.symm).trans (M.splitResolution.stepACohomologyIso n)

/-- Combined reduction summary: given a split extension `hs : f ≫ s = 𝟙 D` with linearly
reductive quotient `D` (`hD`),
1. Positive cohomology of `D` vanishes for every coefficient comodule;
2. Every homogeneous resolution term `Homogeneous.term k B A n` is injective and Hochschild
   acyclic in positive degrees (via Shapiro and linearly reductive induction);
3. Regular homogeneous cochains on `A = SplitKernel.kernel f` compute `Hⁿ(A, k)`;
4. `Hⁿ(B, k)` vanishes iff `Hⁿ(C•(A, k)^D)` vanishes, and in particular vanishes whenever
   `Hⁿ(A, k)` vanishes. -/
theorem master_reduction_summary (M : ComoduleShapiroShearReductionMaster f s hs hD) (n : ℕ) :
    letI : Comodule k B k := Comodule.trivial
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    letI := SplitKernel.comoduleAlgebra f s hs
    (∀ (N : ComoduleCat.{u, u, u} k D),
      IsZero (Comodule.Cohomology.cohomology k D N (n + 1))) ∧
    (∀ m, IsZero (Comodule.Cohomology.cohomology k B
      (Homogeneous.term k B (SplitKernel.kernel f) m) (n + 1))) ∧
    (IsZero (Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n) ↔
      IsZero ((fixedComplex k (SplitKernel.kernel f)
        (Homogeneous.complex k (SplitKernel.kernel f) (SplitKernel.kernel f)
          (show Coalgebra.comul (R := k) (1 : SplitKernel.kernel f) = 1 ⊗ₜ[k] 1 from
            Bialgebra.comul_one))).homology n)) ∧
    (IsZero (Comodule.Cohomology.cohomology k B k n) ↔
      IsZero ((fixedComplex k D (kernelCochainComplex f s hs)).homology n)) ∧
    (IsZero (Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n) →
      IsZero (Comodule.Cohomology.cohomology k B k n)) := by
  let _ : Comodule k B k := Comodule.trivial
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  let _ := SplitKernel.comoduleAlgebra f s hs
  exact ⟨fun N => isZero_cohomology_of_linearlyReductive hD N n,
    fun m => M.splitResolution.term_pos_acyclic m n,
    regular_cohomology_isZero_iff k (SplitKernel.kernel f) n,
    M.splitResolution.ambient_cohomology_isZero_iff n,
    M.splitResolution.ambient_cohomology_isZero_of_kernel n⟩

/-- Vanishing criterion: given `M : ComoduleShapiroShearReductionMaster f s hs hD` and `hReg`
stating that the regular homogeneous complex of the split kernel `SplitKernel.kernel f` has
vanishing fixed homology in degree `n`, the ambient Hopf algebra `B` has vanishing
trivial-coefficient cohomology in both Hochschild models in degree `n`. -/
theorem ambient_cohomology_isZero_of_regularFixed_isZero
    (M : ComoduleShapiroShearReductionMaster f s hs hD) (n : ℕ)
    (hReg : IsZero ((fixedComplex k (SplitKernel.kernel f)
      (Homogeneous.complex k (SplitKernel.kernel f) (SplitKernel.kernel f)
        (show Coalgebra.comul (R := k) (1 : SplitKernel.kernel f) = 1 ⊗ₜ[k] 1 from
          Bialgebra.comul_one))).homology n)) :
    letI : Comodule k B k := Comodule.trivial
    IsZero (Comodule.Cohomology.cohomology k B k n) ∧
      IsZero ((Comodule.hochschildComplex k B k).homology n) := by
  let _ : Comodule k B k := Comodule.trivial
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  have hKer : IsZero (Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n) :=
    (regular_cohomology_isZero_iff k (SplitKernel.kernel f) n).mpr hReg
  have hAmb : IsZero (Comodule.Cohomology.cohomology k B k n) :=
    M.splitResolution.ambient_cohomology_isZero_of_kernel n hKer
  exact ⟨hAmb, (isZero_cohomology_iff_hochschildComplex (R := k) (H := B) (M := k) n).mp hAmb⟩

end ComoduleShapiroShearReductionMaster

/-! ### Part 5.2: Full 12-leaf arc-group and rank-two master assembly -/

/-- Full 12-leaf master unifying assembly for a formally smooth linearly reductive affine group
`Spec H` over a field `k`, binding:
- `ComoduleShapiroShearReductionMaster` on the split arc-group extension
  `H → O(L⁺G) → H` with kernel `O(K₁) = arcKernelHopfAlgebra k H` (unifying `Standard`, `Fixed`,
  `Injective`, `Hochschild`, `Induced`, `LinearlyReductive`, `Shapiro`, `Homogeneous`,
  `SplitInduced`, `CoordinateShear`, `RegularShear`), and
- `FiniteRotationComparisonPackage k H` on every finite congruence jet kernel
  `O(K₁ / K_{N+1})` (unifying `RotationComparison`, `CoordinateShear`, and `RegularShear`). -/
structure ArcGroupComoduleShapiroShearRotationMaster (k H : Type) [Field k] [CommRing H]
    [HopfAlgebra k H] (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) where
  /-- General split-kernel comodule, Shapiro, homogeneous, and shear reduction master for
  `O(L⁺G) → H`. -/
  splitMaster : ComoduleShapiroShearReductionMaster
    (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH
  /-- Finite jet-weight rotation and tangent Chevalley–Eilenberg comparison package. -/
  rotationComparison : FiniteRotationComparisonPackage k H

namespace ArcGroupComoduleShapiroShearRotationMaster

/-- Canonical constructor of `ArcGroupComoduleShapiroShearRotationMaster`, given a formally smooth
linearly reductive commutative Hopf algebra `H` over a field `k`. -/
def canonical (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) :
    ArcGroupComoduleShapiroShearRotationMaster k H hH where
  splitMaster := ComoduleShapiroShearReductionMaster.canonical
    (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH
  rotationComparison := FiniteRotationComparisonPackage.canonical k H

/-- Canonical `SL₂` specialization over any characteristic-zero field `k`. -/
def forSL2 (k : Type) [Field k] [CharZero k] :
    ArcGroupComoduleShapiroShearRotationMaster k (SpecialLinear.coordinateHopfAlgebra k 2)
      ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
        (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2)) :=
  canonical k (SpecialLinear.coordinateHopfAlgebra k 2) _

/-- Canonical `PGL₂` specialization over any characteristic-zero field `k`. -/
def forPGL2 (k : Type) [Field k] [CharZero k] :
    ArcGroupComoduleShapiroShearRotationMaster k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
      ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
        (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k)) :=
  canonical k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) _

section Methods

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
variable {hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H}

/-- Step A rational cohomology isomorphism for the arc group `L⁺(Spec H)` directly from the
12-leaf master assembly. -/
def arcRationalCohomologyIso (M : ArcGroupComoduleShapiroShearRotationMaster k H hH) (n : ℕ) :
    ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n ≅
      (fixedComplex k H (arcKernelCochainComplex k H)).homology n :=
  M.splitMaster.splitResolution.stepACohomologyIso n

/-- If the first congruence kernel `O(K₁)` has vanishing Hochschild cohomology in degree `n`,
then the arc group `L⁺(Spec H)` has vanishing rational cohomology in degree `n`. -/
theorem arcRationalCohomology_isZero_of_kernel_isZero
    (M : ArcGroupComoduleShapiroShearRotationMaster k H hH) (n : ℕ)
    (hK : letI : Comodule k (arcKernelHopfAlgebra k H) k := Comodule.trivial
      IsZero (Comodule.Cohomology.cohomology k (arcKernelHopfAlgebra k H) k n)) :
    IsZero (ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n) :=
  M.splitMaster.splitResolution.ambient_cohomology_isZero_of_kernel n hK

/-- Combined comparison theorem for a formally smooth linearly reductive affine group `Spec H` in
characteristic zero (given `M : ArcGroupComoduleShapiroShearRotationMaster k H hH`): combines
Step A cohomology reduction, kernel-acyclicity descent, regular-shear identification on every
finite jet kernel, tangent-CE rotation eigenvalues `2^w`, and positive-weight degree-zero
vanishing. -/
theorem master_twelve_leaf_theorem [CharZero k] [Algebra.FormallySmooth k H]
    (M : ArcGroupComoduleShapiroShearRotationMaster k H hH) (N w n : ℕ) :
    letI : Comodule k (arcKernelHopfAlgebra k H) k := Comodule.trivial
    (IsZero (ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n) ↔
      IsZero ((fixedComplex k H (arcKernelCochainComplex k H)).homology n)) ∧
    (IsZero (Comodule.Cohomology.cohomology k (arcKernelHopfAlgebra k H) k n) →
      IsZero (ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n)) ∧
    (∀ m, Injective (Homogeneous.term k (jetKernelHopfAlgebra k H N)
      (jetKernelHopfAlgebra k H N) m)) ∧
    (∀ (x : (fixedJetWeightComplex k H N w).X n)
      (v : Fin n → TangentLie k (jetKernelHopfAlgebra k H N)),
      fixedJetWeightTangentCE k H N w n x (jetKernelTangentRotation k H N ∘ v) =
        (2 : k) ^ w • fixedJetWeightTangentCE k H N w n x v) ∧
    (w ≠ 0 → ∀ (x : (fixedJetWeightComplex k H N w).X 0),
      fixedJetWeightTangentCE k H N w 0 x = 0) := by
  let _ : Comodule k (arcKernelHopfAlgebra k H) k := Comodule.trivial
  exact ⟨M.splitMaster.splitResolution.ambient_cohomology_isZero_iff n,
    M.arcRationalCohomology_isZero_of_kernel_isZero n,
    (M.rotationComparison.jetKernelRegularShear N).termInjective,
    M.rotationComparison.jetWeightTangentCERotation N w n,
    fun hw x => fixedJetWeight_tangentCE_degree_zero_eq_zero k H N w hw x⟩

end Methods

end ArcGroupComoduleShapiroShearRotationMaster

/-- Rank-two specialization over any characteristic-zero field `k`: combines the comodule,
Shapiro, homogeneous/split-induced, coordinate/regular-shear, and finite rotation-comparison
theorems for both `SL₂` and `PGL₂`. -/
theorem rankTwo_comodule_shapiro_shear_rotation_master (k : Type) [Field k] [CharZero k]
    (N w n : ℕ) :
    (IsZero (ArcGroup.rationalCohomology k (ArcGroup.SL2Arc k) n) ↔
      IsZero ((fixedComplex k (SpecialLinear.coordinateHopfAlgebra k 2)
        (arcKernelCochainComplex k (SpecialLinear.coordinateHopfAlgebra k 2))).homology n)) ∧
    (IsZero (ArcGroup.rationalCohomology k (ArcGroup.PGL2Arc k) n) ↔
      IsZero ((fixedComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
        (arcKernelCochainComplex k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))).homology n)) ∧
    (∀ (x : (fixedJetWeightComplex k (SpecialLinear.coordinateHopfAlgebra k 2) N w).X n)
      (v : Fin n → TangentLie k
        (jetKernelHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2) N)),
      fixedJetWeightTangentCE k (SpecialLinear.coordinateHopfAlgebra k 2) N w n x
          (jetKernelTangentRotation k (SpecialLinear.coordinateHopfAlgebra k 2) N ∘ v) =
        (2 : k) ^ w •
          fixedJetWeightTangentCE k (SpecialLinear.coordinateHopfAlgebra k 2) N w n x v) ∧
    (∀ (x : (fixedJetWeightComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w).X n)
      (v : Fin n → TangentLie k
        (jetKernelHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N)),
      fixedJetWeightTangentCE k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w n x
          (jetKernelTangentRotation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N ∘ v) =
        (2 : k) ^ w •
          fixedJetWeightTangentCE k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w n x
            v) :=
  let M_SL := ArcGroupComoduleShapiroShearRotationMaster.forSL2 k
  let M_PGL := ArcGroupComoduleShapiroShearRotationMaster.forPGL2 k
  ⟨M_SL.splitMaster.splitResolution.ambient_cohomology_isZero_iff n,
    M_PGL.splitMaster.splitResolution.ambient_cohomology_isZero_iff n,
    M_SL.rotationComparison.jetWeightTangentCERotation N w n,
    M_PGL.rotationComparison.jetWeightTangentCERotation N w n⟩

end MasterAssembly

end ExoticS4.ArcGroup.Reduction.ComoduleShapiroShearReductionAssembly

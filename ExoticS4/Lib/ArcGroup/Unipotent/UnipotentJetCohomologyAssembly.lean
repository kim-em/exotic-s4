/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.ComparisonNaturality
public import ExoticS4.Lib.ArcGroup.Unipotent.FirstJetComparison
public import ExoticS4.Lib.ArcGroup.Unipotent.Restricted
public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetComparison
public import ExoticS4.Lib.ArcGroup.Unipotent.PGL2JetComparison
public import ExoticS4.Lib.ArcGroup.Unipotent.ArcKernelJets
public import ExoticS4.Lib.ArcGroup.Unipotent.HopfDeRham
public import ExoticS4.Lib.ArcGroup.Unipotent.InvariantFormsCE
public import ExoticS4.Lib.ArcGroup.Reduction.RankTwoArcCohomology
public import ExoticS4.Lib.ArcGroup.Reduction.RankTwoRelativeComparison
public import ExoticS4.Lib.ArcGroup.KernelTriviality
public import ExoticS4.Lib.Strict.Unipotent

/-!
# Unipotent jet cohomology assembly and Paper X Lemma 7.9

This pure-library module unifies the `Lib/ArcGroup/Unipotent/`, `Lib/ArcGroup/Reduction/`,
`Lib/ArcGroup/KernelTriviality`, and `Lib/Strict/Unipotent` subsystems, delivering Paper X
Lemma 7.9 (lines 4830–4913; C9 / III.4) together with its characteristic-zero kernel-triviality
and triangulated unipotence consequences:

1. **Natural De Rham–Cofree Resolution & First-Jet Differentiation (`UnipotentDeRhamCEPackage`,
   `FirstJetDifferentiationPackage`)**: unifies `ComparisonNaturality`, `HopfDeRham`,
   `InvariantFormsCE`, `DeRhamResolution`, and `FirstJetComparison` for commutative Hopf algebras
   with finite polynomial coordinates in characteristic zero, establishing functorial cohomology
   transport, zero-vanishing transfer, and the degree-one cotangent identification for the first
   congruence kernel `ker(J₂G → G)`.
2. **Rank-Two `SL₂`/`PGL₂` Congruence-Kernel Étale Transfer & All-Degree Cohomology
   (`RankTwoJetKernelPackage`, `ArcKernelQuotientPackage`)**: combines `PGL2JetComparison`,
   `SL2JetComparison`, and `ArcKernelJets`, proving naturality of the all-degree rational/CE
   comparison under the étale central isogeny `SL₂ → PGL₂`, cohomology and tangent CE transfer
   between `PGL2JetKernel` and `SL2JetKernel`, and an explicit group isomorphism between the
   finite arc-kernel quotients `(K₁/K_{N+1})(SL₂)(R) ≃* (K₁/K_{N+1})(PGL₂)(R)` over every test
   algebra `R`.
3. **Restricted Relative Current Acyclicity & Rank-Two Arc Cohomology Assembly
   (`Lemma79RestrictedCurrentPackage`)**: assembles `Restricted`, `Weights`,
   `RankTwoRelativeComparison`, and `RankTwoArcCohomology`, proving that each fixed-weight
   relative CE complex is a categorical retract of `restrictedRelativeComplex`, packaging the
   complete degree-zero and positive-degree statement of Paper X Lemma 7.9 for `SL₂[[u]]` and
   `PGL₂[[u]]`.
4. **Adjoint Kernel Primitivity & Categorical Unipotent Nilpotence Bridge
   (`KernelTrivialityNilpotenceBridge`, `KernelTrivialityPackage`, `UnipotentNatEndoBridge`)**:
   connects the 5-term inflation–restriction sequence and unipotent kernel triviality
   (`KernelTriviality`) with triangulated unipotence propagation (`Lib/Strict/Unipotent`),
   including commuting-product unipotence and shift-invariant nilpotence closure under zero
   objects, shifts, retracts, and distinguished triangles (Paper F l.1466–1470, 1480–1482).
-/

@[expose] public noncomputable section

namespace ExoticS4.ArcGroup.UnipotentJetCohomologyAssembly

open CategoryTheory CategoryTheory.Limits TauCeti
open TauCeti.ExteriorAlgebra (restrictScalarsIntegerGrading)
open ExoticS4.ArcGroup ExoticS4.ArcGroup.Unipotent ExoticS4.ArcGroup.Reduction
open scoped TensorProduct DirectSum PowerSeries

/-! ## Section 1: Natural De Rham–Cofree Resolution & First-Jet Differentiation -/

section DeRhamCE

attribute [local instance] Comodule.trivial Comodule.cofree

/-- A `ModuleCat k` object is zero if and only if its underlying carrier is a subsingleton. -/
theorem isZero_moduleCat_iff_subsingleton {k : Type u} [Field k] (M : ModuleCat.{u} k) :
    IsZero M ↔ Subsingleton M := by
  constructor
  · intro hM
    refine ⟨fun x y ↦ ?_⟩
    have heq := hM.eq_of_tgt
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k M x))
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k M y))
    simpa using congrArg (fun g : ModuleCat.of k k ⟶ M ↦ g.hom (1 : k)) heq
  · intro hsub
    exact ModuleCat.isZero_of_subsingleton (M := M)

/-- First rational cohomology vanishes if and only if there are no nonzero primitive functions. -/
theorem isZero_rationalCohomology_one_iff_subsingleton_primitive {k A : Type u} [Field k]
    [CommRing A] [Bialgebra k A] :
    IsZero (rationalCohomology k A 1) ↔ Subsingleton (PrimitiveFunctions k A) := by
  constructor
  · exact subsingleton_primitiveFunctions_of_isZero_cohomology_one
  · intro hsub
    have hzero : IsZero (ModuleCat.of k (PrimitiveFunctions k A)) :=
      (isZero_moduleCat_iff_subsingleton _).mpr hsub
    exact hzero.of_iso (rationalFirstCohomologyIsoPrimitive k A)

/-- Hopf–Galois cofree comodule isomorphism `Ωⁿ^{co A} ⊗ A ≅ Ωⁿ` in `ComoduleCat k A` for any
commutative Hopf algebra `A` over a field `k`. -/
def deRhamCofreeComoduleIso (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] (n : ℕ) :
    ComoduleCat.cofree k A (ModuleCat.of k ↥(invariantForms k A n)) ≅ deRhamTerm k A n :=
  ComoduleCat.isoOfLinearEquiv k A (deRhamCofreeLinearEquiv k A n)
    (deRhamCofreeComoduleHom k A n).map_coact

/-- Every homogeneous de Rham module of a commutative Hopf algebra over a field is
Hochschild-acyclic in all positive degrees. -/
theorem deRhamGrading_exactAt (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] (n m : ℕ) :
    (Comodule.hochschildComplex k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))).ExactAt
      (m + 1) :=
  exactAt_deRhamGrading k A n m

/-- Positive rational cohomology with coefficients in `restrictScalarsIntegerGrading k A Ω[A⁄k] n` vanishes. -/
theorem isZero_deRhamGrading_cohomology (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (n m : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))
      (m + 1)) :=
  isZero_cohomology_deRhamGrading k A n m

/-- Maurer–Cartan evaluation on the exact right-invariant 1-form `-dp` of a primitive function
recovers `primitiveDifferentiation k A p`. -/
theorem primitiveNegExactForm_toCE (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]
    (p : PrimitiveFunctions k A) :
    LieModule.Cohomology.oneCochainEquiv k (TangentLie k A) (TangentScalarModule k A)
        (invariantFormToCE k A 1 (primitiveNegExactForm k A p)) =
      (primitiveDifferentiation k A p).val :=
  oneCochainEquiv_invariantFormToCE_primitive k A p

/-- The identity bialgebra endomorphism induces the identity on trivial-coefficient Hochschild
cochains. -/
theorem trivialCochainsMap_id {k A : Type} [Field k] [CommRing A] [Bialgebra k A] (n : ℕ) :
    trivialCochainsMap (BialgHom.id k A) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.map (trivialCochainsMap (BialgHom.id k A) n)
      (BialgHom.id k A).toLinearMap = LinearMap.id
    rw [ih]
    exact TensorProduct.map_id

/-- The identity bialgebra endomorphism induces the identity on the trivial-coefficient Hochschild
cochain complex. -/
theorem trivialCochainComplexMap_id {k A : Type} [Field k] [CommRing A] [Bialgebra k A] :
    trivialCochainComplexMap (BialgHom.id k A) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext (trivialCochainsMap_id n)

/-- A bialgebra equivalence induces an isomorphism of trivial-coefficient Hochschild cochain
complexes. -/
def trivialCochainComplexIso {k A B : Type} [Field k] [CommRing A] [Bialgebra k A]
    [CommRing B] [Bialgebra k B] (e : A ≃ₐc[k] B) :
    Comodule.hochschildComplex k A k ≅ Comodule.hochschildComplex k B k where
  hom := trivialCochainComplexMap e.toBialgHom
  inv := trivialCochainComplexMap e.symm.toBialgHom
  hom_inv_id := by
    rw [← trivialCochainComplexMap_comp, e.symm_comp, trivialCochainComplexMap_id]
  inv_hom_id := by
    rw [← trivialCochainComplexMap_comp, e.comp_symm, trivialCochainComplexMap_id]

/-- A bialgebra equivalence induces an isomorphism in every degree of rational cohomology. -/
def rationalCohomologyIsoOfBialgEquiv {k A B : Type} [Field k] [CommRing A] [Bialgebra k A]
    [CommRing B] [Bialgebra k B] (e : A ≃ₐc[k] B) (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅ Comodule.Cohomology.cohomology k B k n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (trivialCochainComplexIso e)

/-- The forward morphism of `rationalCohomologyIsoOfBialgEquiv` is the homology map of
`trivialCochainComplexMap`. -/
@[simp]
theorem rationalCohomologyIsoOfBialgEquiv_hom {k A B : Type} [Field k] [CommRing A]
    [Bialgebra k A] [CommRing B] [Bialgebra k B] (e : A ≃ₐc[k] B) (n : ℕ) :
    (rationalCohomologyIsoOfBialgEquiv e n).hom =
      HomologicalComplex.homologyMap (trivialCochainComplexMap e.toBialgHom) n := rfl

/-- Rational cohomology vanishing transfers across any bialgebra equivalence. -/
theorem isZero_rationalCohomology_iff_of_bialgEquiv {k A B : Type} [Field k] [CommRing A]
    [Bialgebra k A] [CommRing B] [Bialgebra k B] (e : A ≃ₐc[k] B) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A k n) ↔
      IsZero (Comodule.Cohomology.cohomology k B k n) :=
  ⟨fun h ↦ h.of_iso (rationalCohomologyIsoOfBialgEquiv e n).symm,
    fun h ↦ h.of_iso (rationalCohomologyIsoOfBialgEquiv e n)⟩

/-- Composition of `tangentCEPullback` along inverse bialgebra equivalences is the identity. -/
theorem tangentCEPullback_comp_symm {k A B : Type} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) :
    tangentCEPullback e ≫ tangentCEPullback e.symm = 𝟙 _ := by
  let c₁ := (TrivialLieModule.equiv k (TangentLie k B) k).symm.toLinearMap ∘ₗ
    (TrivialLieModule.equiv k (TangentLie k A) k).toLinearMap
  let c₂ := (TrivialLieModule.equiv k (TangentLie k A) k).symm.toLinearMap ∘ₗ
    (TrivialLieModule.equiv k (TangentLie k B) k).toLinearMap
  have hc₁ : ∀ (x : TangentLie k B) (m : TangentScalarModule k A),
      c₁ ⁅derivationCompLieHom (B := k) e.toBialgHom x, m⁆ = ⁅x, c₁ m⁆ := fun _ _ ↦ rfl
  have hc₂ : ∀ (x : TangentLie k A) (m : TangentScalarModule k B),
      c₂ ⁅derivationCompLieHom (B := k) e.symm.toBialgHom x, m⁆ = ⁅x, c₂ m⁆ := fun _ _ ↦ rfl
  have hcomp := LieModule.Cohomology.cochainComplexMap_comp c₁ c₂
    (derivationCompLieHom (B := k) e.toBialgHom)
    (derivationCompLieHom (B := k) e.symm.toBialgHom) hc₁ hc₂
  have h1 : c₂.comp c₁ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [c₁, c₂]
  have h2 :
      (derivationCompLieHom (B := k) e.toBialgHom).comp
        (derivationCompLieHom (B := k) e.symm.toBialgHom) = LieHom.id := by
    apply LieHom.ext
    intro d
    exact (coordinateTangentEquiv e).apply_symm_apply d
  have hid :
      LieModule.Cohomology.cochainComplexMap (c₂.comp c₁)
        ((derivationCompLieHom (B := k) e.toBialgHom).comp
          (derivationCompLieHom (B := k) e.symm.toBialgHom))
        (fun _ _ ↦ rfl) =
      𝟙 (LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A)) := by
    simp only [h1, h2, LieModule.Cohomology.cochainComplexMap_id]
  exact hcomp.trans hid

/-- A bialgebra equivalence induces an isomorphism of intrinsic tangent CE cochain complexes. -/
def tangentCEPullbackIso {k A B : Type} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) :
    LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A) ≅
      LieModule.Cohomology.cochainComplex k (TangentLie k B) (TangentScalarModule k B) where
  hom := tangentCEPullback e
  inv := tangentCEPullback e.symm
  hom_inv_id := tangentCEPullback_comp_symm e
  inv_hom_id := tangentCEPullback_comp_symm e.symm

/-- The forward morphism of `tangentCEPullbackIso` is `tangentCEPullback`. -/
@[simp]
theorem tangentCEPullbackIso_hom {k A B : Type} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) :
    (tangentCEPullbackIso e).hom = tangentCEPullback e := rfl

/-- The inverse morphism of `tangentCEPullbackIso` is `tangentCEPullback e.symm`. -/
@[simp]
theorem tangentCEPullbackIso_inv {k A B : Type} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) :
    (tangentCEPullbackIso e).inv = tangentCEPullback e.symm := rfl

/-- A bialgebra equivalence induces an isomorphism in every degree of tangent CE cohomology. -/
def tangentCECohomologyIsoOfBialgEquiv {k A B : Type} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) (n : ℕ) :
    LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) n ≅
      LieModule.Cohomology.cohomology k (TangentLie k B) (TangentScalarModule k B) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (tangentCEPullbackIso e)

/-- The forward morphism of `tangentCECohomologyIsoOfBialgEquiv` is the homology map of
`tangentCEPullback`. -/
@[simp]
theorem tangentCECohomologyIsoOfBialgEquiv_hom {k A B : Type} [Field k] [CommRing A]
    [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) (n : ℕ) :
    (tangentCECohomologyIsoOfBialgEquiv e n).hom =
      HomologicalComplex.homologyMap (tangentCEPullback e) n := rfl

/-- Bundled characteristic-zero de Rham–cofree resolution and rational/Chevalley–Eilenberg
cohomology comparison package for a commutative Hopf algebra `A` with finite polynomial
coordinates `A ≃ₐ[k] MvPolynomial σ k` (Paper X Lemma 7.9, lines 4830–4913). -/
structure UnipotentDeRhamCEPackage (k A σ : Type) [Field k] [CharZero k]
    [CommRing A] [HopfAlgebra k A] [Finite σ] where
  /-- Finite polynomial coordinate presentation of `A`. -/
  polyEquiv : A ≃ₐ[k] MvPolynomial σ k

namespace UnipotentDeRhamCEPackage

variable {k A σ : Type} [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A] [Finite σ]

/-- The algebraic de Rham injective resolution of the trivial `A`-comodule. -/
def deRhamResolution (P : UnipotentDeRhamCEPackage k A σ) :
    InjectiveResolution (deRhamTrivial k A) :=
  deRhamInjectiveResolution k A P.polyEquiv

/-- The scalar augmentation into the algebraic de Rham complex is a quasi-isomorphism. -/
theorem deRhamAugmentation_quasiIso (P : UnipotentDeRhamCEPackage k A σ) :
    QuasiIso (deRhamAugmentation k A) :=
  Unipotent.deRhamAugmentation_quasiIso k A P.polyEquiv

/-- Every homogeneous de Rham comodule `deRhamTerm k A n` is injective. -/
theorem deRhamTerm_injective (P : UnipotentDeRhamCEPackage k A σ) (n : ℕ) :
    Injective (deRhamTerm k A n) :=
  P.deRhamResolution.injective n

/-- The Maurer–Cartan evaluation map from right-invariant de Rham forms to tangent CE cochains
is a cochain-complex isomorphism. -/
def invariantFormsToCEIso (P : UnipotentDeRhamCEPackage k A σ) :
    invariantFormsCochainComplex k A ≅
      LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A) :=
  haveI := isIso_invariantFormsToCECochainMap_of_mvPolynomial P.polyEquiv
  asIso (invariantFormsToCECochainMap k A)

/-- In every degree `n`, Maurer–Cartan evaluation `invariantFormToCE k A n` is bijective. -/
theorem invariantFormToCE_bijective (P : UnipotentDeRhamCEPackage k A σ) (n : ℕ) :
    Function.Bijective (invariantFormToCE k A n) :=
  invariantFormToCE_bijective_of_mvPolynomial P.polyEquiv n

/-- Homotopy equivalence between the trivial-coefficient Hochschild cochain complex of `A` and
the Chevalley–Eilenberg cochain complex of `TangentLie k A`. -/
def cochainHomotopyEquiv (P : UnipotentDeRhamCEPackage k A σ) :
    HomotopyEquiv (Comodule.hochschildComplex k A k)
      (LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A)) :=
  polynomialHopfCochainHomotopyEquiv k A P.polyEquiv

/-- All-degree isomorphism between rational cohomology of `A` and CE cohomology of its intrinsic
tangent Lie algebra. -/
def cohomologyCEIso (P : UnipotentDeRhamCEPackage k A σ) (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅
      LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) n :=
  polynomialHopfCohomologyCEIso k A P.polyEquiv n

/-- First-cohomology differentiation is bijective for `A`. -/
theorem firstCohomologyCE_bijective (P : UnipotentDeRhamCEPackage k A σ) :
    Function.Bijective (firstCohomologyCEDifferentiation k A) :=
  polynomialHopfFirstCohomologyCE_bijective k A P.polyEquiv

/-- Linear equivalence in degree one given by `firstCohomologyCEDifferentiation`. -/
def firstCohomologyCEEquiv (P : UnipotentDeRhamCEPackage k A σ) :
    Comodule.Cohomology.cohomology k A k 1 ≃ₗ[k]
      LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) 1 :=
  LinearEquiv.ofBijective _ P.firstCohomologyCE_bijective

/-- Rational cohomology vanishes in degree `n` if and only if tangent CE cohomology vanishes in
degree `n`. -/
theorem isZero_cohomology_iff_tangentCE (P : UnipotentDeRhamCEPackage k A σ) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A k n) ↔
      IsZero (LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) n) :=
  ⟨fun h ↦ h.of_iso (P.cohomologyCEIso n).symm, fun h ↦ h.of_iso (P.cohomologyCEIso n)⟩

/-- First tangent CE cohomology vanishes if and only if there are no nonzero primitive
functions on `A`. -/
theorem isZero_tangentCE_one_iff_subsingleton_primitive (P : UnipotentDeRhamCEPackage k A σ) :
    IsZero (LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) 1) ↔
      Subsingleton (PrimitiveFunctions k A) :=
  (P.isZero_cohomology_iff_tangentCE 1).symm.trans
    isZero_rationalCohomology_one_iff_subsingleton_primitive

/-- Transport a `UnipotentDeRhamCEPackage` along a bialgebra isomorphism `e : A ≃ₐc[k] B`. -/
def transport {B : Type} [CommRing B] [HopfAlgebra k B]
    (P : UnipotentDeRhamCEPackage k A σ) (e : A ≃ₐc[k] B) :
    UnipotentDeRhamCEPackage k B σ where
  polyEquiv := e.symm.toAlgEquiv.trans P.polyEquiv

/-- Naturality up to homotopy of the all-degree Hochschild-to-CE comparison under a bialgebra
isomorphism `e : A ≃ₐc[k] B`. -/
def cochainNaturalityHomotopy {B τ : Type} [CommRing B] [HopfAlgebra k B] [Finite τ]
    (P : UnipotentDeRhamCEPackage k A σ) (Q : UnipotentDeRhamCEPackage k B τ) (e : A ≃ₐc[k] B) :
    Homotopy
      (trivialCochainComplexMap e.toBialgHom ≫ Q.cochainHomotopyEquiv.hom)
      (P.cochainHomotopyEquiv.hom ≫ tangentCEPullback e) :=
  polynomialHopfCochainHomotopyEquivNaturality e P.polyEquiv Q.polyEquiv

/-- Naturality square of rational/CE cohomology comparison isomorphisms in every degree `n`. -/
theorem cohomologyNaturality {B τ : Type} [CommRing B] [HopfAlgebra k B] [Finite τ]
    (P : UnipotentDeRhamCEPackage k A σ) (Q : UnipotentDeRhamCEPackage k B τ)
    (e : A ≃ₐc[k] B) (n : ℕ) :
    (rationalCohomologyIsoOfBialgEquiv e n).hom ≫ (Q.cohomologyCEIso n).hom =
      (P.cohomologyCEIso n).hom ≫ (tangentCECohomologyIsoOfBialgEquiv e n).hom :=
  polynomialHopfCohomologyCEIso_natural e P.polyEquiv Q.polyEquiv n

/-- Resolution-level naturality homotopy comparing the fixed standard cofree and fixed de Rham
resolutions along `e : A ≃ₐc[k] B`. -/
def fixedResolutionNaturality {B τ : Type} [CommRing B] [HopfAlgebra k B] [Finite τ]
    (P : UnipotentDeRhamCEPackage k A σ) (Q : UnipotentDeRhamCEPackage k B τ) (e : A ≃ₐc[k] B) :
    Homotopy
      ((fixedResolutionHomotopyEquiv k A (Reduction.Standard.injectiveResolution k A k)
          P.deRhamResolution).hom ≫
        corestrictFixedComplexMap k A B e.toBialgHom e.injective
          (deRhamResolutionMap k A B e.toBialgHom))
      (corestrictFixedComplexMap k A B e.toBialgHom e.injective
          (cofreeResolutionMap e.toBialgHom) ≫
        (fixedResolutionHomotopyEquiv k B (Reduction.Standard.injectiveResolution k B k)
          Q.deRhamResolution).hom) :=
  fixedResolutionComparisonNaturality k A B e
    (Reduction.Standard.injectiveResolution k A k) P.deRhamResolution
    (Reduction.Standard.injectiveResolution k B k) Q.deRhamResolution
    (cofreeResolutionMap e.toBialgHom) (deRhamResolutionMap k A B e.toBialgHom)
    (cofreeResolutionMap_augmentation e)
    (deRhamResolutionMap_augmentation k A B e P.polyEquiv Q.polyEquiv)

/-- Tangent CE cohomology vanishing transfers across a bialgebra equivalence between polynomial
Hopf algebras via rational cohomology comparison. -/
theorem isZero_tangentCE_iff_of_bialgEquiv {B τ : Type} [CommRing B] [HopfAlgebra k B] [Finite τ]
    (P : UnipotentDeRhamCEPackage k A σ) (Q : UnipotentDeRhamCEPackage k B τ)
    (e : A ≃ₐc[k] B) (n : ℕ) :
    IsZero (LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) n) ↔
      IsZero (LieModule.Cohomology.cohomology k (TangentLie k B) (TangentScalarModule k B) n) :=
  (P.isZero_cohomology_iff_tangentCE n).symm.trans <|
    (isZero_rationalCohomology_iff_of_bialgEquiv e n).trans (Q.isZero_cohomology_iff_tangentCE n)

end UnipotentDeRhamCEPackage

/-- Bundled first-jet vector-group presentation and degree-one rational/CE differentiation
package for the first congruence kernel `ker(J₂G → G)` of a finite-type commutative Hopf
algebra `H` in characteristic zero. -/
structure FirstJetDifferentiationPackage (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] where
  /-- Vector-group bialgebra equivalence `Sym(Ω¹_{G,e}) ≃ₐc O(ker(J₂G → G))`. -/
  vectorEquiv : SymmetricAlgebra k (Bialgebra.CotangentSpace k H) ≃ₐc[k]
    jetKernelHopfAlgebra k H 1
  /-- Linear identification of `TangentLie k (ker(J₂G → G))` with `TangentLie k H`. -/
  tangentLinearEquiv : TangentLie k (jetKernelHopfAlgebra k H 1) ≃ₗ[k] TangentLie k H
  /-- Abelianity of the tangent Lie algebra of the first congruence kernel. -/
  tangentIsAbelian : IsLieAbelian (TangentLie k (jetKernelHopfAlgebra k H 1))
  /-- Bijectivity of degree-one differentiation on primitive functions. -/
  primitiveDiffBijective : Function.Bijective (primitiveDifferentiation k
    (jetKernelHopfAlgebra k H 1))
  /-- Bijectivity of differentiation on categorical first rational cohomology into CE `H¹`. -/
  firstCohomologyCEBijective : Function.Bijective (firstCohomologyCEDifferentiation k
    (jetKernelHopfAlgebra k H 1))

namespace FirstJetDifferentiationPackage

variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The canonical first-jet differentiation package for any finite-type commutative Hopf algebra
in characteristic zero. -/
def canonical : FirstJetDifferentiationPackage k H where
  vectorEquiv := firstJetKernelVectorEquiv k H
  tangentLinearEquiv := firstJetKernelTangentLinearEquiv k H
  tangentIsAbelian := firstJetKernelTangentIsAbelian k H
  primitiveDiffBijective := firstJetKernelPrimitiveDifferentiation_bijective k H
  firstCohomologyCEBijective := firstJetKernelFirstCohomologyCE_bijective k H

variable {k H}

/-- Linear equivalence `H¹(ker(J₂G → G), k) ≃ H¹(Lie(ker(J₂G → G)), k)` induced by
differentiation. -/
def firstCohomologyCEEquiv (P : FirstJetDifferentiationPackage k H) :
    Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H 1) k 1 ≃ₗ[k]
      LieModule.Cohomology.cohomology k (TangentLie k (jetKernelHopfAlgebra k H 1))
        (TrivialLieModule k (TangentLie k (jetKernelHopfAlgebra k H 1)) k) 1 :=
  LinearEquiv.ofBijective _ P.firstCohomologyCEBijective

/-- Primitive regular functions on the first congruence kernel `ker(J₂G → G)` identify linearly
with the cotangent space `Ω¹_{G,e}` of `G` at the identity. -/
def primitiveEquivCotangent (P : FirstJetDifferentiationPackage k H) :
    PrimitiveFunctions k (jetKernelHopfAlgebra k H 1) ≃ₗ[k] Bialgebra.CotangentSpace k H :=
  ((vectorPrimitiveEquiv k (Bialgebra.CotangentSpace k H)).trans
    (coordinatePrimitiveEquiv P.vectorEquiv)).symm

/-- First rational cohomology of the first congruence kernel `ker(J₂G → G)` identifies linearly
with the cotangent space `Ω¹_{G,e}`. -/
def firstCohomologyEquivCotangent (P : FirstJetDifferentiationPackage k H) :
    Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H 1) k 1 ≃ₗ[k]
      Bialgebra.CotangentSpace k H :=
  (rationalFirstCohomologyIsoPrimitive k (jetKernelHopfAlgebra k H 1)).toLinearEquiv.trans
    P.primitiveEquivCotangent

/-- First categorical CE cohomology of the tangent Lie algebra of `ker(J₂G → G)` identifies
linearly with the cotangent space `Ω¹_{G,e}`. -/
def firstTangentCEEquivCotangent (P : FirstJetDifferentiationPackage k H) :
    LieModule.Cohomology.cohomology k (TangentLie k (jetKernelHopfAlgebra k H 1))
        (TrivialLieModule k (TangentLie k (jetKernelHopfAlgebra k H 1)) k) 1 ≃ₗ[k]
      Bialgebra.CotangentSpace k H :=
  P.firstCohomologyCEEquiv.symm.trans P.firstCohomologyEquivCotangent

end FirstJetDifferentiationPackage

end DeRhamCE

/-! ## Section 2: Rank-Two `SL₂`/`PGL₂` Congruence-Kernel Étale Transfer & Cohomology -/

section RankTwoJetKernels

attribute [local instance] Comodule.trivial

/-- Bundled arc-kernel quotient representation package for a formally smooth commutative Hopf
algebra `H` at jet level `N` (Paper X Lemma 7.9, lines 4892–4901). Over every test `k`-algebra
`R`, the finite coordinate Hopf algebra `jetKernelHopfAlgebra k H N` represents `K₁/K_{N+1}`. -/
structure ArcKernelQuotientPackage (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] (N : ℕ) where
  /-- Over every test `k`-algebra `R`, `jetKernelHopfAlgebra k H N` represents `K₁ / K_{N+1}`. -/
  quotientEquiv : ∀ (R : Type) [CommRing R] [Algebra k R],
    (HopfAlgebra.jetProjection k H R 1).ker ⧸ (arcKernelJetProjection k H R N).ker ≃*
      WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R)
  /-- Surjectivity of jet projection `G(R⟦X⟧) → G(R[X]/(X^{N+1}))` over every test algebra. -/
  jetProjSurj : ∀ (R : Type) [CommRing R] [Algebra k R],
    Function.Surjective (HopfAlgebra.jetProjection k H R (N + 1))
  /-- Surjectivity of the arc-kernel projection onto the finite congruence kernel. -/
  arcKernelProjSurj : ∀ (R : Type) [CommRing R] [Algebra k R],
    Function.Surjective (arcKernelJetProjection k H R N)
  /-- The kernel of `arcKernelJetProjection` is the `(N + 1)`-st congruence subgroup inside `K₁`. -/
  projectionKerEq : ∀ (R : Type) [CommRing R] [Algebra k R],
    (arcKernelJetProjection k H R N).ker =
      (HopfAlgebra.congruenceSubgroup k H
        (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (N + 1)})).comap
        (HopfAlgebra.jetProjection k H R 1).ker.subtype
  /-- The first jet projection kernel coincides with the kernel of evaluation at zero. -/
  firstJetKerEqEvalZero : ∀ (R : Type) [CommRing R] [Algebra k R],
    (HopfAlgebra.jetProjection k H R 1).ker =
      (HopfAlgebra.positiveLoopEvalZero k H R).ker

namespace ArcKernelQuotientPackage

/-- Canonical arc-kernel quotient package for any formally smooth Hopf algebra `H`. -/
def canonical (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] (N : ℕ) : ArcKernelQuotientPackage k H N where
  quotientEquiv := fun R _ _ ↦ arcKernelQuotientEquiv k H R N
  jetProjSurj := fun R _ _ ↦ jetProjection_surjective k H R N
  arcKernelProjSurj := fun R _ _ ↦ arcKernelJetProjection_surjective k H R N
  projectionKerEq := fun R _ _ ↦ arcKernelJetProjection_ker k H R N
  firstJetKerEqEvalZero := fun R _ _ ↦ firstJetProjection_ker k H R

end ArcKernelQuotientPackage

/-- Away from characteristic two, the central isogeny `SL₂ → PGL₂` is étale
(Paper X lines 5620–5637). -/
theorem sl2ConjugationMap_etale_of_two_ne_zero_assembly {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (SpecialLinear.conjugationMap 2 K).hom.toAlgHom.toRingHom.Etale :=
  sl2ConjugationMap_etale_of_two_ne_zero K h2

/-- Every `SL₂` congruence-kernel matrix over any commutative ring differs from the identity by a
nilpotent matrix. -/
theorem sl2JetMatrix_nilpotent_sub_one (R : Type) [CommRing R] (N : ℕ) (g : SL2JetMatrix R N) :
    IsNilpotent (g.val.val - 1) :=
  sl2JetMatrix_isNilpotent_sub_one R N g

/-- Bundled rank-two `SL₂`/`PGL₂` congruence-kernel package at jet level `N` in characteristic
zero, unifying `SL2JetComparison`, `PGL2JetComparison`, `ComparisonNaturality`, and
`ArcKernelJets` (Paper X Lemma 7.9, lines 4830–4913). -/
structure RankTwoJetKernelPackage (k : Type) [Field k] [CharZero k] (N : ℕ) where
  /-- De Rham–CE package for the finite `SL₂` congruence kernel at level `N`. -/
  sl2DeRhamCE : UnipotentDeRhamCEPackage k (SL2JetKernel k N) (Fin 3 × Fin N)
  /-- De Rham–CE package for the finite `PGL₂` congruence kernel at level `N`. -/
  pgl2DeRhamCE : UnipotentDeRhamCEPackage k (PGL2JetKernel k N) (Fin 3 × Fin N)
  /-- Étaleness of the central isogeny `SL₂ → PGL₂`. -/
  etaleConjugation : (SpecialLinear.conjugationMap 2 k).hom.toAlgHom.toRingHom.Etale
  /-- Bialgebra equivalence identifying the finite `PGL₂` and `SL₂` congruence kernels. -/
  etaleKernelEquiv : PGL2JetKernel k N ≃ₐc[k] SL2JetKernel k N
  /-- Arc-kernel quotient representation package for `SL₂`. -/
  sl2ArcQuotient : ArcKernelQuotientPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N
  /-- Arc-kernel quotient representation package for `PGL₂`. -/
  pgl2ArcQuotient : ArcKernelQuotientPackage k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N

namespace RankTwoJetKernelPackage

variable (k : Type) [Field k] [CharZero k] (N : ℕ)

/-- Canonical rank-two congruence-kernel package at jet level `N` in characteristic zero. -/
def canonical : RankTwoJetKernelPackage k N where
  sl2DeRhamCE := ⟨sl2JetKernelPolynomialEquiv k N⟩
  pgl2DeRhamCE := ⟨pgl2JetKernelPolynomialEquiv k N⟩
  etaleConjugation := sl2ConjugationMap_etale k
  etaleKernelEquiv := pgl2JetKernelEquivSL2 k N
  sl2ArcQuotient := ArcKernelQuotientPackage.canonical k _ N
  pgl2ArcQuotient := ArcKernelQuotientPackage.canonical k _ N

variable {k N}

/-- Homotopy equivalence of rational and tangent CE complexes for `SL2JetKernel k N`. -/
def sl2CochainHomotopyEquiv (P : RankTwoJetKernelPackage k N) :
    HomotopyEquiv (Comodule.hochschildComplex k (SL2JetKernel k N) k)
      (LieModule.Cohomology.cochainComplex k (TangentLie k (SL2JetKernel k N))
        (TangentScalarModule k (SL2JetKernel k N))) :=
  P.sl2DeRhamCE.cochainHomotopyEquiv

/-- Homotopy equivalence of rational and tangent CE complexes for `PGL2JetKernel k N`. -/
def pgl2CochainHomotopyEquiv (P : RankTwoJetKernelPackage k N) :
    HomotopyEquiv (Comodule.hochschildComplex k (PGL2JetKernel k N) k)
      (LieModule.Cohomology.cochainComplex k (TangentLie k (PGL2JetKernel k N))
        (TangentScalarModule k (PGL2JetKernel k N))) :=
  P.pgl2DeRhamCE.cochainHomotopyEquiv

/-- All-degree rational/CE cohomology isomorphism for `SL2JetKernel k N`. -/
def sl2CohomologyCEIso (P : RankTwoJetKernelPackage k N) (n : ℕ) :
    Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n ≅
      LieModule.Cohomology.cohomology k (TangentLie k (SL2JetKernel k N))
        (TangentScalarModule k (SL2JetKernel k N)) n :=
  P.sl2DeRhamCE.cohomologyCEIso n

/-- All-degree rational/CE cohomology isomorphism for `PGL2JetKernel k N`. -/
def pgl2CohomologyCEIso (P : RankTwoJetKernelPackage k N) (n : ℕ) :
    Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n ≅
      LieModule.Cohomology.cohomology k (TangentLie k (PGL2JetKernel k N))
        (TangentScalarModule k (PGL2JetKernel k N)) n :=
  P.pgl2DeRhamCE.cohomologyCEIso n

/-- Degree-one rational/CE differentiation is bijective for `SL2JetKernel k N`. -/
theorem sl2FirstCohomologyCE_bijective (P : RankTwoJetKernelPackage k N) :
    Function.Bijective (firstCohomologyCEDifferentiation k (SL2JetKernel k N)) :=
  P.sl2DeRhamCE.firstCohomologyCE_bijective

/-- Degree-one rational/CE differentiation is bijective for `PGL2JetKernel k N`. -/
theorem pgl2FirstCohomologyCE_bijective (P : RankTwoJetKernelPackage k N) :
    Function.Bijective (firstCohomologyCEDifferentiation k (PGL2JetKernel k N)) :=
  P.pgl2DeRhamCE.firstCohomologyCE_bijective

/-- The étale central isogeny induces a Lie algebra equivalence on finite congruence-kernel
tangents. -/
def etaleTangentLieEquiv (P : RankTwoJetKernelPackage k N) :
    TangentLie k (SL2JetKernel k N) ≃ₗ⁅k⁆ TangentLie k (PGL2JetKernel k N) :=
  coordinateTangentEquiv P.etaleKernelEquiv

/-- The rational/CE cochain comparisons for `PGL2JetKernel` and `SL2JetKernel` commute up to
homotopy under the étale central isogeny. -/
def etaleCochainComparisonNaturality (P : RankTwoJetKernelPackage k N) :
    Homotopy
      (trivialCochainComplexMap P.etaleKernelEquiv.toBialgHom ≫ P.sl2CochainHomotopyEquiv.hom)
      (P.pgl2CochainHomotopyEquiv.hom ≫ tangentCEPullback P.etaleKernelEquiv) :=
  P.pgl2DeRhamCE.cochainNaturalityHomotopy P.sl2DeRhamCE P.etaleKernelEquiv

/-- Commuting naturality square on all-degree cohomology between `PGL2JetKernel k N` and
`SL2JetKernel k N` under the étale central isogeny. -/
theorem etaleCohomologyComparisonNaturality (P : RankTwoJetKernelPackage k N) (n : ℕ) :
    (rationalCohomologyIsoOfBialgEquiv P.etaleKernelEquiv n).hom ≫
        (P.sl2CohomologyCEIso n).hom =
      (P.pgl2CohomologyCEIso n).hom ≫
        (tangentCECohomologyIsoOfBialgEquiv P.etaleKernelEquiv n).hom :=
  P.pgl2DeRhamCE.cohomologyNaturality P.sl2DeRhamCE P.etaleKernelEquiv n

/-- All-degree rational cohomology isomorphism between `PGL2JetKernel k N` and
`SL2JetKernel k N` induced by the étale central isogeny. -/
def pgl2EquivSL2CohomologyIso (P : RankTwoJetKernelPackage k N) (n : ℕ) :
    Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n ≅
      Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n :=
  rationalCohomologyIsoOfBialgEquiv P.etaleKernelEquiv n

/-- All-degree tangent CE cohomology isomorphism between `PGL2JetKernel k N` and
`SL2JetKernel k N` induced by the étale central isogeny. -/
def pgl2EquivSL2TangentCEIso (P : RankTwoJetKernelPackage k N) (n : ℕ) :
    LieModule.Cohomology.cohomology k (TangentLie k (PGL2JetKernel k N))
        (TangentScalarModule k (PGL2JetKernel k N)) n ≅
      LieModule.Cohomology.cohomology k (TangentLie k (SL2JetKernel k N))
        (TangentScalarModule k (SL2JetKernel k N)) n :=
  tangentCECohomologyIsoOfBialgEquiv P.etaleKernelEquiv n

/-- Over every test `k`-algebra `R`, the étale central isogeny identifies the finite arc-kernel
quotients `(K₁/K_{N+1})(SL₂)(R) ≃* (K₁/K_{N+1})(PGL₂)(R)`. -/
def etaleArcKernelQuotientEquiv (P : RankTwoJetKernelPackage k N)
    (R : Type) [CommRing R] [Algebra k R] :
    ((HopfAlgebra.jetProjection k (SpecialLinear.coordinateHopfAlgebra k 2) R 1).ker ⧸
        (arcKernelJetProjection k (SpecialLinear.coordinateHopfAlgebra k 2) R N).ker) ≃*
      ((HopfAlgebra.jetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) R 1).ker ⧸
        (arcKernelJetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) R N).ker) :=
  (P.sl2ArcQuotient.quotientEquiv R).trans <|
    (MonoidHom.toMulEquiv
      (BialgHom.mapDomain P.etaleKernelEquiv.toBialgHom)
      (BialgHom.mapDomain P.etaleKernelEquiv.symm.toBialgHom)
      (by rw [← BialgHom.mapDomain_comp, P.etaleKernelEquiv.comp_symm, BialgHom.mapDomain_id])
      (by rw [← BialgHom.mapDomain_comp, P.etaleKernelEquiv.symm_comp,
        BialgHom.mapDomain_id])).trans
      (P.pgl2ArcQuotient.quotientEquiv R).symm

end RankTwoJetKernelPackage

end RankTwoJetKernels

/-! ## Section 3: Restricted Relative Current Acyclicity & Paper X Lemma 7.9 Assembly -/

section Lemma79Assembly

attribute [local instance] Comodule.trivial

/-- Inclusion of the fixed-weight `w` relative CE complex into the restricted direct-sum relative
CE complex. -/
def weightToRestrictedComplex (k : Type) [Field k] (w : ℕ) :
    weightRelativeComplex k w ⟶ restrictedRelativeComplex k where
  f n := ModuleCat.ofHom (DirectSum.lof k ℕ (fun w' ↦ weightRelativeCochains k w' n) w)
  comm' i j hij := by
    obtain rfl : j = i + 1 := by simpa using hij.symm
    rw [restrictedRelativeComplex_d_succ]
    simp only [weightRelativeComplex, LieModule.Cohomology.cochainSubcomplex_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (ω : weightRelativeCochains k w i)
    change restrictedRelativeD k i
        (DirectSum.lof k ℕ (fun w' ↦ weightRelativeCochains k w' i) w ω) =
      DirectSum.lof k ℕ (fun w' ↦ weightRelativeCochains k w' (i + 1)) w
        (LieModule.Cohomology.cochainSubcomplexD (weightRelativeCochains k w)
          (fun _ _ ↦ d_mem_weightRelativeCochains k) i ω)
    rw [restrictedRelativeD, DirectSum.lmap_lof]

/-- Projection from the restricted direct-sum relative CE complex onto its weight-`w` summand. -/
def restrictedToWeightComplex (k : Type) [Field k] (w : ℕ) :
    restrictedRelativeComplex k ⟶ weightRelativeComplex k w where
  f n := ModuleCat.ofHom (DirectSum.component k ℕ (fun w' ↦ weightRelativeCochains k w' n) w)
  comm' i j hij := by
    obtain rfl : j = i + 1 := by simpa using hij.symm
    rw [restrictedRelativeComplex_d_succ]
    simp only [weightRelativeComplex, LieModule.Cohomology.cochainSubcomplex_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (ω : RestrictedRelativeCochains k i)
    change LieModule.Cohomology.cochainSubcomplexD (weightRelativeCochains k w)
        (fun _ _ ↦ d_mem_weightRelativeCochains k) i (ω w) =
      (restrictedRelativeD k i ω) w
    rw [restrictedRelativeD, DirectSum.lmap_apply]

/-- Every fixed-weight relative CE complex `weightRelativeComplex k w` is a categorical retract
of `restrictedRelativeComplex k`. -/
theorem weightToRestrictedComplex_comp_restrictedToWeightComplex (k : Type) [Field k] (w : ℕ) :
    weightToRestrictedComplex k w ≫ restrictedToWeightComplex k w = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (ω : weightRelativeCochains k w n)
  change (DirectSum.lof k ℕ (fun w'' ↦ weightRelativeCochains k w'' n) w ω) w = ω
  exact DFinsupp.single_eq_same

/-- Distinct weight summands are orthogonal under the inclusion and projection chain maps. -/
theorem weightToRestrictedComplex_comp_restrictedToWeightComplex_of_ne (k : Type) [Field k]
    {w w' : ℕ} (hne : w ≠ w') :
    weightToRestrictedComplex k w ≫ restrictedToWeightComplex k w' = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (ω : weightRelativeCochains k w n)
  change (DirectSum.lof k ℕ (fun w'' ↦ weightRelativeCochains k w'' n) w ω) w' = 0
  exact DFinsupp.single_eq_of_ne hne.symm

/-- Complete assembly package for Paper X Lemma 7.9 (lines 4830–4913; C9 / III.4) in
characteristic zero, uniting restricted relative current acyclicity (`Restricted`, `Weights`),
rank-two finite-jet relative comparisons (`RankTwoRelativeComparison`, `ConstantLieInvariants`),
and rational cohomology vanishing of `SL₂[[u]]` and `PGL₂[[u]]` (`RankTwoArcCohomology`). -/
structure Lemma79RestrictedCurrentPackage (k : Type) [Field k] [CharZero k] where
  /-- Degree-zero rational cohomology `H⁰(SL₂[[u]], k) ≅ k`. -/
  sl2ArcZeroIso : rationalCohomology k (SL2Arc k) 0 ≅ ModuleCat.of k k
  /-- Degree-zero rational cohomology `H⁰(PGL₂[[u]], k) ≅ k`. -/
  pgl2ArcZeroIso : rationalCohomology k (PGL2Arc k) 0 ≅ ModuleCat.of k k
  /-- Level-`N` rank-two congruence-kernel étale/de Rham/CE packages. -/
  jetKernelPackage : ∀ N : ℕ, RankTwoJetKernelPackage k N
  /-- Constant Lie invariance of the `SL₂` finite-jet comparison. -/
  sl2ConstantLieInvariant : ∀ (N w : ℕ),
    ConstantInvariantComparison k (SpecialLinear.coordinateHopfAlgebra k 2) N w
      (sl2JetKernelLieEquivPositiveCurrent k N)
  /-- Constant Lie invariance of the `PGL₂` finite-jet comparison. -/
  pgl2ConstantLieInvariant : ∀ (N w : ℕ),
    ConstantInvariantComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w
      (pgl2JetKernelLieEquivPositiveCurrent k N)
  /-- Step B finite-jet weightwise quasi-isomorphisms for `SL₂`. -/
  sl2FiniteComparison : FiniteJetWeightComparison k (SpecialLinear.coordinateHopfAlgebra k 2)
  /-- Step B finite-jet weightwise quasi-isomorphisms for `PGL₂`. -/
  pgl2FiniteComparison : FiniteJetWeightComparison k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Fixed-weight relative CE exactness in positive degrees. -/
  weightRelativeExact : ∀ (w n : ℕ),
    Function.Exact
      (LieModule.Cohomology.cochainSubcomplexD (weightRelativeCochains k w)
        (fun _ _ ↦ d_mem_weightRelativeCochains k) n)
      (LieModule.Cohomology.cochainSubcomplexD (weightRelativeCochains k w)
        (fun _ _ ↦ d_mem_weightRelativeCochains k) (n + 1))
  /-- Positive-degree cohomology vanishing of each fixed-weight relative CE complex. -/
  weightRelativeCohomologyZero : ∀ (w n : ℕ),
    IsZero ((weightRelativeComplex k w).homology (n + 1))
  /-- Exactness of the restricted direct-sum relative CE differential in positive degrees. -/
  restrictedRelativeExact : ∀ (n : ℕ),
    Function.Exact (restrictedRelativeD k n) (restrictedRelativeD k (n + 1))
  /-- Positive-degree cohomology vanishing of the restricted relative CE complex. -/
  restrictedRelativeCohomologyZero : ∀ (n : ℕ),
    IsZero ((restrictedRelativeComplex k).homology (n + 1))
  /-- Paper X Lemma 7.9: positive-degree rational cohomology vanishing of `SL₂[[u]]` and
  `PGL₂[[u]]`. -/
  arcCohomology : CohomologyOfRankTwoArcs k

namespace Lemma79RestrictedCurrentPackage

/-- Canonical characteristic-zero assembly of Paper X Lemma 7.9. -/
def canonical (k : Type) [Field k] [CharZero k] : Lemma79RestrictedCurrentPackage k where
  sl2ArcZeroIso := rationalCohomologyZeroIso k (SL2Arc k)
  pgl2ArcZeroIso := rationalCohomologyZeroIso k (PGL2Arc k)
  jetKernelPackage := RankTwoJetKernelPackage.canonical k
  sl2ConstantLieInvariant := fun N w n x ↦
    sl2JetTangentCE_lie_invariant k N _ (fixedJetWeightCochain_arcFixed k N w n x)
  pgl2ConstantLieInvariant := fun N w n x ↦
    pgl2JetTangentCE_lie_invariant k N _ (fixedJetWeightCochain_arcFixed k N w n x)
  sl2FiniteComparison := sl2FiniteJetWeightComparison_of_invariant k fun N w n x ↦
    sl2JetTangentCE_lie_invariant k N _ (fixedJetWeightCochain_arcFixed k N w n x)
  pgl2FiniteComparison := pgl2FiniteJetWeightComparison_of_invariant k fun N w n x ↦
    pgl2JetTangentCE_lie_invariant k N _ (fixedJetWeightCochain_arcFixed k N w n x)
  weightRelativeExact := weightRelativeD_exact k
  weightRelativeCohomologyZero := weightRelativeCohomologyVanishes k
  restrictedRelativeExact := restrictedRelativeD_exact k
  restrictedRelativeCohomologyZero := restrictedRelativeCohomologyVanishes k
  arcCohomology := cohomologyOfRankTwoArcs k

variable {k : Type} [Field k] [CharZero k]

/-- Every restricted relative cocycle in degree `n + 1` admits a restricted relative primitive. -/
theorem exists_restrictedRelative_primitive (P : Lemma79RestrictedCurrentPackage k) (n : ℕ)
    (ω : RestrictedRelativeCochains k (n + 1)) (hω : restrictedRelativeD k (n + 1) ω = 0) :
    ∃ θ : RestrictedRelativeCochains k n, restrictedRelativeD k n θ = ω :=
  (P.restrictedRelativeExact n ω).mp hω

/-- Categorical exactness of `restrictedRelativeComplex k` at every positive degree `n + 1`. -/
theorem restrictedRelativeComplex_exactAt (P : Lemma79RestrictedCurrentPackage k) (n : ℕ) :
    (restrictedRelativeComplex k).ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (P.restrictedRelativeCohomologyZero n)

/-- Positive-degree rational cohomology of `SL₂[[u]]` vanishes (Paper X Lemma 7.9). -/
theorem sl2ArcPositiveCohomology_isZero (P : Lemma79RestrictedCurrentPackage k) (n : ℕ) :
    IsZero (rationalCohomology k (SL2Arc k) (n + 1)) :=
  P.arcCohomology.1 n

/-- Positive-degree rational cohomology of `PGL₂[[u]]` vanishes in characteristic zero
(Paper X Lemma 7.9). -/
theorem pgl2ArcPositiveCohomology_isZero (P : Lemma79RestrictedCurrentPackage k) (n : ℕ) :
    IsZero (rationalCohomology k (PGL2Arc k) (n + 1)) :=
  P.arcCohomology.2 two_ne_zero n

/-- `SL₂[[u]]` has no nonzero primitive regular functions in characteristic zero. -/
theorem sl2Arc_primitive_subsingleton (P : Lemma79RestrictedCurrentPackage k) :
    Subsingleton (PrimitiveFunctions k (SL2Arc k)) :=
  subsingleton_primitiveFunctions_of_isZero_cohomology_one (P.sl2ArcPositiveCohomology_isZero 0)

/-- `PGL₂[[u]]` has no nonzero primitive regular functions in characteristic zero. -/
theorem pgl2Arc_primitive_subsingleton (P : Lemma79RestrictedCurrentPackage k) :
    Subsingleton (PrimitiveFunctions k (PGL2Arc k)) :=
  subsingleton_primitiveFunctions_of_isZero_cohomology_one (P.pgl2ArcPositiveCohomology_isZero 0)

end Lemma79RestrictedCurrentPackage

end Lemma79Assembly

/-! ## Section 4: Adjoint Kernel Primitivity & Categorical Unipotent Nilpotence Bridge -/

section CategoricalUnipotence

open CategoryTheory Category Limits Pretriangulated ExoticS4.Strict

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A natural endomorphism `u : F ⟶ F` is unipotent of exponent `r` at an object `X` if the
`r`-th power of its defect `u - 𝟙 F` vanishes at `X` (Paper F l.1466–1470, 1480–1482). -/
def IsUnipotentAt [Preadditive D] {F : C ⥤ D} (u : F ⟶ F) (X : C) (r : ℕ) : Prop :=
  natPow (u - 𝟙 F) X r = 0

/-- Monotonicity of vanishing exponents for `natPow`. -/
theorem natPow_eq_zero_of_le [Preadditive D] {F : C ⥤ D} (n : F ⟶ F) (X : C) {r s : ℕ}
    (hr : natPow n X r = 0) (hle : r ≤ s) : natPow n X s = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [natPow_add, hr, zero_comp]

/-- On a zero object in the target, every natural endomorphism has vanishing first power. -/
theorem natPow_one_of_isZero [Preadditive D] {F : C ⥤ D} (n : F ⟶ F) {X : C}
    (hX : IsZero (F.obj X)) : natPow n X 1 = 0 :=
  hX.eq_of_src _ _

/-- `natPow n X r` coincides with the `r`-th power of `End.of (n.app X)` in the endomorphism
ring `End (F.obj X)`. -/
theorem natPow_eq_end_pow {F : C ⥤ D} (n : F ⟶ F) (X : C) (r : ℕ) :
    End.of (natPow n X r) = (End.of (n.app X)) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [natPow, pow_succ, ← ih]
    rfl

/-- Binomial nilpotence for objectwise-commuting natural endomorphisms: if `m` and `n` commute
at `X` with `m^r = 0` and `n^s = 0`, then `(m + n)^(r + s) = 0` at `X`. -/
theorem natPow_add_eq_zero_of_comm [Preadditive D] {F : C ⥤ D} (m n : F ⟶ F) (X : C)
    (hcomm : m.app X ≫ n.app X = n.app X ≫ m.app X) {r s : ℕ}
    (hm : natPow m X r = 0) (hn : natPow n X s = 0) :
    natPow (m + n) X (r + s) = 0 := by
  have hme : (End.of (m.app X)) ^ r = 0 := by
    rw [← natPow_eq_end_pow, hm]
    rfl
  have hne : (End.of (n.app X)) ^ s = 0 := by
    rw [← natPow_eq_end_pow, hn]
    rfl
  have hc : Commute (End.of (m.app X)) (End.of (n.app X)) := by
    apply End.ext
    exact hcomm.symm
  suffices hsum : End.of (natPow (m + n) X (r + s)) = 0 from congrArg End.asHom hsum
  rw [natPow_eq_end_pow]
  change (End.of (m.app X) + End.of (n.app X)) ^ (r + s) = 0
  rw [hc.add_pow]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hkr : r ≤ k
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkr
    rw [pow_add, hme, zero_mul, zero_mul, zero_mul]
  · have hns : s ≤ r + s - k := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hns
    rw [ht, pow_add, hne, zero_mul, mul_zero, zero_mul]

/-- Unipotence is monotone in the nilpotence exponent. -/
theorem isUnipotentAt_of_le [Preadditive D] {F : C ⥤ D} {u : F ⟶ F} {X : C} {r s : ℕ}
    (hu : IsUnipotentAt u X r) (hle : r ≤ s) : IsUnipotentAt u X s :=
  natPow_eq_zero_of_le (u - 𝟙 F) X hu hle

/-- **Retract closure of unipotence.** If `u : F ⟶ F` is unipotent of exponent `r` at `Y` and
`X` is a retract of `Y`, then `u` is unipotent of exponent `r` at `X`. -/
theorem isUnipotentAt_of_retract [Preadditive D] {F : C ⥤ D} (u : F ⟶ F) {X Y : C}
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) {r : ℕ} (hY : IsUnipotentAt u Y r) :
    IsUnipotentAt u X r :=
  natTrans_pow_eq_zero_of_retract (u - 𝟙 F) i p h hY

/-- **Composition of commuting unipotent natural endomorphisms.** If `u` and `v` commute at `X`
and are unipotent of exponents `r` and `s` at `X`, then `u ≫ v` is unipotent of exponent
`r + s` at `X`. -/
theorem isUnipotentAt_comp_of_comm [Preadditive D] {F : C ⥤ D} (u v : F ⟶ F) (X : C)
    (hcomm : u.app X ≫ v.app X = v.app X ≫ u.app X) {r s : ℕ}
    (hu : IsUnipotentAt u X r) (hv : IsUnipotentAt v X s) :
    IsUnipotentAt (u ≫ v) X (r + s) := by
  unfold IsUnipotentAt at hu hv ⊢
  let a : End (F.obj X) := End.of (u.app X - 𝟙 (F.obj X))
  let b : End (F.obj X) := End.of (v.app X - 𝟙 (F.obj X))
  let c : End (F.obj X) := End.of (v.app X)
  have ha : a ^ r = 0 := by
    rw [show a = End.of ((u - 𝟙 F).app X) from rfl, ← natPow_eq_end_pow, hu]
    rfl
  have hb : b ^ s = 0 := by
    rw [show b = End.of ((v - 𝟙 F).app X) from rfl, ← natPow_eq_end_pow, hv]
    rfl
  have hdecomp : End.of ((u ≫ v - 𝟙 F).app X) = a * c + b := by
    apply End.ext
    change u.app X ≫ v.app X - 𝟙 (F.obj X) =
      v.app X ≫ (u.app X - 𝟙 (F.obj X)) + (v.app X - 𝟙 (F.obj X))
    rw [Preadditive.comp_sub, comp_id, hcomm]
    abel
  have hac_comm : Commute a c := by
    apply End.ext
    change v.app X ≫ (u.app X - 𝟙 (F.obj X)) = (u.app X - 𝟙 (F.obj X)) ≫ v.app X
    rw [Preadditive.comp_sub, Preadditive.sub_comp, comp_id, id_comp, hcomm]
  have hab_comm : Commute (a * c) b := by
    have hbc : Commute c b := by
      apply End.ext
      change (v.app X - 𝟙 (F.obj X)) ≫ v.app X = v.app X ≫ (v.app X - 𝟙 (F.obj X))
      rw [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, comp_id]
    have hab : Commute a b := by
      apply End.ext
      change (v.app X - 𝟙 (F.obj X)) ≫ (u.app X - 𝟙 (F.obj X)) =
        (u.app X - 𝟙 (F.obj X)) ≫ (v.app X - 𝟙 (F.obj X))
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, comp_id, hcomm]
      abel
    exact hab.mul_left hbc
  have hac_pow : (a * c) ^ r = 0 := by
    rw [hac_comm.mul_pow, ha, zero_mul]
  suffices hpow : End.of (natPow (u ≫ v - 𝟙 F) X (r + s)) = 0 from congrArg End.asHom hpow
  rw [natPow_eq_end_pow, hdecomp, hab_comm.add_pow]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hkr : r ≤ k
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkr
    rw [pow_add, hac_pow, zero_mul, zero_mul, zero_mul]
  · have hns : s ≤ r + s - k := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hns
    rw [ht, pow_add, hb, zero_mul, mul_zero, zero_mul]

section ShiftNilpotent

variable [HasShift C ℤ] [Preadditive D]

/-- The shift-invariant nilpotence predicate of a natural endomorphism `n : F ⟶ F`: objects `X`
on whose every shift `X⟦m⟧` some finite power of `n` vanishes (Paper F l.1466–1470). -/
def shiftInvariantNilpotent (F : C ⥤ D) (n : F ⟶ F) : ObjectProperty C :=
  fun X ↦ ∀ m : ℤ, ∃ r : ℕ, natPow n (X⟦m⟧) r = 0

/-- Every zero object satisfies `shiftInvariantNilpotent`. -/
theorem shiftInvariantNilpotent_of_isZero [Preadditive C] [∀ m : ℤ, (shiftFunctor C m).Additive]
    (F : C ⥤ D) [F.Additive] (n : F ⟶ F) {X : C} (hX : IsZero X) :
    shiftInvariantNilpotent F n X := by
  intro m
  refine ⟨1, natPow_one_of_isZero n ?_⟩
  exact F.map_isZero ((shiftFunctor C m).map_isZero hX)

/-- `shiftInvariantNilpotent` is closed under all shifts `X⟦k⟧`. -/
theorem shiftInvariantNilpotent_shift (F : C ⥤ D) (n : F ⟶ F) {X : C}
    (hX : shiftInvariantNilpotent F n X) (k : ℤ) :
    shiftInvariantNilpotent F n (X⟦k⟧) := by
  intro m
  obtain ⟨r, hr⟩ := hX (k + m)
  let e : (X⟦k⟧)⟦m⟧ ≅ X⟦k + m⟧ := (shiftFunctorAdd' C k m (k + m) rfl).symm.app X
  exact ⟨r, natTrans_pow_eq_zero_of_retract n e.hom e.inv e.hom_inv_id hr⟩

/-- `shiftInvariantNilpotent` is closed under retracts. -/
theorem shiftInvariantNilpotent_of_retract (F : C ⥤ D) (n : F ⟶ F) {X Y : C}
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) (hY : shiftInvariantNilpotent F n Y) :
    shiftInvariantNilpotent F n X := by
  intro m
  obtain ⟨r, hr⟩ := hY m
  refine ⟨r, natTrans_pow_eq_zero_of_retract n ((shiftFunctor C m).map i)
    ((shiftFunctor C m).map p) ?_ hr⟩
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]

end ShiftNilpotent

section Triangulated

variable [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D] [Preadditive C]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Triangle step for unipotence** (Paper F l.1480–1482). If `u : F ⟶ F` is unipotent of
exponent `r` on `T.obj₁⟦1⟧` and exponent `s` on `T.obj₂` in a distinguished triangle `T`, then
`u` is unipotent of exponent `r + s` on `T.obj₃`. -/
theorem isUnipotentAt_of_distinguished (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (u : F ⟶ F) (T : Triangle C) (hT : T ∈ distTriang C) {r s : ℕ}
    (h₁ : IsUnipotentAt u (T.obj₁⟦(1 : ℤ)⟧) r) (h₂ : IsUnipotentAt u T.obj₂ s) :
    IsUnipotentAt u T.obj₃ (r + s) :=
  natTrans_pow_eq_zero_of_distinguished F (u - 𝟙 F) T hT h₁ h₂

/-- `shiftInvariantNilpotent` is closed under taking the third vertex of any distinguished
triangle (Paper F l.1466–1470, 1480–1482). -/
theorem shiftInvariantNilpotent_of_distinguished (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (n : F ⟶ F) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : shiftInvariantNilpotent F n T.obj₁) (h₂ : shiftInvariantNilpotent F n T.obj₂) :
    shiftInvariantNilpotent F n T.obj₃ := by
  intro m
  have hTm : (Triangle.shiftFunctor C m).obj T ∈ distTriang C :=
    Triangle.shift_distinguished T hT m
  obtain ⟨r, hr⟩ := (shiftInvariantNilpotent_shift F n h₁ m) 1
  obtain ⟨s, hs⟩ := h₂ m
  exact ⟨r + s, natTrans_pow_eq_zero_of_distinguished F n ((Triangle.shiftFunctor C m).obj T)
    hTm hr hs⟩

/-- Bundled triangulated unipotence propagation bridge for a triangulated functor `F : C ⥤ D`
and a natural endomorphism `u : F ⟶ F` (Paper F l.1466–1470, 1480–1482). -/
structure UnipotentNatEndoBridge (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] where
  /-- The natural endomorphism whose defect `u - 𝟙 F` is tested for nilpotence. -/
  endo : F ⟶ F

namespace UnipotentNatEndoBridge

variable {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]

/-- The defect natural endomorphism `u - 𝟙 F`. -/
def defect (B : UnipotentNatEndoBridge F) : F ⟶ F := B.endo - 𝟙 F

/-- Unipotence passes to retracts with unchanged exponent. -/
theorem retract (B : UnipotentNatEndoBridge F) {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X)
    (h : i ≫ p = 𝟙 X) {r : ℕ} (hY : IsUnipotentAt B.endo Y r) :
    IsUnipotentAt B.endo X r :=
  isUnipotentAt_of_retract B.endo i p h hY

/-- Unipotence passes through distinguished triangles with additive exponents. -/
theorem distinguished (B : UnipotentNatEndoBridge F) (T : Triangle C) (hT : T ∈ distTriang C)
    {r s : ℕ} (h₁ : IsUnipotentAt B.endo (T.obj₁⟦(1 : ℤ)⟧) r)
    (h₂ : IsUnipotentAt B.endo T.obj₂ s) :
    IsUnipotentAt B.endo T.obj₃ (r + s) :=
  isUnipotentAt_of_distinguished F B.endo T hT h₁ h₂

/-- The shift-invariant unipotence locus of `B.endo`. -/
def unipotentLocus (B : UnipotentNatEndoBridge F) : ObjectProperty C :=
  shiftInvariantNilpotent F B.defect

/-- The shift-invariant unipotence locus is closed under shifts, retracts, and distinguished
triangles. -/
theorem unipotentLocus_closed (B : UnipotentNatEndoBridge F) :
    (∀ {X : C} (k : ℤ), B.unipotentLocus X → B.unipotentLocus (X⟦k⟧)) ∧
    (∀ {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X →
      B.unipotentLocus Y → B.unipotentLocus X) ∧
    (∀ (T : Triangle C), T ∈ distTriang C →
      B.unipotentLocus T.obj₁ → B.unipotentLocus T.obj₂ → B.unipotentLocus T.obj₃) :=
  ⟨fun k hX ↦ shiftInvariantNilpotent_shift F B.defect hX k,
    fun i p h hY ↦ shiftInvariantNilpotent_of_retract F B.defect i p h hY,
    fun T hT h₁ h₂ ↦ shiftInvariantNilpotent_of_distinguished F B.defect T hT h₁ h₂⟩

end UnipotentNatEndoBridge

end Triangulated

end CategoricalUnipotence

section KernelTrivialityBridge

open _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra WithConv
open scoped MatrixGroups

/-- Bundled adjoint kernel-primitivity and 5-term inflation–restriction package for a short
exact sequence `H --f--> P --q--> N` in `CommHopfAlgCat k` (Paper X §7, lines 4796–4826). -/
structure KernelTrivialityPackage {k : Type u} [Field k]
    {H P N : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ P) (q : P ⟶ N) where
  /-- Exactness of the sequence `H --f--> P --q--> N` of commutative Hopf algebras. -/
  shortExact : IsShortExact f q

namespace KernelTrivialityPackage

variable {k : Type u} [Field k] {H P N : _root_.CommHopfAlgCat.{u} k}
  {f : H ⟶ P} {q : P ⟶ N}

/-- The rational adjoint `H`-comodule structure on `PrimitiveFunctions k N`. -/
abbrev adjointComodule (K : KernelTrivialityPackage f q) :
    Comodule k H (PrimitiveFunctions k N) :=
  adjointKernelPrimitiveComodule K.shortExact

/-- Exactness of the 5-term inflation–restriction sequence on primitives and `H²(H, k)`:
`0 → Prim(H) → Prim(P) → Prim(O(N))^H → H²(H, k)`. -/
theorem inflationRestrictionExact (K : KernelTrivialityPackage f q) :
    Function.Injective (primitiveMap k H f.hom) ∧
    LinearMap.ker (kernelPrimitiveRestrict K.shortExact) =
      LinearMap.range (primitiveMap k H f.hom) ∧
    LinearMap.ker (kernelPrimitiveTransgression K.shortExact) =
      LinearMap.range (kernelPrimitiveRestrict K.shortExact) :=
  ⟨primitiveMap_injective_of_isShortExact K.shortExact,
    ker_kernelPrimitiveRestrict_eq_range K.shortExact,
    ker_kernelPrimitiveTransgression_eq_range K.shortExact⟩

/-- Vanishing of `H²(H, k)` and `H¹(P, k)` forces every `H`-invariant primitive element of the
kernel `O(N)` to vanish. -/
theorem fixedKernelPrimitives_subsingleton (K : KernelTrivialityPackage f q)
    (hH2 : IsZero (rationalCohomology k H 2))
    (hP1 : IsZero (rationalCohomology k P 1)) :
    letI := K.adjointComodule
    Subsingleton (Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)) :=
  subsingleton_fixedSubcomodule_kernelPrimitive K.shortExact hH2
    (subsingleton_primitiveFunctions_of_isZero_cohomology_one hP1)

/-- If the kernel `O(N)` is unipotent with trivial adjoint `H`-coaction on `Prim(O(N))`, and
both `H²(H, k) = 0` and `H¹(P, k) = 0`, then `f : H ⟶ P` is a Hopf algebra isomorphism. -/
def isoOfUnipotentTrivialAction (K : KernelTrivialityPackage f q)
    (hH2 : IsZero (rationalCohomology k H 2))
    (hP1 : IsZero (rationalCohomology k P 1))
    (hact : letI := K.adjointComodule
      ∀ v : PrimitiveFunctions k N, Comodule.coact (R := k) (C := H) v = v ⊗ₜ[k] (1 : H))
    (hunip : unipotentCommHopfAlgProperty k N) :
    H ≅ P :=
  isoOfKernelUnipotentTrivialAction K.shortExact hH2
    (subsingleton_primitiveFunctions_of_isZero_cohomology_one hP1) hact hunip

/-- The forward morphism of `isoOfUnipotentTrivialAction` is `f`. -/
@[simp]
theorem isoOfUnipotentTrivialAction_hom (K : KernelTrivialityPackage f q)
    (hH2 : IsZero (rationalCohomology k H 2))
    (hP1 : IsZero (rationalCohomology k P 1))
    (hact : letI := K.adjointComodule
      ∀ v : PrimitiveFunctions k N, Comodule.coact (R := k) (C := H) v = v ⊗ₜ[k] (1 : H))
    (hunip : unipotentCommHopfAlgProperty k N) :
    (K.isoOfUnipotentTrivialAction hH2 hP1 hact hunip).hom = f :=
  isoOfKernelUnipotentTrivialAction_hom K.shortExact hH2
    (subsingleton_primitiveFunctions_of_isZero_cohomology_one hP1) hact hunip

end KernelTrivialityPackage

/-- Unified bridge connecting Paper X Lemma 7.9 (`Lemma79RestrictedCurrentPackage`),
adjoint kernel primitivity and unipotent kernel triviality for `PGL₂[[u]]` (`KernelTriviality`),
and the triangulated unipotence propagation API (`UnipotentNatEndoBridge` from
`ExoticS4.Strict.Unipotent`). -/
structure KernelTrivialityNilpotenceBridge (K : Type) [Field K] [IsAlgClosed K] [CharZero K] where
  /-- The complete Paper X Lemma 7.9 assembly supplying `H²(L⁺PGL₂, K) = 0`. -/
  lemma79 : Lemma79RestrictedCurrentPackage K

namespace KernelTrivialityNilpotenceBridge

/-- Canonical bridge over any algebraically closed characteristic-zero field `K`. -/
def canonical (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    KernelTrivialityNilpotenceBridge K where
  lemma79 := Lemma79RestrictedCurrentPackage.canonical K

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

/-- Supply `H²(L⁺PGL₂, K) = 0` directly from the Lemma 7.9 assembly. -/
theorem pgl2ArcCohomologyTwo_isZero (B : KernelTrivialityNilpotenceBridge K) :
    IsZero (rationalCohomology K (PGL2Arc K) 2) :=
  B.lemma79.pgl2ArcPositiveCohomology_isZero 1

/-- In a short exact sequence `PGL2Arc K --f--> P --q--> N`, trivial constant-torus action on
`Prim(O(N))` and `H¹(P, K) = 0` kill all primitive elements of the kernel `O(N)`. -/
theorem kernelPrimitives_eq_zero (B : KernelTrivialityNilpotenceBridge K)
    {P N : _root_.CommHopfAlgCat.{0} K}
    {f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P} {q : P ⟶ N}
    (h : IsShortExact f q)
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus : letI := adjointKernelPrimitiveComodule h
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K N),
        rationalLoopAction K _ (PrimitiveFunctions K N) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (v : N) (hv : Bialgebra.IsPrimitiveElem K v) : v = 0 :=
  primitive_kernel_eq_zero_of_constant_torus h two_ne_zero B.pgl2ArcCohomologyTwo_isZero
    (subsingleton_primitiveFunctions_of_isZero_cohomology_one hP1) htorus v hv

/-- Unipotent kernel augmentation vanishing `HopfIdeal.augmentation K N = ⊥` from Lemma 7.9,
`H¹(P, K) = 0`, trivial constant-torus action, and comodule unipotence of `N`. -/
theorem kernelAugmentation_eq_bot (B : KernelTrivialityNilpotenceBridge K)
    {P N : _root_.CommHopfAlgCat.{0} K}
    {f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P} {q : P ⟶ N}
    (h : IsShortExact f q)
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus : letI := adjointKernelPrimitiveComodule h
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K N),
        rationalLoopAction K _ (PrimitiveFunctions K N) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K N) :
    HopfIdeal.augmentation K N = ⊥ :=
  augmentation_eq_bot_of_unipotent_of_primitive_eq_zero N hunip
    (B.kernelPrimitives_eq_zero h hP1 htorus)

/-- Hopf-algebra isomorphism `PGL2Arc K ≅ P` from faithful flatness, `H¹(P, K) = 0`, trivial
constant-torus action on kernel primitives, and unipotence of the kernel. -/
def pgl2ArcIso (B : KernelTrivialityNilpotenceBridge K)
    {P : _root_.CommHopfAlgCat.{0} K}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus :
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of K (PGL2Arc K) ≅ P :=
  pgl2ArcIsoOfConstantTorus f hf two_ne_zero B.pgl2ArcCohomologyTwo_isZero
    (subsingleton_primitiveFunctions_of_isZero_cohomology_one hP1) htorus hunip

/-- The forward morphism of `pgl2ArcIso` is `f`. -/
theorem pgl2ArcIso_hom (B : KernelTrivialityNilpotenceBridge K)
    {P : _root_.CommHopfAlgCat.{0} K}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus :
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    (B.pgl2ArcIso f hf hP1 htorus hunip).hom = f := by
  unfold pgl2ArcIso pgl2ArcIsoOfConstantTorus isoOfKernelUnipotentTrivialAction
  exact isoOfKernelAugmentationEqBot_hom _ _

/-- Conditional isomorphism `PGL2Arc K ≅ P`, given `B : KernelTrivialityNilpotenceBridge K`,
projective matrix jet surjectivity (`hpoints`, `hjets`), `H¹(P, K) = 0` (`hP1`), trivial
constant-torus action on kernel primitives (`htorus`), and kernel unipotence (`hunip`). -/
def pgl2ArcIsoOfProjectiveJets (B : KernelTrivialityNilpotenceBridge K)
    {P : _root_.CommHopfAlgCat.{0} K} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (points : Γ → WithConv (P →ₐ[K] K)) (matrices : Γ → PGL(Fin 2, K⟦X⟧))
    (hpoints : ∀ z, loopOfSourcePoint f (points z) = projectiveMatrixPoint K _ (matrices z))
    (hjets : ∀ N : ℕ, Function.Surjective (fun z ↦ projectiveJet K (N + 1) (matrices z)))
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus :
      letI hf := faithfullyFlat_of_projective_matrix_jets f points matrices hpoints hjets
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of K (PGL2Arc K) ≅ P :=
  B.pgl2ArcIso f (faithfullyFlat_of_projective_matrix_jets f points matrices hpoints hjets)
    hP1 htorus hunip

/-- Conditional isomorphism `PGL2Arc K ≅ P`, given `B : KernelTrivialityNilpotenceBridge K`,
entrywise constant-determinant jet surjectivity (`hquot`, `htrunc`), `H¹(P, K) = 0` (`hP1`),
trivial constant-torus action on kernel primitives (`htorus`), and kernel unipotence (`hunip`). -/
def pgl2ArcIsoOfConstDet (B : KernelTrivialityNilpotenceBridge K)
    {P : _root_.CommHopfAlgCat.{0} K} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (points : Γ → WithConv (P →ₐ[K] K)) (νg : Γ → constDetSubgroup K)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint K _ (projectivizeConstDet (νg z)))
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup K), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j))
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus :
      letI hf := faithfullyFlat_of_constDet_trunc two_ne_zero f points νg hquot htrunc
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of K (PGL2Arc K) ≅ P :=
  B.pgl2ArcIso f (faithfullyFlat_of_constDet_trunc two_ne_zero f points νg hquot htrunc)
    hP1 htorus hunip

/-- The forward morphism of `pgl2ArcIsoOfConstDet` is `f`. -/
theorem pgl2ArcIsoOfConstDet_hom (B : KernelTrivialityNilpotenceBridge K)
    {P : _root_.CommHopfAlgCat.{0} K} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (points : Γ → WithConv (P →ₐ[K] K)) (νg : Γ → constDetSubgroup K)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint K _ (projectivizeConstDet (νg z)))
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup K), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j))
    (hP1 : IsZero (rationalCohomology K P 1))
    (htorus :
      letI hf := faithfullyFlat_of_constDet_trunc two_ne_zero f points νg hquot htrunc
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    (B.pgl2ArcIsoOfConstDet f points νg hquot htrunc hP1 htorus hunip).hom = f := by
  unfold pgl2ArcIsoOfConstDet pgl2ArcIso pgl2ArcIsoOfConstantTorus
    isoOfKernelUnipotentTrivialAction
  exact isoOfKernelAugmentationEqBot_hom _ _

end KernelTrivialityNilpotenceBridge

end KernelTrivialityBridge

end ExoticS4.ArcGroup.UnipotentJetCohomologyAssembly

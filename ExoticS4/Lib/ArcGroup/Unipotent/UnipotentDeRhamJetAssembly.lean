/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.Weights
public import ExoticS4.Lib.ArcGroup.Unipotent.FirstJet
public import ExoticS4.Lib.ArcGroup.Unipotent.JetKernels
public import ExoticS4.Lib.ArcGroup.Unipotent.CurrentJets
public import ExoticS4.Lib.ArcGroup.Unipotent.CurrentJetTangent
public import ExoticS4.Lib.ArcGroup.Unipotent.EtaleJetKernels
public import ExoticS4.Lib.ArcGroup.Unipotent.RankTwoJetTangent
public import ExoticS4.Lib.ArcGroup.Unipotent.WeilTangent
public import ExoticS4.Lib.ArcGroup.Unipotent.VectorFirst
public import ExoticS4.Lib.ArcGroup.Unipotent.FirstCE
public import ExoticS4.Lib.ArcGroup.Unipotent.FirstComparison
public import ExoticS4.Lib.ArcGroup.Unipotent.PolynomialFormsBasis
public import ExoticS4.Lib.ArcGroup.Unipotent.PolynomialDeRham
public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamResolution
public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamContraction

/-!
# Unipotent De Rham and Jet Cohomology Assembly

This pure-library assembly module unifies the 15 foundational leaves of
`ExoticS4/Lib/ArcGroup/Unipotent/` underlying the characteristic-zero algebraic de Rham,
finite congruence-kernel tangent, degree-one differentiation, and weight-stabilized current-jet
components of Paper X Lemma 7.9 (lines 4830–4913):

1. **Weight-Stabilized Current Jet Truncation & Vanishing** (`Weights`, `CurrentJets`):
   Promotes rotation-weight projectors to orthogonal idempotent linear maps and split categorical
   retracts of `relativeCochainComplex`, proves contravariant functoriality of
   `currentJetTruncation` on cochains and categorical complexes `jetWeightComplex` /
   `jetWeightRelativeComplex`, establishes stabilization isomorphisms
   `jetWeightRelativeComplex k N w ≅ weightRelativeComplex k w` and
   `jetWeightRelativeComplex k N w ≅ jetWeightRelativeComplex k M w` for `w < N ≤ M`, and derives
   exactness and positive-degree homology vanishing (`WeightStabilizedJetPackage`).
2. **Étale, Weil-Restriction & Rank-Two Congruence-Kernel Tangent Identification** (`FirstJet`,
   `JetKernels`, `CurrentJetTangent`, `EtaleJetKernels`, `WeilTangent`, `RankTwoJetTangent`):
   Proves abelianity of the tangent Lie algebra of every first congruence kernel, constructs
   truncation-compatible étale transfer of finite congruence kernels and their tangent Lie algebras
   (`EtaleJetKernelTransfer`), proves `CurrentJet k 1 ≃ₗ⁅k⁆ sl2Over k k`, and unifies the commuting
   triangle of Lie equivalences among `TangentLie k (SL2JetKernel k N)`,
   `TangentLie k (PGL2JetKernel k N)`, `PositiveSL2JetMatrices k N`, and `PositiveCurrentJet k N`
   (`RankTwoJetTangentPackage`).
3. **Degree-One Primitive & Chevalley–Eilenberg Comparison** (`VectorFirst`, `FirstComparison`,
   `FirstCE`, `FirstJet`):
   Establishes exact compatibility among rational, primitive, low-degree Lie, and categorical CE
   first cohomology, proves transport of degree-one differentiation bijectivity across bialgebra
   equivalences, unifies the connected-group injectivity and vector-group bijectivity theorems,
   and deduces degree-one comparison bijectivity for the first congruence kernel of every
   finite-type commutative Hopf algebra in characteristic zero (`DegreeOneComparisonPackage`).
4. **Polynomial Algebraic De Rham Contraction & Resolution Equivalence** (`DeRhamContraction`,
   `PolynomialDeRham`, `PolynomialFormsBasis`, `DeRhamResolution`):
   Packages the Cartan calculus identities, proves square-zero and exactness properties of the
   radial Poincaré homotopy (`PolynomialPoincareContraction`), deduces top-degree vanishing of
   invariant forms, tangent CE cohomology, and rational cohomology above the coordinate dimension
   `Fintype.card σ`, and assembles the full characteristic-zero Hopf-to-CE de Rham resolution
   isomorphism (`PolynomialDeRhamResolutionPackage`).
5. **Master Unifying Assembly**:
   Combines all four packages into `UnipotentDeRhamJetMasterPackage` and top-level master theorems
   for rank-two congruence kernels, first congruence kernels, and formally étale polynomial
   transfers.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArcGroup.Unipotent.UnipotentDeRhamJetAssembly

open CategoryTheory CategoryTheory.Limits TauCeti
open ExoticS4.ArcGroup ExoticS4.ArcGroup.Unipotent
open scoped TensorProduct DirectSum Polynomial
open TauCeti.ExteriorAlgebra (restrictScalarsIntegerGrading restrictScalarsIntegerGrading_of_neg)

/-! ## Section 1: Weight-Stabilized Current Jet Truncation & Vanishing -/

section WeightStabilizedJets

variable (k : Type) [Field k]

/-- Rotation weight projection is additive on polynomial current cochains. -/
theorem weightProject_add (w s n : ℕ)
    (ω η : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightProject k w s n (ω + η) =
      weightProject k w s n ω + weightProject k w s n η :=
  ext_modes fun m z ↦ by
    by_cases h : s + ∑ j, m j = w
    all_goals simp [weightProject_modes, h]

/-- Rotation weight projection is `k`-homogeneous on polynomial current cochains. -/
theorem weightProject_smul (w s n : ℕ) (c : k)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightProject k w s n (c • ω) = c • weightProject k w s n ω :=
  ext_modes fun m z ↦ by
    by_cases h : s + ∑ j, m j = w
    all_goals simp [weightProject_modes, h]

/-- Rotation weight projection as a `k`-linear endomorphism of current `n`-cochains. -/
def weightProjectLinear (w s n : ℕ) :
    (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k]
      (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) where
  toFun := weightProject k w s n
  map_add' := weightProject_add k w s n
  map_smul' c ω := by simpa only [RingHom.id_apply] using weightProject_smul k w s n c ω

@[simp]
theorem weightProjectLinear_apply (w s n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightProjectLinear k w s n ω = weightProject k w s n ω := rfl

/-- Distinct rotation-weight projectors are mutually orthogonal. -/
theorem weightProject_orthogonal {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightProject k w₁ 0 n (weightProject k w₂ 0 n ω) = 0 :=
  ext_modes fun m z ↦ by
    by_cases h₁ : ∑ j, m j = w₁
    · have h₂ : ∑ j, m j ≠ w₂ := by omega
      simp [weightProject_modes, h₂]
    · simp [weightProject_modes, h₁]

/-- A cochain lies in `weightCochains k w n` if and only if it is fixed by
`weightProject k w 0 n`. -/
theorem mem_weightCochains_iff_weightProject_eq {w n : ℕ}
    {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k} :
    ω ∈ weightCochains k w n ↔ weightProject k w 0 n ω = ω :=
  ⟨weightProject_eq_self k, fun h ↦ h ▸ weightProject_mem k w n ω⟩

/-- Distinct weight subspaces of current cochains are disjoint. -/
theorem weightCochains_disjoint {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) (n : ℕ) :
    Disjoint (weightCochains k w₁ n) (weightCochains k w₂ n) := by
  rw [Submodule.disjoint_def]
  intro ω h₁ h₂
  have hfix := weightProject_eq_self k h₁
  have hfix₂ := weightProject_eq_self k h₂
  rw [← hfix, ← hfix₂, weightProject_orthogonal k h n ω]

/-- Distinct weight subspaces of relative current cochains are disjoint. -/
theorem weightRelativeCochains_disjoint {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) (n : ℕ) :
    Disjoint (weightRelativeCochains k w₁ n) (weightRelativeCochains k w₂ n) :=
  (weightCochains_disjoint k h n).mono inf_le_right inf_le_right

/-- Degreewise inclusion of fixed-weight relative cochains into all relative cochains. -/
def weightRelativeIncl (w n : ℕ) :
    weightRelativeCochains k w n →ₗ[k]
      TauCeti.LieModule.Cohomology.relativeCochains k (Coeff k) (constCurrents k) n :=
  Submodule.inclusion inf_le_left

/-- Degreewise projection of relative cochains onto fixed rotation weight `w`. -/
def weightRelativeProj (w n : ℕ) :
    TauCeti.LieModule.Cohomology.relativeCochains k (Coeff k) (constCurrents k) n →ₗ[k]
      weightRelativeCochains k w n :=
  ((weightProjectLinear k w 0 n).comp (Submodule.subtype _)).codRestrict
    (weightRelativeCochains k w n)
    fun ω ↦ ⟨weightProject_mem_relativeCochains k w ω.property, weightProject_mem k w n ω.val⟩

/-- `weightRelativeProj` is a left inverse to `weightRelativeIncl`. -/
theorem weightRelativeProj_comp_incl (w n : ℕ) :
    (weightRelativeProj k w n).comp (weightRelativeIncl k w n) = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  exact Subtype.ext (weightProject_eq_self k ω.property.2)

/-- Distinct weight projections vanish on each other's images. -/
theorem weightRelativeProj_comp_incl_ne {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) (n : ℕ) :
    (weightRelativeProj k w₁ n).comp (weightRelativeIncl k w₂ n) = 0 := by
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  change weightProject k w₁ 0 n ω.val = 0
  rw [← weightProject_eq_self k ω.property.2, weightProject_orthogonal k h n ω.val]

/-- Categorical cochain-complex inclusion of a fixed-weight relative complex into the full
relative current complex. -/
def weightRelativeComplexIncl (w : ℕ) :
    weightRelativeComplex k w ⟶
      TauCeti.LieModule.Cohomology.relativeCochainComplex k (Coeff k) (constCurrents k) where
  f n := ModuleCat.ofHom (weightRelativeIncl k w n)
  comm' := by
    rintro n _ rfl
    simp only [weightRelativeComplex, TauCeti.LieModule.Cohomology.relativeCochainComplex,
      TauCeti.LieModule.Cohomology.cochainSubcomplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ Subtype.ext ?_)
    exact (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
      (TauCeti.LieModule.Cohomology.relativeCochains k (Coeff k) (constCurrents k))
      (fun _ _ ↦ TauCeti.LieModule.Cohomology.d_mem_relativeCochains)
      (weightRelativeIncl k w n ω)).trans
      (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
        (weightRelativeCochains k w) (fun _ _ ↦ d_mem_weightRelativeCochains k) ω).symm

/-- Categorical cochain-complex projection from the full relative current complex onto weight `w`.
-/
def weightRelativeComplexProj (w : ℕ) :
    TauCeti.LieModule.Cohomology.relativeCochainComplex k (Coeff k) (constCurrents k) ⟶
      weightRelativeComplex k w where
  f n := ModuleCat.ofHom (weightRelativeProj k w n)
  comm' := by
    rintro n _ rfl
    simp only [weightRelativeComplex, TauCeti.LieModule.Cohomology.relativeCochainComplex,
      TauCeti.LieModule.Cohomology.cochainSubcomplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ Subtype.ext ?_)
    let ω' : ↥(TauCeti.LieModule.Cohomology.relativeCochains k (Coeff k) (constCurrents k) n) := ω
    exact (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
      (weightRelativeCochains k w) (fun _ _ ↦ d_mem_weightRelativeCochains k)
      (weightRelativeProj k w n ω')).trans
      ((d_weightProject k n w 0 ω'.val).trans
        (congrArg (weightProject k w 0 (n + 1))
          (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
            (TauCeti.LieModule.Cohomology.relativeCochains k (Coeff k) (constCurrents k))
            (fun _ _ ↦ TauCeti.LieModule.Cohomology.d_mem_relativeCochains) ω').symm))

/-- Each fixed-weight relative CE complex is a split categorical retract of the full relative
current complex. -/
theorem weightRelativeComplexIncl_comp_proj (w : ℕ) :
    weightRelativeComplexIncl k w ≫ weightRelativeComplexProj k w =
      𝟙 (weightRelativeComplex k w) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext (weightRelativeProj_comp_incl k w n)

/-- Distinct fixed-weight relative complexes are mutually orthogonal inside the full relative
complex. -/
theorem weightRelativeComplexIncl_comp_proj_ne {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) :
    weightRelativeComplexIncl k w₂ ≫ weightRelativeComplexProj k w₁ = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext (weightRelativeProj_comp_incl_ne k h n)

/-- Fixed-weight subcomplex of all polynomial current cochains (without the relative condition). -/
def weightComplex (w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  TauCeti.LieModule.Cohomology.cochainSubcomplex (weightCochains k w)
    (fun _ _ ↦ d_mem_weightCochains k)

/-- Identity truncation on a current jet quotient is the identity Lie homomorphism. -/
theorem currentJetTruncation_refl (N : ℕ) :
    currentJetTruncation k (le_refl N) = LieHom.id := by
  apply LieHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (currentJetIdeal k N).surjective_mkQ x
  exact DFunLike.congr_fun (currentJetTruncation_projection k (le_refl N)) y

/-- Current jet truncations compose functorially along `N ≤ M ≤ L`. -/
theorem currentJetTruncation_comp {N M L : ℕ} (hNM : N ≤ M) (hML : M ≤ L) :
    (currentJetTruncation k hNM).comp (currentJetTruncation k hML) =
      currentJetTruncation k (hNM.trans hML) := by
  apply LieHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (currentJetIdeal k L).surjective_mkQ x
  have h1 : currentJetTruncation k hML (currentJetProjection k L y) =
      currentJetProjection k M y :=
    DFunLike.congr_fun (currentJetTruncation_projection k hML) y
  have h2 : currentJetTruncation k hNM (currentJetProjection k M y) =
      currentJetProjection k N y :=
    DFunLike.congr_fun (currentJetTruncation_projection k hNM) y
  have h3 : currentJetTruncation k (hNM.trans hML) (currentJetProjection k L y) =
      currentJetProjection k N y :=
    DFunLike.congr_fun (currentJetTruncation_projection k (hNM.trans hML)) y
  change currentJetTruncation k hNM (currentJetTruncation k hML (currentJetProjection k L y)) =
    currentJetTruncation k (hNM.trans hML) (currentJetProjection k L y)
  rw [h1, h2, h3]

/-- Every current jet truncation `CurrentJet k M → CurrentJet k N` (`N ≤ M`) is surjective. -/
theorem currentJetTruncation_surjective {N M : ℕ} (hNM : N ≤ M) :
    Function.Surjective (currentJetTruncation k hNM) := by
  intro y
  obtain ⟨x, rfl⟩ := (currentJetIdeal k N).surjective_mkQ y
  refine ⟨currentJetProjection k M x, ?_⟩
  exact DFunLike.congr_fun (currentJetTruncation_projection k hNM) x

/-- Pullback of CE cochains along a current-jet truncation `N ≤ M`. -/
def jetTruncationCochainPullback {N M : ℕ} (hNM : N ≤ M) (n : ℕ) :
    (CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k]
      (CurrentJet k M [⋀^Fin n]→ₗ[k] Coeff k) :=
  TauCeti.LieModule.Cohomology.cochainMap LinearMap.id (currentJetTruncation k hNM) n

/-- Pointwise formula for truncation pullback of jet CE cochains. -/
theorem jetTruncationCochainPullback_eq {N M : ℕ} (hNM : N ≤ M) (n : ℕ)
    (β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :
    jetTruncationCochainPullback k hNM n β =
      β.compLinearMap (currentJetTruncation k hNM).toLinearMap := by
  ext v
  exact TauCeti.LieModule.Cohomology.cochainMap_apply LinearMap.id
    (currentJetTruncation k hNM) β v

/-- Pullback along `currentJetTruncation` is compatible with pullback to polynomial currents. -/
theorem jetCochainPullback_comp_truncation {N M : ℕ} (hNM : N ≤ M) (n : ℕ)
    (β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :
    jetCochainPullback k M n (jetTruncationCochainPullback k hNM n β) =
      jetCochainPullback k N n β := by
  rw [jetCochainPullback_eq, jetCochainPullback_eq, jetTruncationCochainPullback_eq]
  exact currentJetTruncation_cochain k hNM β

/-- Pullback along `currentJetTruncation` is injective in every cochain degree. -/
theorem jetTruncationCochainPullback_injective {N M : ℕ} (hNM : N ≤ M) (n : ℕ) :
    Function.Injective (jetTruncationCochainPullback k hNM n) := by
  intro β γ h
  apply jetCochainPullback_injective k N n
  rw [← jetCochainPullback_comp_truncation k hNM n β,
    ← jetCochainPullback_comp_truncation k hNM n γ, h]

/-- Truncation pullback commutes with the Chevalley–Eilenberg differential in every degree. -/
theorem jetTruncationCochainPullback_d {N M : ℕ} (hNM : N ≤ M) (n : ℕ)
    (β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :
    jetTruncationCochainPullback k hNM (n + 1)
        (TauCeti.LieModule.Cohomology.d k (CurrentJet k N) (Coeff k) n β) =
      TauCeti.LieModule.Cohomology.d k (CurrentJet k M) (Coeff k) n
        (jetTruncationCochainPullback k hNM n β) :=
  TauCeti.LieModule.Cohomology.cochainMap_d LinearMap.id (currentJetTruncation k hNM)
    (fun _ _ ↦ by simp only [LieModule.IsTrivial.trivial, LinearMap.id_apply]) n β

/-- Truncation pullback preserves fixed-weight jet cochains. -/
theorem jetTruncationCochainPullback_mem_jetWeightCochains {N M w n : ℕ} (hNM : N ≤ M)
    {β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k} (hβ : β ∈ jetWeightCochains k N w n) :
    jetTruncationCochainPullback k hNM n β ∈ jetWeightCochains k M w n := by
  change jetCochainPullback k M n (jetTruncationCochainPullback k hNM n β) ∈ weightCochains k w n
  rw [jetCochainPullback_comp_truncation]
  exact hβ

/-- Truncation pullback preserves fixed-weight relative jet cochains. -/
theorem jetTruncationCochainPullback_mem_jetWeightRelativeCochains {N M w n : ℕ} (hNM : N ≤ M)
    {β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k}
    (hβ : β ∈ jetWeightRelativeCochains k N w n) :
    jetTruncationCochainPullback k hNM n β ∈ jetWeightRelativeCochains k M w n := by
  change jetCochainPullback k M n (jetTruncationCochainPullback k hNM n β) ∈
    weightRelativeCochains k w n
  rw [jetCochainPullback_comp_truncation]
  exact hβ

/-- The categorical fixed-weight CE cochain complex on `CurrentJet k N`. -/
def jetWeightComplex (N w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  TauCeti.LieModule.Cohomology.cochainSubcomplex (jetWeightCochains k N w)
    (fun _ _ ↦ d_mem_jetWeightCochains k)

/-- The categorical fixed-weight relative CE cochain complex on `CurrentJet k N`. -/
def jetWeightRelativeComplex (N w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  TauCeti.LieModule.Cohomology.cochainSubcomplex (jetWeightRelativeCochains k N w)
    (fun _ _ ↦ d_mem_jetWeightRelativeCochains k)

/-- Pullback of fixed-weight relative jet cochains to polynomial currents. -/
def jetWeightRelativePullback (N w n : ℕ) :
    jetWeightRelativeCochains k N w n →ₗ[k] weightRelativeCochains k w n :=
  ((jetCochainPullback k N n).comp (jetWeightRelativeCochains k N w n).subtype).codRestrict _
    fun β ↦ β.property

/-- Above the weight cutoff `w < N`, pullback of fixed-weight relative cochains is bijective in
every degree. -/
theorem jetWeightRelativePullback_bijective {N w : ℕ} (hN : w < N) (n : ℕ) :
    Function.Bijective (jetWeightRelativePullback k N w n) := by
  refine ⟨?_, ?_⟩
  · intro β γ h
    exact Subtype.ext (jetCochainPullback_injective k N n (congrArg Subtype.val h))
  · rintro ⟨ω, hω⟩
    obtain ⟨β, hβ⟩ := exists_currentJetCochain k ω hω.2 hN
    have hβ' : jetCochainPullback k N n β = ω := (jetCochainPullback_eq k N n β).trans hβ
    refine ⟨⟨β, ?_⟩, Subtype.ext hβ'⟩
    change jetCochainPullback k N n β ∈ weightRelativeCochains k w n
    rwa [hβ']

/-- Degreewise linear equivalence between fixed-weight relative jet cochains and polynomial
current relative cochains once `w < N`. -/
def jetWeightRelativeEquiv {N w : ℕ} (hN : w < N) (n : ℕ) :
    jetWeightRelativeCochains k N w n ≃ₗ[k] weightRelativeCochains k w n :=
  LinearEquiv.ofBijective (jetWeightRelativePullback k N w n)
    (jetWeightRelativePullback_bijective k hN n)

/-- Categorical cochain-complex morphism pulling back fixed-weight jet cochains to polynomial
currents. -/
def jetWeightPullbackHom (N w : ℕ) : jetWeightComplex k N w ⟶ weightComplex k w where
  f n := ModuleCat.ofHom (jetWeightPullback k N w n)
  comm' := by
    rintro n _ rfl
    simp only [jetWeightComplex, weightComplex,
      TauCeti.LieModule.Cohomology.cochainSubcomplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ Subtype.ext ?_)
    let β' : ↥(jetWeightCochains k N w n) := β
    exact (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
      (weightCochains k w) (fun _ _ ↦ d_mem_weightCochains k)
      (jetWeightPullback k N w n β')).trans
      ((jetCochainPullback_d k N n β'.val).symm.trans
        (congrArg (jetCochainPullback k N (n + 1))
          (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
            (jetWeightCochains k N w) (fun _ _ ↦ d_mem_jetWeightCochains k) β').symm))

/-- Categorical cochain-complex morphism pulling back fixed-weight relative jet cochains to
`weightRelativeComplex k w`. -/
def jetWeightRelativePullbackHom (N w : ℕ) :
    jetWeightRelativeComplex k N w ⟶ weightRelativeComplex k w where
  f n := ModuleCat.ofHom (jetWeightRelativePullback k N w n)
  comm' := by
    rintro n _ rfl
    simp only [jetWeightRelativeComplex, weightRelativeComplex,
      TauCeti.LieModule.Cohomology.cochainSubcomplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ Subtype.ext ?_)
    let β' : ↥(jetWeightRelativeCochains k N w n) := β
    exact (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
      (weightRelativeCochains k w) (fun _ _ ↦ d_mem_weightRelativeCochains k)
      (jetWeightRelativePullback k N w n β')).trans
      ((jetCochainPullback_d k N n β'.val).symm.trans
        (congrArg (jetCochainPullback k N (n + 1))
          (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
            (jetWeightRelativeCochains k N w)
            (fun _ _ ↦ d_mem_jetWeightRelativeCochains k) β').symm))

/-- Categorical cochain-complex morphism induced by current-jet truncation on fixed-weight
relative complexes. -/
def jetWeightRelativeTruncationHom {N M : ℕ} (hNM : N ≤ M) (w : ℕ) :
    jetWeightRelativeComplex k N w ⟶ jetWeightRelativeComplex k M w where
  f n := ModuleCat.ofHom
    (((jetTruncationCochainPullback k hNM n).comp
        (jetWeightRelativeCochains k N w n).subtype).codRestrict _
      fun β ↦ jetTruncationCochainPullback_mem_jetWeightRelativeCochains k hNM β.property)
  comm' := by
    rintro n _ rfl
    simp only [jetWeightRelativeComplex, TauCeti.LieModule.Cohomology.cochainSubcomplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ Subtype.ext ?_)
    let β' : ↥(jetWeightRelativeCochains k N w n) := β
    exact (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
      (jetWeightRelativeCochains k M w) (fun _ _ ↦ d_mem_jetWeightRelativeCochains k)
      ⟨jetTruncationCochainPullback k hNM n β'.val,
        jetTruncationCochainPullback_mem_jetWeightRelativeCochains k hNM β'.property⟩).trans
      ((jetTruncationCochainPullback_d k hNM n β'.val).symm.trans
        (congrArg (jetTruncationCochainPullback k hNM (n + 1))
          (TauCeti.LieModule.Cohomology.coe_cochainSubcomplexD
            (jetWeightRelativeCochains k N w)
            (fun _ _ ↦ d_mem_jetWeightRelativeCochains k) β').symm))

/-- Truncation between fixed-weight relative jet complexes is compatible with pullback to
`weightRelativeComplex k w`. -/
theorem jetWeightRelativeTruncationHom_comp_pullback {N M : ℕ} (hNM : N ≤ M) (w : ℕ) :
    jetWeightRelativeTruncationHom k hNM w ≫ jetWeightRelativePullbackHom k M w =
      jetWeightRelativePullbackHom k N w := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ Subtype.ext ?_)
  exact jetCochainPullback_comp_truncation k hNM n β.val

/-- Truncation at `N ≤ N` is the identity on `jetWeightRelativeComplex k N w`. -/
theorem jetWeightRelativeTruncationHom_refl (N w : ℕ) :
    jetWeightRelativeTruncationHom k (le_refl N) w = 𝟙 (jetWeightRelativeComplex k N w) := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ Subtype.ext ?_)
  apply jetCochainPullback_injective k N n
  exact jetCochainPullback_comp_truncation k (le_refl N) n β.val

/-- Truncation morphisms on fixed-weight relative jet complexes compose functorially. -/
theorem jetWeightRelativeTruncationHom_comp {N M L : ℕ} (hNM : N ≤ M) (hML : M ≤ L) (w : ℕ) :
    jetWeightRelativeTruncationHom k hNM w ≫ jetWeightRelativeTruncationHom k hML w =
      jetWeightRelativeTruncationHom k (hNM.trans hML) w := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ Subtype.ext ?_)
  apply jetCochainPullback_injective k L n
  change jetCochainPullback k L n
      (jetTruncationCochainPullback k hML n (jetTruncationCochainPullback k hNM n β.val)) =
    jetCochainPullback k L n (jetTruncationCochainPullback k (hNM.trans hML) n β.val)
  rw [jetCochainPullback_comp_truncation, jetCochainPullback_comp_truncation,
    jetCochainPullback_comp_truncation]

/-- **Fixed-weight cochain-complex stabilization (absolute).** Once `w < N`, pullback identifies
`jetWeightComplex k N w` with `weightComplex k w`. -/
def jetWeightComplexIso {N w : ℕ} (hN : w < N) :
    jetWeightComplex k N w ≅ weightComplex k w :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (jetWeightEquiv k hN n).toModuleIso)
    (by
      rintro n _ rfl
      exact (jetWeightPullbackHom k N w).comm n (n + 1))

/-- **Fixed-weight relative cochain-complex stabilization.** Once `w < N`, pullback identifies
`jetWeightRelativeComplex k N w` with `weightRelativeComplex k w`. -/
def jetWeightRelativeComplexIso {N w : ℕ} (hN : w < N) :
    jetWeightRelativeComplex k N w ≅ weightRelativeComplex k w :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (jetWeightRelativeEquiv k hN n).toModuleIso)
    (by
      rintro n _ rfl
      exact (jetWeightRelativePullbackHom k N w).comm n (n + 1))

@[simp]
theorem jetWeightRelativeComplexIso_hom {N w : ℕ} (hN : w < N) :
    (jetWeightRelativeComplexIso k hN).hom = jetWeightRelativePullbackHom k N w := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- **Finite-jet transition stabilization.** For `w < N ≤ M`, truncation between fixed-weight
relative jet complexes is an isomorphism of cochain complexes. -/
def jetWeightRelativeTruncationIso {N M w : ℕ} (hN : w < N) (hNM : N ≤ M) :
    jetWeightRelativeComplex k N w ≅ jetWeightRelativeComplex k M w :=
  (jetWeightRelativeComplexIso k hN).trans
    (jetWeightRelativeComplexIso k (lt_of_lt_of_le hN hNM)).symm

/-- The forward morphism of `jetWeightRelativeTruncationIso` is the actual truncation pullback. -/
theorem jetWeightRelativeTruncationIso_hom {N M w : ℕ} (hN : w < N) (hNM : N ≤ M) :
    (jetWeightRelativeTruncationIso k hN hNM).hom = jetWeightRelativeTruncationHom k hNM w := by
  rw [← cancel_mono (jetWeightRelativeComplexIso k (lt_of_lt_of_le hN hNM)).hom]
  rw [jetWeightRelativeTruncationIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, jetWeightRelativeComplexIso_hom,
    jetWeightRelativeComplexIso_hom]
  exact (jetWeightRelativeTruncationHom_comp_pullback k hNM w).symm

/-- Induced homology isomorphism between finite-jet and polynomial-current fixed-weight relative
complexes once `w < N`. -/
def jetWeightRelativeHomologyIso {N w : ℕ} (hN : w < N) (n : ℕ) :
    (jetWeightRelativeComplex k N w).homology n ≅ (weightRelativeComplex k w).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (jetWeightRelativeComplexIso k hN)

/-- Fixed-weight relative homology vanishes at jet level `N > w` if and only if it vanishes in the
polynomial current relative complex of weight `w`. -/
theorem isZero_jetWeightRelativeHomology_iff {N w : ℕ} (hN : w < N) (n : ℕ) :
    IsZero ((jetWeightRelativeComplex k N w).homology n) ↔
      IsZero ((weightRelativeComplex k w).homology n) :=
  ⟨fun h ↦ h.of_iso (jetWeightRelativeHomologyIso k hN n).symm,
    fun h ↦ h.of_iso (jetWeightRelativeHomologyIso k hN n)⟩

section CharZeroWeights

variable [CharZero k]

/-- In characteristic zero, the stabilized finite-jet relative complex of weight `w < N` has
vanishing cohomology in every positive degree. -/
theorem jetWeightRelativeCohomologyVanishes {N w : ℕ} (hN : w < N) (n : ℕ) :
    IsZero ((jetWeightRelativeComplex k N w).homology (n + 1)) :=
  (isZero_jetWeightRelativeHomology_iff k hN (n + 1)).mpr
    (weightRelativeCohomologyVanishes k w n)

/-- In characteristic zero, the stabilized finite-jet relative complex of weight `w < N` is exact
at every positive degree `n + 1`. -/
theorem jetWeightRelativeComplex_exactAt {N w : ℕ} (hN : w < N) (n : ℕ) :
    (jetWeightRelativeComplex k N w).ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (jetWeightRelativeCohomologyVanishes k hN n)

/-- Bundled fixed-weight current-jet stabilization and vanishing package (unifying `Weights` and
`CurrentJets` for Paper X Lemma 7.9, lines 4892–4901). -/
structure WeightStabilizedJetPackage (k : Type) [Field k] [CharZero k] (w N : ℕ) where
  /-- The jet level `N` strictly exceeds the fixed rotation weight `w`. -/
  cutoff_gt : w < N
  /-- Stabilization isomorphism `jetWeightRelativeComplex k N w ≅ weightRelativeComplex k w`. -/
  relativeComplexIso : jetWeightRelativeComplex k N w ≅ weightRelativeComplex k w
  /-- Absolute stabilization isomorphism `jetWeightComplex k N w ≅ weightComplex k w`. -/
  absoluteComplexIso : jetWeightComplex k N w ≅ weightComplex k w

namespace WeightStabilizedJetPackage

variable {k : Type} [Field k] [CharZero k] {w N : ℕ}

/-- Canonical stabilization package for any weight `w` at jet level `N > w`. -/
def ofLt (hN : w < N) : WeightStabilizedJetPackage k w N where
  cutoff_gt := hN
  relativeComplexIso := jetWeightRelativeComplexIso k hN
  absoluteComplexIso := jetWeightComplexIso k hN

/-- Canonical minimal stabilization package at level `N = w + 1`. -/
def minimal (w : ℕ) : WeightStabilizedJetPackage k w (w + 1) :=
  ofLt (Nat.lt_succ_self w)

/-- Truncation stabilization isomorphism to any higher jet level `M ≥ N`. -/
def stabilizeTo (P : WeightStabilizedJetPackage k w N) {M : ℕ} (hNM : N ≤ M) :
    jetWeightRelativeComplex k N w ≅ jetWeightRelativeComplex k M w :=
  jetWeightRelativeTruncationIso k P.cutoff_gt hNM

/-- Every weight-`w` relative cocycle at level `N` has a weight-`w` relative primitive at level `N`.
-/
theorem exists_primitive (P : WeightStabilizedJetPackage k w N) (n : ℕ)
    (β : CurrentJet k N [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hβ : β ∈ jetWeightRelativeCochains k N w (n + 1))
    (hd : TauCeti.LieModule.Cohomology.d k (CurrentJet k N) (Coeff k) (n + 1) β = 0) :
    ∃ γ ∈ jetWeightRelativeCochains k N w n,
      TauCeti.LieModule.Cohomology.d k (CurrentJet k N) (Coeff k) n γ = β :=
  exists_jetWeightRelativeCochain_d_eq k P.cutoff_gt n β hβ hd

/-- Vanishing of positive-degree homology at finite jet level `N`. -/
theorem homology_vanishes (P : WeightStabilizedJetPackage k w N) (n : ℕ) :
    IsZero ((jetWeightRelativeComplex k N w).homology (n + 1)) :=
  jetWeightRelativeCohomologyVanishes k P.cutoff_gt n

/-- Exactness at every positive degree of the finite-jet relative complex. -/
theorem exactAt_succ (P : WeightStabilizedJetPackage k w N) (n : ℕ) :
    (jetWeightRelativeComplex k N w).ExactAt (n + 1) :=
  jetWeightRelativeComplex_exactAt k P.cutoff_gt n

/-- Split retraction into the full relative polynomial-current complex. -/
theorem split_retract_relative (P : WeightStabilizedJetPackage k w N) :
    (P.relativeComplexIso.hom ≫ weightRelativeComplexIncl k w) ≫
      (weightRelativeComplexProj k w ≫ P.relativeComplexIso.inv) =
      𝟙 (jetWeightRelativeComplex k N w) := by
  rw [Category.assoc, ← Category.assoc (weightRelativeComplexIncl k w),
    weightRelativeComplexIncl_comp_proj, Category.id_comp, Iso.hom_inv_id]

end WeightStabilizedJetPackage

end CharZeroWeights

end WeightStabilizedJets

/-! ## Section 2: Étale, Weil-Restriction & Rank-Two Congruence-Kernel Tangent Identification -/

section JetKernelTangents

/-- A bialgebra equivalence induces a Lie algebra equivalence on intrinsic tangent Lie algebras
(contravariantly). -/
def tangentLieEquivOfBialgEquiv {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (e : A ≃ₐc[k] B) :
    TangentLie k B ≃ₗ⁅k⁆ TangentLie k A := by
  let f := derivationCompLieHom (B := k) e.toBialgHom
  let g := derivationCompLieHom (B := k) e.symm.toBialgHom
  have hfg : Function.LeftInverse g f := fun d ↦ by
    change (g.comp f) d = d
    rw [show g.comp f = LieHom.id from by
      dsimp only [g, f]
      rw [← derivationCompLieHom_comp, e.comp_symm, derivationCompLieHom_id]]
    rfl
  have hgf : Function.RightInverse g f := fun d ↦ by
    change (f.comp g) d = d
    rw [show f.comp g = LieHom.id from by
      dsimp only [f, g]
      rw [← derivationCompLieHom_comp, e.symm_comp, derivationCompLieHom_id]]
    rfl
  exact LieEquiv.ofBijective f ⟨hfg.injective, hgf.surjective⟩

@[simp]
theorem tangentLieEquivOfBialgEquiv_apply {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (e : A ≃ₐc[k] B) (d : TangentLie k B) :
    tangentLieEquivOfBialgEquiv e d = derivationCompLieHom (B := k) e.toBialgHom d := rfl

@[simp]
theorem tangentLieEquivOfBialgEquiv_symm {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (e : A ≃ₐc[k] B) :
    (tangentLieEquivOfBialgEquiv e).symm = tangentLieEquivOfBialgEquiv e.symm := by
  apply LieEquiv.ext
  intro d
  apply (tangentLieEquivOfBialgEquiv e).injective
  change tangentLieEquivOfBialgEquiv e ((tangentLieEquivOfBialgEquiv e).symm d) =
    tangentLieEquivOfBialgEquiv e (tangentLieEquivOfBialgEquiv e.symm d)
  rw [LieEquiv.apply_symm_apply]
  change d = (derivationCompLieHom (B := k) e.toBialgHom).comp
      (derivationCompLieHom (B := k) e.symm.toBialgHom) d
  rw [← derivationCompLieHom_comp, e.symm_comp, derivationCompLieHom_id]
  rfl

/-- Composition of `tangentLieEquivOfBialgEquiv` along `e₁.trans e₂` is contravariant. -/
theorem tangentLieEquivOfBialgEquiv_trans {k A B C : Type} [CommRing k] [CommRing A]
    [CommRing B] [CommRing C] [Bialgebra k A] [Bialgebra k B] [Bialgebra k C]
    (e₁ : A ≃ₐc[k] B) (e₂ : B ≃ₐc[k] C) :
    tangentLieEquivOfBialgEquiv (e₁.trans e₂) =
      (tangentLieEquivOfBialgEquiv e₂).trans (tangentLieEquivOfBialgEquiv e₁) := by
  apply LieEquiv.ext
  intro d
  change derivationCompLieHom (B := k) (e₂.toBialgHom.comp e₁.toBialgHom) d =
    (derivationCompLieHom (B := k) e₁.toBialgHom).comp
      (derivationCompLieHom (B := k) e₂.toBialgHom) d
  rw [derivationCompLieHom_comp]

section FirstJetTangent

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The intrinsic tangent Lie algebra of the first congruence kernel identifies with the tangent
Lie algebra of the vector group on `Bialgebra.CotangentSpace k H`. -/
def firstJetKernelTangentLieEquiv :
    TangentLie k (jetKernelHopfAlgebra k H 1) ≃ₗ⁅k⁆
      TangentLie k (SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :=
  tangentLieEquivOfBialgEquiv (firstJetKernelVectorEquiv k H)

/-- The tangent Lie algebra of the first congruence kernel of any commutative Hopf algebra is
abelian. -/
theorem firstJetKernel_isLieAbelian :
    IsLieAbelian (TangentLie k (jetKernelHopfAlgebra k H 1)) :=
  (firstJetKernelTangentLieEquiv k H).injective.isLieAbelian inferInstance

/-- Every Lie bracket vanishes in the tangent Lie algebra of the first congruence kernel. -/
theorem firstJetKernel_bracket_eq_zero (x y : TangentLie k (jetKernelHopfAlgebra k H 1)) :
    ⁅x, y⁆ = 0 :=
  haveI := firstJetKernel_isLieAbelian k H
  LieModule.IsTrivial.trivial x y

/-- The tangent space of the first congruence kernel is linearly equivalent to the linear dual
of the cotangent space `Bialgebra.CotangentSpace k H →ₗ[k] k`. -/
def firstJetKernelTangentDualEquiv :
    TangentLie k (jetKernelHopfAlgebra k H 1) ≃ₗ[k] (Bialgebra.CotangentSpace k H →ₗ[k] k) :=
  (firstJetKernelTangentLieEquiv k H).toLinearEquiv.trans
    (AdditiveGroup.tangentLinearEquiv (R := k) (M := Bialgebra.CotangentSpace k H) (B := k))

/-- Bundled representation of the first congruence kernel `ker(J₂G → G)` as the additive tangent
vector group (unifying `FirstJet` and `JetKernels`). -/
structure FirstJetKernelPackage (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H] where
  /-- Hopf algebra isomorphism `Sym(ker ε / (ker ε)²) ≃ₐc[k] ker(J₂G → G)`. -/
  vectorEquiv :
    SymmetricAlgebra k (Bialgebra.CotangentSpace k H) ≃ₐc[k] jetKernelHopfAlgebra k H 1
  /-- Tangent Lie equivalence with the additive tangent group. -/
  tangentLieEquiv :
    TangentLie k (jetKernelHopfAlgebra k H 1) ≃ₗ⁅k⁆
      TangentLie k (SymmetricAlgebra k (Bialgebra.CotangentSpace k H))
  /-- Linear equivalence of the tangent space with the cotangent dual. -/
  tangentDualEquiv :
    TangentLie k (jetKernelHopfAlgebra k H 1) ≃ₗ[k] (Bialgebra.CotangentSpace k H →ₗ[k] k)
  /-- Abelianity of the tangent Lie algebra of the first congruence kernel. -/
  isLieAbelian : IsLieAbelian (TangentLie k (jetKernelHopfAlgebra k H 1))

/-- Canonical `FirstJetKernelPackage` for any commutative Hopf algebra `H` over `k`. -/
def firstJetKernelPackage : FirstJetKernelPackage k H where
  vectorEquiv := firstJetKernelVectorEquiv k H
  tangentLieEquiv := firstJetKernelTangentLieEquiv k H
  tangentDualEquiv := firstJetKernelTangentDualEquiv k H
  isLieAbelian := firstJetKernel_isLieAbelian k H

end FirstJetTangent

section EtaleTransfer

variable (k H K : Type) [CommRing k] [CommRing H] [CommRing K]
  [HopfAlgebra k H] [HopfAlgebra k K]

/-- A formally étale Hopf morphism induces a Lie algebra equivalence on congruence-kernel tangent
Lie algebras at every jet level `N`. -/
def etaleJetKernelTangentLieEquiv (N : ℕ) (f : H →ₐc[k] K)
    (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    TangentLie k (jetKernelHopfAlgebra k K N) ≃ₗ⁅k⁆
      TangentLie k (jetKernelHopfAlgebra k H N) :=
  tangentLieEquivOfBialgEquiv (etaleJetKernelEquiv k H K N f hf)

/-- A formally étale Hopf morphism induces a Lie equivalence on positive coefficient-valued
derivations at every jet level `N`, via Weil-restriction tangent identification (`WeilTangent`). -/
def etaleJetKernelPositiveDerivEquiv (N : ℕ) (f : H →ₐc[k] K)
    (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    (Derivation.lieMapValue (A := K) ((truncatedConstantCoeff k N).restrictScalars k)).ker ≃ₗ⁅k⁆
      (Derivation.lieMapValue (A := H) ((truncatedConstantCoeff k N).restrictScalars k)).ker :=
  (jetKernelTangentPositiveEquiv k K N).symm.trans <|
    (etaleJetKernelTangentLieEquiv k H K N f hf).trans
      (jetKernelTangentPositiveEquiv k H N)

/-- The formally étale congruence-kernel Hopf isomorphism commutes with the scheme-theoretic
truncation maps `jetKernelTruncation` at every jet level `N`. -/
theorem etaleJetKernelEquiv_truncation (N : ℕ) (f : H →ₐc[k] K)
    (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    (etaleJetKernelEquiv k H K (N + 1) f hf).toBialgHom.comp (jetKernelTruncation k H N) =
      (jetKernelTruncation k K N).comp (etaleJetKernelEquiv k H K N f hf).toBialgHom := by
  let F := CommHopfAlgCat.pointsFunctor (R := k)
  let eN : _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H N) ⟶
      _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K N) :=
    _root_.CommHopfAlgCat.ofHom (etaleJetKernelEquiv k H K N f hf).toBialgHom
  let eN1 : _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H (N + 1)) ⟶
      _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K (N + 1)) :=
    _root_.CommHopfAlgCat.ofHom (etaleJetKernelEquiv k H K (N + 1) f hf).toBialgHom
  let tH : _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H N) ⟶
      _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H (N + 1)) :=
    _root_.CommHopfAlgCat.ofHom (jetKernelTruncation k H N)
  let tK : _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K N) ⟶
      _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K (N + 1)) :=
    _root_.CommHopfAlgCat.ofHom (jetKernelTruncation k K N)
  suffices hcat : tH ≫ eN1 = eN ≫ tK from congrArg _root_.CommHopfAlgCat.Hom.hom hcat
  apply Quiver.Hom.op_inj
  apply F.map_injective
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  have heN : F.map eN.op = (etaleJetKernelPointsIso k H K N f hf).hom := by
    change F.map ((F.preimageIso
      (X := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K N)))
      (Y := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H N)))
      (etaleJetKernelPointsIso k H K N f hf)).hom) = _
    exact F.map_preimage _
  have heN1 : F.map eN1.op = (etaleJetKernelPointsIso k H K (N + 1) f hf).hom := by
    change F.map ((F.preimageIso
      (X := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K (N + 1))))
      (Y := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H (N + 1))))
      (etaleJetKernelPointsIso k H K (N + 1) f hf)).hom) = _
    exact F.map_preimage _
  rw [heN, heN1]
  ext A x
  exact (etaleJetKernelPointsEquiv_truncation k H K A N f hf x).symm

/-- On tangent Lie algebras, the étale congruence-kernel equivalence intertwines the differentials
of the truncation maps `jetKernelTruncation`. -/
theorem etaleJetKernelTangentLieEquiv_truncation (N : ℕ) (f : H →ₐc[k] K)
    (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (d : TangentLie k (jetKernelHopfAlgebra k K (N + 1))) :
    derivationCompLieHom (B := k) (jetKernelTruncation k H N)
        (etaleJetKernelTangentLieEquiv k H K (N + 1) f hf d) =
      etaleJetKernelTangentLieEquiv k H K N f hf
        (derivationCompLieHom (B := k) (jetKernelTruncation k K N) d) := by
  change ((derivationCompLieHom (B := k) (jetKernelTruncation k H N)).comp
      (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H K (N + 1) f hf).toBialgHom)) d =
    ((derivationCompLieHom (B := k) (etaleJetKernelEquiv k H K N f hf).toBialgHom).comp
      (derivationCompLieHom (B := k) (jetKernelTruncation k K N))) d
  rw [← derivationCompLieHom_comp, ← derivationCompLieHom_comp,
    etaleJetKernelEquiv_truncation k H K N f hf]

/-- Induced CE cohomology isomorphism across a formally étale congruence-kernel equivalence. -/
def etaleJetKernelTangentCECohomologyIso (N : ℕ) (f : H →ₐc[k] K)
    (hf : f.toAlgHom.toRingHom.FormallyEtale) (n : ℕ) :
    TauCeti.LieModule.Cohomology.cohomology k (TangentLie k (jetKernelHopfAlgebra k K N))
        (TangentScalarModule k (jetKernelHopfAlgebra k K N)) n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k (jetKernelHopfAlgebra k H N))
        (TangentScalarModule k (jetKernelHopfAlgebra k H N)) n :=
  TauCeti.LieModule.Cohomology.cohomologyIso
    (show TangentScalarModule k (jetKernelHopfAlgebra k K N) ≃ₗ[k]
        TangentScalarModule k (jetKernelHopfAlgebra k H N) from LinearEquiv.refl k k)
    (etaleJetKernelTangentLieEquiv k H K N f hf).symm (fun _ _ ↦ rfl) n

/-- Bundled formally étale congruence-kernel transfer package (unifying `EtaleJetKernels`,
`JetKernels`, and `WeilTangent`). -/
structure EtaleJetKernelTransfer (k H K : Type) [CommRing k] [CommRing H] [CommRing K]
    [HopfAlgebra k H] [HopfAlgebra k K] (f : H →ₐc[k] K) where
  /-- Formal étaleness of `f`. -/
  formallyEtale : f.toAlgHom.toRingHom.FormallyEtale

namespace EtaleJetKernelTransfer

variable {k H K : Type} [CommRing k] [CommRing H] [CommRing K]
  [HopfAlgebra k H] [HopfAlgebra k K] {f : H →ₐc[k] K}

/-- Congruence-kernel Hopf algebra equivalence at level `N`. -/
def kernelEquiv (T : EtaleJetKernelTransfer k H K f) (N : ℕ) :
    jetKernelHopfAlgebra k H N ≃ₐc[k] jetKernelHopfAlgebra k K N :=
  etaleJetKernelEquiv k H K N f T.formallyEtale

/-- Congruence-kernel tangent Lie equivalence at level `N`. -/
def tangentLieEquiv (T : EtaleJetKernelTransfer k H K f) (N : ℕ) :
    TangentLie k (jetKernelHopfAlgebra k K N) ≃ₗ⁅k⁆
      TangentLie k (jetKernelHopfAlgebra k H N) :=
  etaleJetKernelTangentLieEquiv k H K N f T.formallyEtale

/-- Positive-derivation tangent Lie equivalence at level `N`. -/
def positiveDerivEquiv (T : EtaleJetKernelTransfer k H K f) (N : ℕ) :
    (Derivation.lieMapValue (A := K) ((truncatedConstantCoeff k N).restrictScalars k)).ker ≃ₗ⁅k⁆
      (Derivation.lieMapValue (A := H) ((truncatedConstantCoeff k N).restrictScalars k)).ker :=
  etaleJetKernelPositiveDerivEquiv k H K N f T.formallyEtale

/-- Compatibility with scheme-theoretic jet truncations. -/
theorem truncation_comm (T : EtaleJetKernelTransfer k H K f) (N : ℕ) :
    (T.kernelEquiv (N + 1)).toBialgHom.comp (jetKernelTruncation k H N) =
      (jetKernelTruncation k K N).comp (T.kernelEquiv N).toBialgHom :=
  etaleJetKernelEquiv_truncation k H K N f T.formallyEtale

/-- Compatibility of tangent Lie equivalences with truncation differentials. -/
theorem tangent_truncation_comm (T : EtaleJetKernelTransfer k H K f) (N : ℕ)
    (d : TangentLie k (jetKernelHopfAlgebra k K (N + 1))) :
    derivationCompLieHom (B := k) (jetKernelTruncation k H N) (T.tangentLieEquiv (N + 1) d) =
      T.tangentLieEquiv N (derivationCompLieHom (B := k) (jetKernelTruncation k K N) d) :=
  etaleJetKernelTangentLieEquiv_truncation k H K N f T.formallyEtale d

/-- All-degree tangent CE cohomology isomorphism at level `N`. -/
def tangentCECohomologyIso (T : EtaleJetKernelTransfer k H K f) (N n : ℕ) :
    TauCeti.LieModule.Cohomology.cohomology k (TangentLie k (jetKernelHopfAlgebra k K N))
        (TangentScalarModule k (jetKernelHopfAlgebra k K N)) n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k (jetKernelHopfAlgebra k H N))
        (TangentScalarModule k (jetKernelHopfAlgebra k H N)) n :=
  etaleJetKernelTangentCECohomologyIso k H K N f T.formallyEtale n

end EtaleJetKernelTransfer

end EtaleTransfer

section RankTwoJetTangentAssembly

variable (k : Type) [Field k]

/-- On the first jet (`N = 0`), matrix reduction `sl2JetMatrixReduction k 0` is surjective onto
constant trace-zero matrices `sl2Over k k`. -/
theorem sl2JetMatrixReduction_first_surjective :
    Function.Surjective (sl2JetMatrixReduction k 0) := by
  intro y
  let y' : LieAlgebra.SpecialLinear.sl (Fin 2) k := ⟨y.val, y.property⟩
  let c : Fin 3 → k := fun i ↦ (TauCeti.slFinTwoBasis k).repr y' i
  have hy : y = ∑ i : Fin 3, c i •
      (⟨(TauCeti.slFinTwoBasis k i).val, (TauCeti.slFinTwoBasis k i).property⟩ : sl2Over k k) := by
    apply Subtype.ext
    have hsum := congrArg Subtype.val ((TauCeti.slFinTwoBasis k).sum_repr y').symm
    exact hsum
  refine ⟨∑ i : Fin 3, c i •
      currentJetMatrixEquiv k 0
        (currentJetProjection k 1 (Polynomial.monomial 0 (1 : k) ⊗ₜ[k]
          TauCeti.slFinTwoBasis k i)), ?_⟩
  rw [map_sum, hy]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  congr 1
  apply Subtype.ext
  simpa only [↓reduceIte] using currentJetMatrixEquiv_mode_constantCoeff k 0 0 i

/-- The first jet of trace-zero matrices is Lie-isomorphic to constant trace-zero matrices. -/
def sl2FirstJetMatrixEquiv : sl2Over k (TruncatedJetRing k 0) ≃ₗ⁅k⁆ sl2Over k k :=
  LieEquiv.ofBijective (sl2JetMatrixReduction k 0)
    ⟨sl2JetMatrixReduction_first_injective k, sl2JetMatrixReduction_first_surjective k⟩

/-- The first current jet `CurrentJet k 1` is Lie-isomorphic to constant trace-zero matrices
`sl2Over k k`. -/
def firstCurrentJetEquivSl2 : CurrentJet k 1 ≃ₗ⁅k⁆ sl2Over k k :=
  (currentJetMatrixEquiv k 0).trans (sl2FirstJetMatrixEquiv k)

/-- The canonical Lie equivalence `TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆
TangentLie k (SL2JetKernel k N)` induced by the étale central isogeny `SL₂ → PGL₂`. -/
def pgl2ToSl2JetKernelTangentEquiv [CharZero k] (N : ℕ) :
    TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆ TangentLie k (SL2JetKernel k N) :=
  tangentLieEquivOfBialgEquiv (pgl2JetKernelEquivSL2 k N).symm

/-- Exact triangle identity: `sl2JetKernelLieEquivPositiveCurrent` followed by
`positiveCurrentJetMatrixEquiv` recovers `sl2JetKernelLieEquivPositiveMatrices`. -/
theorem sl2JetKernelLieEquiv_triangle (N : ℕ) :
    (sl2JetKernelLieEquivPositiveCurrent k N).trans (positiveCurrentJetMatrixEquiv k N) =
      sl2JetKernelLieEquivPositiveMatrices k N := by
  apply LieEquiv.ext
  intro d
  simp [sl2JetKernelLieEquivPositiveCurrent]

/-- Exact triangle identity for `PGL₂`: `pgl2JetKernelLieEquivPositiveCurrent` followed by
`positiveCurrentJetMatrixEquiv` recovers `pgl2JetKernelLieEquivPositiveMatrices`. -/
theorem pgl2JetKernelLieEquiv_triangle [CharZero k] (N : ℕ) :
    (pgl2JetKernelLieEquivPositiveCurrent k N).trans (positiveCurrentJetMatrixEquiv k N) =
      pgl2JetKernelLieEquivPositiveMatrices k N := by
  apply LieEquiv.ext
  intro d
  simp [pgl2JetKernelLieEquivPositiveCurrent]

/-- Exact compatibility of the étale central-isogeny tangent transfer with the positive matrix
identification. -/
theorem pgl2ToSl2JetKernelTangentEquiv_comp_matrices [CharZero k] (N : ℕ) :
    (pgl2ToSl2JetKernelTangentEquiv k N).trans (sl2JetKernelLieEquivPositiveMatrices k N) =
      pgl2JetKernelLieEquivPositiveMatrices k N := by
  apply LieEquiv.ext
  intro d
  rfl

/-- Exact compatibility of the étale central-isogeny tangent transfer with the positive current
quotient identification. -/
theorem pgl2ToSl2JetKernelTangentEquiv_comp_current [CharZero k] (N : ℕ) :
    (pgl2ToSl2JetKernelTangentEquiv k N).trans (sl2JetKernelLieEquivPositiveCurrent k N) =
      pgl2JetKernelLieEquivPositiveCurrent k N := by
  apply LieEquiv.ext
  intro d
  rfl

attribute [local instance] Comodule.trivial

/-- Rational cohomology isomorphism between the finite `SL₂` and `PGL₂` congruence kernels in every
degree `n`, factored through the shared positive current quotient `PositiveCurrentJet k N`. -/
def sl2Pgl2JetCohomologyIso [CharZero k] (N n : ℕ) :
    Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n ≅
      Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n :=
  (sl2JetCohomologyPositiveCurrentIso k N n).trans
    (pgl2JetCohomologyPositiveCurrentIso k N n).symm

/-- Rational cohomology of `SL2JetKernel k N` vanishes in degree `n` if and only if rational
cohomology of `PGL2JetKernel k N` vanishes in degree `n`, and if and only if CE cohomology of
`PositiveCurrentJet k N` vanishes in degree `n`. -/
theorem isZero_rankTwoJetCohomology_tfae [CharZero k] (N n : ℕ) :
    List.TFAE
      [ IsZero (Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n),
        IsZero (Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n),
        IsZero (TauCeti.LieModule.Cohomology.cohomology k (PositiveCurrentJet k N)
          (TrivialLieModule k (PositiveCurrentJet k N) k) n) ] := by
  tfae_have 1 ↔ 3 :=
    ⟨fun h ↦ h.of_iso (sl2JetCohomologyPositiveCurrentIso k N n).symm,
      fun h ↦ h.of_iso (sl2JetCohomologyPositiveCurrentIso k N n)⟩
  tfae_have 2 ↔ 3 :=
    ⟨fun h ↦ h.of_iso (pgl2JetCohomologyPositiveCurrentIso k N n).symm,
      fun h ↦ h.of_iso (pgl2JetCohomologyPositiveCurrentIso k N n)⟩
  tfae_finish

/-- Bundled rank-two congruence-kernel tangent and cohomology identification package for `SL₂` and
`PGL₂` at jet level `N` (unifying `JetKernels`, `EtaleJetKernels`, `WeilTangent`,
`RankTwoJetTangent`, and `CurrentJetTangent`). -/
structure RankTwoJetTangentPackage (k : Type) [Field k] [CharZero k] (N : ℕ) where
  /-- Formally étale central-isogeny transfer `SL₂ → PGL₂`. -/
  etaleTransfer :
    EtaleJetKernelTransfer k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
      (SpecialLinear.coordinateHopfAlgebra k 2)
      (SpecialLinear.conjugationMap 2 k).hom
  /-- Finite congruence-kernel Hopf equivalence `PGL2JetKernel k N ≃ₐc[k] SL2JetKernel k N`. -/
  pgl2EquivSL2 : PGL2JetKernel k N ≃ₐc[k] SL2JetKernel k N
  /-- Tangent Lie equivalence `TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆
  TangentLie k (SL2JetKernel k N)`. -/
  pgl2ToSl2Tangent : TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆ TangentLie k (SL2JetKernel k N)
  /-- `SL₂` congruence-kernel tangent to positive truncated trace-zero matrices. -/
  sl2ToPositiveMatrices : TangentLie k (SL2JetKernel k N) ≃ₗ⁅k⁆ PositiveSL2JetMatrices k N
  /-- `PGL₂` congruence-kernel tangent to positive truncated trace-zero matrices. -/
  pgl2ToPositiveMatrices : TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆ PositiveSL2JetMatrices k N
  /-- `SL₂` congruence-kernel tangent to positive current jets. -/
  sl2ToPositiveCurrent : TangentLie k (SL2JetKernel k N) ≃ₗ⁅k⁆ PositiveCurrentJet k N
  /-- `PGL₂` congruence-kernel tangent to positive current jets. -/
  pgl2ToPositiveCurrent : TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆ PositiveCurrentJet k N
  /-- Matrix-to-current identification on positive jets. -/
  currentToMatrix : PositiveCurrentJet k N ≃ₗ⁅k⁆ PositiveSL2JetMatrices k N
  /-- Commutativity of the `SL₂` current-matrix triangle. -/
  sl2_triangle : sl2ToPositiveCurrent.trans currentToMatrix = sl2ToPositiveMatrices
  /-- Commutativity of the `PGL₂` current-matrix triangle. -/
  pgl2_triangle : pgl2ToPositiveCurrent.trans currentToMatrix = pgl2ToPositiveMatrices
  /-- Compatibility of `PGL₂ → SL₂` tangent transfer with the positive current model. -/
  transfer_compat : pgl2ToSl2Tangent.trans sl2ToPositiveCurrent = pgl2ToPositiveCurrent

/-- Canonical `RankTwoJetTangentPackage` over any characteristic-zero field `k` at jet level `N`.
-/
def rankTwoJetTangentPackage [CharZero k] (N : ℕ) : RankTwoJetTangentPackage k N where
  etaleTransfer := ⟨(sl2ConjugationMap_etale k).formallyEtale⟩
  pgl2EquivSL2 := pgl2JetKernelEquivSL2 k N
  pgl2ToSl2Tangent := pgl2ToSl2JetKernelTangentEquiv k N
  sl2ToPositiveMatrices := sl2JetKernelLieEquivPositiveMatrices k N
  pgl2ToPositiveMatrices := pgl2JetKernelLieEquivPositiveMatrices k N
  sl2ToPositiveCurrent := sl2JetKernelLieEquivPositiveCurrent k N
  pgl2ToPositiveCurrent := pgl2JetKernelLieEquivPositiveCurrent k N
  currentToMatrix := positiveCurrentJetMatrixEquiv k N
  sl2_triangle := sl2JetKernelLieEquiv_triangle k N
  pgl2_triangle := pgl2JetKernelLieEquiv_triangle k N
  transfer_compat := pgl2ToSl2JetKernelTangentEquiv_comp_current k N

end RankTwoJetTangentAssembly

end JetKernelTangents

/-! ## Section 3: Degree-One Primitive & Chevalley–Eilenberg Comparison -/

section DegreeOneComparison

/-- For trivial coefficients, the canonical linear equivalence between low-degree first Lie
cohomology and the cocycle module, inverse to `firstCohomologyMk`. -/
def firstCohomologyEquivOneCocycle (k L M : Type) [CommRing k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
    [LieModule.IsTrivial L M] :
    LieModule.Cohomology.firstCohomology k L M ≃ₗ[k] LieModule.Cohomology.oneCocycle k L M :=
  LinearEquiv.ofLinearMap
    (LieModule.Cohomology.firstCohomologyLift k L M LinearMap.id fun m ↦ by
      apply Subtype.ext
      ext x
      simp only [LinearMap.id_apply, LieModule.Cohomology.d₀₁Cocycle_coe,
        LieModule.Cohomology.d₀₁_apply, LieModule.IsTrivial.trivial, Submodule.coe_zero,
        LinearMap.zero_apply])
    (LieModule.Cohomology.firstCohomologyMk k L M)
    (LinearMap.ext fun c ↦ LieModule.Cohomology.firstCohomologyLift_mk k L M LinearMap.id _ c)
    (LinearMap.ext fun q ↦ by
      obtain ⟨c, rfl⟩ := LieModule.Cohomology.firstCohomologyMk_surjective k L M q
      exact congrArg (LieModule.Cohomology.firstCohomologyMk k L M)
        (LieModule.Cohomology.firstCohomologyLift_mk k L M LinearMap.id _ c))

section GeneralDegreeOne

variable (k A : Type) [CommRing k] [CommRing A] [Bialgebra k A]

attribute [local instance] Comodule.trivial

/-- Applying the low-degree CE equivalence to `firstCohomologyCEDifferentiation` recovers
`firstCohomologyDifferentiation`. -/
theorem lieFirstCohomologyEquivLowDegree_firstCohomologyCEDifferentiation
    (x : Comodule.Cohomology.cohomology k A k 1) :
    lieFirstCohomologyEquivLowDegree k (TangentLie k A) (TangentScalarModule k A)
        (firstCohomologyCEDifferentiation k A x) =
      firstCohomologyDifferentiation k A x :=
  (lieFirstCohomologyEquivLowDegree k (TangentLie k A)
    (TangentScalarModule k A)).apply_symm_apply _

/-- Passing through `lieFirstCohomologyEquivLowDegree` and `firstCohomologyEquivOneCocycle`
turns `firstCohomologyCEDifferentiation` into `primitiveDifferentiation` on the corresponding
primitive function. -/
theorem firstCohomologyEquivOneCocycle_firstCohomologyCEDifferentiation
    (x : Comodule.Cohomology.cohomology k A k 1) :
    firstCohomologyEquivOneCocycle k (TangentLie k A) (TangentScalarModule k A)
        (lieFirstCohomologyEquivLowDegree k (TangentLie k A) (TangentScalarModule k A)
          (firstCohomologyCEDifferentiation k A x)) =
      primitiveDifferentiation k A ((rationalFirstCohomologyIsoPrimitive k A).hom.hom x) := by
  rw [lieFirstCohomologyEquivLowDegree_firstCohomologyCEDifferentiation]
  exact LieModule.Cohomology.firstCohomologyLift_mk k (TangentLie k A) (TangentScalarModule k A)
    LinearMap.id _ (primitiveDifferentiation k A
      ((rationalFirstCohomologyIsoPrimitive k A).hom.hom x))

/-- `firstCohomologyDifferentiation` is injective if and only if `primitiveDifferentiation` is
injective. -/
theorem firstCohomologyDifferentiation_injective_iff :
    Function.Injective (firstCohomologyDifferentiation k A) ↔
      Function.Injective (primitiveDifferentiation k A) := by
  constructor
  · intro hinj p q hpq
    have hmk : primitiveToFirstLieCohomology k A p = primitiveToFirstLieCohomology k A q :=
      congrArg (LieModule.Cohomology.firstCohomologyMk k _ _) hpq
    let e := (rationalFirstCohomologyIsoPrimitive k A).toLinearEquiv
    have hpre := hinj (show firstCohomologyDifferentiation k A (e.symm p) =
        firstCohomologyDifferentiation k A (e.symm q) by
      change primitiveToFirstLieCohomology k A (e (e.symm p)) =
        primitiveToFirstLieCohomology k A (e (e.symm q))
      rw [e.apply_symm_apply, e.apply_symm_apply, hmk])
    exact e.symm.injective hpre
  · intro hinj x y hxy
    apply (rationalFirstCohomologyIsoPrimitive k A).toLinearEquiv.injective
    exact hinj (firstLieCohomologyMk_injective k (TangentLie k A)
      (TangentScalarModule k A) hxy)

/-- `firstCohomologyCEDifferentiation` is injective if and only if `primitiveDifferentiation` is
injective. -/
theorem firstCohomologyCEDifferentiation_injective_iff :
    Function.Injective (firstCohomologyCEDifferentiation k A) ↔
      Function.Injective (primitiveDifferentiation k A) := by
  rw [← firstCohomologyDifferentiation_injective_iff k A]
  let e := (lieFirstCohomologyEquivLowDegree k (TangentLie k A) (TangentScalarModule k A)).symm
  exact ⟨fun h x y hxy ↦ h (congrArg e hxy), fun h ↦ e.injective.comp h⟩

/-- `firstCohomologyDifferentiation` is bijective if and only if `primitiveDifferentiation` is
bijective. -/
theorem firstCohomologyDifferentiation_bijective_iff :
    Function.Bijective (firstCohomologyDifferentiation k A) ↔
      Function.Bijective (primitiveDifferentiation k A) := by
  let eR := (rationalFirstCohomologyIsoPrimitive k A).toLinearEquiv
  let eL := LinearEquiv.ofBijective
    (LieModule.Cohomology.firstCohomologyMk k (TangentLie k A) (TangentScalarModule k A))
    ⟨firstLieCohomologyMk_injective k (TangentLie k A) (TangentScalarModule k A),
      LieModule.Cohomology.firstCohomologyMk_surjective k (TangentLie k A)
        (TangentScalarModule k A)⟩
  have hfac : (firstCohomologyDifferentiation k A : _ → _) =
      (eL : _ → _) ∘ (primitiveDifferentiation k A : _ → _) ∘ (eR : _ → _) := by
    funext x
    rfl
  rw [hfac]
  constructor
  · intro h
    have h1 : Function.Bijective ((primitiveDifferentiation k A : _ → _) ∘ (eR : _ → _)) := by
      have := eL.symm.bijective.comp h
      simpa [Function.comp_assoc] using this
    have h2 : Function.Bijective
        (((primitiveDifferentiation k A : _ → _) ∘ (eR : _ → _)) ∘ (eR.symm : _ → _)) :=
      h1.comp eR.symm.bijective
    have hEq : (((primitiveDifferentiation k A : _ → _) ∘ (eR : _ → _)) ∘ (eR.symm : _ → _)) =
        (primitiveDifferentiation k A : _ → _) := by
      funext p
      simp
    rwa [hEq] at h2
  · intro h
    exact eL.bijective.comp (h.comp eR.bijective)

/-- `firstCohomologyCEDifferentiation` is bijective if and only if `primitiveDifferentiation` is
bijective. -/
theorem firstCohomologyCEDifferentiation_bijective_iff :
    Function.Bijective (firstCohomologyCEDifferentiation k A) ↔
      Function.Bijective (primitiveDifferentiation k A) := by
  rw [← firstCohomologyDifferentiation_bijective_iff k A]
  let e := (lieFirstCohomologyEquivLowDegree k (TangentLie k A) (TangentScalarModule k A)).symm
  constructor
  · intro h
    have := e.symm.bijective.comp h
    simpa [firstCohomologyCEDifferentiation, Function.comp_assoc] using this
  · intro h
    exact e.bijective.comp h

end GeneralDegreeOne

section BialgEquivTransport

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B]

/-- A bialgebra equivalence induces a linear equivalence on primitive regular functions. -/
def primitiveEquivOfBialgEquiv (e : A ≃ₐc[k] B) :
    PrimitiveFunctions k A ≃ₗ[k] PrimitiveFunctions k B where
  toLinearMap := primitiveMap k A e.toBialgHom
  invFun := primitiveMap k B e.symm.toBialgHom
  left_inv p := Subtype.ext (e.symm_apply_apply p.val)
  right_inv q := Subtype.ext (e.apply_symm_apply q.val)

/-- A bialgebra equivalence induces a linear equivalence on degree-one Lie cocycles. -/
def oneCocycleEquivOfBialgEquiv (e : A ≃ₐc[k] B) :
    LieModule.Cohomology.oneCocycle k (TangentLie k A) (TangentScalarModule k A) ≃ₗ[k]
      LieModule.Cohomology.oneCocycle k (TangentLie k B) (TangentScalarModule k B) :=
  let tE := tangentLieEquivOfBialgEquiv e
  let sE : TangentScalarModule k A ≃ₗ[k] TangentScalarModule k B :=
    (TrivialLieModule.equiv k (TangentLie k A) k).trans
      (TrivialLieModule.equiv k (TangentLie k B) k).symm
  let arr : (TangentLie k A →ₗ[k] TangentScalarModule k A) ≃ₗ[k]
      (TangentLie k B →ₗ[k] TangentScalarModule k B) :=
    LinearEquiv.arrowCongr tE.toLinearEquiv.symm sE
  { toFun := fun g ↦ ⟨arr g.val, by
      rw [LieModule.Cohomology.mem_oneCocycle_iff]
      intro x y
      change sE (g.val (tE ⁅x, y⁆)) = ⁅x, sE (g.val (tE y))⁆ - ⁅y, sE (g.val (tE x))⁆
      have hg := (LieModule.Cohomology.mem_oneCocycle_iff k _ _).mp g.property (tE x) (tE y)
      rw [LieEquiv.map_lie, hg]
      simp only [LieModule.IsTrivial.trivial, sub_self, map_zero]⟩
    invFun := fun f ↦ ⟨arr.symm f.val, by
      rw [LieModule.Cohomology.mem_oneCocycle_iff]
      intro x y
      change sE.symm (f.val (tE.symm ⁅x, y⁆)) =
        ⁅x, sE.symm (f.val (tE.symm y))⁆ - ⁅y, sE.symm (f.val (tE.symm x))⁆
      have hf := (LieModule.Cohomology.mem_oneCocycle_iff k _ _).mp f.property
        (tE.symm x) (tE.symm y)
      rw [LieEquiv.map_lie, hf]
      simp only [LieModule.IsTrivial.trivial, sub_self, map_zero]⟩
    left_inv := fun g ↦ Subtype.ext (arr.symm_apply_apply g.val)
    right_inv := fun f ↦ Subtype.ext (arr.apply_symm_apply f.val)
    map_add' := fun g₁ g₂ ↦ Subtype.ext (arr.map_add g₁.val g₂.val)
    map_smul' := fun r g ↦ Subtype.ext (arr.map_smul r g.val) }

/-- Naturality of `primitiveDifferentiation` along a bialgebra equivalence. -/
theorem primitiveDifferentiation_naturality_equiv (e : A ≃ₐc[k] B) (p : PrimitiveFunctions k A) :
    primitiveDifferentiation k B (primitiveEquivOfBialgEquiv e p) =
      oneCocycleEquivOfBialgEquiv e (primitiveDifferentiation k A p) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  apply (TrivialLieModule.equiv k (TangentLie k B) k).injective
  have hnat := differentiate_naturality k A e.toBialgHom p.val d
  simpa only [oneCocycleEquivOfBialgEquiv, primitiveEquivOfBialgEquiv,
    primitiveDifferentiation, primitiveToLieCocycle, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LinearEquiv.arrowCongr_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, LieEquiv.coe_toLinearEquiv,
    tangentLieEquivOfBialgEquiv_apply, primitiveMap, LinearMap.codRestrict_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, BialgHom.coe_toLinearMap] using hnat

/-- Injectivity of `primitiveDifferentiation` transfers across any bialgebra equivalence. -/
theorem primitiveDifferentiation_injective_of_bialgEquiv (e : A ≃ₐc[k] B)
    (h : Function.Injective (primitiveDifferentiation k A)) :
    Function.Injective (primitiveDifferentiation k B) := by
  intro q₁ q₂ hq
  apply (primitiveEquivOfBialgEquiv e).symm.injective
  apply h
  apply (oneCocycleEquivOfBialgEquiv e).injective
  rw [← primitiveDifferentiation_naturality_equiv, ← primitiveDifferentiation_naturality_equiv,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hq]

/-- Bijectivity of `primitiveDifferentiation` transfers across any bialgebra equivalence. -/
theorem primitiveDifferentiation_bijective_of_bialgEquiv (e : A ≃ₐc[k] B)
    (h : Function.Bijective (primitiveDifferentiation k A)) :
    Function.Bijective (primitiveDifferentiation k B) := by
  refine ⟨primitiveDifferentiation_injective_of_bialgEquiv e h.1, fun c ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.2 ((oneCocycleEquivOfBialgEquiv e).symm c)
  refine ⟨primitiveEquivOfBialgEquiv e p, ?_⟩
  rw [primitiveDifferentiation_naturality_equiv, hp, LinearEquiv.apply_symm_apply]

/-- Bijectivity of `firstCohomologyCEDifferentiation` transfers across any bialgebra equivalence.
-/
theorem firstCohomologyCEDifferentiation_bijective_of_bialgEquiv (e : A ≃ₐc[k] B)
    (h : Function.Bijective (firstCohomologyCEDifferentiation k A)) :
    Function.Bijective (firstCohomologyCEDifferentiation k B) :=
  (firstCohomologyCEDifferentiation_bijective_iff k B).mpr <|
    primitiveDifferentiation_bijective_of_bialgEquiv e <|
      (firstCohomologyCEDifferentiation_bijective_iff k A).mp h

end BialgEquivTransport

section ConnectedAndVectorFirst

attribute [local instance] Comodule.trivial

/-- Additive-character rigidity for connected finite-type affine groups in characteristic zero:
two primitive functions coincide if and only if their additive characters have the same
differential at the identity. -/
theorem additiveCharacter_differential_eq_iff_of_connected (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (p q : PrimitiveFunctions k H) :
    derivationCompLieHom (B := k) (additiveCharacter k H p) =
        derivationCompLieHom (B := k) (additiveCharacter k H q) ↔ p = q := by
  constructor
  · intro hdiff
    have hf := CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected hH
      (CommHopfAlgCat.ofHom (additiveCharacter k H p))
      (CommHopfAlgCat.ofHom (additiveCharacter k H q)) hdiff
    exact Subtype.ext <| by
      simpa using congrArg
        (fun (g : CommHopfAlgCat.of k (SymmetricAlgebra k k) ⟶ CommHopfAlgCat.of k H) ↦
          g.hom (SymmetricAlgebra.ι k k 1)) hf
  · rintro rfl
    rfl

/-- Every zero object in `ModuleCat k` has a subsingleton carrier. -/
private theorem subsingleton_of_isZero_moduleCat {k : Type u} [Field k]
    (M : ModuleCat.{u} k) (hM : IsZero M) : Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have heq := hM.eq_of_tgt
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k M x))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k M y))
  have h1 := congrArg (fun g : ModuleCat.of k k ⟶ M ↦ g.hom (1 : k)) heq
  simpa only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] using h1

/-- For a geometrically connected finite-type affine group in characteristic zero, vanishing of
first tangent CE cohomology forces vanishing of first rational cohomology and absence of nonzero
primitive functions. -/
theorem subsingleton_primitive_of_isZero_ce_one_of_connected (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (hce : IsZero (TauCeti.LieModule.Cohomology.cohomology k (TangentLie k H)
      (TangentScalarModule k H) 1)) :
    Subsingleton (PrimitiveFunctions k H) := by
  refine ⟨fun p q ↦ ?_⟩
  let eR := (rationalFirstCohomologyIsoPrimitive k H).toLinearEquiv
  apply eR.symm.injective
  apply firstCohomologyCEDifferentiation_injective_of_connected k H hH
  have hsub := subsingleton_of_isZero_moduleCat _ hce
  exact hsub.elim _ _

/-- Dimension equality `finrank H¹_rat(Sym M) = finrank M = finrank H¹_CE(Lie(Sym M))` for any
finite-dimensional vector group in characteristic zero (`VectorFirst` + `FirstCE`). -/
theorem vectorFirstCohomology_finrank_eq (k M : Type) [Field k] [CharZero k]
    [AddCommGroup M] [Module k M] [Module.Finite k M] :
    Module.finrank k (Comodule.Cohomology.cohomology k (SymmetricAlgebra k M) k 1) =
        Module.finrank k M ∧
      Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k
        (TangentLie k (SymmetricAlgebra k M))
        (TangentScalarModule k (SymmetricAlgebra k M)) 1) = Module.finrank k M := by
  have h1 : Module.finrank k (Comodule.Cohomology.cohomology k (SymmetricAlgebra k M) k 1) =
      Module.finrank k M :=
    ((rationalFirstCohomologyIsoPrimitive k (SymmetricAlgebra k M)).toLinearEquiv.trans
      (vectorPrimitiveEquiv k M).symm).finrank_eq
  have h2 : Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k
        (TangentLie k (SymmetricAlgebra k M))
        (TangentScalarModule k (SymmetricAlgebra k M)) 1) =
      Module.finrank k (Comodule.Cohomology.cohomology k (SymmetricAlgebra k M) k 1) :=
    (vectorFirstCohomologyCEEquiv k M).symm.finrank_eq
  exact ⟨h1, h2.trans h1⟩

/-- **First-congruence-kernel degree-one CE comparison theorem** (bridging `FirstJet`,
`VectorFirst`, and `FirstCE`): for any commutative Hopf algebra `H` with finite-dimensional
cotangent space over a characteristic-zero field `k`, first-cohomology differentiation on
`jetKernelHopfAlgebra k H 1` is bijective! -/
theorem firstJetKernelFirstCohomologyCE_bijective (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] :
    Function.Bijective (firstCohomologyCEDifferentiation k (jetKernelHopfAlgebra k H 1)) :=
  firstCohomologyCEDifferentiation_bijective_of_bialgEquiv (firstJetKernelVectorEquiv k H)
    (vectorFirstCohomologyCE_bijective k (Bialgebra.CotangentSpace k H))

/-- Explicit linear equivalence between first rational cohomology of the first congruence kernel
`ker(J₂G → G)` and the cotangent space `Bialgebra.CotangentSpace k H`. -/
def firstJetKernelFirstCohomologyEquivCotangent (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] :
    Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H 1) k 1 ≃ₗ[k]
      Bialgebra.CotangentSpace k H :=
  ((rationalFirstCohomologyIsoPrimitive k (jetKernelHopfAlgebra k H 1)).toLinearEquiv.trans
    (primitiveEquivOfBialgEquiv (firstJetKernelVectorEquiv k H).symm)).trans
      (vectorPrimitiveEquiv k (Bialgebra.CotangentSpace k H)).symm

/-- Unified degree-one rational-to-CE comparison package (`VectorFirst`, `FirstComparison`,
`FirstCE`). -/
structure DegreeOneComparisonPackage (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] where
  /-- Identification of `H¹_rat(H)` with primitive regular functions on `H`. -/
  rationalToPrimitive : Comodule.Cohomology.cohomology k H k 1 ≃ₗ[k] PrimitiveFunctions k H
  /-- Injectivity of `firstCohomologyCEDifferentiation k H : H¹_rat(H) → H¹_CE(Lie H)`. -/
  ceDiff_injective : Function.Injective (firstCohomologyCEDifferentiation k H)

namespace DegreeOneComparisonPackage

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Construct a `DegreeOneComparisonPackage` for any geometrically connected finite-type group in
characteristic zero (`FirstComparison` + `FirstCE`). -/
def ofConnected [CharZero k] [Algebra.FiniteType k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H)) :
    DegreeOneComparisonPackage k H where
  rationalToPrimitive := (rationalFirstCohomologyIsoPrimitive k H).toLinearEquiv
  ceDiff_injective := firstCohomologyCEDifferentiation_injective_of_connected k H hH

/-- Construct a `DegreeOneComparisonPackage` from a bijectivity proof. -/
def ofBijective (hbij : Function.Bijective (firstCohomologyCEDifferentiation k H)) :
    DegreeOneComparisonPackage k H where
  rationalToPrimitive := (rationalFirstCohomologyIsoPrimitive k H).toLinearEquiv
  ceDiff_injective := hbij.1

/-- Primitive differentiation is injective. -/
theorem primitiveDiff_injective (P : DegreeOneComparisonPackage k H) :
    Function.Injective (primitiveDifferentiation k H) :=
  (firstCohomologyCEDifferentiation_injective_iff k H).mp P.ceDiff_injective

/-- Low-degree first-cohomology differentiation is injective. -/
theorem lowDegreeDiff_injective (P : DegreeOneComparisonPackage k H) :
    Function.Injective (firstCohomologyDifferentiation k H) :=
  (firstCohomologyDifferentiation_injective_iff k H).mpr P.primitiveDiff_injective

/-- Vanishing of `H¹_CE` implies vanishing of `H¹_rat` and absence of nonzero primitive functions.
-/
theorem isZero_rational_of_isZero_ce (P : DegreeOneComparisonPackage k H)
    (hce : IsZero (TauCeti.LieModule.Cohomology.cohomology k (TangentLie k H)
      (TangentScalarModule k H) 1)) :
    IsZero (Comodule.Cohomology.cohomology k H k 1) := by
  have hsubCE := subsingleton_of_isZero_moduleCat _ hce
  have hsubRat : Subsingleton (Comodule.Cohomology.cohomology k H k 1) :=
    ⟨fun x y ↦ P.ceDiff_injective (hsubCE.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton (M := Comodule.Cohomology.cohomology k H k 1)

end DegreeOneComparisonPackage

/-- Strengthened degree-one bijective comparison package (`H¹_rat ≃ₗ[k] H¹_CE`). -/
structure DegreeOneBijectivePackage (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
    extends DegreeOneComparisonPackage k H where
  /-- Bijectivity of `firstCohomologyCEDifferentiation k H`. -/
  ceDiff_bijective : Function.Bijective (firstCohomologyCEDifferentiation k H)

namespace DegreeOneBijectivePackage

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Linear equivalence `H¹_rat(H) ≃ₗ[k] H¹_CE(Lie H)` given by differentiation. -/
def firstCohomologyCEEquiv (P : DegreeOneBijectivePackage k H) :
    Comodule.Cohomology.cohomology k H k 1 ≃ₗ[k]
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k H) (TangentScalarModule k H) 1 :=
  LinearEquiv.ofBijective _ P.ceDiff_bijective

/-- Linear equivalence between primitive functions and degree-one Lie cocycles. -/
def primitiveDiffEquiv (P : DegreeOneBijectivePackage k H) :
    PrimitiveFunctions k H ≃ₗ[k]
      LieModule.Cohomology.oneCocycle k (TangentLie k H) (TangentScalarModule k H) :=
  LinearEquiv.ofBijective _
    ((firstCohomologyCEDifferentiation_bijective_iff k H).mp P.ceDiff_bijective)

/-- Canonical `DegreeOneBijectivePackage` for a finite-dimensional vector group in characteristic
zero (`VectorFirst` + `FirstCE`). -/
def ofVector (k M : Type) [Field k] [CharZero k] [AddCommGroup M] [Module k M]
    [Module.Finite k M] : DegreeOneBijectivePackage k (SymmetricAlgebra k M) where
  rationalToPrimitive :=
    (rationalFirstCohomologyIsoPrimitive k (SymmetricAlgebra k M)).toLinearEquiv
  ceDiff_injective := (vectorFirstCohomologyCE_bijective k M).1
  ceDiff_bijective := vectorFirstCohomologyCE_bijective k M

/-- Canonical `DegreeOneBijectivePackage` for the first congruence kernel `ker(J₂G → G)` of any
Hopf algebra with finite-dimensional cotangent space in characteristic zero. -/
def ofFirstJetKernel (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Module.Finite k (Bialgebra.CotangentSpace k H)] :
    DegreeOneBijectivePackage k (jetKernelHopfAlgebra k H 1) where
  rationalToPrimitive :=
    (rationalFirstCohomologyIsoPrimitive k (jetKernelHopfAlgebra k H 1)).toLinearEquiv
  ceDiff_injective := (firstJetKernelFirstCohomologyCE_bijective k H).1
  ceDiff_bijective := firstJetKernelFirstCohomologyCE_bijective k H

/-- Canonical `DegreeOneBijectivePackage` for any Hopf algebra with finite polynomial coordinates
in characteristic zero (`DeRhamResolution`). -/
def ofPolynomial (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    {σ : Type*} [Finite σ] (e : H ≃ₐ[k] MvPolynomial σ k) :
    DegreeOneBijectivePackage k H where
  rationalToPrimitive := (rationalFirstCohomologyIsoPrimitive k H).toLinearEquiv
  ceDiff_injective := (polynomialHopfFirstCohomologyCE_bijective k H e).1
  ceDiff_bijective := polynomialHopfFirstCohomologyCE_bijective k H e

/-- Transport a `DegreeOneBijectivePackage` across any bialgebra equivalence. -/
def transport {B : Type} [CommRing B] [HopfAlgebra k B]
    (P : DegreeOneBijectivePackage k H) (e : H ≃ₐc[k] B) :
    DegreeOneBijectivePackage k B where
  rationalToPrimitive := (rationalFirstCohomologyIsoPrimitive k B).toLinearEquiv
  ceDiff_injective := (firstCohomologyCEDifferentiation_bijective_of_bialgEquiv e
    P.ceDiff_bijective).1
  ceDiff_bijective := firstCohomologyCEDifferentiation_bijective_of_bialgEquiv e P.ceDiff_bijective

end DegreeOneBijectivePackage

end ConnectedAndVectorFirst

end DegreeOneComparison

/-! ## Section 4: Polynomial Algebraic De Rham Contraction & Resolution Equivalence -/

section PolynomialDeRhamResolution

section CartanCalculus

open CliffordAlgebra TauCeti.KaehlerDeRham

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- Interior multiplication along the zero vector field vanishes on every differential form. -/
theorem deRhamContraction_zero_derivation (x : ExteriorAlgebra S Ω[S⁄k]) :
    deRhamContraction (0 : Derivation k S S) x = 0 := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy => simp [deRhamContraction_mul, ihx, ihy]
  | add x y ihx ihy => simp [ihx, ihy]

/-- The de Rham Lie derivative along a vector field commutes with interior multiplication along
the same vector field. -/
theorem deRhamLieDeriv_comm_deRhamContraction_self (δ : Derivation k S S)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    δ.deRhamLieDeriv (fun r ↦ by simp) (deRhamContraction δ x) =
      deRhamContraction δ (δ.deRhamLieDeriv (fun r ↦ by simp) x) := by
  have hc := deRhamLieDeriv_deRhamContraction δ δ x
  rw [lie_self, deRhamContraction_zero_derivation] at hc
  exact sub_eq_zero.mp hc

/-- On a closed form, exterior derivative of a contraction equals the Lie derivative. -/
theorem extDeriv_deRhamContraction_of_closed (δ : Derivation k S S)
    {x : ExteriorAlgebra S Ω[S⁄k]} (hx : extDeriv k S x = 0) :
    extDeriv k S (deRhamContraction δ x) = δ.deRhamLieDeriv (fun r ↦ by simp) x := by
  have hc := deRham_cartan δ x
  rwa [hx, map_zero, add_zero] at hc

/-- On a horizontal form (`i_δ x = 0`), contraction of `dx` equals the Lie derivative. -/
theorem deRhamContraction_extDeriv_of_horizontal (δ : Derivation k S S)
    {x : ExteriorAlgebra S Ω[S⁄k]} (hx : deRhamContraction δ x = 0) :
    deRhamContraction δ (extDeriv k S x) = δ.deRhamLieDeriv (fun r ↦ by simp) x := by
  have hc := deRham_cartan δ x
  rwa [hx, map_zero, zero_add] at hc

/-- Iterated interior multiplication along `n` derivations lowers integer form degree by `n`. -/
theorem iterDeRhamContraction_mem_grading {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] :
    ∀ (n : ℕ) (δ : Fin n → Derivation k A A) {p : ℤ} {x : ExteriorAlgebra A Ω[A⁄k]},
      x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] p → iterDeRhamContraction k A n δ x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (p - n)
  | 0, _, p, x, hx => by simpa using hx
  | m + 1, δ, p, x, hx => by
    rw [iterDeRhamContraction_succ]
    have h1 : deRhamContraction (δ 0) x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (p - 1) :=
      deRhamContraction_mem_grading (δ 0) hx
    have h2 := iterDeRhamContraction_mem_grading m (Fin.tail δ) h1
    simpa only [Nat.cast_add, Nat.cast_one, sub_sub, add_comm (m : ℤ) 1] using h2

/-- Contracting a homogeneous `m`-form more than `m` times yields zero. -/
theorem iterDeRhamContraction_eq_zero_of_lt {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {m n : ℕ} (hmn : m < n) (δ : Fin n → Derivation k A A)
    {x : ExteriorAlgebra A Ω[A⁄k]} (hx : x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (m : ℕ)) :
    iterDeRhamContraction k A n δ x = 0 := by
  have hmem := iterDeRhamContraction_mem_grading n δ hx
  have hneg : (m : ℤ) - (n : ℤ) < 0 := by omega
  rw [restrictScalarsIntegerGrading_of_neg hneg, Submodule.mem_bot] at hmem
  exact hmem

end CartanCalculus

section PoincareContraction

open CliffordAlgebra TauCeti.KaehlerDeRham

variable (k σ : Type*) [Field k] [CharZero k]

local notation "Poly" => MvPolynomial σ k
local notation "PolyForms" => ExteriorAlgebra Poly Ω[Poly⁄k]

/-- The radial constant projection is idempotent on all polynomial differential forms. -/
theorem radialConstantProj_idempotent (x : PolyForms) :
    radialConstantProj k σ (radialConstantProj k σ x) = radialConstantProj k σ x :=
  radialConstantProj_of_mem_zero k σ (radialConstantProj_mem_zero k σ x)

/-- The radial Poincaré homotopy vanishes on the image of `radialConstantProj`. -/
theorem radialHomotopy_radialConstantProj (x : PolyForms) :
    radialHomotopy k σ (radialConstantProj k σ x) = 0 :=
  radialHomotopy_of_mem_zero k σ (radialConstantProj_mem_zero k σ x)

/-- Exact polynomial forms have zero radial constant projection. -/
theorem radialConstantProj_extDeriv (x : PolyForms) :
    radialConstantProj k σ (extDeriv k Poly x) = 0 := by
  have htop : x ∈ ⨆ n, radialPiece k σ n := by
    rw [iSup_radialPiece_eq_top k σ]
    trivial
  refine Submodule.iSup_induction (radialPiece k σ)
    (motive := fun z ↦ radialConstantProj k σ (extDeriv k Poly z) = 0) htop
    (fun n z hz ↦ ?_) (by simp) (fun y₁ y₂ hy₁ hy₂ ↦ by simp [hy₁, hy₂])
  cases n with
  | zero =>
    obtain ⟨c, rfl⟩ := hz
    simp
  | succ n =>
    exact radialConstantProj_of_mem_succ k σ (extDeriv_mem_radialPiece k σ hz)

/-- The radial Poincaré contracting homotopy is square-zero (`H ∘ H = 0`). -/
theorem radialHomotopy_radialHomotopy (x : PolyForms) :
    radialHomotopy k σ (radialHomotopy k σ x) = 0 := by
  have htop : x ∈ ⨆ n, radialPiece k σ n := by
    rw [iSup_radialPiece_eq_top k σ]
    trivial
  refine Submodule.iSup_induction (radialPiece k σ)
    (motive := fun z ↦ radialHomotopy k σ (radialHomotopy k σ z) = 0) htop
    (fun n z hz ↦ ?_) (by simp) (fun y₁ y₂ hy₁ hy₂ ↦ by simp [hy₁, hy₂])
  cases n with
  | zero =>
    rw [radialHomotopy_of_mem_zero k σ hz, map_zero]
  | succ n =>
    rw [radialHomotopy_of_mem_succ k σ hz, _root_.map_smul]
    have hmem := deRhamContraction_mem_radialPiece_succ k σ n hz
    rw [radialHomotopy_of_mem_succ k σ hmem, deRhamContraction_self, smul_zero, smul_zero]

/-- Every closed homogeneous polynomial form of positive degree is explicitly exact via
`radialHomotopy`. -/
theorem extDeriv_radialHomotopy_of_closed_pos (m : ℕ) {x : PolyForms}
    (hx : x ∈ restrictScalarsIntegerGrading k Poly Ω[Poly⁄k] (m + 1 : ℕ)) (hclosed : extDeriv k Poly x = 0) :
    extDeriv k Poly (radialHomotopy k σ x) = x := by
  have hid := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv_of_pos k σ m hx
  rwa [hclosed, map_zero, add_zero] at hid

/-- A degree-zero polynomial form is closed if and only if it is a constant scalar. -/
theorem closed_zero_iff_mem_constants {x : PolyForms} (hx : x ∈ restrictScalarsIntegerGrading k Poly Ω[Poly⁄k] 0) :
    extDeriv k Poly x = 0 ↔ x ∈ LinearMap.range (Algebra.linearMap k PolyForms) := by
  constructor
  · intro hclosed
    have hid := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv k σ x
    rw [radialHomotopy_eq_zero_of_mem_grading_zero k σ hx, hclosed, map_zero, map_zero,
      add_zero] at hid
    have hEq : x = radialConstantProj k σ x := sub_eq_zero.mp hid.symm
    rw [hEq]
    exact radialConstantProj_mem_zero k σ x
  · rintro ⟨c, rfl⟩
    simp

/-- Bundled algebraic Poincaré contraction package on polynomial de Rham forms
(`DeRhamContraction` + `PolynomialDeRham`). -/
structure PolynomialPoincareContraction (k σ : Type*) [Field k] [CharZero k] where
  /-- Radial decomposition into radial pieces `⨁ n, radialPiece k σ n`. -/
  decompose : ExteriorAlgebra (MvPolynomial σ k) Ω[MvPolynomial σ k⁄k] ≃ₗ[k]
    ⨁ n : ℕ, radialPiece k σ n
  /-- Explicit contracting homotopy `H`. -/
  homotopy : Module.End k (ExteriorAlgebra (MvPolynomial σ k) Ω[MvPolynomial σ k⁄k])
  /-- Projection onto constant forms. -/
  constProj : Module.End k (ExteriorAlgebra (MvPolynomial σ k) Ω[MvPolynomial σ k⁄k])
  /-- Global chain-homotopy identity `d ∘ H + H ∘ d = id - constProj`. -/
  homotopy_eq : ∀ x, extDeriv k (MvPolynomial σ k) (homotopy x) +
      homotopy (extDeriv k (MvPolynomial σ k) x) = x - constProj x
  /-- Positive-degree contraction `d ∘ H + H ∘ d = id`. -/
  homotopy_pos : ∀ (m : ℕ) {x}, x ∈ restrictScalarsIntegerGrading k (MvPolynomial σ k) Ω[(MvPolynomial σ k)⁄k] (m + 1 : ℕ) →
    extDeriv k (MvPolynomial σ k) (homotopy x) + homotopy (extDeriv k (MvPolynomial σ k) x) = x
  /-- Side conditions: `H ∘ H = 0`, `H ∘ constProj = 0`, `constProj ∘ d = 0`. -/
  homotopy_sq : ∀ x, homotopy (homotopy x) = 0
  homotopy_constProj : ∀ x, homotopy (constProj x) = 0
  constProj_extDeriv : ∀ x, constProj (extDeriv k (MvPolynomial σ k) x) = 0

/-- Canonical `PolynomialPoincareContraction` for any coordinate index type `σ` over a
characteristic-zero field `k`. -/
def polynomialPoincareContraction : PolynomialPoincareContraction k σ where
  decompose := radialDecomposeEquiv k σ
  homotopy := radialHomotopy k σ
  constProj := radialConstantProj k σ
  homotopy_eq := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv k σ
  homotopy_pos := fun m _ hx ↦
    extDeriv_radialHomotopy_add_radialHomotopy_extDeriv_of_pos k σ m hx
  homotopy_sq := radialHomotopy_radialHomotopy k σ
  homotopy_constProj := radialHomotopy_radialConstantProj k σ
  constProj_extDeriv := radialConstantProj_extDeriv k σ

end PoincareContraction

section TopDegreeVanishingAndResolution

universe u

/-- There are no strictly increasing maps `Fin n → Fin r` when `r < n`. -/
theorem isEmpty_strictTuple_of_lt {n r : ℕ} (h : r < n) : IsEmpty (StrictTuple n r) :=
  ⟨fun I ↦ by
    have hle := Fintype.card_le_of_injective I.val I.property.injective
    simp only [Fintype.card_fin] at hle
    omega⟩

/-- Above the number of polynomial coordinates `r < n`, every alternating `n`-form on
`TangentLie k A` vanishes identically (`PolynomialFormsBasis`). -/
theorem subsingleton_tangentCE_cochains_of_finPoly_lt {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {r n : ℕ} (e : A ≃ₐ[k] MvPolynomial (Fin r) k) (hrn : r < n) :
    Subsingleton (TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A) := by
  have : IsEmpty (StrictTuple n r) := isEmpty_strictTuple_of_lt hrn
  refine ⟨fun α β ↦ sub_eq_zero.mp ?_⟩
  exact alternatingMap_eq_zero_of_strictTuple e (α - β) (fun I ↦ (IsEmpty.false I).elim)

/-- Above `Fintype.card σ`, every CE `n`-cochain on `TangentLie k A` vanishes. -/
theorem subsingleton_tangentCE_cochains_of_card_lt {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {σ : Type*} [Fintype σ] (e : A ≃ₐ[k] MvPolynomial σ k)
    {n : ℕ} (hn : Fintype.card σ < n) :
    Subsingleton (TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A) :=
  subsingleton_tangentCE_cochains_of_finPoly_lt
    (e.trans (MvPolynomial.renameEquiv k (Fintype.equivFin σ))) hn

/-- Above `Fintype.card σ`, the module of right-invariant `n`-forms vanishes
(`PolynomialFormsBasis`). -/
theorem subsingleton_invariantForms_of_card_lt {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {σ : Type*} [Fintype σ] (e : A ≃ₐ[k] MvPolynomial σ k)
    {n : ℕ} (hn : Fintype.card σ < n) :
    Subsingleton ↥(invariantForms k A n) := by
  have := subsingleton_tangentCE_cochains_of_card_lt e hn
  exact (invariantFormToCEEquivOfMvPolynomial e n).injective.subsingleton

/-- If the `n`-th term of a cochain complex of `ModuleCat k` is subsingleton, its `n`-th homology
is zero. -/
theorem isZero_homology_of_subsingleton_X {k : Type u} [Ring k]
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) (hsub : Subsingleton (C.X n)) :
    IsZero (C.homology n) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology C n).mp ?_
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' C 0 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    exact ⟨0, hsub.elim _ _⟩
  | succ m =>
    rw [HomologicalComplex.exactAt_iff' C m (m + 1) (m + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    exact ⟨0, hsub.elim _ _⟩

/-- **Top-degree CE cohomology vanishing.** If `A ≃ₐ[k] MvPolynomial σ k` with `[Fintype σ]`, then
tangent CE cohomology vanishes in every degree `n > Fintype.card σ`. -/
theorem isZero_tangentCECohomology_of_card_lt {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {σ : Type*} [Fintype σ] (e : A ≃ₐ[k] MvPolynomial σ k)
    {n : ℕ} (hn : Fintype.card σ < n) :
    IsZero (TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A)
      (TangentScalarModule k A) n) :=
  isZero_homology_of_subsingleton_X
    (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A))
    n (subsingleton_tangentCE_cochains_of_card_lt e hn)

attribute [local instance] Comodule.trivial

/-- **Top-degree rational cohomology vanishing.** Over a characteristic-zero field `k`, if a
commutative Hopf algebra admits finite polynomial coordinates `A ≃ₐ[k] MvPolynomial σ k`, then its
rational cohomology vanishes in every degree `n > Fintype.card σ`. -/
theorem isZero_rationalCohomology_of_card_lt {k A : Type u} [Field k] [CharZero k]
    [CommRing A] [HopfAlgebra k A] {σ : Type*} [Fintype σ] (e : A ≃ₐ[k] MvPolynomial σ k)
    {n : ℕ} (hn : Fintype.card σ < n) :
    IsZero (Comodule.Cohomology.cohomology k A k n) :=
  (isZero_tangentCECohomology_of_card_lt e hn).of_iso (polynomialHopfCohomologyCEIso k A e n)

/-- Categorical isomorphism between the right-invariant de Rham complex and the tangent CE complex
for any polynomial-coordinate Hopf algebra (`PolynomialFormsBasis`). -/
def invariantFormsToCEIsoOfMvPolynomial {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {σ : Type*} [Finite σ] (e : A ≃ₐ[k] MvPolynomial σ k) :
    invariantFormsCochainComplex k A ≅
      TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A)
        (TangentScalarModule k A) :=
  haveI := isIso_invariantFormsToCECochainMap_of_mvPolynomial e
  asIso (invariantFormsToCECochainMap k A)

/-- Induced homology isomorphism between right-invariant de Rham cohomology and tangent CE
cohomology in every degree `n`. -/
def invariantFormsHomologyCEIso {k A : Type u} [CommRing k] [CommRing A]
    [HopfAlgebra k A] {σ : Type*} [Finite σ] (e : A ≃ₐ[k] MvPolynomial σ k) (n : ℕ) :
    (invariantFormsCochainComplex k A).homology n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A)
        (TangentScalarModule k A) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (invariantFormsToCEIsoOfMvPolynomial e)

/-- Full characteristic-zero Hopf-to-CE algebraic de Rham resolution package (unifying
`DeRhamContraction`, `PolynomialDeRham`, `PolynomialFormsBasis`, and `DeRhamResolution`). -/
structure PolynomialDeRhamResolutionPackage (k A : Type) (σ : Type*) [Field k] [CharZero k]
    [CommRing A] [HopfAlgebra k A] [Fintype σ] where
  /-- Finite polynomial coordinate presentation of `A`. -/
  polyEquiv : A ≃ₐ[k] MvPolynomial σ k
  /-- Radial Poincaré contraction on the polynomial coordinate model. -/
  poincare : PolynomialPoincareContraction k σ
  /-- Algebraic de Rham injective resolution of the trivial comodule. -/
  injectiveResolution : InjectiveResolution (deRhamTrivial k A)
  /-- Cochain-complex isomorphism from invariant forms to tangent CE cochains. -/
  invariantFormsCEIso :
    invariantFormsCochainComplex k A ≅
      TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A)
  /-- Cochain homotopy equivalence between Hochschild and tangent CE complexes. -/
  cochainHomotopyEquiv :
    HomotopyEquiv (Comodule.hochschildComplex k A k)
      (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A))
  /-- Degree-one differentiation bijectivity package. -/
  degreeOne : DegreeOneBijectivePackage k A

namespace PolynomialDeRhamResolutionPackage

variable {k A : Type} {σ : Type*} [Field k] [CharZero k]
  [CommRing A] [HopfAlgebra k A] [Fintype σ]

/-- Construct the canonical `PolynomialDeRhamResolutionPackage` from any finite polynomial
presentation `e : A ≃ₐ[k] MvPolynomial σ k`. -/
def ofPolyEquiv (e : A ≃ₐ[k] MvPolynomial σ k) :
    PolynomialDeRhamResolutionPackage k A σ where
  polyEquiv := e
  poincare := polynomialPoincareContraction k σ
  injectiveResolution := deRhamInjectiveResolution k A e
  invariantFormsCEIso := invariantFormsToCEIsoOfMvPolynomial e
  cochainHomotopyEquiv := polynomialHopfCochainHomotopyEquiv k A e
  degreeOne := DegreeOneBijectivePackage.ofPolynomial k A e

/-- All-degree rational-to-CE cohomology isomorphism. -/
def cohomologyCEIso (P : PolynomialDeRhamResolutionPackage k A σ) (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) n :=
  polynomialHopfCohomologyCEIso k A P.polyEquiv n

/-- Rational cohomology vanishes in degree `n` if and only if tangent CE cohomology vanishes. -/
theorem isZero_cohomology_iff (P : PolynomialDeRhamResolutionPackage k A σ) (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A k n) ↔
      IsZero (TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A)
        (TangentScalarModule k A) n) :=
  ⟨fun h ↦ h.of_iso (P.cohomologyCEIso n).symm, fun h ↦ h.of_iso (P.cohomologyCEIso n)⟩

/-- Top-degree vanishing of rational cohomology strictly above `Fintype.card σ`. -/
theorem rational_vanishes_above_dim (P : PolynomialDeRhamResolutionPackage k A σ)
    {n : ℕ} (hn : Fintype.card σ < n) :
    IsZero (Comodule.Cohomology.cohomology k A k n) :=
  isZero_rationalCohomology_of_card_lt P.polyEquiv hn

/-- Top-degree vanishing of tangent CE cohomology strictly above `Fintype.card σ`. -/
theorem ce_vanishes_above_dim (P : PolynomialDeRhamResolutionPackage k A σ)
    {n : ℕ} (hn : Fintype.card σ < n) :
    IsZero (TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A)
      (TangentScalarModule k A) n) :=
  isZero_tangentCECohomology_of_card_lt P.polyEquiv hn

/-- Top-degree vanishing of right-invariant differential forms strictly above `Fintype.card σ`. -/
theorem invariantForms_subsingleton_above_dim (P : PolynomialDeRhamResolutionPackage k A σ)
    {n : ℕ} (hn : Fintype.card σ < n) :
    Subsingleton ↥(invariantForms k A n) :=
  subsingleton_invariantForms_of_card_lt P.polyEquiv hn

/-- Dimension equality between rational and tangent CE cohomology in every degree `n`. -/
theorem finrank_cohomology_eq (P : PolynomialDeRhamResolutionPackage k A σ) (n : ℕ) :
    Module.finrank k (Comodule.Cohomology.cohomology k A k n) =
      Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A)
        (TangentScalarModule k A) n) :=
  (P.cohomologyCEIso n).toLinearEquiv.finrank_eq

/-- Transport a `PolynomialDeRhamResolutionPackage` along any bialgebra equivalence `A ≃ₐc[k] B`.
-/
def transport {B : Type} [CommRing B] [HopfAlgebra k B]
    (P : PolynomialDeRhamResolutionPackage k A σ) (e : A ≃ₐc[k] B) :
    PolynomialDeRhamResolutionPackage k B σ :=
  ofPolyEquiv (e.symm.toAlgEquiv.trans P.polyEquiv)

end PolynomialDeRhamResolutionPackage

end TopDegreeVanishingAndResolution

end PolynomialDeRhamResolution

/-! ## Section 5: Top-Level Unifying Master Assembly -/

section MasterAssembly

attribute [local instance] Comodule.trivial

/-- **Master Unifying Package** for the rank-two (`SL₂` / `PGL₂`) finite congruence kernels at jet
level `N` over a characteristic-zero field `k`, assembling all four packages across all 15 leaves:
1. Weight-stabilized current-jet truncation & vanishing (`WeightStabilizedJetPackage`) for every
   weight `w ≤ N`;
2. Étale, Weil-restriction & rank-two congruence-kernel tangent identification
   (`RankTwoJetTangentPackage`);
3. Degree-one primitive & CE comparison (`DegreeOneBijectivePackage`) for `SL₂` and `PGL₂`;
4. Full polynomial algebraic de Rham contraction & resolution equivalence
   (`PolynomialDeRhamResolutionPackage`) for `SL2JetKernel k N` and `PGL2JetKernel k N`. -/
structure UnipotentDeRhamJetMasterPackage (k : Type) [Field k] [CharZero k] (N : ℕ) where
  /-- Rank-two congruence-kernel tangent & étale identification package. -/
  rankTwoTangent : RankTwoJetTangentPackage k N
  /-- Full polynomial algebraic de Rham resolution package for `SL2JetKernel k N`. -/
  sl2DeRham : PolynomialDeRhamResolutionPackage k (SL2JetKernel k N) (Fin 3 × Fin N)
  /-- Full polynomial algebraic de Rham resolution package for `PGL2JetKernel k N`. -/
  pgl2DeRham : PolynomialDeRhamResolutionPackage k (PGL2JetKernel k N) (Fin 3 × Fin N)
  /-- Weight-stabilized current-jet package at level `N + 1` for every rotation weight `w ≤ N`. -/
  weightStabilized : ∀ w : ℕ, w ≤ N → WeightStabilizedJetPackage k w (N + 1)

/-- Canonical `UnipotentDeRhamJetMasterPackage` for any characteristic-zero field `k` and jet
level `N`. -/
def unipotentDeRhamJetMasterPackage (k : Type) [Field k] [CharZero k] (N : ℕ) :
    UnipotentDeRhamJetMasterPackage k N where
  rankTwoTangent := rankTwoJetTangentPackage k N
  sl2DeRham := PolynomialDeRhamResolutionPackage.ofPolyEquiv (sl2JetKernelPolynomialEquiv k N)
  pgl2DeRham := PolynomialDeRhamResolutionPackage.ofPolyEquiv (pgl2JetKernelPolynomialEquiv k N)
  weightStabilized := fun _ hw ↦ WeightStabilizedJetPackage.ofLt (Nat.lt_succ_of_le hw)

/-- **Master Theorem I (Rank-Two Congruence-Kernel Cohomology, Top-Degree Vanishing &
Weight-Stabilized Jet Acyclicity):** Over any characteristic-zero field `k` and at every jet
level `N`:
1. Both `SL2JetKernel k N` and `PGL2JetKernel k N` have bijective degree-one CE differentiation;
2. Both have vanishing rational cohomology in every degree `n > 3 * N`;
3. For every `n`, rational cohomology of `SL2JetKernel k N`, rational cohomology of
   `PGL2JetKernel k N`, and CE cohomology of `PositiveCurrentJet k N` have equal dimensions and
   vanish simultaneously;
4. For every rotation weight `w ≤ N` and every positive degree `n + 1`, the finite-jet relative
   weight complex `jetWeightRelativeComplex k (N + 1) w` is exact with vanishing homology. -/
theorem master_rankTwo_jet_cohomology_and_vanishing (k : Type) [Field k] [CharZero k] (N : ℕ) :
    Function.Bijective (firstCohomologyCEDifferentiation k (SL2JetKernel k N)) ∧
    Function.Bijective (firstCohomologyCEDifferentiation k (PGL2JetKernel k N)) ∧
    (∀ n : ℕ, 3 * N < n →
      IsZero (Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n) ∧
      IsZero (Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n)) ∧
    (∀ n : ℕ,
      Module.finrank k (Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n) =
        Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k (PositiveCurrentJet k N)
          (TrivialLieModule k (PositiveCurrentJet k N) k) n) ∧
      Module.finrank k (Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n) =
        Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k (PositiveCurrentJet k N)
          (TrivialLieModule k (PositiveCurrentJet k N) k) n)) ∧
    (∀ w : ℕ, w ≤ N → ∀ n : ℕ,
      (jetWeightRelativeComplex k (N + 1) w).ExactAt (n + 1) ∧
      IsZero ((jetWeightRelativeComplex k (N + 1) w).homology (n + 1))) := by
  let M := unipotentDeRhamJetMasterPackage k N
  refine ⟨M.sl2DeRham.degreeOne.ceDiff_bijective, M.pgl2DeRham.degreeOne.ceDiff_bijective,
    ?_, ?_, ?_⟩
  · intro n hn
    have hcard : Fintype.card (Fin 3 × Fin N) < n := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hn
    exact ⟨M.sl2DeRham.rational_vanishes_above_dim hcard,
      M.pgl2DeRham.rational_vanishes_above_dim hcard⟩
  · intro n
    exact ⟨(sl2JetCohomologyPositiveCurrentIso k N n).toLinearEquiv.finrank_eq,
      (pgl2JetCohomologyPositiveCurrentIso k N n).toLinearEquiv.finrank_eq⟩
  · intro w hw n
    exact ⟨(M.weightStabilized w hw).exactAt_succ n,
      (M.weightStabilized w hw).homology_vanishes n⟩

/-- **Master Theorem II (First Congruence-Kernel Vector-Group & Degree-One Comparison):**
For any commutative Hopf algebra `H` with finite-dimensional cotangent space over a
characteristic-zero field `k`, the first congruence kernel `ker(J₂G → G)` has:
1. abelian tangent Lie algebra;
2. bijective first-cohomology CE differentiation;
3. `finrank H¹_rat = finrank H¹_CE = finrank (Bialgebra.CotangentSpace k H)`. -/
theorem master_firstJetKernel_comparison (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] :
    IsLieAbelian (TangentLie k (jetKernelHopfAlgebra k H 1)) ∧
    Function.Bijective (firstCohomologyCEDifferentiation k (jetKernelHopfAlgebra k H 1)) ∧
    Module.finrank k (Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H 1) k 1) =
      Module.finrank k (Bialgebra.CotangentSpace k H) ∧
    Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k
        (TangentLie k (jetKernelHopfAlgebra k H 1))
        (TangentScalarModule k (jetKernelHopfAlgebra k H 1)) 1) =
      Module.finrank k (Bialgebra.CotangentSpace k H) := by
  let F := firstJetKernelPackage k H
  let D := DegreeOneBijectivePackage.ofFirstJetKernel k H
  have h1 : Module.finrank k (Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H 1) k 1) =
      Module.finrank k (Bialgebra.CotangentSpace k H) :=
    (firstJetKernelFirstCohomologyEquivCotangent k H).finrank_eq
  have h2 : Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k
        (TangentLie k (jetKernelHopfAlgebra k H 1))
        (TangentScalarModule k (jetKernelHopfAlgebra k H 1)) 1) =
      Module.finrank k (Bialgebra.CotangentSpace k H) :=
    D.firstCohomologyCEEquiv.symm.finrank_eq.trans h1
  exact ⟨F.isLieAbelian, D.ceDiff_bijective, h1, h2⟩

/-- **Master Theorem III (Formally Étale Transfer of Polynomial De Rham Resolution):**
Given a formally étale Hopf morphism `f : H →ₐc[k] K` over a characteristic-zero field `k` and a
finite polynomial coordinate presentation `jetKernelHopfAlgebra k K N ≃ₐ[k] MvPolynomial σ k`, the
source congruence kernel `jetKernelHopfAlgebra k H N` canonically inherits the full
`PolynomialDeRhamResolutionPackage`. -/
def etaleTransferPolynomialDeRham {k H K : Type} {σ : Type*} [Field k] [CharZero k]
    [CommRing H] [CommRing K] [HopfAlgebra k H] [HopfAlgebra k K] [Fintype σ]
    (N : ℕ) (f : H →ₐc[k] K) (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (eK : jetKernelHopfAlgebra k K N ≃ₐ[k] MvPolynomial σ k) :
    PolynomialDeRhamResolutionPackage k (jetKernelHopfAlgebra k H N) σ :=
  (PolynomialDeRhamResolutionPackage.ofPolyEquiv eK).transport
    (etaleJetKernelEquiv k H K N f hf).symm

/-- Consequences of `etaleTransferPolynomialDeRham`: bijective degree-one CE differentiation,
all-degree dimension equality between `jetKernelHopfAlgebra k H N` and `jetKernelHopfAlgebra k K N`,
and top-degree vanishing strictly above `Fintype.card σ`. -/
theorem master_etale_polynomial_comparison {k H K : Type} {σ : Type*} [Field k] [CharZero k]
    [CommRing H] [CommRing K] [HopfAlgebra k H] [HopfAlgebra k K] [Fintype σ]
    (N : ℕ) (f : H →ₐc[k] K) (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (eK : jetKernelHopfAlgebra k K N ≃ₐ[k] MvPolynomial σ k) :
    Function.Bijective (firstCohomologyCEDifferentiation k (jetKernelHopfAlgebra k H N)) ∧
    (∀ n : ℕ,
      Module.finrank k (Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H N) k n) =
        Module.finrank k (Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k K N) k n)) ∧
    (∀ n : ℕ, Fintype.card σ < n →
      IsZero (Comodule.Cohomology.cohomology k (jetKernelHopfAlgebra k H N) k n)) := by
  let PH := etaleTransferPolynomialDeRham N f hf eK
  let PK := PolynomialDeRhamResolutionPackage.ofPolyEquiv eK
  refine ⟨PH.degreeOne.ceDiff_bijective, ?_, fun n hn ↦ PH.rational_vanishes_above_dim hn⟩
  intro n
  have h1 := PH.finrank_cohomology_eq n
  have h2 := PK.finrank_cohomology_eq n
  have hce : Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k
        (TangentLie k (jetKernelHopfAlgebra k H N))
        (TangentScalarModule k (jetKernelHopfAlgebra k H N)) n) =
      Module.finrank k (TauCeti.LieModule.Cohomology.cohomology k
        (TangentLie k (jetKernelHopfAlgebra k K N))
        (TangentScalarModule k (jetKernelHopfAlgebra k K N)) n) :=
    (etaleJetKernelTangentCECohomologyIso k H K N f hf n).symm.toLinearEquiv.finrank_eq
  omega

end MasterAssembly

end ExoticS4.ArcGroup.Unipotent.UnipotentDeRhamJetAssembly

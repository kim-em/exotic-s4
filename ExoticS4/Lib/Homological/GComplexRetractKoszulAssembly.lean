module

public import ExoticS4.Lib.Homological.HomologicalGrading
public import ExoticS4.Lib.Homological.GComplex
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Homological.GComplexTransport
public import ExoticS4.Lib.Homological.Cohomology
public import ExoticS4.Lib.Homological.Subcomplex
public import ExoticS4.Lib.Homological.Quotient
public import ExoticS4.Lib.Homological.Acyclic
public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Lib.Homological.FieldFormality
public import ExoticS4.Lib.Homological.Koszul
public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Homological.RootExtension
public import ExoticS4.Lib.Homological.TensorEndHomotopy
public import ExoticS4.Lib.Homological.TensorEndNilpotence

/-!
# Bigraded complex transport, deformation retracts, Koszul symmetry, and end telescopes

This pure-library assembly unifies fifteen root `ExoticS4.Lib.Homological` leaf modules into five
interlocking packages (Paper X l.211–258, 3052–3070, 3800–3812, 6753–6757; Paper F l.203–217,
662–690, 1281–1354, 2773–2786, 3155–3179, 3398–3416):

1. **`BigradedCohomologyTransferPackage`** (`GComplex`, `HomologicalGrading`, `GComplexTransport`,
   `GComplexInverse`, `Cohomology`, `Subcomplex`, `Quotient`):
   - Internal direct-sum decompositions of total cohomology by bidegree (`Hdeg_isInternal`),
     diagonal degree (`Hδ_isInternal`), and homological degree (`homologicalPiece_internal`).
   - Two-of-three laws and bidegree/diagonal/homological equivalences for quasi-isomorphisms,
     transport equivalences (`transportMap`, `transportInv`), and bijective chain inverses.
   - The full ring-general long exact sequence `H(S) → H(A) → H(A/S) → H(S)` with its bidegree
     `(1, 0)` connecting homomorphism `subcomplexConnectingMap`, plus kernel/range subcomplexes
     and the first isomorphism theorem via `GComplex.transport`.
2. **`FieldFormalitySplittingPackage`** (`Acyclic`, `DeformationRetract`, `FieldFormality`):
   - Full algebra of bigraded deformation retracts (identity, composition, shifts, quantum shifts,
     transport, tensor products, odd-parity anticommutation, and induced null homotopies).
   - Equivalence `φ.QuasiIso ↔ (cone φ).Acyclic` over any commutative ring, homogeneous odd
     contractions of acyclic complexes over a field, and tensor preservation of acyclicity.
   - Construction of the zero-differential cohomology model `cohomologyModel A` for every
     `GComplex` and, over a field, the canonical bigraded formality deformation retract
     `formalityRetract A : DeformationRetract A (cohomologyModel A)`.
3. **`KoszulRelativeBoundRootPackage`** (`Koszul`, `RelativeBound`, `RootExtension`):
   - Involutive, natural, bijective `koszulHom`, its exact identification with `Hom.inverse`,
     and preservation of `Hdeg`, `Hδ`, `homologicalPiece`, `CohGE`, `CohHLE`, and retracts.
   - Ring-general Yoneda deformation retract `yonedaDeformationRetract` (via `homogeneousPart` of
     `yonedaK`), cofiber-bound injectivity, and field-level relative-bound invariance and
     strictness of quasi-fully-faithful dg functors.
   - Root-extension coefficient chain maps, cohomology injectivity of `unitHom`, sign-invariance
     cohomology descent (`forall_signHom_mapH_iff`) when `IsUnit (2 : k)`, and preservation of
     `CohGE`, acyclicity, and deformation retracts.
4. **`TensorEndNilpotenceTelescopePackage`** (`TensorEndHomotopy`, `TensorEndNilpotence`):
   - Two-sided ideal algebra of `Hom.NullHomotopy`, Koszul/retract/root-extension transfer, and
     endomorphism-telescope acyclicity characterization (`endTelescope_acyclic_iff`).
   - Unified ring-general (null-homotopic power, explicit exponent `m + n - 1`) and field-level
     (Künneth local nilpotence) slot-sum telescope vanishing, plus bar-tensor end-difference
     telescope acyclicity from `end_difference_locallyNilpotent_of_stringActions`.
5. **Combined assembly theorems** connecting all four packages in both commutative-ring and
   field settings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Homological.GComplexRetractKoszulAssembly

open TensorProduct DirectSum
open ExoticS4
open ExoticS4.GComplex
open ExoticS4.DGCat

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Bigraded Complex Transport, Subcomplex/Quotient & Inverse Package -/

section BigradedCohomologyTransfer

variable {k : Type} [CommRing k] {A B C D : GComplex k}

/-! ### 1.1 Algebraic operations on bidegree-zero chain maps -/

/-- The zero chain map between two bigraded complexes. -/
def homZero (A B : GComplex k) : GComplex.Hom A B where
  f := 0
  comm := by simp
  deg_le _ _ _ _ := zero_mem _

/-- Negation of a bidegree-zero chain map. -/
def homNeg (φ : GComplex.Hom A B) : GComplex.Hom A B where
  f := -φ.f
  comm := by
    ext x
    simp [φ.comm_apply]
  deg_le h q _ hx := neg_mem (φ.deg_le h q hx)

/-- Addition of bidegree-zero chain maps. -/
def homAdd (φ ψ : GComplex.Hom A B) : GComplex.Hom A B where
  f := φ.f + ψ.f
  comm := by
    ext x
    simp [φ.comm_apply, ψ.comm_apply]
  deg_le h q _ hx := add_mem (φ.deg_le h q hx) (ψ.deg_le h q hx)

/-- Subtraction of bidegree-zero chain maps. -/
def homSub (φ ψ : GComplex.Hom A B) : GComplex.Hom A B where
  f := φ.f - ψ.f
  comm := by
    ext x
    simp [φ.comm_apply, ψ.comm_apply]
  deg_le h q _ hx := sub_mem (φ.deg_le h q hx) (ψ.deg_le h q hx)

/-- Scalar multiplication of a bidegree-zero chain map. -/
def homSmul (c : k) (φ : GComplex.Hom A B) : GComplex.Hom A B where
  f := c • φ.f
  comm := by
    ext x
    simp [φ.comm_apply]
  deg_le h q _ hx := Submodule.smul_mem _ c (φ.deg_le h q hx)

/-- The zero chain map induces zero on cohomology. -/
@[simp] theorem homZero_mapH (A B : GComplex k) : (homZero A B).mapH = 0 := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, LinearMap.zero_apply, cls_eq_zero_iff_exists]
  exact ⟨0, map_zero B.d⟩

/-- Negation of chain maps induces negation on cohomology. -/
@[simp] theorem homNeg_mapH (φ : GComplex.Hom A B) : (homNeg φ).mapH = -φ.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

/-- Addition of chain maps induces addition on cohomology. -/
@[simp] theorem homAdd_mapH (φ ψ : GComplex.Hom A B) :
    (homAdd φ ψ).mapH = φ.mapH + ψ.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

/-- Subtraction of chain maps induces subtraction on cohomology. -/
@[simp] theorem homSub_mapH (φ ψ : GComplex.Hom A B) :
    (homSub φ ψ).mapH = φ.mapH - ψ.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

/-- Scalar multiplication of chain maps induces scalar multiplication on cohomology. -/
@[simp] theorem homSmul_mapH (c : k) (φ : GComplex.Hom A B) :
    (homSmul c φ).mapH = c • φ.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

/-! ### 1.2 Internal direct-sum decompositions of cohomology -/

/-- Homogeneous cohomology projection fixes classes already in that bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- Homogeneous cohomology projection is idempotent. -/
theorem hproj_idempotent (A : GComplex k) (p : ℤ × ℤ) (ξ : A.H) :
    A.HProj p (A.HProj p ξ) = A.HProj p ξ :=
  hproj_of_mem_hdeg A (A.HProj_mem p ξ)

/-- Distinct homogeneous cohomology projections are orthogonal. -/
theorem hproj_comp_ne (A : GComplex k) {p r : ℤ × ℤ} (hne : r ≠ p) (ξ : A.H) :
    A.HProj p (A.HProj r ξ) = 0 :=
  A.HProj_of_mem_ne hne (A.HProj_mem r ξ)

/-- A cohomology class vanishes if all of its bidegree projections vanish. -/
theorem eq_zero_of_all_hproj (A : GComplex k) {ξ : A.H} (h0 : ∀ p, A.HProj p ξ = 0) :
    ξ = 0 := by
  obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
  rw [hs]
  exact Finset.sum_eq_zero fun p _ => h0 p

/-- Total cohomology decomposes as the internal direct sum of its bidegree pieces `H^{h,q}`. -/
theorem hdeg_isInternal (A : GComplex k) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => A.Hdeg p.1 p.2) := by
  refine isInternal_of_proj (fun p : ℤ × ℤ => A.Hdeg p.1 p.2) (fun _ : ℤ × ℤ => A.H)
    id A.HProj ?_ ?_ ?_
  · refine top_unique fun ξ _ => ?_
    obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
    rw [hs]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.mem_iSup_of_mem p (A.HProj_mem p ξ)
  · intro i j hne ξ hξ
    exact A.HProj_of_mem_ne (Ne.symm hne) hξ
  · intro ξ hξ
    exact eq_zero_of_all_hproj A hξ

/-- Total cohomology decomposes as the internal direct sum of its diagonal pieces `H_δ^n`. -/
theorem hδ_isInternal (A : GComplex k) :
    DirectSum.IsInternal (fun n : ℤ => A.Hδ n) := by
  refine isInternal_of_proj (fun n : ℤ => A.Hδ n) (fun _ : ℤ × ℤ => A.H)
    (fun p => p.1 + p.2) A.HProj ?_ ?_ ?_
  · refine top_unique fun ξ _ => ?_
    obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
    rw [hs]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.mem_iSup_of_mem (p.1 + p.2) (A.Hdeg_le_Hδ rfl (A.HProj_mem p ξ))
  · intro i p hne ξ hξ
    exact A.HProj_of_mem_Hδ hne hξ
  · intro ξ hξ
    exact eq_zero_of_all_hproj A hξ

/-- The canonical direct-sum equivalence `⨁_{h,q} H^{h,q}(A) ≃ₗ[k] H(A)`. -/
def hdegDecomp (A : GComplex k) : (⨁ p : ℤ × ℤ, A.Hdeg p.1 p.2) ≃ₗ[k] A.H :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hdeg_isInternal A)

/-- The canonical direct-sum equivalence `⨁_n H_δ^n(A) ≃ₗ[k] H(A)`. -/
def hδDecomp (A : GComplex k) : (⨁ n : ℤ, A.Hδ n) ≃ₗ[k] A.H :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (hδ_isInternal A)

/-- The canonical direct-sum equivalence `⨁_h H^{h,*}(A) ≃ₗ[k] H(A)` from
`HomologicalGrading.homologicalPiece_internal`. -/
def homologicalPieceDecomp (A : GComplex k) :
    (⨁ h : ℤ, A.homologicalPiece h) ≃ₗ[k] A.H :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) A.homologicalPiece_internal

/-- Every bidegree-zero chain map preserves each homological-degree piece `homologicalPiece h`. -/
theorem mapH_mem_homologicalPiece (φ : GComplex.Hom A B) {h : ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.homologicalPiece h) : φ.mapH ξ ∈ B.homologicalPiece h := by
  have hle : A.homologicalPiece h ≤ (B.homologicalPiece h).comap φ.mapH :=
    iSup_le fun q _ hη => le_iSup (B.Hdeg h) q (φ.mapH_mem_Hdeg hη)
  exact hle hξ

/-- Projection onto the homological-degree `h` summand of total cohomology. -/
def homologicalProj (A : GComplex k) (h : ℤ) : A.H →ₗ[k] A.H :=
  (A.homologicalPiece h).subtype ∘ₗ
    DirectSum.component k ℤ (fun i => A.homologicalPiece i) h ∘ₗ
    (homologicalPieceDecomp A).symm.toLinearMap

/-- `homologicalProj A h` lands in `A.homologicalPiece h`. -/
theorem homologicalProj_mem (A : GComplex k) (h : ℤ) (ξ : A.H) :
    homologicalProj A h ξ ∈ A.homologicalPiece h :=
  Subtype.property _

/-- `homologicalProj A h` fixes elements of `A.homologicalPiece h`. -/
theorem homologicalProj_of_mem (A : GComplex k) {h : ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.homologicalPiece h) : homologicalProj A h ξ = ξ := by
  have hsymm : (homologicalPieceDecomp A).symm ξ =
      DirectSum.lof k ℤ (fun i => A.homologicalPiece i) h ⟨ξ, hξ⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of _ h ⟨ξ, hξ⟩).symm
  simp [homologicalProj, hsymm]

/-- `homologicalProj A h` kills elements of `A.homologicalPiece h'` when `h' ≠ h`. -/
theorem homologicalProj_of_mem_ne (A : GComplex k) {h h' : ℤ} (hne : h' ≠ h) {ξ : A.H}
    (hξ : ξ ∈ A.homologicalPiece h') : homologicalProj A h ξ = 0 := by
  have hsymm : (homologicalPieceDecomp A).symm ξ =
      DirectSum.lof k ℤ (fun i => A.homologicalPiece i) h' ⟨ξ, hξ⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of _ h' ⟨ξ, hξ⟩).symm
  simp [homologicalProj, hsymm, DirectSum.component.of, hne]

/-- Chain maps commute with homological-degree cohomology projections. -/
theorem mapH_homologicalProj (φ : GComplex.Hom A B) (h : ℤ) (ξ : A.H) :
    φ.mapH (homologicalProj A h ξ) = homologicalProj B h (φ.mapH ξ) := by
  have heq : φ.mapH ∘ₗ homologicalProj A h = homologicalProj B h ∘ₗ φ.mapH := by
    have hle : (⊤ : Submodule k A.H) ≤
        LinearMap.eqLocus (φ.mapH ∘ₗ homologicalProj A h) (homologicalProj B h ∘ₗ φ.mapH) := by
      rw [← A.homologicalPiece_internal.submodule_iSup_eq_top]
      refine iSup_le fun h' η hη => ?_
      simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply]
      by_cases hh : h' = h
      · subst hh
        rw [homologicalProj_of_mem A hη,
          homologicalProj_of_mem B (mapH_mem_homologicalPiece φ hη)]
      · rw [homologicalProj_of_mem_ne A hh hη, map_zero,
          homologicalProj_of_mem_ne B hh (mapH_mem_homologicalPiece φ hη)]
    exact LinearMap.ext fun η => hle Submodule.mem_top
  exact LinearMap.congr_fun heq ξ

/-! ### 1.3 Quasi-isomorphism calculus, graded equivalences, and transport/inverse package -/

/-- The identity chain map is a quasi-isomorphism. -/
theorem quasiIso_id (A : GComplex k) : (Hom.id A).QuasiIso := by
  have h : (Hom.id A).mapH = LinearMap.id := LinearMap.ext (Hom.mapH_id A)
  rw [Hom.QuasiIso, h]
  exact Function.bijective_id

/-- Quasi-isomorphisms are closed under composition. -/
theorem quasiIso_comp {φ : GComplex.Hom A B} {ψ : GComplex.Hom B C}
    (hφ : φ.QuasiIso) (hψ : ψ.QuasiIso) : (ψ.comp φ).QuasiIso := by
  have h : (ψ.comp φ).mapH = ψ.mapH ∘ₗ φ.mapH := LinearMap.ext (Hom.mapH_comp ψ φ)
  rw [Hom.QuasiIso, h]
  exact hψ.comp hφ

/-- Left cancellation (2-of-3) for quasi-isomorphisms. -/
theorem quasiIso_of_comp_left {φ : GComplex.Hom A B} {ψ : GComplex.Hom B C}
    (hψ : ψ.QuasiIso) (hcomp : (ψ.comp φ).QuasiIso) : φ.QuasiIso := by
  have h : (ψ.comp φ).mapH = ψ.mapH ∘ₗ φ.mapH := LinearMap.ext (Hom.mapH_comp ψ φ)
  rw [Hom.QuasiIso, h] at hcomp
  refine ⟨fun x y hxy => hcomp.1 (congrArg ψ.mapH hxy), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hcomp.2 (ψ.mapH y)
  exact ⟨x, hψ.1 hx⟩

/-- Right cancellation (2-of-3) for quasi-isomorphisms. -/
theorem quasiIso_of_comp_right {φ : GComplex.Hom A B} {ψ : GComplex.Hom B C}
    (hφ : φ.QuasiIso) (hcomp : (ψ.comp φ).QuasiIso) : ψ.QuasiIso := by
  have h : (ψ.comp φ).mapH = ψ.mapH ∘ₗ φ.mapH := LinearMap.ext (Hom.mapH_comp ψ φ)
  rw [Hom.QuasiIso, h] at hcomp
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨x', rfl⟩ := hφ.2 x
    obtain ⟨y', rfl⟩ := hφ.2 y
    exact congrArg φ.mapH (hcomp.1 hxy)
  · obtain ⟨x, hx⟩ := hcomp.2 z
    exact ⟨φ.mapH x, hx⟩

/-- Reflexivity of `QuasiIsomorphic`. -/
theorem quasiIsomorphic_refl (A : GComplex k) : QuasiIsomorphic A A :=
  ⟨A, Hom.id A, Hom.id A, quasiIso_id A, quasiIso_id A⟩

/-- Symmetry of `QuasiIsomorphic`. -/
theorem quasiIsomorphic_symm (h : QuasiIsomorphic A B) : QuasiIsomorphic B A :=
  let ⟨Z, f, g, hf, hg⟩ := h
  ⟨Z, g, f, hg, hf⟩

/-- Any quasi-isomorphism yields a span witness of `QuasiIsomorphic`. -/
theorem quasiIsomorphic_of_quasiIso {φ : GComplex.Hom A B} (hφ : φ.QuasiIso) :
    QuasiIsomorphic A B :=
  ⟨A, Hom.id A, φ, quasiIso_id A, hφ⟩

/-- Total cohomology equivalence induced by a quasi-isomorphism. -/
def cohomologyEquivOfQuasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective φ.mapH hφ

/-- A quasi-isomorphism restricts to a linear equivalence on each bidegree `H^{h,q}`. -/
def hdegEquivOfQuasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ he => Subtype.ext (hφ.1 (congrArg Subtype.val he)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change φ.mapH (A.HProj (h, q) ξ) = η
       rw [φ.mapH_HProj, hξ, hproj_of_mem_hdeg B hη]⟩

/-- A quasi-isomorphism restricts to a linear equivalence on each diagonal degree `H_δ^n`. -/
def hδEquivOfQuasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (n : ℤ) :
    A.Hδ n ≃ₗ[k] B.Hδ n :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hδ hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ he => Subtype.ext (hφ.1 (congrArg Subtype.val he)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       obtain ⟨ξ', hξ', heq⟩ := φ.exists_mem_Hδ_of_mapH_mem (hξ.symm ▸ hη)
       exact ⟨⟨ξ', hξ'⟩, Subtype.ext (heq.trans hξ)⟩⟩

/-- A quasi-isomorphism restricts to a linear equivalence on each `homologicalPiece h`. -/
def homologicalPieceEquivOfQuasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h : ℤ) :
    A.homologicalPiece h ≃ₗ[k] B.homologicalPiece h :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => mapH_mem_homologicalPiece φ hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ he => Subtype.ext (hφ.1 (congrArg Subtype.val he)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       refine ⟨⟨homologicalProj A h ξ, homologicalProj_mem A h ξ⟩, Subtype.ext ?_⟩
       change φ.mapH (homologicalProj A h ξ) = η
       rw [mapH_homologicalProj φ h ξ, hξ, homologicalProj_of_mem B hη]⟩

/-- Upper homological bounds `CohHLE` pass backward along maps injective on cohomology. -/
theorem cohHLE_of_injective (φ : GComplex.Hom A B) (hφ : Function.Injective φ.mapH) {n : ℤ}
    (hB : B.CohHLE n) : A.CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro ξ hξ
  have hmem := φ.mapH_mem_Hdeg hξ
  rw [hB h q hh, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot k).2 (hφ (hmem.trans (map_zero φ.mapH).symm))

/-- Upper homological bounds `CohHLE` pass forward along maps surjective on cohomology. -/
theorem cohHLE_of_surjective (φ : GComplex.Hom A B) (hφ : Function.Surjective φ.mapH) {n : ℤ}
    (hA : A.CohHLE n) : B.CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, rfl⟩ := hφ η
  have hproj : A.HProj (h, q) ξ = 0 := by
    have hmem := A.HProj_mem (h, q) ξ
    rwa [hA h q hh, Submodule.mem_bot] at hmem
  have h0 : φ.mapH ξ = 0 := by
    rw [← hproj_of_mem_hdeg B hη, ← φ.mapH_HProj, hproj, map_zero]
  exact (Submodule.mem_bot k).2 h0

/-- `CohGE` is invariant across any quasi-isomorphism. -/
theorem cohGE_iff_of_quasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n :=
  ⟨CohGE.of_surjective φ hφ.2, CohGE.of_injective φ hφ.1⟩

/-- `CohHLE` is invariant across any quasi-isomorphism. -/
theorem cohHLE_iff_of_quasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (n : ℤ) :
    A.CohHLE n ↔ B.CohHLE n :=
  ⟨cohHLE_of_surjective φ hφ.2, cohHLE_of_injective φ hφ.1⟩

/-- `CohHLE` is invariant under spans of quasi-isomorphisms. -/
theorem cohHLE_of_quasiIsomorphic (h : QuasiIsomorphic A B) {n : ℤ} (hA : A.CohHLE n) :
    B.CohHLE n := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact cohHLE_of_surjective g hg.2 (cohHLE_of_injective f hf.1 hA)

/-- Acyclicity is invariant across any quasi-isomorphism. -/
theorem acyclic_iff_of_quasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    A.Acyclic ↔ B.Acyclic := by
  constructor
  · intro hA η
    obtain ⟨ξ, rfl⟩ := hφ.2 η
    rw [hA ξ, map_zero]
  · intro hB ξ
    exact hφ.1 ((hB (φ.mapH ξ)).trans (map_zero φ.mapH).symm)

/-- The inverse of a bijective chain map is itself bijective. -/
theorem inverse_bijective (φ : GComplex.Hom A B) (hφ : Function.Bijective φ.f) :
    Function.Bijective (φ.inverse hφ).f :=
  ⟨Function.LeftInverse.injective (φ.apply_inverse hφ),
   Function.RightInverse.surjective (φ.inverse_apply hφ)⟩

/-- The inverse of a bijective chain map is a quasi-isomorphism. -/
theorem inverse_quasiIso (φ : GComplex.Hom A B) (hφ : Function.Bijective φ.f) :
    (φ.inverse hφ).QuasiIso :=
  (φ.inverse hφ).quasiIso_of_bijective (inverse_bijective φ hφ)

/-- Explicit total cohomology equivalence from a bijective chain map and its chain inverse. -/
def cohomologyEquivOfBijective (φ : GComplex.Hom A B) (hφ : Function.Bijective φ.f) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofLinearMap φ.mapH (φ.inverse hφ).mapH
    (LinearMap.ext (φ.inverse_mapH_right hφ))
    (LinearMap.ext (φ.inverse_mapH_left hφ))

/-- The transport chain map along a linear equivalence is bijective. -/
theorem transportMap_bijective {M : Type} [AddCommGroup M] [Module k M]
    (A : GComplex k) (e : A.V ≃ₗ[k] M) :
    Function.Bijective (A.transportMap e).f :=
  e.bijective

/-- The transport chain map is a quasi-isomorphism. -/
theorem transportMap_quasiIso {M : Type} [AddCommGroup M] [Module k M]
    (A : GComplex k) (e : A.V ≃ₗ[k] M) :
    (A.transportMap e).QuasiIso :=
  (A.transportMap e).quasiIso_of_bijective (transportMap_bijective A e)

/-- The inverse transport chain map is a quasi-isomorphism. -/
theorem transportInv_quasiIso {M : Type} [AddCommGroup M] [Module k M]
    (A : GComplex k) (e : A.V ≃ₗ[k] M) :
    (A.transportInv e).QuasiIso :=
  (A.transportInv e).quasiIso_of_bijective e.symm.bijective

/-- The chain inverse of `transportMap` agrees with `transportInv` on chains. -/
theorem transportMap_inverse_apply {M : Type} [AddCommGroup M] [Module k M]
    (A : GComplex k) (e : A.V ≃ₗ[k] M) (m : M) :
    ((A.transportMap e).inverse (transportMap_bijective A e)).f m =
      (A.transportInv e).f m := by
  apply e.injective
  change (A.transportMap e).f (((A.transportMap e).inverse (transportMap_bijective A e)).f m) =
    e (e.symm m)
  rw [Hom.apply_inverse, e.apply_symm_apply]

/-- Transport induces a canonical linear equivalence on total cohomology. -/
def transportCohomologyEquiv {M : Type} [AddCommGroup M] [Module k M]
    (A : GComplex k) (e : A.V ≃ₗ[k] M) :
    A.H ≃ₗ[k] (A.transport e).H :=
  LinearEquiv.ofLinearMap (A.transportMap e).mapH (A.transportInv e).mapH
    (LinearMap.ext fun ξ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Hom.mapH_comp,
        Hom.mapH_congr (ψ := Hom.id (A.transport e)) (fun x => e.apply_symm_apply x),
        Hom.mapH_id])
    (LinearMap.ext fun ξ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Hom.mapH_comp,
        Hom.mapH_congr (ψ := Hom.id A) (fun x => e.symm_apply_apply x), Hom.mapH_id])

/-- Transport preserves `CohGE`, `CohHLE`, and `Acyclic`. -/
theorem transport_invariants {M : Type} [AddCommGroup M] [Module k M]
    (A : GComplex k) (e : A.V ≃ₗ[k] M) (n : ℤ) :
    ((A.transport e).CohGE n ↔ A.CohGE n) ∧
      ((A.transport e).CohHLE n ↔ A.CohHLE n) ∧
      ((A.transport e).Acyclic ↔ A.Acyclic) :=
  ⟨(cohGE_iff_of_quasiIso (A.transportMap e) (transportMap_quasiIso A e) n).symm,
   (cohHLE_iff_of_quasiIso (A.transportMap e) (transportMap_quasiIso A e) n).symm,
   (acyclic_iff_of_quasiIso (A.transportMap e) (transportMap_quasiIso A e)).symm⟩

/-! ### 1.4 Subcomplexes, quotients, long exact sequence, and first isomorphism theorem -/

/-- The preimage of a graded subcomplex under a chain map is a graded subcomplex. -/
def subcomplexComap (φ : GComplex.Hom A B) (T : Subcomplex B) : Subcomplex A where
  carrier := T.carrier.comap φ.f
  sgn_mem x hx := by
    change φ.f (A.sgn x) ∈ T.carrier
    rw [φ.sgn_apply]
    exact T.sgn_mem _ hx
  d_mem x hx := by
    change φ.f (A.d x) ∈ T.carrier
    rw [φ.comm_apply]
    exact T.d_mem _ hx
  proj_mem p x hx := by
    change φ.f (A.proj p x) ∈ T.carrier
    rw [φ.proj_apply]
    exact T.proj_mem p _ hx

/-- The image of a graded subcomplex under a chain map is a graded subcomplex. -/
def subcomplexMap (φ : GComplex.Hom A B) (S : Subcomplex A) : Subcomplex B where
  carrier := S.carrier.map φ.f
  sgn_mem _ hx := by
    rcases hx with ⟨a, ha, rfl⟩
    exact ⟨A.sgn a, S.sgn_mem a ha, φ.sgn_apply a⟩
  d_mem _ hx := by
    rcases hx with ⟨a, ha, rfl⟩
    exact ⟨A.d a, S.d_mem a ha, φ.comm_apply a⟩
  proj_mem p _ hx := by
    rcases hx with ⟨a, ha, rfl⟩
    exact ⟨A.proj p a, S.proj_mem p a ha, φ.proj_apply p a⟩

/-- The zero graded subcomplex. -/
def subcomplexBot (A : GComplex k) : Subcomplex A where
  carrier := ⊥
  sgn_mem _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  d_mem _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  proj_mem p _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The full graded subcomplex. -/
def subcomplexTop (A : GComplex k) : Subcomplex A where
  carrier := ⊤
  sgn_mem _ _ := Submodule.mem_top
  d_mem _ _ := Submodule.mem_top
  proj_mem _ _ _ := Submodule.mem_top

/-- The kernel of a chain map as a graded subcomplex. -/
def subcomplexKer (φ : GComplex.Hom A B) : Subcomplex A where
  carrier := LinearMap.ker φ.f
  sgn_mem x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [φ.sgn_apply, hx, map_zero]
  d_mem x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [φ.comm_apply, hx, map_zero]
  proj_mem p x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [φ.proj_apply, hx, map_zero]

/-- The range of a chain map as a graded subcomplex. -/
def subcomplexRange (φ : GComplex.Hom A B) : Subcomplex B where
  carrier := LinearMap.range φ.f
  sgn_mem _ hx := by
    rcases hx with ⟨a, rfl⟩
    exact ⟨A.sgn a, φ.sgn_apply a⟩
  d_mem _ hx := by
    rcases hx with ⟨a, rfl⟩
    exact ⟨A.d a, φ.comm_apply a⟩
  proj_mem p _ hx := by
    rcases hx with ⟨a, rfl⟩
    exact ⟨A.proj p a, φ.proj_apply p a⟩

/-- Intersection of two graded subcomplexes. -/
def subcomplexInf (S T : Subcomplex A) : Subcomplex A where
  carrier := S.carrier ⊓ T.carrier
  sgn_mem x hx := ⟨S.sgn_mem x hx.1, T.sgn_mem x hx.2⟩
  d_mem x hx := ⟨S.d_mem x hx.1, T.d_mem x hx.2⟩
  proj_mem p x hx := ⟨S.proj_mem p x hx.1, T.proj_mem p x hx.2⟩

/-- Sum of two graded subcomplexes. -/
def subcomplexSup (S T : Subcomplex A) : Subcomplex A where
  carrier := S.carrier ⊔ T.carrier
  sgn_mem x hx := by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S.sgn_mem a ha) (T.sgn_mem b hb)
  d_mem x hx := by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S.d_mem a ha) (T.d_mem b hb)
  proj_mem p x hx := by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S.proj_mem p a ha) (T.proj_mem p b hb)

/-- The canonical bijective chain map `(subcomplexKer φ).quotient → (subcomplexRange φ).complex`. -/
def firstIsoHom (φ : GComplex.Hom A B) :
    GComplex.Hom (subcomplexKer φ).quotient (subcomplexRange φ).complex where
  f := (LinearMap.quotKerEquivRange φ.f).toLinearMap
  comm := by
    refine LinearMap.ext ((subcomplexKer φ).carrier.mkQ_surjective.forall.2 fun x => ?_)
    apply Subtype.ext
    exact φ.comm_apply x
  deg_le h q _ hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact φ.deg_le h q hy

/-- First isomorphism theorem for bigraded complexes: the quotient by `subcomplexKer φ` is
bijectively chain-isomorphic (hence quasi-isomorphic) to `(subcomplexRange φ).complex`. -/
theorem firstIsoHom_bijective (φ : GComplex.Hom A B) :
    Function.Bijective (firstIsoHom φ).f :=
  (LinearMap.quotKerEquivRange φ.f).bijective

/-- The first isomorphism map is a quasi-isomorphism over every commutative ring. -/
theorem firstIsoHom_quasiIso (φ : GComplex.Hom A B) : (firstIsoHom φ).QuasiIso :=
  (firstIsoHom φ).quasiIso_of_bijective (firstIsoHom_bijective φ)

/-- The composite `S.complex → A → S.quotient` vanishes at the chain level. -/
theorem quotientMap_comp_incl_apply (S : Subcomplex A) (x : S.complex.V) :
    (S.quotientMap.comp S.incl).f x = 0 :=
  (Submodule.Quotient.mk_eq_zero S.carrier).2 x.property

/-- The composite `H(S.complex) → H(A) → H(S.quotient)` is zero. -/
theorem quotientMap_mapH_incl (S : Subcomplex A) (ξ : S.complex.H) :
    S.quotientMap.mapH (S.incl.mapH ξ) = 0 := by
  rw [← Hom.mapH_comp,
    Hom.mapH_congr (ψ := homZero S.complex S.quotient) (quotientMap_comp_incl_apply S),
    homZero_mapH, LinearMap.zero_apply]

/-- Chain-level short exactness of `0 → S.complex → A → S.quotient → 0`. -/
theorem subcomplex_short_exact (S : Subcomplex A) :
    Function.Injective S.incl.f ∧
      Function.Surjective S.quotientMap.f ∧
      LinearMap.ker S.quotientMap.f = LinearMap.range S.incl.f :=
  ⟨Subtype.val_injective, S.carrier.mkQ_surjective, by
    change LinearMap.ker S.carrier.mkQ = LinearMap.range S.carrier.subtype
    rw [Submodule.ker_mkQ, Submodule.range_subtype]⟩

/-- Exactness at the middle term `A.H` of `H(S.complex) → H(A) → H(S.quotient)`. -/
theorem subcomplex_exact_at_middle (S : Subcomplex A) (ξ : A.H) :
    S.quotientMap.mapH ξ = 0 ↔ ∃ η : S.complex.H, S.incl.mapH η = ξ := by
  constructor
  · intro h0
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
    obtain ⟨q, hq⟩ := h0
    obtain ⟨y, rfl⟩ := S.carrier.mkQ_surjective q
    have hmem : x - A.d y ∈ S.carrier := by
      rw [← Submodule.Quotient.mk_eq_zero S.carrier]
      change S.carrier.mkQ (x - A.d y) = 0
      rw [map_sub, sub_eq_zero]
      exact hq.symm
    have hclosed : S.complex.d ⟨x - A.d y, hmem⟩ = 0 := by
      apply Subtype.ext
      change A.d (x - A.d y) = 0
      rw [map_sub, hx, A.d_d, sub_self]
    refine ⟨S.complex.cls ⟨x - A.d y, hmem⟩ hclosed, ?_⟩
    rw [Hom.mapH_cls]
    exact A.cls_eq_of_sub_eq_d (S.incl.map_closed hclosed) hx (-y) (by
      change A.d (-y) = (x - A.d y) - x
      rw [map_neg]
      abel)
  · rintro ⟨η, rfl⟩
    exact quotientMap_mapH_incl S η

/-- Chains in `A` whose differential lands in `S.carrier` (preimages of quotient cocycles). -/
def subcomplexPreCocycles (S : Subcomplex A) : Submodule k A.V :=
  S.carrier.comap A.d

/-- The surjection from `subcomplexPreCocycles S` to `S.quotient.cocycles`. -/
def subcomplexPreCocyclesToQuotient (S : Subcomplex A) :
    subcomplexPreCocycles S →ₗ[k] S.quotient.cocycles :=
  (S.carrier.mkQ ∘ₗ (subcomplexPreCocycles S).subtype).codRestrict S.quotient.cocycles
    fun ⟨x, hx⟩ => by
      change S.carrier.mapQ S.carrier A.d S.d_mem (S.carrier.mkQ x) = 0
      exact (Submodule.Quotient.mk_eq_zero S.carrier).2 hx

/-- `subcomplexPreCocyclesToQuotient S` is surjective. -/
theorem subcomplexPreCocyclesToQuotient_surjective (S : Subcomplex A) :
    Function.Surjective (subcomplexPreCocyclesToQuotient S) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective q
  have hx : A.d x ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 hq
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The linear map `subcomplexPreCocycles S → H(S.complex)` sending `x` to `[d x]`. -/
def subcomplexPreCocyclesDiffCls (S : Subcomplex A) :
    subcomplexPreCocycles S →ₗ[k] S.complex.H :=
  (Submodule.mkQ _).comp
    ((A.d ∘ₗ (subcomplexPreCocycles S).subtype).codRestrict S.carrier (fun x => x.property)
      |>.codRestrict S.complex.cocycles fun x => Subtype.ext (A.d_d x.val))

/-- The kernel of `subcomplexPreCocyclesToQuotient` is annihilated by
`subcomplexPreCocyclesDiffCls`. -/
theorem subcomplexPreCocycles_ker_le (S : Subcomplex A) :
    LinearMap.ker (subcomplexPreCocyclesToQuotient S) ≤
      LinearMap.ker (subcomplexPreCocyclesDiffCls S) := by
  rintro ⟨x, hx⟩ hker
  have hxS : x ∈ S.carrier := by
    have h0 : S.carrier.mkQ x = 0 := congrArg Subtype.val hker
    exact (Submodule.Quotient.mk_eq_zero S.carrier).1 h0
  rw [LinearMap.mem_ker]
  exact (S.complex.cls_eq_zero_iff_exists ⟨A.d x, hx⟩ (Subtype.ext (A.d_d x))).2
    ⟨⟨x, hxS⟩, rfl⟩

/-- The cocycle-level connecting homomorphism `Z(S.quotient) → H(S.complex)`. -/
def subcomplexConnectingCocycles (S : Subcomplex A) :
    S.quotient.cocycles →ₗ[k] S.complex.H :=
  ((LinearMap.ker (subcomplexPreCocyclesToQuotient S)).liftQ (subcomplexPreCocyclesDiffCls S)
    (subcomplexPreCocycles_ker_le S)) ∘ₗ
    ((subcomplexPreCocyclesToQuotient S).quotKerEquivOfSurjective
      (subcomplexPreCocyclesToQuotient_surjective S)).symm.toLinearMap

private theorem connectingCocycles_mkQ (S : Subcomplex A) (x : A.V) (hx : A.d x ∈ S.carrier) :
    subcomplexConnectingCocycles S
        ⟨S.carrier.mkQ x, (Submodule.Quotient.mk_eq_zero S.carrier).2 hx⟩ =
      S.complex.cls ⟨A.d x, hx⟩ (Subtype.ext (A.d_d x)) := by
  let y : subcomplexPreCocycles S := ⟨x, hx⟩
  have heq :
      (⟨S.carrier.mkQ x, (Submodule.Quotient.mk_eq_zero S.carrier).2 hx⟩ : S.quotient.cocycles) =
        subcomplexPreCocyclesToQuotient S y := rfl
  rw [heq]
  simp only [subcomplexConnectingCocycles, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hinv :
      ((subcomplexPreCocyclesToQuotient S).quotKerEquivOfSurjective
        (subcomplexPreCocyclesToQuotient_surjective S)).symm
          (subcomplexPreCocyclesToQuotient S y) = Submodule.Quotient.mk y := by
    apply ((subcomplexPreCocyclesToQuotient S).quotKerEquivOfSurjective
      (subcomplexPreCocyclesToQuotient_surjective S)).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hinv]
  rfl

/-- The connecting homomorphism `δ : H(S.quotient) →ₗ[k] H(S.complex)` of the short exact
sequence `0 → S.complex → A → S.quotient → 0`, over any commutative ring `k`. -/
def subcomplexConnectingMap (S : Subcomplex A) : S.quotient.H →ₗ[k] S.complex.H :=
  Submodule.liftQ _ (subcomplexConnectingCocycles S) (by
    rintro ⟨q, hq⟩ ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := S.carrier.mkQ_surjective y
    have hqeq : q = S.carrier.mkQ (A.d a) := hy.symm
    have had : A.d (A.d a) ∈ S.carrier := by rw [A.d_d]; exact zero_mem _
    have hsub : (⟨q, hq⟩ : S.quotient.cocycles) =
        ⟨S.carrier.mkQ (A.d a), (Submodule.Quotient.mk_eq_zero S.carrier).2 had⟩ :=
      Subtype.ext hqeq
    rw [LinearMap.mem_ker, hsub, connectingCocycles_mkQ S (A.d a) had]
    exact (S.complex.cls_eq_zero_iff_exists _ _).2 ⟨0, Subtype.ext (by simp)⟩)

/-- Explicit evaluation of `subcomplexConnectingMap` on the class of a lifted cocycle. -/
theorem subcomplexConnectingMap_cls (S : Subcomplex A) (x : A.V) (hx : A.d x ∈ S.carrier) :
    subcomplexConnectingMap S
      (S.quotient.cls (S.carrier.mkQ x) ((Submodule.Quotient.mk_eq_zero S.carrier).2 hx)) =
      S.complex.cls ⟨A.d x, hx⟩ (Subtype.ext (A.d_d x)) :=
  connectingCocycles_mkQ S x hx

/-- The connecting homomorphism has bidegree `(1, 0)`. -/
theorem subcomplexConnectingMap_mem_Hdeg (S : Subcomplex A) {h q : ℤ} {ξ : S.quotient.H}
    (hξ : ξ ∈ S.quotient.Hdeg h q) :
    subcomplexConnectingMap S ξ ∈ S.complex.Hdeg (h + 1) q := by
  obtain ⟨u, hu, hdeg, rfl⟩ := S.quotient.exists_cls_of_mem_Hdeg hξ
  rcases hdeg with ⟨x, hxdeg, rfl⟩
  have hx : A.d x ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 hu
  rw [subcomplexConnectingMap_cls S x hx]
  exact S.complex.cls_mem_Hdeg (x := (⟨A.d x, hx⟩ : S.complex.V))
    (Subtype.ext (A.d_d x)) (A.d_deg h q x hxdeg)

/-- The connecting homomorphism shifts diagonal degree by `+1`. -/
theorem subcomplexConnectingMap_mem_Hδ (S : Subcomplex A) {n : ℤ} {ξ : S.quotient.H}
    (hξ : ξ ∈ S.quotient.Hδ n) :
    subcomplexConnectingMap S ξ ∈ S.complex.Hδ (n + 1) := by
  have hle : S.quotient.Hδ n ≤ (S.complex.Hδ (n + 1)).comap (subcomplexConnectingMap S) := by
    refine iSup_le fun h η hη => ?_
    exact S.complex.Hdeg_le_Hδ (by ring) (subcomplexConnectingMap_mem_Hdeg S hη)
  exact hle hξ

/-- Exactness at `H(S.quotient)` of the long exact sequence
`H(A) → H(S.quotient) → H(S.complex)`. -/
theorem subcomplex_exact_at_quotient (S : Subcomplex A) (ξ : S.quotient.H) :
    subcomplexConnectingMap S ξ = 0 ↔ ∃ η : A.H, S.quotientMap.mapH η = ξ := by
  constructor
  · intro h0
    obtain ⟨u, hu, rfl⟩ := exists_cls ξ
    obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective u
    have hx : A.d x ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 hu
    rw [subcomplexConnectingMap_cls S x hx, cls_eq_zero_iff_exists] at h0
    obtain ⟨⟨s, hs⟩, hds⟩ := h0
    have hds' : A.d s = A.d x := congrArg Subtype.val hds
    have hclosed : A.d (x - s) = 0 := by rw [map_sub, hds', sub_self]
    refine ⟨A.cls (x - s) hclosed, ?_⟩
    rw [Hom.mapH_cls]
    apply S.quotient.cls_congr
    change S.carrier.mkQ (x - s) = S.carrier.mkQ x
    rw [map_sub, show S.carrier.mkQ s = 0 from (Submodule.Quotient.mk_eq_zero S.carrier).2 hs,
      sub_zero]
  · rintro ⟨η, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls η
    rw [Hom.mapH_cls]
    have hmem : A.d x ∈ S.carrier := by rw [hx]; exact zero_mem _
    change subcomplexConnectingMap S
      (S.quotient.cls (S.carrier.mkQ x) ((Submodule.Quotient.mk_eq_zero S.carrier).2 hmem)) = 0
    rw [subcomplexConnectingMap_cls S x hmem]
    exact (S.complex.cls_eq_zero_iff_exists _ _).2 ⟨0, Subtype.ext (by simp [hx])⟩

/-- Exactness at `H(S.complex)` of the long exact sequence `H(S.quotient) → H(S.complex) → H(A)`. -/
theorem subcomplex_exact_at_subcomplex (S : Subcomplex A) (η : S.complex.H) :
    S.incl.mapH η = 0 ↔ ∃ ξ : S.quotient.H, subcomplexConnectingMap S ξ = η := by
  constructor
  · intro h0
    obtain ⟨⟨s, hs⟩, hds, rfl⟩ := exists_cls η
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
    obtain ⟨x, hx⟩ := h0
    have hdx : A.d x ∈ S.carrier := hx.symm ▸ hs
    refine ⟨S.quotient.cls (S.carrier.mkQ x)
      ((Submodule.Quotient.mk_eq_zero S.carrier).2 hdx), ?_⟩
    rw [subcomplexConnectingMap_cls S x hdx]
    exact S.complex.cls_congr _ _ (Subtype.ext hx)
  · rintro ⟨ξ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_cls ξ
    obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective u
    have hdx : A.d x ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 hu
    rw [subcomplexConnectingMap_cls S x hdx, Hom.mapH_cls, cls_eq_zero_iff_exists]
    exact ⟨x, rfl⟩

/-- Quotienting by an acyclic graded subcomplex is a quasi-isomorphism. -/
theorem quotientMap_quasiIso_of_acyclic (S : Subcomplex A) (hS : S.complex.Acyclic) :
    S.quotientMap.QuasiIso := by
  refine ⟨fun x y hxy => ?_, fun ξ => ?_⟩
  · have hsub : S.quotientMap.mapH (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨η, hη⟩ := (subcomplex_exact_at_middle S (x - y)).1 hsub
    rw [hS η, map_zero] at hη
    exact sub_eq_zero.mp hη.symm
  · exact (subcomplex_exact_at_quotient S ξ).1 (hS _)

/-- Inclusion of a graded subcomplex with acyclic quotient is a quasi-isomorphism. -/
theorem incl_quasiIso_of_quotient_acyclic (S : Subcomplex A) (hQ : S.quotient.Acyclic) :
    S.incl.QuasiIso := by
  refine ⟨fun x y hxy => ?_, fun ξ => ?_⟩
  · have hsub : S.incl.mapH (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨ζ, hζ⟩ := (subcomplex_exact_at_subcomplex S (x - y)).1 hsub
    rw [hQ ζ, map_zero] at hζ
    exact sub_eq_zero.mp hζ.symm
  · exact (subcomplex_exact_at_middle S ξ).1 (hQ _)

/-- Extension closure of acyclicity for graded subcomplexes. -/
theorem acyclic_of_sub_and_quotient (S : Subcomplex A) (hS : S.complex.Acyclic)
    (hQ : S.quotient.Acyclic) : A.Acyclic :=
  (acyclic_iff_of_quasiIso S.quotientMap (quotientMap_quasiIso_of_acyclic S hS)).2 hQ

/-- Extension closure of `CohGE n` for graded subcomplexes. -/
theorem cohGE_of_sub_and_quotient (S : Subcomplex A) {n : ℤ}
    (hS : S.complex.CohGE n) (hQ : S.quotient.CohGE n) : A.CohGE n := by
  intro m hm
  rw [eq_bot_iff]
  intro ξ hξ
  have hq : S.quotientMap.mapH ξ = 0 := by
    have hmem := S.quotientMap.mapH_mem_Hδ hξ
    rwa [hQ m hm, Submodule.mem_bot] at hmem
  obtain ⟨η, rfl⟩ := (subcomplex_exact_at_middle S ξ).1 hq
  obtain ⟨η', hη', heq⟩ := S.incl.exists_mem_Hδ_of_mapH_mem hξ
  rw [hS m hm, Submodule.mem_bot] at hη'
  rw [Submodule.mem_bot, ← heq, hη', map_zero]

/-- Extension closure of `CohHLE n` for graded subcomplexes. -/
theorem cohHLE_of_sub_and_quotient (S : Subcomplex A) {n : ℤ}
    (hS : S.complex.CohHLE n) (hQ : S.quotient.CohHLE n) : A.CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro ξ hξ
  have hq : S.quotientMap.mapH ξ = 0 := by
    have hmem := S.quotientMap.mapH_mem_Hdeg hξ
    rwa [hQ h q hh, Submodule.mem_bot] at hmem
  obtain ⟨η, rfl⟩ := (subcomplex_exact_at_middle S ξ).1 hq
  have hproj : S.complex.HProj (h, q) η = 0 := by
    have hmem := S.complex.HProj_mem (h, q) η
    rwa [hS h q hh, Submodule.mem_bot] at hmem
  rw [Submodule.mem_bot, ← hproj_of_mem_hdeg A hξ, ← S.incl.mapH_HProj, hproj, map_zero]

/-- Unified Package 1: Bigraded complex transport, subcomplex/quotient long exact sequence,
internal cohomology decompositions, and bijective chain-map inverse transfer. -/
structure BigradedCohomologyTransferPackage (A : GComplex k) (S : Subcomplex A)
    {M : Type} [AddCommGroup M] [Module k M] (e : A.V ≃ₗ[k] M) where
  /-- Internal bidegree decomposition of `A.H`. -/
  hdegInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => A.Hdeg p.1 p.2)
  /-- Internal diagonal decomposition of `A.H`. -/
  hδInternal : DirectSum.IsInternal (fun n : ℤ => A.Hδ n)
  /-- Internal homological-degree decomposition of `A.H`. -/
  homologicalInternal : DirectSum.IsInternal A.homologicalPiece
  /-- Cohomology equivalence induced by transporting `A` along `e`. -/
  transportEquiv : A.H ≃ₗ[k] (A.transport e).H
  /-- Exactness of `H(S) → H(A) → H(A/S)`. -/
  exactMiddle : ∀ ξ : A.H, S.quotientMap.mapH ξ = 0 ↔ ∃ η : S.complex.H, S.incl.mapH η = ξ
  /-- Exactness of `H(A) → H(A/S) → H(S)`. -/
  exactQuotient : ∀ ξ : S.quotient.H,
    subcomplexConnectingMap S ξ = 0 ↔ ∃ η : A.H, S.quotientMap.mapH η = ξ
  /-- Exactness of `H(A/S) → H(S) → H(A)`. -/
  exactSubcomplex : ∀ η : S.complex.H,
    S.incl.mapH η = 0 ↔ ∃ ξ : S.quotient.H, subcomplexConnectingMap S ξ = η
  /-- The connecting homomorphism has bidegree `(1, 0)`. -/
  connectingDeg : ∀ {h q : ℤ} {ξ : S.quotient.H},
    ξ ∈ S.quotient.Hdeg h q → subcomplexConnectingMap S ξ ∈ S.complex.Hdeg (h + 1) q

/-- Canonical construction of `BigradedCohomologyTransferPackage` for any complex, subcomplex,
and linear transport equivalence. -/
def buildBigradedCohomologyTransferPackage (A : GComplex k) (S : Subcomplex A)
    {M : Type} [AddCommGroup M] [Module k M] (e : A.V ≃ₗ[k] M) :
    BigradedCohomologyTransferPackage A S e where
  hdegInternal := hdeg_isInternal A
  hδInternal := hδ_isInternal A
  homologicalInternal := A.homologicalPiece_internal
  transportEquiv := transportCohomologyEquiv A e
  exactMiddle := subcomplex_exact_at_middle S
  exactQuotient := subcomplex_exact_at_quotient S
  exactSubcomplex := subcomplex_exact_at_subcomplex S
  connectingDeg := subcomplexConnectingMap_mem_Hdeg S

end BigradedCohomologyTransfer

/-! ## Section 2: Acyclicity, Deformation Retracts & Field Formality Splitting Package -/

section AcyclicityRetractFormality

variable {k : Type} [CommRing k] {A B C D : GComplex k}

/-! ### 2.1 Ring-general algebra of bigraded deformation retracts -/

/-- The contracting homotopy of any bigraded deformation retract anticommutes with `sgn`. -/
theorem retract_homotopy_sgn (r : DeformationRetract A B) (x : A.V) :
    r.homotopy (A.sgn x) = -A.sgn (r.homotopy x) := by
  have heq : r.homotopy ∘ₗ A.sgn = -(A.sgn ∘ₗ r.homotopy) := A.hom_ext fun h q a ha => by
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [A.sgn_deg h q a ha, map_zsmul, A.sgn_deg (h - 1) q _ (r.homotopy_deg ha),
      negOnePow_pred_val, neg_smul, neg_neg]
  exact LinearMap.congr_fun heq x

/-- On cohomology, `r.embed.mapH` is left inverse to `r.project.mapH`. -/
theorem retract_embed_project_mapH (r : DeformationRetract A B) (ξ : A.H) :
    r.embed.mapH (r.project.mapH ξ) = ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rw [r.project.mapH_cls, r.embed.mapH_cls]
  symm
  apply A.cls_eq_of_sub_eq_d hx _ (r.homotopy x)
  simpa only [hx, map_zero, add_zero] using r.contract x

/-- On cohomology, `r.project.mapH` is left inverse to `r.embed.mapH`. -/
theorem retract_project_embed_mapH (r : DeformationRetract A B) (ξ : B.H) :
    r.project.mapH (r.embed.mapH ξ) = ξ := by
  rw [← Hom.mapH_comp]
  exact (Hom.mapH_congr (ψ := Hom.id B) r.project_include ξ).trans (Hom.mapH_id B ξ)

/-- The embedding of a deformation retract is also a quasi-isomorphism. -/
theorem retract_embed_quasiIso (r : DeformationRetract A B) : r.embed.QuasiIso :=
  ⟨Function.LeftInverse.injective (retract_project_embed_mapH r),
   Function.RightInverse.surjective (retract_embed_project_mapH r)⟩

/-- Cohomology equivalence induced by a deformation retract. -/
def retractCohomologyEquiv (r : DeformationRetract A B) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofLinearMap r.project.mapH r.embed.mapH
    (LinearMap.ext (retract_project_embed_mapH r))
    (LinearMap.ext (retract_embed_project_mapH r))

/-- A deformation retract preserves `CohGE`, `CohHLE`, and `Acyclic`. -/
theorem retract_invariants (r : DeformationRetract A B) (n : ℤ) :
    (A.CohGE n ↔ B.CohGE n) ∧ (A.CohHLE n ↔ B.CohHLE n) ∧ (A.Acyclic ↔ B.Acyclic) :=
  ⟨cohGE_iff_of_quasiIso r.project r.project_quasiIso n,
   cohHLE_iff_of_quasiIso r.project r.project_quasiIso n,
   acyclic_iff_of_quasiIso r.project r.project_quasiIso⟩

/-- The kernel subcomplex of a deformation retract's projection is acyclic. -/
theorem retract_ker_acyclic (r : DeformationRetract A B) :
    (subcomplexKer r.project).complex.Acyclic := by
  refine acyclic_of_cycles_bound fun ⟨x, hx⟩ hdx => ?_
  have hd : A.d x = 0 := congrArg Subtype.val hdx
  have hp : r.project.f x = 0 := hx
  have hprim : A.d (r.homotopy x) = x := r.primitive hd hp
  have hker : r.project.f (r.homotopy x - r.embed.f (r.project.f (r.homotopy x))) = 0 := by
    rw [map_sub, r.project_include, sub_self]
  refine ⟨⟨r.homotopy x - r.embed.f (r.project.f (r.homotopy x)), hker⟩, Subtype.ext ?_⟩
  change A.d (r.homotopy x - r.embed.f (r.project.f (r.homotopy x))) = x
  rw [map_sub, ← r.embed.comm_apply, ← r.project.comm_apply, hprim, hp, map_zero, sub_zero]

/-- Every bigraded deformation retract supplies a `Hom.NullHomotopy` for
`Hom.id A - r.embed.comp r.project`. -/
def retractToNullHomotopy (r : DeformationRetract A B) :
    (homSub (Hom.id A) (r.embed.comp r.project)).NullHomotopy where
  homotopy := r.homotopy
  homotopy_deg := r.homotopy_deg
  contract := r.contract

/-- The identity deformation retract on any complex. -/
def retractId (A : GComplex k) : DeformationRetract A A where
  project := Hom.id A
  embed := Hom.id A
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include _ := rfl
  contract x := by simp [Hom.id]

/-- Composition of bigraded deformation retracts. -/
def retractComp (r₁ : DeformationRetract A B) (r₂ : DeformationRetract B C) :
    DeformationRetract A C where
  project := r₂.project.comp r₁.project
  embed := r₁.embed.comp r₂.embed
  homotopy := r₁.homotopy + r₁.embed.f ∘ₗ r₂.homotopy ∘ₗ r₁.project.f
  homotopy_deg hx :=
    add_mem (r₁.homotopy_deg hx)
      (r₁.embed.deg_le _ _ (r₂.homotopy_deg (r₁.project.deg_le _ _ hx)))
  project_include x := by
    change r₂.project.f (r₁.project.f (r₁.embed.f (r₂.embed.f x))) = x
    rw [r₁.project_include, r₂.project_include]
  contract x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    rw [← r₁.embed.comm_apply, r₁.project.comm_apply]
    have h1 := r₁.contract x
    have h2 := r₂.contract (r₁.project.f x)
    calc A.d (r₁.homotopy x) + r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
            (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x))))
        = (A.d (r₁.homotopy x) + r₁.homotopy (A.d x)) +
            r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x)) +
              r₂.homotopy (B.d (r₁.project.f x))) := by
          rw [map_add]; abel
      _ = (x - r₁.embed.f (r₁.project.f x)) +
            r₁.embed.f (r₁.project.f x - r₂.embed.f (r₂.project.f (r₁.project.f x))) := by
          rw [h1, h2]
      _ = x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x))) := by
          rw [map_sub]; abel

/-- Homological shift `A[1]` preserves deformation retracts (negating the homotopy). -/
def retractShift (r : DeformationRetract A B) : DeformationRetract A.shift B.shift where
  project := ⟨r.project.f, by ext x; simp [GComplex.shift, r.project.comm_apply],
    fun h q => r.project.deg_le (h + 1) q⟩
  embed := ⟨r.embed.f, by ext x; simp [GComplex.shift, r.embed.comm_apply],
    fun h q => r.embed.deg_le (h + 1) q⟩
  homotopy := -r.homotopy
  homotopy_deg {h q x} hx := by
    have hdeg := r.homotopy_deg hx
    have heq : h + 1 - 1 = h - 1 + 1 := by ring
    rw [heq] at hdeg
    exact neg_mem hdeg
  project_include := r.project_include
  contract x := by
    let x' : A.V := x
    change -A.d (-r.homotopy x') + -r.homotopy (-A.d x') = x' - r.embed.f (r.project.f x')
    simp only [map_neg, neg_neg]
    exact r.contract x'

/-- Inverse homological shift `A[-1]` preserves deformation retracts. -/
def retractUnshift (r : DeformationRetract A B) : DeformationRetract A.unshift B.unshift where
  project := ⟨r.project.f, by ext x; simp [GComplex.unshift, r.project.comm_apply],
    fun h q => r.project.deg_le (h - 1) q⟩
  embed := ⟨r.embed.f, by ext x; simp [GComplex.unshift, r.embed.comm_apply],
    fun h q => r.embed.deg_le (h - 1) q⟩
  homotopy := -r.homotopy
  homotopy_deg {h q x} hx := by
    have hdeg := r.homotopy_deg hx
    have heq : h - 1 - 1 = h - 1 - 1 := rfl
    exact neg_mem hdeg
  project_include := r.project_include
  contract x := by
    let x' : A.V := x
    change -A.d (-r.homotopy x') + -r.homotopy (-A.d x') = x' - r.embed.f (r.project.f x')
    simp only [map_neg, neg_neg]
    exact r.contract x'

/-- Transport along linear equivalences preserves deformation retracts. -/
def retractTransport (r : DeformationRetract A B)
    {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (eA : A.V ≃ₗ[k] M) (eB : B.V ≃ₗ[k] N) :
    DeformationRetract (A.transport eA) (B.transport eB) where
  project := ((B.transportMap eB).comp r.project).comp (A.transportInv eA)
  embed := ((A.transportMap eA).comp r.embed).comp (B.transportInv eB)
  homotopy := eA.toLinearMap ∘ₗ r.homotopy ∘ₗ eA.symm.toLinearMap
  homotopy_deg hx := by
    rcases hx with ⟨a, ha, rfl⟩
    change eA (r.homotopy (eA.symm (eA a))) ∈ (A.deg _ _).map eA.toLinearMap
    rw [eA.symm_apply_apply]
    exact Submodule.mem_map_of_mem (r.homotopy_deg ha)
  project_include y := by
    change eB (r.project.f (eA.symm (eA (r.embed.f (eB.symm y))))) = y
    rw [eA.symm_apply_apply, r.project_include, eB.apply_symm_apply]
  contract x := by
    let x' : M := x
    change eA (A.d (eA.symm (eA (r.homotopy (eA.symm x'))))) +
        eA (r.homotopy (eA.symm (eA (A.d (eA.symm x'))))) =
      x' - eA (r.embed.f (eB.symm (eB (r.project.f (eA.symm x')))))
    rw [eA.symm_apply_apply, eA.symm_apply_apply, eB.symm_apply_apply, ← map_add,
      r.contract (eA.symm x'), map_sub, eA.apply_symm_apply]

/-- Tensor product of two bigraded deformation retracts over any commutative ring `k`. -/
def retractTensor (r₁ : DeformationRetract A B) (r₂ : DeformationRetract C D) :
    DeformationRetract (A.tensor C) (B.tensor D) where
  project := r₁.project.tensorMap r₂.project
  embed := r₁.embed.tensorMap r₂.embed
  homotopy := TensorProduct.map r₁.homotopy LinearMap.id +
    TensorProduct.map ((r₁.embed.comp r₁.project).f ∘ₗ A.sgn) r₂.homotopy
  homotopy_deg {h q _} hx := by
    refine (tensorDeg_le A C (h := h) (q := q)
      (S := (tensorDeg A C (h - 1) q).comap _) (fun a b x y hx hy => ?_)) hx
    simp only [Submodule.mem_comap, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.comp_apply]
    refine add_mem
      (tmul_mem_tensorDeg A C (r₁.homotopy_deg hx) hy (by ring) (by ring))
      (tmul_mem_tensorDeg A C ((r₁.embed.comp r₁.project).deg_le a b (A.sgn_mem hx))
        (r₂.homotopy_deg hy) (by ring) (by ring))
  project_include z := by
    have heq : (r₁.project.tensorMap r₂.project).f ∘ₗ (r₁.embed.tensorMap r₂.embed).f =
        LinearMap.id := TensorProduct.ext' fun b d => by
      change r₁.project.f (r₁.embed.f b) ⊗ₜ[k] r₂.project.f (r₂.embed.f d) = b ⊗ₜ[k] d
      rw [r₁.project_include, r₂.project_include]
    exact LinearMap.congr_fun heq z
  contract z := by
    let e₁ : Hom A A := r₁.embed.comp r₁.project
    let H₁ : (A.tensor C).V →ₗ[k] (A.tensor C).V := TensorProduct.map r₁.homotopy LinearMap.id
    let H₂ : (A.tensor C).V →ₗ[k] (A.tensor C).V :=
      TensorProduct.map (e₁.f ∘ₗ A.sgn) r₂.homotopy
    have heq : (A.tensor C).d ∘ₗ (H₁ + H₂) + (H₁ + H₂) ∘ₗ (A.tensor C).d =
        LinearMap.id - (r₁.embed.tensorMap r₂.embed).f ∘ₗ
          (r₁.project.tensorMap r₂.project).f := by
      refine TensorProduct.ext' fun a c => ?_
      have hH1 : (A.tensor C).d (H₁ (a ⊗ₜ[k] c)) + H₁ ((A.tensor C).d (a ⊗ₜ[k] c)) =
          (a - e₁.f a) ⊗ₜ[k] c := by
        change (A.tensor C).d (r₁.homotopy a ⊗ₜ[k] c) +
            H₁ (A.d a ⊗ₜ[k] c + A.sgn a ⊗ₜ[k] C.d c) = (a - r₁.embed.f (r₁.project.f a)) ⊗ₜ[k] c
        rw [tensor_d_tmul, map_add]
        change A.d (r₁.homotopy a) ⊗ₜ[k] c + A.sgn (r₁.homotopy a) ⊗ₜ[k] C.d c +
            (r₁.homotopy (A.d a) ⊗ₜ[k] c + r₁.homotopy (A.sgn a) ⊗ₜ[k] C.d c) =
          (a - r₁.embed.f (r₁.project.f a)) ⊗ₜ[k] c
        rw [retract_homotopy_sgn r₁, TensorProduct.neg_tmul, ← r₁.contract a,
          TensorProduct.add_tmul]
        abel
      have hH2 : (A.tensor C).d (H₂ (a ⊗ₜ[k] c)) + H₂ ((A.tensor C).d (a ⊗ₜ[k] c)) =
          e₁.f a ⊗ₜ[k] (c - r₂.embed.f (r₂.project.f c)) := by
        change (A.tensor C).d (e₁.f (A.sgn a) ⊗ₜ[k] r₂.homotopy c) +
            H₂ (A.d a ⊗ₜ[k] c + A.sgn a ⊗ₜ[k] C.d c) = _
        rw [tensor_d_tmul, map_add]
        change A.d (e₁.f (A.sgn a)) ⊗ₜ[k] r₂.homotopy c +
            A.sgn (e₁.f (A.sgn a)) ⊗ₜ[k] C.d (r₂.homotopy c) +
            (e₁.f (A.sgn (A.d a)) ⊗ₜ[k] r₂.homotopy c +
              e₁.f (A.sgn (A.sgn a)) ⊗ₜ[k] r₂.homotopy (C.d c)) = _
        rw [← e₁.comm_apply, A.d_sgn, map_neg, TensorProduct.neg_tmul,
          ← e₁.sgn_apply, A.sgn_sgn, ← r₂.contract c, TensorProduct.tmul_add]
        abel
      change (A.tensor C).d (H₁ (a ⊗ₜ[k] c) + H₂ (a ⊗ₜ[k] c)) +
          (H₁ ((A.tensor C).d (a ⊗ₜ[k] c)) + H₂ ((A.tensor C).d (a ⊗ₜ[k] c))) =
        a ⊗ₜ[k] c - e₁.f a ⊗ₜ[k] r₂.embed.f (r₂.project.f c)
      rw [map_add]
      calc (A.tensor C).d (H₁ (a ⊗ₜ[k] c)) + (A.tensor C).d (H₂ (a ⊗ₜ[k] c)) +
              (H₁ ((A.tensor C).d (a ⊗ₜ[k] c)) + H₂ ((A.tensor C).d (a ⊗ₜ[k] c)))
          = ((A.tensor C).d (H₁ (a ⊗ₜ[k] c)) + H₁ ((A.tensor C).d (a ⊗ₜ[k] c))) +
              ((A.tensor C).d (H₂ (a ⊗ₜ[k] c)) + H₂ ((A.tensor C).d (a ⊗ₜ[k] c))) := by abel
        _ = (a - e₁.f a) ⊗ₜ[k] c + e₁.f a ⊗ₜ[k] (c - r₂.embed.f (r₂.project.f c)) := by
            rw [hH1, hH2]
        _ = a ⊗ₜ[k] c - e₁.f a ⊗ₜ[k] r₂.embed.f (r₂.project.f c) := by
            rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
            abel
    exact LinearMap.congr_fun heq z

/-! ### 2.2 Acyclicity, mapping cones, and homogeneous contractions -/

/-- A chain map is a quasi-isomorphism if and only if its mapping cone is acyclic
(over any commutative ring `k`). -/
theorem quasiIso_iff_acyclic_cone (φ : GComplex.Hom A B) :
    φ.QuasiIso ↔ (cone φ).Acyclic := by
  constructor
  · exact φ.acyclic_cone
  · intro hcone
    refine ⟨fun ξ₁ ξ₂ heq => ?_, fun η => ?_⟩
    · have hsub : φ.mapH (ξ₁ - ξ₂) = 0 := by rw [map_sub, heq, sub_self]
      obtain ⟨a, ha, hcls⟩ := exists_cls (ξ₁ - ξ₂)
      rw [← hcls, Hom.mapH_cls, cls_eq_zero_iff_exists] at hsub
      obtain ⟨b, hb⟩ := hsub
      have hcyc : (cone φ).d ((a, -b) : A.V × B.V) = 0 := by
        rw [cone_d_apply, ha, neg_zero, map_neg, hb, add_neg_cancel]
        rfl
      obtain ⟨⟨u, v⟩, huv⟩ := hcone.cycle_bounds (a, -b) hcyc
      rw [cone_d_apply] at huv
      have hu : A.d (-u) = a := by
        rw [map_neg]
        exact congrArg Prod.fst huv
      have h0 : ξ₁ - ξ₂ = 0 := by
        rw [← hcls, cls_eq_zero_iff_exists]
        exact ⟨-u, hu⟩
      exact sub_eq_zero.mp h0
    · obtain ⟨b, hb, rfl⟩ := exists_cls η
      have hcyc : (cone φ).d ((0, b) : A.V × B.V) = 0 := by
        rw [cone_d_apply, map_zero, neg_zero, map_zero, zero_add, hb]
        rfl
      obtain ⟨⟨u, v⟩, huv⟩ := hcone.cycle_bounds (0, b) hcyc
      rw [cone_d_apply] at huv
      have hu : A.d u = 0 := neg_eq_zero.mp (congrArg Prod.fst huv)
      have hv : φ.f u + B.d v = b := congrArg Prod.snd huv
      refine ⟨A.cls u hu, ?_⟩
      rw [Hom.mapH_cls]
      exact B.cls_eq_of_sub_eq_d (φ.map_closed hu) hb (-v) (by
        rw [map_neg, ← hv]
        abel)

/-- Extracting the `(-1, 0)`-homogeneous part of a contracting homotopy preserves the
homotopy identity over any commutative ring `k`. -/
theorem homogeneousPart_contract_hom (p : GComplex.Hom A B) (i : GComplex.Hom B A)
    (g : A.V →ₗ[k] A.V) (hg : ∀ x, A.d (g x) + g (A.d x) = x - i.f (p.f x)) (x : A.V) :
    A.d (homogeneousPart g (-1) 0 x) + homogeneousPart g (-1) 0 (A.d x) =
      x - i.f (p.f x) := by
  suffices he : A.d ∘ₗ homogeneousPart g (-1) 0 + homogeneousPart g (-1) 0 ∘ₗ A.d =
      LinearMap.id - i.f ∘ₗ p.f from LinearMap.congr_fun he x
  refine A.hom_ext fun h q a ha => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [homogeneousPart_apply g (-1) 0 ha, homogeneousPart_apply g (-1) 0 (A.d_deg h q a ha),
    A.d_proj_shift]
  simp only [add_zero]
  rw [show h + -1 + 1 = h by omega, show h + 1 + -1 = h by omega, ← map_add, hg]
  exact A.proj_of_mem (h, q) (sub_mem ha (i.map_mem_deg (p.map_mem_deg ha)))

/-- Tensoring a complex admitting an odd contraction on the left with any complex is acyclic. -/
theorem acyclic_tensor_of_odd_contraction (A B : GComplex k) (h : A.V →ₗ[k] A.V)
    (hh : ∀ x, A.d (h x) + h (A.d x) = x) (hsgn : ∀ x, h (A.sgn x) = -A.sgn (h x)) :
    (A.tensor B).Acyclic := by
  let H : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map h LinearMap.id
  have hH : (A.tensor B).d ∘ₗ H + H ∘ₗ (A.tensor B).d = LinearMap.id := by
    refine TensorProduct.ext' fun a b => ?_
    change (A.tensor B).d (h a ⊗ₜ[k] b) + H (A.d a ⊗ₜ[k] b + A.sgn a ⊗ₜ[k] B.d b) =
      a ⊗ₜ[k] b
    rw [tensor_d_tmul, map_add]
    change A.d (h a) ⊗ₜ[k] b + A.sgn (h a) ⊗ₜ[k] B.d b +
        (h (A.d a) ⊗ₜ[k] b + h (A.sgn a) ⊗ₜ[k] B.d b) = a ⊗ₜ[k] b
    rw [hsgn, TensorProduct.neg_tmul]
    conv_rhs => rw [← hh a]
    rw [TensorProduct.add_tmul]
    abel
  refine acyclic_of_cycles_bound fun z hz => ⟨H z, ?_⟩
  have hspec := LinearMap.congr_fun hH z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero,
    add_zero] at hspec
  exact hspec

/-- Tensoring any complex on the left with a complex admitting a contraction is acyclic. -/
theorem acyclic_tensor_of_right_contraction (A B : GComplex k) (h : B.V →ₗ[k] B.V)
    (hh : ∀ y, B.d (h y) + h (B.d y) = y) :
    (A.tensor B).Acyclic := by
  let H : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map A.sgn h
  have hH : (A.tensor B).d ∘ₗ H + H ∘ₗ (A.tensor B).d = LinearMap.id := by
    refine TensorProduct.ext' fun a b => ?_
    change (A.tensor B).d (A.sgn a ⊗ₜ[k] h b) + H (A.d a ⊗ₜ[k] b + A.sgn a ⊗ₜ[k] B.d b) =
      a ⊗ₜ[k] b
    rw [tensor_d_tmul, map_add]
    change A.d (A.sgn a) ⊗ₜ[k] h b + A.sgn (A.sgn a) ⊗ₜ[k] B.d (h b) +
        (A.sgn (A.d a) ⊗ₜ[k] h b + A.sgn (A.sgn a) ⊗ₜ[k] h (B.d b)) = a ⊗ₜ[k] b
    rw [A.d_sgn, A.sgn_sgn, TensorProduct.neg_tmul]
    conv_rhs => rw [← hh b]
    rw [TensorProduct.tmul_add]
    abel
  refine acyclic_of_cycles_bound fun z hz => ⟨H z, ?_⟩
  have hspec := LinearMap.congr_fun hH z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero,
    add_zero] at hspec
  exact hspec

/-! ### 2.3 Canonical zero-differential cohomology model (ring-general) -/

/-- The parity operator induced on total cohomology by `A.sgn`. -/
def cohomologySgn (A : GComplex k) : A.H →ₗ[k] A.H :=
  Submodule.mapQ _ _
    (A.sgn.restrict (p := A.cocycles) (q := A.cocycles) fun x hx => by
      simp only [cocycles, LinearMap.mem_ker] at hx ⊢
      rw [A.d_sgn, hx, map_zero, neg_zero])
    (by
      rintro ⟨x, _⟩ ⟨y, hy⟩
      refine ⟨-A.sgn y, ?_⟩
      simp only [Submodule.coe_subtype] at hy
      change A.d (-A.sgn y) = A.sgn x
      rw [map_neg, A.d_sgn, neg_neg, hy])

/-- Action of `cohomologySgn` on the class of a cocycle. -/
theorem cohomologySgn_cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) :
    cohomologySgn A (A.cls x hx) =
      A.cls (A.sgn x) (by rw [A.d_sgn, hx, map_zero, neg_zero]) :=
  rfl

/-- The canonical zero-differential cohomology complex `H^*(A)` associated to any bigraded
complex `A` over any commutative ring `k`. -/
def cohomologyModel (A : GComplex k) : GComplex k where
  V := A.H
  deg := A.Hdeg
  d := 0
  sgn := cohomologySgn A
  isInternal := hdeg_isInternal A
  d_sq := by simp
  d_deg _ _ _ _ := zero_mem _
  sgn_deg h q ξ hξ := by
    obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
    rw [cohomologySgn_cls]
    have h1 : A.cls (A.sgn x) (by rw [A.d_sgn, hx, map_zero, neg_zero]) =
        A.cls (((Int.negOnePow h : ℤˣ) : ℤ) • x)
          (by rw [map_zsmul, hx, smul_zero]) :=
      A.cls_congr _ _ (A.sgn_deg h q x hdeg)
    rw [h1]
    rfl

/-- `cohomologyModel A` always has zero differential. -/
@[simp] theorem cohomologyModel_d (A : GComplex k) : (cohomologyModel A).d = 0 := rfl

/-- The canonical linear equivalence `M.V ≃ₗ[k] M.H` for any zero-differential complex `M`. -/
def zeroDiffCohomologyEquiv (M : GComplex k) (hd : M.d = 0) : M.V ≃ₗ[k] M.H := by
  let f : M.V →ₗ[k] M.H := (Submodule.mkQ _).comp
    ((LinearMap.id : M.V →ₗ[k] M.V).codRestrict M.cocycles (fun y => by
      change M.d y = 0
      rw [hd, LinearMap.zero_apply]))
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).1
    apply eq_bot_iff.mpr
    intro x hx
    have hclosed : M.d x = 0 := by rw [hd, LinearMap.zero_apply]
    obtain ⟨y, hy⟩ := (M.cls_eq_zero_iff_exists x hclosed).1 hx
    rw [hd, LinearMap.zero_apply] at hy
    exact (Submodule.mem_bot k).2 hy.symm
  · intro ξ
    obtain ⟨x, _, rfl⟩ := M.exists_cls ξ
    exact ⟨x, rfl⟩

/-- Functoriality of `cohomologyModel` on bidegree-zero chain maps. -/
def cohomologyModelMap (φ : GComplex.Hom A B) :
    GComplex.Hom (cohomologyModel A) (cohomologyModel B) where
  f := φ.mapH
  comm := by simp [cohomologyModel]
  deg_le _ _ _ hξ := φ.mapH_mem_Hdeg hξ

/-- `cohomologyModelMap` sends `Hom.id` to `Hom.id` on underlying elements. -/
theorem cohomologyModelMap_id (A : GComplex k) (ξ : (cohomologyModel A).V) :
    (cohomologyModelMap (Hom.id A)).f ξ = (Hom.id (cohomologyModel A)).f ξ :=
  Hom.mapH_id A ξ

/-- `cohomologyModelMap` respects composition on underlying elements. -/
theorem cohomologyModelMap_comp (ψ : GComplex.Hom B C) (φ : GComplex.Hom A B)
    (ξ : (cohomologyModel A).V) :
    (cohomologyModelMap (ψ.comp φ)).f ξ =
      ((cohomologyModelMap ψ).comp (cohomologyModelMap φ)).f ξ :=
  Hom.mapH_comp ψ φ ξ

/-- `cohomologyModelMap φ` is bijective iff `φ` is a quasi-isomorphism. -/
theorem cohomologyModelMap_bijective_iff (φ : GComplex.Hom A B) :
    Function.Bijective (cohomologyModelMap φ).f ↔ φ.QuasiIso :=
  Iff.rfl

/-! ### 2.4 Field formality splitting onto zero-differential cohomology models -/

section Field

variable {K : Type} [Field K] {X Y M : GComplex K}

/-- Over a field, every acyclic complex admits a `(-1, 0)`-homogeneous contraction (hence a
`Hom.NullHomotopy` of `Hom.id X`) that automatically anticommutes with `sgn`. -/
def acyclicNullHomotopy (hX : X.Acyclic) : (Hom.id X).NullHomotopy := by
  let h := hX.exists_contraction.choose
  have hh : ∀ x, X.d (h x) + h (X.d x) = x := hX.exists_contraction.choose_spec
  refine
    { homotopy := homogeneousPart h (-1) 0
      homotopy_deg := fun hx => by
        simpa only [sub_eq_add_neg, add_zero] using homogeneousPart_mem h (-1) 0 hx
      contract := fun x => ?_ }
  have h0 := homogeneousPart_contract_hom (homZero X (ofModule (k := K) PUnit))
    (homZero (ofModule (k := K) PUnit) X) h (fun y => by simpa [homZero] using hh y) x
  simpa [homZero, Hom.id] using h0

/-- Over a field, every acyclic complex admits a bigraded deformation retract onto the zero
complex `ofModule PUnit`. -/
def acyclicDeformationRetractZero (hX : X.Acyclic) :
    DeformationRetract X (ofModule (k := K) PUnit) where
  project := homZero X (ofModule (k := K) PUnit)
  embed := homZero (ofModule (k := K) PUnit) X
  homotopy := (acyclicNullHomotopy hX).homotopy
  homotopy_deg := (acyclicNullHomotopy hX).homotopy_deg
  project_include _ := rfl
  contract x := by
    simpa [homZero, Hom.id] using (acyclicNullHomotopy hX).contract x

/-- Over a field, tensoring an acyclic complex on the left with any complex yields an acyclic
complex (bridging `Acyclic.exists_odd_contraction`). -/
theorem acyclic_tensor_left (hX : X.Acyclic) (Y : GComplex K) : (X.tensor Y).Acyclic :=
  let ⟨h, hh, hsgn⟩ := hX.exists_odd_contraction
  acyclic_tensor_of_odd_contraction X Y h hh hsgn

/-- Over a field, tensoring any complex on the left with an acyclic complex yields an acyclic
complex (bridging `Acyclic.exists_contraction`). -/
theorem acyclic_tensor_right (X : GComplex K) (hY : Y.Acyclic) : (X.tensor Y).Acyclic :=
  let ⟨h, hh⟩ := hY.exists_contraction
  acyclic_tensor_of_right_contraction X Y h hh

/-- Unhomogenized linear projection `X.V →ₗ[K] (cohomologyModel X).V` splitting the coboundary
map over a field `K`. -/
def cohomologyModelProjectRaw (X : GComplex K) : X.V →ₗ[K] (cohomologyModel X).V :=
  let dB := X.d.rangeRestrict
  let hs := dB.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr X.d.surjective_rangeRestrict)
  let π : X.V →ₗ[K] X.cocycles := (LinearMap.id - hs.choose ∘ₗ dB).codRestrict
    X.cocycles fun x => by
      change X.d (x - hs.choose (dB x)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hs.choose_spec (dB x))).symm
  (Submodule.mkQ _).comp π

/-- On any cocycle `x`, `cohomologyModelProjectRaw X x = X.cls x hx`. -/
theorem cohomologyModelProjectRaw_of_closed (X : GComplex K) {x : X.V} (hx : X.d x = 0) :
    cohomologyModelProjectRaw X x = X.cls x hx := by
  change Submodule.mkQ _ _ = Submodule.mkQ _ (⟨x, hx⟩ : X.cocycles)
  congr 1
  apply Subtype.ext
  let s := (X.d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr X.d.surjective_rangeRestrict)).choose
  change x - s (X.d.rangeRestrict x) = x
  rw [show X.d.rangeRestrict x = 0 from Subtype.ext hx, map_zero, sub_zero]

/-- `cohomologyModelProjectRaw X` kills coboundaries. -/
theorem cohomologyModelProjectRaw_d (X : GComplex K) (x : X.V) :
    cohomologyModelProjectRaw X (X.d x) = 0 := by
  rw [cohomologyModelProjectRaw_of_closed X (X.d_d x)]
  exact (X.cls_eq_zero_iff_exists (X.d x) (X.d_d x)).2 ⟨x, rfl⟩

/-- Over a field, every bigraded complex `X` admits a bidegree-zero quasi-isomorphism
`X → cohomologyModel X`. -/
def cohomologyModelProject (X : GComplex K) : GComplex.Hom X (cohomologyModel X) where
  f := homogeneousPart (cohomologyModelProjectRaw X) 0 0
  comm := by
    rw [cohomologyModel_d, LinearMap.zero_comp]
    refine X.hom_ext fun h q x hx => ?_
    change homogeneousPart (cohomologyModelProjectRaw X) 0 0 (X.d x) = 0
    rw [homogeneousPart_apply (cohomologyModelProjectRaw X) 0 0 (X.d_deg h q x hx),
      cohomologyModelProjectRaw_d, map_zero]
  deg_le h q x hx := by
    change homogeneousPart (cohomologyModelProjectRaw X) 0 0 x ∈ (cohomologyModel X).deg h q
    simpa only [add_zero] using homogeneousPart_mem (cohomologyModelProjectRaw X) 0 0 hx

/-- On any cocycle `x`, `(cohomologyModelProject X).f x = X.cls x hx`. -/
theorem cohomologyModelProject_of_closed (X : GComplex K) {x : X.V} (hx : X.d x = 0) :
    (cohomologyModelProject X).f x = X.cls x hx := by
  obtain ⟨s, hs⟩ := X.exists_sum_proj x
  have hproj_closed (p : ℤ × ℤ) : X.d (X.proj p x) = 0 := by
    rw [X.d_proj_shift, hx, map_zero]
  have hterm (p : ℤ × ℤ) :
      (cohomologyModelProject X).f (X.proj p x) = X.HProj p (X.cls x hx) := by
    change homogeneousPart (cohomologyModelProjectRaw X) 0 0 (X.proj p x) =
      X.HProj p (X.cls x hx)
    rw [homogeneousPart_apply (cohomologyModelProjectRaw X) 0 0 (X.proj_mem p x),
      add_zero, add_zero, cohomologyModelProjectRaw_of_closed X (hproj_closed p)]
    change (cohomologyModel X).proj p (X.cls (X.proj p x) (hproj_closed p)) = _
    rw [(cohomologyModel X).proj_of_mem p (X.cls_mem_Hdeg (hproj_closed p) (X.proj_mem p x))]
    rfl
  calc (cohomologyModelProject X).f x
      = (cohomologyModelProject X).f (∑ p ∈ s, X.proj p x) := congrArg _ hs
    _ = ∑ p ∈ s, (cohomologyModelProject X).f (X.proj p x) := map_sum _ _ _
    _ = ∑ p ∈ s, X.HProj p (X.cls x hx) := Finset.sum_congr rfl fun p _ => hterm p
    _ = X.cls x hx := by
        have hsum : (⟨x, hx⟩ : X.cocycles) =
            ∑ p ∈ s, ⟨X.proj p x, hproj_closed p⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          exact hs
        change _ = Submodule.mkQ _ (⟨x, hx⟩ : X.cocycles)
        rw [hsum, map_sum]
        rfl

/-- `cohomologyModelProject X` is a quasi-isomorphism onto `cohomologyModel X`. -/
theorem cohomologyModelProject_quasiIso (X : GComplex K) :
    (cohomologyModelProject X).QuasiIso := by
  have heq : (cohomologyModelProject X).mapH =
      (zeroDiffCohomologyEquiv (cohomologyModel X) rfl).toLinearMap := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨x, hx, rfl⟩ := X.exists_cls ξ
    rw [Hom.mapH_cls]
    exact (cohomologyModel X).cls_congr _ _ (cohomologyModelProject_of_closed X hx)
  rw [Hom.QuasiIso, heq]
  exact (zeroDiffCohomologyEquiv (cohomologyModel X) rfl).bijective

/-- **Field Formality Theorem:** Over a field `K`, every bigraded complex `X` admits a
canonical bigraded deformation retract onto its zero-differential cohomology model
`cohomologyModel X`. -/
def formalityRetract (X : GComplex K) : DeformationRetract X (cohomologyModel X) :=
  DeformationRetract.ofQuasiIso (cohomologyModelProject X)
    (cohomologyModelProject_quasiIso X) rfl

/-- The projection of `formalityRetract X` is `cohomologyModelProject X`. -/
@[simp] theorem formalityRetract_project (X : GComplex K) :
    (formalityRetract X).project = cohomologyModelProject X :=
  DeformationRetract.ofQuasiIso_project _ _ _

/-- Any quasi-isomorphism to a zero-differential model concentrated in homological degree `0`
yields a deformation retract, vanishing cohomology outside `h = 0`, and quantum-shifted
retracts (bridging `DeformationRetract.cohomology_eq_bot`, `qshift`, and `FieldFormality`). -/
theorem formality_degreeZero_splitting (p : GComplex.Hom X M) (hp : p.QuasiIso)
    (hd : M.d = 0) (hdeg0 : ∀ h q : ℤ, h ≠ 0 → M.deg h q = ⊥) (j : ℤ) :
    (∀ h q : ℤ, h ≠ 0 → X.Hdeg h q = ⊥) ∧
      ((DeformationRetract.ofQuasiIso p hp hd).qshift j).project.QuasiIso :=
  ⟨fun _ _ hh => (DeformationRetract.ofQuasiIso p hp hd).cohomology_eq_bot hdeg0 hh,
   ((DeformationRetract.ofQuasiIso p hp hd).qshift j).project_quasiIso⟩

/-- Unified Package 2: Acyclicity, bigraded deformation retracts, and canonical field-formality
splitting onto zero-differential cohomology models. -/
structure FieldFormalitySplittingPackage (X : GComplex K) where
  /-- Canonical deformation retract onto `cohomologyModel X`. -/
  retract : DeformationRetract X (cohomologyModel X)
  /-- Projection is a quasi-isomorphism. -/
  projectQuasiIso : retract.project.QuasiIso
  /-- Embedding is a quasi-isomorphism. -/
  embedQuasiIso : retract.embed.QuasiIso
  /-- Quantum shift `j` retains a deformation retract for every `j : ℤ`. -/
  qshiftRetract : ∀ j : ℤ, DeformationRetract (X.qshift j) ((cohomologyModel X).qshift j)
  /-- Acyclicity of `X` is equivalent to `H(X) = 0`, and implies a homogeneous null homotopy. -/
  acyclicContraction : X.Acyclic → (Hom.id X).NullHomotopy
  /-- Comparison from any zero-differential model splits into a retract retaining the embedding. -/
  fromZeroSplit : ∀ (M : GComplex K) (i : GComplex.Hom M X),
    i.QuasiIso → M.d = 0 →
      ∃ r : DeformationRetract X M, r.embed = i ∧ r.project.QuasiIso

/-- Canonical construction of `FieldFormalitySplittingPackage` for any complex over a field. -/
def buildFieldFormalitySplittingPackage (X : GComplex K) :
    FieldFormalitySplittingPackage X where
  retract := formalityRetract X
  projectQuasiIso := (formalityRetract X).project_quasiIso
  embedQuasiIso := retract_embed_quasiIso (formalityRetract X)
  qshiftRetract j := (formalityRetract X).qshift j
  acyclicContraction := acyclicNullHomotopy
  fromZeroSplit _ i hi hd :=
    ⟨DeformationRetract.ofQuasiIsoFromZero i hi hd,
     DeformationRetract.ofQuasiIsoFromZero_embed i hi hd,
     (DeformationRetract.ofQuasiIsoFromZero i hi hd).project_quasiIso⟩

end Field
end AcyclicityRetractFormality

/-! ## Section 3: Koszul Symmetry, Relative Bounds & Root-Extension Sign Rigidity Package -/

section KoszulRelativeBoundRoot

variable {k : Type} [CommRing k]

/-! ### 3.1 Koszul symmetry involution, naturality, and cohomology equivalence -/

/-- Koszul symmetry is involutive on chains: `koszul B A (koszul A B z) = z`. -/
theorem koszul_involutive (A B : GComplex k) (z : (A.tensor B).V) :
    koszul B A (koszul A B z) = z := by
  have heq : koszul B A ∘ₗ koszul A B = LinearMap.id := by
    refine tensor_hom_ext A B fun h q r s x y hx hy => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [koszul_tmul A B hx hy, map_zsmul, koszul_tmul B A hy hx, mul_comm r h,
      negOnePow_smul_smul]
  exact LinearMap.congr_fun heq z

/-- `koszul A B` is bijective over any commutative ring `k`. -/
theorem koszul_bijective (A B : GComplex k) : Function.Bijective (koszul A B) :=
  ⟨Function.LeftInverse.injective (koszul_involutive A B),
   Function.RightInverse.surjective (koszul_involutive B A)⟩

/-- `koszulHom A B` is a quasi-isomorphism over any commutative ring `k`. -/
theorem koszulHom_quasiIso (A B : GComplex k) : (koszulHom A B).QuasiIso :=
  (koszulHom A B).quasiIso_of_bijective (koszul_bijective A B)

/-- The chain inverse of `koszulHom A B` equals `koszulHom B A` on chains. -/
theorem koszulHom_inverse_apply (A B : GComplex k) (z : (B.tensor A).V) :
    ((koszulHom A B).inverse (koszul_bijective A B)).f z = (koszulHom B A).f z := by
  apply (koszul_bijective A B).1
  change (koszulHom A B).f (((koszulHom A B).inverse (koszul_bijective A B)).f z) =
    koszul A B (koszul B A z)
  rw [Hom.apply_inverse, koszul_involutive B A z]

/-- Naturality of `koszulHom` with respect to tensor products of chain maps. -/
theorem koszulHom_natural {A A' B B' : GComplex k}
    (φ : GComplex.Hom A A') (ψ : GComplex.Hom B B') (z : (A.tensor B).V) :
    ((ψ.tensorMap φ).comp (koszulHom A B)).f z =
      ((koszulHom A' B').comp (φ.tensorMap ψ)).f z := by
  have heq : TensorProduct.map ψ.f φ.f ∘ₗ koszul A B =
      koszul A' B' ∘ₗ TensorProduct.map φ.f ψ.f := by
    refine tensor_hom_ext A B fun h q r s x y hx hy => ?_
    simp only [LinearMap.comp_apply]
    rw [koszul_tmul A B hx hy, map_zsmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      koszul_tmul A' B' (φ.deg_le h q hx) (ψ.deg_le r s hy)]
  exact LinearMap.congr_fun heq z

/-- Naturality of `koszulHom` on cohomology. -/
theorem koszulHom_natural_mapH {A A' B B' : GComplex k}
    (φ : GComplex.Hom A A') (ψ : GComplex.Hom B B') (ξ : (A.tensor B).H) :
    (ψ.tensorMap φ).mapH ((koszulHom A B).mapH ξ) =
      (koszulHom A' B').mapH ((φ.tensorMap ψ).mapH ξ) := by
  rw [← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr (koszulHom_natural φ ψ) ξ

/-- Canonical linear equivalence `(A.tensor B).H ≃ₗ[k] (B.tensor A).H` induced by Koszul
symmetry. -/
def koszulCohomologyEquiv (A B : GComplex k) : (A.tensor B).H ≃ₗ[k] (B.tensor A).H :=
  LinearEquiv.ofLinearMap (koszulHom A B).mapH (koszulHom B A).mapH
    (LinearMap.ext fun ξ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Hom.mapH_comp,
        Hom.mapH_congr (ψ := Hom.id (B.tensor A)) (koszul_involutive B A), Hom.mapH_id])
    (LinearMap.ext fun ξ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Hom.mapH_comp,
        Hom.mapH_congr (ψ := Hom.id (A.tensor B)) (koszul_involutive A B), Hom.mapH_id])

/-- Koszul symmetry preserves `CohGE`, `CohHLE`, and `Acyclic`. -/
theorem koszul_invariants (A B : GComplex k) (n : ℤ) :
    ((A.tensor B).CohGE n ↔ (B.tensor A).CohGE n) ∧
      ((A.tensor B).CohHLE n ↔ (B.tensor A).CohHLE n) ∧
      ((A.tensor B).Acyclic ↔ (B.tensor A).Acyclic) :=
  ⟨cohGE_iff_of_quasiIso (koszulHom A B) (koszulHom_quasiIso A B) n,
   cohHLE_iff_of_quasiIso (koszulHom A B) (koszulHom_quasiIso A B) n,
   acyclic_iff_of_quasiIso (koszulHom A B) (koszulHom_quasiIso A B)⟩

/-- Conjugating a tensor endomorphism `f ⊗ 1` by `koszulHom` yields `1 ⊗ f`. -/
theorem koszul_conjugate_tensorMap_id {A B : GComplex k} (f : GComplex.Hom A A)
    (z : (B.tensor A).V) :
    ((koszulHom A B).comp ((f.tensorMap (Hom.id B)).comp (koszulHom B A))).f z =
      ((Hom.id B).tensorMap f).f z := by
  have hnat := koszulHom_natural f (Hom.id B) ((koszulHom B A).f z)
  change ((koszulHom A B).comp (f.tensorMap (Hom.id B))).f ((koszulHom B A).f z) = _
  rw [← hnat]
  change ((Hom.id B).tensorMap f).f (koszul A B (koszul B A z)) = _
  rw [koszul_involutive B A z]

/-! ### 3.2 Relative bounds, Yoneda deformation retract, and strict dg functors -/

/-- Monotonicity of `GComplex.CohGE` in the bound threshold. -/
theorem cohGE_mono {A : GComplex k} {d d' : ℤ} (hd : d' ≤ d) (hA : A.CohGE d) :
    A.CohGE d' :=
  fun m hm => hA m (lt_of_lt_of_le hm hd)

/-- Monotonicity of `LeftModule.HasRelativeBound`. -/
theorem leftModule_hasRelativeBound_mono {C : DGCat k} {L : C.LeftModule} {d d' : ℤ}
    (hd : d' ≤ d) (hL : L.HasRelativeBound d) : L.HasRelativeBound d' :=
  fun M hM => cohGE_mono hd (hL.cohGE M hM)

/-- Monotonicity of `RightModule.HasRelativeBound`. -/
theorem rightModule_hasRelativeBound_mono {C : DGCat k} {M : C.RightModule} {d d' : ℤ}
    (hd : d' ≤ d) (hM : M.HasRelativeBound d) : M.HasRelativeBound d' :=
  fun L hL => cohGE_mono hd (hM L hL)

/-- Restriction of a left module along a dg functor preserves `CohGE`. -/
theorem restrictLeft_cohGE {C D : DGCat k} (F : DGFunctor C D) {L : D.LeftModule} {n : ℤ}
    (hL : L.CohGE n) : (F.restrictLeft L).CohGE n :=
  fun c => hL (F.obj c)

/-- Restriction of a right module along a dg functor preserves `CohGE`. -/
theorem restrictRight_cohGE {C D : DGCat k} (F : DGFunctor C D) {M : D.RightModule} {n : ℤ}
    (hM : M.CohGE n) : (F.restrictRight M).CohGE n :=
  fun c => hM (F.obj c)

/-- **Ring-General Yoneda Deformation Retract:** Taking the `(-1, 0)`-homogeneous part of the
extra-degeneracy homotopy `yonedaK M a` upgrades the Yoneda bar comparison
`barTensor M (C.yoneda a) → M.obj a` to a genuine bigraded `DeformationRetract` over ANY
commutative ring `k`. -/
def yonedaDeformationRetract {C : DGCat k} (M : C.RightModule) (a : C.Obj) :
    DeformationRetract (barTensor M (C.yoneda a)) (M.obj a) where
  project := yonedaAug M a
  embed := yonedaUnit M a
  homotopy := homogeneousPart (yonedaK M a) (-1) 0
  homotopy_deg hx := by
    simpa only [sub_eq_add_neg, add_zero] using homogeneousPart_mem (yonedaK M a) (-1) 0 hx
  project_include := yonedaAug_unit M a
  contract := homogeneousPart_contract_hom (yonedaAug M a) (yonedaUnit M a) (yonedaK M a)
    (yonedaK_spec M a)

/-- Explicit cohomology equivalence `(barTensor M (C.yoneda a)).H ≃ₗ[k] (M.obj a).H` from
`yonedaDeformationRetract`. -/
def yonedaCohomologyEquiv {C : DGCat k} (M : C.RightModule) (a : C.Obj) :
    (barTensor M (C.yoneda a)).H ≃ₗ[k] (M.obj a).H :=
  retractCohomologyEquiv (yonedaDeformationRetract M a)

/-- The Yoneda comparison from `barTensor_yoneda_quasiIso` agrees with
`(yonedaDeformationRetract M a).embed` and preserves `CohGE`, `CohHLE`, and `Acyclic`. -/
theorem yoneda_bar_invariants {C : DGCat k} (M : C.RightModule) (a : C.Obj) (n : ℤ) :
    ((barTensor M (C.yoneda a)).CohGE n ↔ (M.obj a).CohGE n) ∧
      ((barTensor M (C.yoneda a)).CohHLE n ↔ (M.obj a).CohHLE n) ∧
      ((barTensor M (C.yoneda a)).Acyclic ↔ (M.obj a).Acyclic) :=
  retract_invariants (yonedaDeformationRetract M a) n

/-- Over a field, every objectwise acyclic left module has relative bound `d` for every `d : ℤ`. -/
theorem leftModule_hasRelativeBound_of_acyclic {K : Type} [Field K] {C : DGCat K}
    (L : C.LeftModule) (hL : ∀ c, (L.obj c).Acyclic) (d : ℤ) :
    L.HasRelativeBound d :=
  fun M _ => (barTensor_acyclic M L hL).cohGE d

/-- Over a field, a quasi-fully-faithful dg functor has left cofiber of arbitrary relative bound
(in particular relative bound `1`). -/
theorem leftCofiber_hasRelativeBound_of_quasiFullyFaithful {K : Type} [Field K]
    {C D : DGCat K} (F : DGFunctor C D) (hF : F.IsQuasiFullyFaithful) (a : C.Obj) (d : ℤ) :
    (F.leftCofiber a).HasRelativeBound d :=
  leftModule_hasRelativeBound_of_acyclic (F.leftCofiber a)
    (fun b => ((F.yonedaMap a).app b).acyclic_cone (hF a b)) d

/-! ### 3.3 Root-extension chain functoriality, sign rigidity, and cohomology descent -/

section RootExtensionSignRigidity

variable {S : Type} [CommRing S] [Algebra k S] {ι : Type} [DecidableEq ι]
  {D : ι → k} (R : MultiRootExt k S D)

/-- A general linear map `A.V → B.V` acts coefficientwise on `S ⊗[k] A.V`. -/
theorem coeff_lTensor_hom {A B : GComplex k} (f : A.V →ₗ[k] B.V)
    (z : S ⊗[k] A.V) (I : Finset ι) :
    R.coeff I (LinearMap.lTensor S f z) = f (R.coeff I z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [LinearMap.lTensor_tmul, R.coeff_tmul, R.coeff_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Functoriality of `MultiRootExt.complex` on bidegree-zero chain maps. -/
def rootMapHom {A B : GComplex k} (φ : GComplex.Hom A B) :
    GComplex.Hom (R.complex A) (R.complex B) where
  f := LinearMap.lTensor S φ.f
  comm := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, φ.comm]
  deg_le h q z hz := by
    change LinearMap.lTensor S φ.f z ∈ (R.complex B).deg h q
    rw [R.mem_complex_deg] at hz ⊢
    intro I
    rw [coeff_lTensor_hom R φ.f z I]
    exact φ.deg_le h q (hz I)

/-- `rootMapHom` preserves `Hom.id` on chains. -/
theorem rootMapHom_id (C : GComplex k) (z : (R.complex C).V) :
    (rootMapHom R (Hom.id C)).f z = (Hom.id (R.complex C)).f z := by
  change LinearMap.lTensor S LinearMap.id z = z
  simp

/-- `rootMapHom` preserves composition on chains. -/
theorem rootMapHom_comp {A B C : GComplex k} (ψ : GComplex.Hom B C) (φ : GComplex.Hom A B)
    (z : (R.complex A).V) :
    (rootMapHom R (ψ.comp φ)).f z = ((rootMapHom R ψ).comp (rootMapHom R φ)).f z := by
  change LinearMap.lTensor S (ψ.f ∘ₗ φ.f) z = _
  rw [LinearMap.lTensor_comp]
  rfl

/-- `rootMapHom` commutes with every sign change `signHom j`. -/
theorem rootMapHom_comm_signHom {A B : GComplex k} (φ : GComplex.Hom A B) (j : ι)
    (z : (R.complex A).V) :
    ((rootMapHom R φ).comp (R.signHom A j)).f z =
      ((R.signHom B j).comp (rootMapHom R φ)).f z := by
  apply R.ext_coeff
  intro I
  change R.coeff I (LinearMap.lTensor S φ.f (R.sign j z)) =
    R.coeff I (R.sign j (LinearMap.lTensor S φ.f z))
  rw [coeff_lTensor_hom, R.coeff_sign, R.coeff_sign, coeff_lTensor_hom]
  split_ifs <;> simp

/-- `rootMapHom` is natural with respect to `unitHom`. -/
theorem rootMapHom_unitHom {A B : GComplex k} (φ : GComplex.Hom A B) (x : A.V) :
    ((rootMapHom R φ).comp (R.unitHom A)).f x = ((R.unitHom B).comp φ).f x :=
  rfl

/-- Extracting the `I`-th monomial coefficient is a bidegree-zero chain map `R.complex C → C`. -/
def rootCoeffHom (C : GComplex k) (I : Finset ι) : GComplex.Hom (R.complex C) C where
  f := R.coeff I
  comm := LinearMap.ext fun z => R.coeff_d C z I
  deg_le _ _ z hz := (R.mem_complex_deg C z).1 hz I

/-- Embedding `C` into the `I`-th monomial summand `x ↦ d_I ⊗ x` is a bidegree-zero chain map. -/
def rootBasisInclHom (C : GComplex k) (I : Finset ι) : GComplex.Hom C (R.complex C) where
  f := TensorProduct.mk k S C.V (R.basis I)
  comm := LinearMap.ext fun _ => rfl
  deg_le h q x hx := by
    change R.basis I ⊗ₜ[k] x ∈ (R.complex C).deg h q
    rw [R.mem_complex_deg]
    intro J
    rw [R.coeff_tmul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · simpa using hx
    · simp

/-- Coefficient of `R.basis I ⊗ₜ x` at `J` is `x` if `I = J` and `0` otherwise. -/
theorem coeff_basisInclHom (C : GComplex k) (I J : Finset ι) (x : C.V) :
    (rootCoeffHom R C J).f ((rootBasisInclHom R C I).f x) = if I = J then x else 0 := by
  change R.coeff J (R.basis I ⊗ₜ[k] x) = _
  rw [R.coeff_tmul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : I = J
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `rootCoeffHom R C ∅` is a chain retraction of `R.unitHom C`. -/
theorem coeffHom_empty_unitHom (C : GComplex k) (x : C.V) :
    (rootCoeffHom R C ∅).f ((R.unitHom C).f x) = x := by
  change R.coeff ∅ ((1 : S) ⊗ₜ[k] x) = x
  simp [R.coeff_one_tmul]

/-- `R.unitHom C` is injective on total cohomology over every commutative ring `k`. -/
theorem unitHom_mapH_injective (C : GComplex k) : Function.Injective (R.unitHom C).mapH := by
  refine Function.LeftInverse.injective (g := (rootCoeffHom R C ∅).mapH) fun ξ => ?_
  rw [← Hom.mapH_comp,
    Hom.mapH_congr (ψ := Hom.id C) (coeffHom_empty_unitHom R C), Hom.mapH_id]

open Classical in
/-- Every chain in `R.complex C` equals the finite sum of its monomial components. -/
theorem root_sum_coeff (C : GComplex k) (z : (R.complex C).V) :
    ∃ s : Finset (Finset ι), z = ∑ I ∈ s, (rootBasisInclHom R C I).f (R.coeff I z) := by
  refine ⟨((R.sumEquiv C).symm z).support, ?_⟩
  apply R.ext_coeff
  intro J
  rw [map_sum]
  have hterm : ∀ I : Finset ι,
      R.coeff J ((rootBasisInclHom R C I).f (R.coeff I z)) =
        if I = J then R.coeff I z else 0 :=
    fun I => coeff_basisInclHom R C I J (R.coeff I z)
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have h0 : (R.sumEquiv C).symm z J = 0 := by
      simpa [DFinsupp.mem_support_iff] using hmem
    simpa [R.sumEquiv_symm_apply] using h0

/-- Every sign change `signHom j` is involutive on chains. -/
theorem signHom_involutive (C : GComplex k) (j : ι) (z : (R.complex C).V) :
    (R.signHom C j).f ((R.signHom C j).f z) = z := by
  apply R.ext_coeff
  intro I
  change R.coeff I (R.sign j (R.sign j z)) = R.coeff I z
  by_cases hj : j ∈ I <;> simp [hj]

/-- Every sign change `signHom j` is bijective and hence a quasi-isomorphism. -/
theorem signHom_quasiIso (C : GComplex k) (j : ι) : (R.signHom C j).QuasiIso :=
  (R.signHom C j).quasiIso_of_bijective
    ⟨Function.LeftInverse.injective (signHom_involutive R C j),
     Function.RightInverse.surjective (signHom_involutive R C j)⟩

/-- Distinct sign changes commute on chains. -/
theorem signHom_comm (C : GComplex k) (i j : ι) (z : (R.complex C).V) :
    (R.signHom C i).f ((R.signHom C j).f z) = (R.signHom C j).f ((R.signHom C i).f z) := by
  apply R.ext_coeff
  intro I
  change R.coeff I (R.sign i (R.sign j z)) = R.coeff I (R.sign j (R.sign i z))
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]

/-- Every sign change fixes the image of `unitHom` on cohomology. -/
theorem signHom_mapH_unitHom (C : GComplex k) (j : ι) (ξ : C.H) :
    (R.signHom C j).mapH ((R.unitHom C).mapH ξ) = (R.unitHom C).mapH ξ := by
  rw [← Hom.mapH_comp]
  exact Hom.mapH_congr (R.sign_unitHom C j) ξ

/-- Effect of `signHom j` after extracting the `I`-th monomial coefficient on cohomology. -/
theorem coeffHom_mapH_signHom (C : GComplex k) (I : Finset ι) (j : ι) (ξ : (R.complex C).H) :
    (rootCoeffHom R C I).mapH ((R.signHom C j).mapH ξ) =
      if j ∈ I then -((rootCoeffHom R C I).mapH ξ) else (rootCoeffHom R C I).mapH ξ := by
  obtain ⟨z, hz, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, Hom.mapH_cls, Hom.mapH_cls]
  by_cases hj : j ∈ I
  · simp only [hj, ↓reduceIte]
    change C.cls (R.coeff I (R.sign j z)) _ = -C.cls (R.coeff I z) _
    have hcoeff : R.coeff I (R.sign j z) = -R.coeff I z := by simp [R.coeff_sign, hj]
    exact (C.cls_congr _ (by rw [map_neg, ← R.coeff_d, hz, map_zero, neg_zero]) hcoeff).trans rfl
  · simp only [hj, ↓reduceIte]
    have hcoeff : R.coeff I (R.sign j z) = R.coeff I z := by simp [R.coeff_sign, hj]
    exact C.cls_congr _ _ hcoeff

/-- If `2` is a unit in `k`, a cohomology class in `R.complex C` is fixed by every sign change
`signHom j` if and only if it lies in the image of `(R.unitHom C).mapH` (cohomological
extension of `RootExtension.forall_signHom_iff`, F l.3398–3416). -/
theorem forall_signHom_mapH_iff (C : GComplex k) (h2 : IsUnit (2 : k))
    (ξ : (R.complex C).H) :
    (∀ j, (R.signHom C j).mapH ξ = ξ) ↔ ∃ η : C.H, (R.unitHom C).mapH η = ξ := by
  constructor
  · intro hfix
    obtain ⟨z, hz, rfl⟩ := exists_cls ξ
    have hvanish : ∀ I : Finset ι, I ≠ ∅ →
        ∃ w : C.V, C.d w = R.coeff I z := by
      intro I hne
      obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hact := coeffHom_mapH_signHom R C I j ((R.complex C).cls z hz)
      rw [hfix j] at hact
      simp only [hj, ↓reduceIte] at hact
      have h2zero : (2 : k) • (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) = 0 := by
        rw [two_smul, ← sub_eq_zero]
        have : (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) +
            (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) = 0 := by
          calc (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) +
                (rootCoeffHom R C I).mapH ((R.complex C).cls z hz)
              = -((rootCoeffHom R C I).mapH ((R.complex C).cls z hz)) +
                  (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) := by rw [← hact]
            _ = 0 := neg_add_cancel _
        simpa using this
      obtain ⟨u, hu⟩ := h2
      have hcls0 : (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) = 0 := by
        have hmul := congrArg (fun t => (u⁻¹ : kˣ) • t) h2zero
        simp only [smul_zero, Units.smul_def, smul_smul] at hmul
        have hinv : ((u⁻¹ : kˣ) : k) * (2 : k) = 1 := by
          rw [← hu]
          exact Units.inv_mul u
        rwa [hinv, one_smul] at hmul
      rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hcls0
      exact hcls0
    obtain ⟨s, hs⟩ := root_sum_coeff R C z
    let wFun : Finset ι → C.V := fun I =>
      if hne : I ≠ ∅ then (hvanish I hne).choose else 0
    let w : (R.complex C).V := ∑ I ∈ s, (rootBasisInclHom R C I).f (wFun I)
    have hcoeff0 : C.d (R.coeff ∅ z) = 0 := by rw [← R.coeff_d, hz, map_zero]
    refine ⟨C.cls (R.coeff ∅ z) hcoeff0, ?_⟩
    rw [Hom.mapH_cls]
    symm
    apply (R.complex C).cls_eq_of_sub_eq_d hz ((R.unitHom C).map_closed hcoeff0) w
    apply R.ext_coeff
    intro I
    rw [R.coeff_d, map_sub, R.unitHom_apply, R.coeff_one_tmul]
    have hcoeff_w : R.coeff I w = if I ∈ s then wFun I else 0 := by
      dsimp only [w]
      rw [map_sum]
      have hterm : ∀ J : Finset ι,
          R.coeff I ((rootBasisInclHom R C J).f (wFun J)) = if J = I then wFun J else 0 :=
        fun J => coeff_basisInclHom R C J I (wFun J)
      simp_rw [hterm, Finset.sum_ite_eq']
    have hcoeff_z : R.coeff I z = if I ∈ s then R.coeff I z else 0 := by
      conv_lhs => rw [hs]
      rw [map_sum]
      have hterm : ∀ J : Finset ι,
          R.coeff I ((rootBasisInclHom R C J).f (R.coeff J z)) =
            if J = I then R.coeff J z else 0 :=
        fun J => coeff_basisInclHom R C J I (R.coeff J z)
      simp_rw [hterm, Finset.sum_ite_eq']
    rw [hcoeff_w]
    by_cases hI : I = ∅
    · subst hI
      simp [wFun]
    · have hne : ∅ ≠ I := Ne.symm hI
      simp only [hne, ↓reduceIte, sub_zero]
      by_cases hmem : I ∈ s
      · simp only [hmem, ↓reduceIte]
        dsimp only [wFun]
        split_ifs with hne'
        · exact (hvanish I hne').choose_spec
        · exact absurd hI hne'
      · simp only [hmem, ↓reduceIte, map_zero]
        rw [hcoeff_z]
        simp only [hmem, ↓reduceIte]
  · rintro ⟨η, rfl⟩ j
    exact signHom_mapH_unitHom R C j η

/-- The sign-invariant chains form a graded subcomplex of `R.complex C`. -/
def rootSignFixedSubcomplex (C : GComplex k) : Subcomplex (R.complex C) where
  carrier := ⨅ j : ι, LinearMap.eqLocus (R.signHom C j).f LinearMap.id
  sgn_mem z hz := by
    rw [Submodule.mem_iInf] at hz ⊢
    intro j
    have hzj : (R.signHom C j).f z = z := hz j
    change (R.signHom C j).f ((R.complex C).sgn z) = (R.complex C).sgn z
    rw [(R.signHom C j).sgn_apply, hzj]
  d_mem z hz := by
    rw [Submodule.mem_iInf] at hz ⊢
    intro j
    have hzj : (R.signHom C j).f z = z := hz j
    change (R.signHom C j).f ((R.complex C).d z) = (R.complex C).d z
    rw [(R.signHom C j).comm_apply, hzj]
  proj_mem p z hz := by
    rw [Submodule.mem_iInf] at hz ⊢
    intro j
    have hzj : (R.signHom C j).f z = z := hz j
    change (R.signHom C j).f ((R.complex C).proj p z) = (R.complex C).proj p z
    rw [(R.signHom C j).proj_apply, hzj]

/-- When `2` is a unit, `unitHom` restricts to a bijective chain isomorphism from `C` onto
`(rootSignFixedSubcomplex R C).complex`. -/
def unitHomToSignFixed (C : GComplex k) :
    GComplex.Hom C (rootSignFixedSubcomplex R C).complex where
  f := (R.unitHom C).f.codRestrict (rootSignFixedSubcomplex R C).carrier fun x => by
    change (R.unitHom C).f x ∈ ⨅ j : ι, LinearMap.eqLocus (R.signHom C j).f LinearMap.id
    rw [Submodule.mem_iInf]
    intro j
    exact R.sign_unitHom C j x
  comm := LinearMap.ext fun x => Subtype.ext ((R.unitHom C).comm_apply x)
  deg_le h q x hx := (R.unitHom C).deg_le h q hx

/-- When `2` is a unit, `unitHomToSignFixed R C` is bijective and hence a quasi-isomorphism. -/
theorem unitHomToSignFixed_bijective (C : GComplex k) (h2 : IsUnit (2 : k)) :
    Function.Bijective (unitHomToSignFixed R C).f := by
  refine ⟨fun x y hxy => R.unitHom_injective C ?_, fun ⟨z, hz⟩ => ?_⟩
  · exact congrArg Subtype.val hxy
  · have hz' : z ∈ ⨅ j : ι, LinearMap.eqLocus (R.signHom C j).f LinearMap.id := hz
    have hfix : ∀ j, (R.signHom C j).f z = z := fun j => (Submodule.mem_iInf _).mp hz' j
    obtain ⟨x, hx⟩ := (R.forall_signHom_iff C h2 z).1 hfix
    exact ⟨x, Subtype.ext hx⟩

/-- Scalar root extension preserves `CohGE n` in both directions. -/
theorem root_cohGE_iff (C : GComplex k) (n : ℤ) : (R.complex C).CohGE n ↔ C.CohGE n := by
  constructor
  · exact CohGE.of_injective (R.unitHom C) (unitHom_mapH_injective R C)
  · intro hC m hm
    rw [eq_bot_iff]
    intro ξ hξ
    obtain ⟨z, hz, rfl⟩ := exists_cls ξ
    have hzero : ∀ I : Finset ι, (rootCoeffHom R C I).mapH ((R.complex C).cls z hz) = 0 := by
      intro I
      have hmem := (rootCoeffHom R C I).mapH_mem_Hδ hξ
      rwa [hC m hm, Submodule.mem_bot] at hmem
    obtain ⟨s, hs⟩ := root_sum_coeff R C z
    have hex : ∀ I : Finset ι, ∃ w : C.V, C.d w = R.coeff I z := fun I => by
      have h0 := hzero I
      rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
      exact h0
    let w : (R.complex C).V := ∑ I ∈ s, (rootBasisInclHom R C I).f (hex I).choose
    rw [Submodule.mem_bot, cls_eq_zero_iff_exists]
    refine ⟨w, ?_⟩
    apply R.ext_coeff
    intro J
    rw [R.coeff_d]
    have hwJ : R.coeff J w = if J ∈ s then (hex J).choose else 0 := by
      dsimp only [w]
      rw [map_sum]
      have hterm : ∀ I : Finset ι,
          R.coeff J ((rootBasisInclHom R C I).f (hex I).choose) =
            if I = J then (hex I).choose else 0 :=
        fun I => coeff_basisInclHom R C I J (hex I).choose
      simp_rw [hterm, Finset.sum_ite_eq']
    have hzJ : R.coeff J z = if J ∈ s then R.coeff J z else 0 := by
      conv_lhs => rw [hs]
      rw [map_sum]
      have hterm : ∀ I : Finset ι,
          R.coeff J ((rootBasisInclHom R C I).f (R.coeff I z)) =
            if I = J then R.coeff I z else 0 :=
        fun I => coeff_basisInclHom R C I J (R.coeff I z)
      simp_rw [hterm, Finset.sum_ite_eq']
    by_cases hmem : J ∈ s
    · rw [hwJ]
      simp only [hmem, ↓reduceIte]
      exact (hex J).choose_spec
    · rw [hwJ]
      simp only [hmem, ↓reduceIte, map_zero]
      rw [hzJ]
      simp only [hmem, ↓reduceIte]

/-- Scalar root extension preserves acyclicity in both directions. -/
theorem root_acyclic_iff (C : GComplex k) : (R.complex C).Acyclic ↔ C.Acyclic := by
  constructor
  · intro hR ξ
    exact unitHom_mapH_injective R C ((hR _).trans (map_zero _).symm)
  · intro hC
    refine acyclic_of_cycles_bound fun z hz => ?_
    obtain ⟨s, hs⟩ := root_sum_coeff R C z
    have hex : ∀ I : Finset ι, ∃ w : C.V, C.d w = R.coeff I z := fun I =>
      hC.cycle_bounds (R.coeff I z) (by rw [← R.coeff_d, hz, map_zero])
    let w : (R.complex C).V := ∑ I ∈ s, (rootBasisInclHom R C I).f (hex I).choose
    refine ⟨w, ?_⟩
    apply R.ext_coeff
    intro J
    rw [R.coeff_d]
    have hwJ : R.coeff J w = if J ∈ s then (hex J).choose else 0 := by
      dsimp only [w]
      rw [map_sum]
      have hterm : ∀ I : Finset ι,
          R.coeff J ((rootBasisInclHom R C I).f (hex I).choose) =
            if I = J then (hex I).choose else 0 :=
        fun I => coeff_basisInclHom R C I J (hex I).choose
      simp_rw [hterm, Finset.sum_ite_eq']
    have hzJ : R.coeff J z = if J ∈ s then R.coeff J z else 0 := by
      conv_lhs => rw [hs]
      rw [map_sum]
      have hterm : ∀ I : Finset ι,
          R.coeff J ((rootBasisInclHom R C I).f (R.coeff I z)) =
            if I = J then R.coeff I z else 0 :=
        fun I => coeff_basisInclHom R C I J (R.coeff I z)
      simp_rw [hterm, Finset.sum_ite_eq']
    by_cases hmem : J ∈ s
    · rw [hwJ]
      simp only [hmem, ↓reduceIte]
      exact (hex J).choose_spec
    · rw [hwJ]
      simp only [hmem, ↓reduceIte, map_zero]
      rw [hzJ]
      simp only [hmem, ↓reduceIte]

/-- Scalar root extension lifts any bigraded deformation retract `A ↠ B` to a sign-equivariant
deformation retract `R.complex A ↠ R.complex B`. -/
def rootDeformationRetract {A B : GComplex k} (r : DeformationRetract A B) :
    DeformationRetract (R.complex A) (R.complex B) where
  project := rootMapHom R r.project
  embed := rootMapHom R r.embed
  homotopy := LinearMap.lTensor S r.homotopy
  homotopy_deg {h q z} hz := by
    rw [R.mem_complex_deg] at hz ⊢
    intro I
    rw [coeff_lTensor_hom]
    exact r.homotopy_deg (hz I)
  project_include z := by
    apply R.ext_coeff
    intro I
    change R.coeff I (LinearMap.lTensor S r.project.f (LinearMap.lTensor S r.embed.f z)) =
      R.coeff I z
    rw [coeff_lTensor_hom, coeff_lTensor_hom, r.project_include]
  contract z := by
    apply R.ext_coeff
    intro I
    change R.coeff I ((R.complex A).d (LinearMap.lTensor S r.homotopy z) +
        LinearMap.lTensor S r.homotopy ((R.complex A).d z)) =
      R.coeff I (z - LinearMap.lTensor S r.embed.f (LinearMap.lTensor S r.project.f z))
    rw [map_add, map_sub, R.coeff_d, coeff_lTensor_hom, coeff_lTensor_hom, R.coeff_d,
      coeff_lTensor_hom, coeff_lTensor_hom]
    exact r.contract (R.coeff I z)

/-- Unified Package 3: Koszul symmetry, Yoneda/cofiber relative bounds, and multi-square-root
sign rigidity & cohomology descent. -/
structure KoszulRelativeBoundRootPackage {C : DGCat k} (M : C.RightModule) (a : C.Obj)
    (A B : GComplex k) where
  /-- Koszul symmetry cohomology equivalence `H(A ⊗ B) ≃ₗ[k] H(B ⊗ A)`. -/
  koszulEquiv : (A.tensor B).H ≃ₗ[k] (B.tensor A).H
  /-- Ring-general Yoneda deformation retract `barTensor M (yoneda a) ↠ M a`. -/
  yonedaRetract : DeformationRetract (barTensor M (C.yoneda a)) (M.obj a)
  /-- Representable left modules have relative bound zero. -/
  yonedaBoundZero : (C.yoneda a).HasRelativeBound 0
  /-- `unitHom` is injective on both chains and total cohomology of `R.complex (A.tensor B)`. -/
  rootUnitInj : Function.Injective (R.unitHom (A.tensor B)).f ∧
    Function.Injective (R.unitHom (A.tensor B)).mapH
  /-- Sign-invariance rigidity on chains and cohomology whenever `IsUnit (2 : k)`. -/
  rootSignDescent : IsUnit (2 : k) →
    (∀ z : (R.complex (A.tensor B)).V,
      (∀ j, (R.signHom (A.tensor B) j).f z = z) ↔ ∃ x, (R.unitHom (A.tensor B)).f x = z) ∧
    (∀ ξ : (R.complex (A.tensor B)).H,
      (∀ j, (R.signHom (A.tensor B) j).mapH ξ = ξ) ↔ ∃ η, (R.unitHom (A.tensor B)).mapH η = ξ)
  /-- Root extension preserves `CohGE n` for every `n : ℤ`. -/
  rootCohGEIff : ∀ n : ℤ, (R.complex (A.tensor B)).CohGE n ↔ (A.tensor B).CohGE n

/-- Canonical construction of `KoszulRelativeBoundRootPackage`. -/
def buildKoszulRelativeBoundRootPackage {C : DGCat k} (M : C.RightModule) (a : C.Obj)
    (A B : GComplex k) : KoszulRelativeBoundRootPackage R M a A B where
  koszulEquiv := koszulCohomologyEquiv A B
  yonedaRetract := yonedaDeformationRetract M a
  yonedaBoundZero := yoneda_hasRelativeBound C a
  rootUnitInj := ⟨R.unitHom_injective (A.tensor B), unitHom_mapH_injective R (A.tensor B)⟩
  rootSignDescent h2 :=
    ⟨R.forall_signHom_iff (A.tensor B) h2, forall_signHom_mapH_iff R (A.tensor B) h2⟩
  rootCohGEIff := root_cohGE_iff R (A.tensor B)

end RootExtensionSignRigidity
end KoszulRelativeBoundRoot

/-! ## Section 4: Tensor Slot-Sum Local Nilpotence & End-Telescope Vanishing Package -/

section TensorEndTelescope

variable {k : Type} [CommRing k] {A B C : GComplex k}

/-! ### 4.1 Null-homotopy ideal algebra and root-extension / Koszul lifting -/

/-- Addition of null homotopies. -/
def nullHomotopyAdd {φ ψ : GComplex.Hom A B} (s : φ.NullHomotopy) (t : ψ.NullHomotopy) :
    (homAdd φ ψ).NullHomotopy where
  homotopy := s.homotopy + t.homotopy
  homotopy_deg hx := add_mem (s.homotopy_deg hx) (t.homotopy_deg hx)
  contract x := by
    simp only [LinearMap.add_apply, map_add, homAdd]
    calc B.d (s.homotopy x) + B.d (t.homotopy x) + (s.homotopy (A.d x) + t.homotopy (A.d x))
        = (B.d (s.homotopy x) + s.homotopy (A.d x)) +
            (B.d (t.homotopy x) + t.homotopy (A.d x)) := by abel
      _ = φ.f x + ψ.f x := by rw [s.contract x, t.contract x]

/-- Negation of a null homotopy. -/
def nullHomotopyNeg {φ : GComplex.Hom A B} (s : φ.NullHomotopy) :
    (homNeg φ).NullHomotopy where
  homotopy := -s.homotopy
  homotopy_deg hx := neg_mem (s.homotopy_deg hx)
  contract x := by
    simp only [LinearMap.neg_apply, map_neg, homNeg, ← neg_add, s.contract x]

/-- Left composition of a null homotopy with a chain map. -/
def nullHomotopyCompLeft {φ : GComplex.Hom A B} (ψ : GComplex.Hom B C) (s : φ.NullHomotopy) :
    (ψ.comp φ).NullHomotopy where
  homotopy := ψ.f ∘ₗ s.homotopy
  homotopy_deg hx := ψ.deg_le _ _ (s.homotopy_deg hx)
  contract x := by
    simp only [LinearMap.comp_apply, Hom.comp]
    rw [← ψ.comm_apply, ← map_add, s.contract x]

/-- Right composition of a null homotopy with a chain map. -/
def nullHomotopyCompRight {φ : GComplex.Hom B C} (s : φ.NullHomotopy) (ψ : GComplex.Hom A B) :
    (φ.comp ψ).NullHomotopy where
  homotopy := s.homotopy ∘ₗ ψ.f
  homotopy_deg hx := s.homotopy_deg (ψ.deg_le _ _ hx)
  contract x := by
    simp only [LinearMap.comp_apply, Hom.comp]
    rw [ψ.comm_apply, s.contract (ψ.f x)]

/-- Lifting a null homotopy along a multi-square-root scalar extension. -/
def nullHomotopyRootExtension {S : Type} [CommRing S] [Algebra k S] {ι : Type} [DecidableEq ι]
    {D : ι → k} (R : MultiRootExt k S D) {φ : GComplex.Hom A B} (s : φ.NullHomotopy) :
    (rootMapHom R φ).NullHomotopy where
  homotopy := LinearMap.lTensor S s.homotopy
  homotopy_deg {h q z} hz := by
    rw [R.mem_complex_deg] at hz ⊢
    intro I
    rw [coeff_lTensor_hom]
    exact s.homotopy_deg (hz I)
  contract z := by
    apply R.ext_coeff
    intro I
    change R.coeff I ((R.complex B).d (LinearMap.lTensor S s.homotopy z) +
        LinearMap.lTensor S s.homotopy ((R.complex A).d z)) =
      R.coeff I (LinearMap.lTensor S φ.f z)
    rw [map_add, R.coeff_d, coeff_lTensor_hom, coeff_lTensor_hom, R.coeff_d, coeff_lTensor_hom]
    exact s.contract (R.coeff I z)

/-! ### 4.2 Endomorphism telescope acyclicity, invariance, and slot-sum vanishing -/

/-- A subsingleton cohomology module is equivalent to acyclicity. -/
theorem subsingleton_H_iff_acyclic (X : GComplex k) : Subsingleton X.H ↔ X.Acyclic :=
  ⟨fun _ ξ => Subsingleton.elim ξ 0, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩

/-- The endomorphism telescope of `f` is acyclic iff `f.mapH` is locally nilpotent. -/
theorem endTelescope_acyclic_iff (f : GComplex.Hom A A) :
    (endTelescope f).colimit.Acyclic ↔ ∀ ξ : A.H, ∃ n : ℕ, (f.mapH ^ n) ξ = 0 :=
  (subsingleton_H_iff_acyclic _).symm.trans (endTelescope_subsingleton_iff f)

/-- If a quasi-isomorphism intertwines `f` and `g` on cohomology, then their endomorphism
telescopes are simultaneously acyclic. -/
theorem endTelescope_acyclic_iff_of_quasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (hcomm : ∀ ξ : A.H, φ.mapH (f.mapH ξ) = g.mapH (φ.mapH ξ)) :
    (endTelescope f).colimit.Acyclic ↔ (endTelescope g).colimit.Acyclic := by
  rw [endTelescope_acyclic_iff, endTelescope_acyclic_iff]
  constructor
  · intro hf
    exact locallyNilpotent_of_semiconj φ.mapH hφ.2 hcomm hf
  · intro hg ξ
    obtain ⟨n, hn⟩ := hg (φ.mapH ξ)
    refine ⟨n, hφ.1 ?_⟩
    have hs : Function.Semiconj φ.mapH f.mapH g.mapH := hcomm
    have hit : φ.mapH ((f.mapH ^ n) ξ) = (g.mapH ^ n) (φ.mapH ξ) := by
      simpa only [FunLike.coe_pow_eq_iterate] using hs.iterate_right n ξ
    rw [hit, hn, map_zero]

/-- Endomorphism telescope acyclicity transfers across any deformation retract intertwining
the endomorphisms on cohomology. -/
theorem endTelescope_acyclic_iff_of_retract (r : DeformationRetract A B)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (hcomm : ∀ ξ : A.H, r.project.mapH (f.mapH ξ) = g.mapH (r.project.mapH ξ)) :
    (endTelescope f).colimit.Acyclic ↔ (endTelescope g).colimit.Acyclic :=
  endTelescope_acyclic_iff_of_quasiIso r.project r.project_quasiIso f g hcomm

/-- The chain-level slot-sum endomorphism `f ⊗ 1 + 1 ⊗ g` on `A.tensor B`. -/
def tensorSlotSumHom (f : GComplex.Hom A A) (g : GComplex.Hom B B) :
    GComplex.Hom (A.tensor B) (A.tensor B) :=
  homAdd (f.tensorMap (Hom.id B)) ((Hom.id A).tensorMap g)

/-- On cohomology, `tensorSlotSumHom f g` induces `(f ⊗ 1)_* + (1 ⊗ g)_*`. -/
@[simp] theorem tensorSlotSumHom_mapH (f : GComplex.Hom A A) (g : GComplex.Hom B B) :
    (tensorSlotSumHom f g).mapH =
      (f.tensorMap (Hom.id B)).mapH + ((Hom.id A).tensorMap g).mapH :=
  homAdd_mapH _ _

/-- Koszul symmetry conjugates `tensorSlotSumHom f g` on `A ⊗ B` to `tensorSlotSumHom g f`
on `B ⊗ A`. -/
theorem koszul_intertwines_tensorSlotSum (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (z : (A.tensor B).V) :
    (koszulHom A B).f ((tensorSlotSumHom f g).f z) =
      (tensorSlotSumHom g f).f ((koszulHom A B).f z) := by
  change (koszulHom A B).f ((f.tensorMap (Hom.id B)).f z + ((Hom.id A).tensorMap g).f z) =
    (g.tensorMap (Hom.id A)).f ((koszulHom A B).f z) +
      ((Hom.id B).tensorMap f).f ((koszulHom A B).f z)
  rw [map_add]
  have h1 := koszulHom_natural f (Hom.id B) z
  have h2 := koszulHom_natural (Hom.id A) g z
  change ((koszulHom A B).comp (f.tensorMap (Hom.id B))).f z +
      ((koszulHom A B).comp ((Hom.id A).tensorMap g)).f z = _
  rw [← h1, ← h2, add_comm]
  rfl

/-- Right-factor ring-general telescope vanishing from a null-homotopic power of `g`. -/
theorem endTelescope_id_tensorMap_subsingleton (g : GComplex.Hom B B) {n : ℕ}
    (s : (g.iter n).NullHomotopy) (C : GComplex k) :
    Subsingleton (endTelescope ((Hom.id C).tensorMap g)).colimit.H :=
  (endTelescope_subsingleton_iff _).2 fun ξ =>
    ⟨n, by rw [g.id_tensorMap_mapH_pow_eq_zero s C, LinearMap.zero_apply]⟩

/-- **Ring-general slot-sum telescope vanishing:** If `f^m` and `g^n` are null-homotopic,
then `endTelescope (tensorSlotSumHom f g)` has subsingleton cohomology, is acyclic, and
satisfies `CohGE d` for every `d : ℤ`, over any commutative ring `k`. -/
theorem endTelescope_tensorSlotSum_of_nullHomotopy (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    {m n : ℕ} (sf : (f.iter m).NullHomotopy) (sg : (g.iter n).NullHomotopy) :
    Subsingleton (endTelescope (tensorSlotSumHom f g)).colimit.H ∧
      (endTelescope (tensorSlotSumHom f g)).colimit.Acyclic ∧
      ∀ d : ℤ, (endTelescope (tensorSlotSumHom f g)).colimit.CohGE d := by
  have hsub : Subsingleton (endTelescope (tensorSlotSumHom f g)).colimit.H := by
    rw [endTelescope_subsingleton_iff, tensorSlotSumHom_mapH]
    exact tensorSlotSum_mapH_locallyNilpotent_of_nullHomotopy f g sf sg
  have hacyc : (endTelescope (tensorSlotSumHom f g)).colimit.Acyclic :=
    (subsingleton_H_iff_acyclic _).1 hsub
  exact ⟨hsub, hacyc, fun d => hacyc.cohGE d⟩

/-- **Field-level tensor and slot-sum telescope vanishing:** Over a field `K`, elementwise
local nilpotence of `f.mapH` and `g.mapH` (with no uniform null-homotopy exponent) implies
acyclicity of the endomorphism telescopes of `f ⊗ 1`, `1 ⊗ g`, and `f ⊗ 1 + 1 ⊗ g`. -/
theorem endTelescope_tensorSlotSum_of_field {K : Type} [Field K] {X Y : GComplex K}
    (f : GComplex.Hom X X) (g : GComplex.Hom Y Y)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0)
    (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    (endTelescope (f.tensorMap (Hom.id Y))).colimit.Acyclic ∧
      (endTelescope ((Hom.id X).tensorMap g)).colimit.Acyclic ∧
      (endTelescope (tensorSlotSumHom f g)).colimit.Acyclic := by
  refine ⟨?_, ?_, ?_⟩
  · rw [endTelescope_acyclic_iff]
    exact f.tensorMap_mapH_locallyNilpotent (Hom.id Y) (.inl hf)
  · rw [endTelescope_acyclic_iff]
    exact (Hom.id X).tensorMap_mapH_locallyNilpotent g (.inr hg)
  · rw [endTelescope_acyclic_iff, tensorSlotSumHom_mapH]
    exact tensorSlotSum_mapH_locallyNilpotent f g hf hg

/-- Root-extension invariance of endomorphism telescope acyclicity over any commutative ring `k`. -/
theorem endTelescope_rootMapHom_acyclic_iff {S : Type} [CommRing S] [Algebra k S]
    {ι : Type} [DecidableEq ι] {D : ι → k} (R : MultiRootExt k S D)
    {C : GComplex k} (f : GComplex.Hom C C) :
    (endTelescope (rootMapHom R f)).colimit.Acyclic ↔ (endTelescope f).colimit.Acyclic := by
  rw [endTelescope_acyclic_iff, endTelescope_acyclic_iff]
  constructor
  · intro hR ξ
    obtain ⟨n, hn⟩ := hR ((R.unitHom C).mapH ξ)
    refine ⟨n, unitHom_mapH_injective R C ?_⟩
    have hsemi : Function.Semiconj (R.unitHom C).mapH f.mapH (rootMapHom R f).mapH := fun η => by
      rw [← Hom.mapH_comp, ← Hom.mapH_comp]
      exact (Hom.mapH_congr (rootMapHom_unitHom R f) η).symm
    have hit : (R.unitHom C).mapH ((f.mapH ^ n) ξ) =
        ((rootMapHom R f).mapH ^ n) ((R.unitHom C).mapH ξ) := by
      simpa only [FunLike.coe_pow_eq_iterate] using hsemi.iterate_right n ξ
    rw [hit, hn, map_zero]
  · intro hf ξ
    obtain ⟨z, hz, rfl⟩ := exists_cls ξ
    obtain ⟨s, hs⟩ := root_sum_coeff R C z
    have hclosed_coeff (I : Finset ι) : C.d (R.coeff I z) = 0 := by
      rw [← R.coeff_d, hz, map_zero]
    have hnil (I : Finset ι) :
        ∃ n : ℕ, (f.mapH ^ n) (C.cls (R.coeff I z) (hclosed_coeff I)) = 0 :=
      hf _
    let N : ℕ := s.sup fun I => (hnil I).choose
    refine ⟨N, ?_⟩
    have hiter_incl (I : Finset ι) (x : C.V) :
        ((rootMapHom R f).iter N).f ((rootBasisInclHom R C I).f x) =
          (rootBasisInclHom R C I).f ((f.iter N).f x) := by
      induction N with
      | zero => rfl
      | succ m ih =>
        change LinearMap.lTensor S f.f (((rootMapHom R f).iter m).f _) =
          R.basis I ⊗ₜ[k] f.f ((f.iter m).f x)
        rw [ih]
        rfl
    have hterm_zero (I : Finset ι) (hI : I ∈ s) :
        ((rootMapHom R f).mapH ^ N)
          ((rootBasisInclHom R C I).mapH (C.cls (R.coeff I z) (hclosed_coeff I))) = 0 := by
      rw [← Hom.iter_mapH, ← Hom.mapH_comp, Hom.mapH_cls]
      have hle : (hnil I).choose ≤ N := Finset.le_sup (f := fun J => (hnil J).choose) hI
      have h0 : (f.mapH ^ N) (C.cls (R.coeff I z) (hclosed_coeff I)) = 0 :=
        Module.End.pow_map_zero_of_le hle (hnil I).choose_spec
      rw [← Hom.iter_mapH, Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
      obtain ⟨w, hw⟩ := h0
      rw [cls_eq_zero_iff_exists]
      refine ⟨(rootBasisInclHom R C I).f w, ?_⟩
      change (R.complex C).d (R.basis I ⊗ₜ[k] w) =
        ((rootMapHom R f).iter N).f ((rootBasisInclHom R C I).f (R.coeff I z))
      rw [hiter_incl, R.complex_d_tmul, hw]
      rfl
    have hcls_sum : (R.complex C).cls z hz =
        ∑ I ∈ s, (rootBasisInclHom R C I).mapH (C.cls (R.coeff I z) (hclosed_coeff I)) := by
      have hcyc : (⟨z, hz⟩ : (R.complex C).cocycles) =
          ∑ I ∈ s, ⟨(rootBasisInclHom R C I).f (R.coeff I z),
            (rootBasisInclHom R C I).map_closed (hclosed_coeff I)⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact hs
      change Submodule.mkQ _ (⟨z, hz⟩ : (R.complex C).cocycles) = _
      rw [hcyc, map_sum]
      rfl
    rw [hcls_sum, map_sum]
    exact Finset.sum_eq_zero fun I hI => hterm_zero I hI

/-- **Sewn Bar-Tensor End-Difference Telescope Vanishing:** Unifying
`TensorEndNilpotence.end_difference_locallyNilpotent_of_stringActions` with
`TensorEndHomotopy.endTelescope_subsingleton_iff`, string-action local nilpotence implies
acyclicity of the endomorphism telescope `endTelescope (homSub left right)` over any commutative
ring `k`. -/
theorem endTelescope_endDifference_of_stringActions {C : DGCat k}
    (M : C.RightModule) (L : C.LeftModule)
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right)
    {I : ℕ → Type} {V : ∀ n, I n → Type}
    [∀ n i, AddCommGroup (V n i)] [∀ n i, Module k (V n i)]
    (strings : ∀ n, (⨁ i, V n i) →ₗ[k] (barLayer M L n).H)
    (hstrings : ∀ n, Function.Surjective (strings n))
    (actions : ∀ n (i : I n), V n i →ₗ[k] V n i)
    (hAction : ∀ n, Function.Semiconj (strings n) (DirectSum.lmap (actions n))
      ((barTopMap M L left hl n).mapH - (barTopMap M L right hr n).mapH))
    (hnil : ∀ n i x, ∃ j : ℕ, ((actions n i) ^ j) x = 0) :
    Subsingleton (endTelescope (homSub left right)).colimit.H ∧
      (endTelescope (homSub left right)).colimit.Acyclic ∧
      ∀ d : ℤ, (endTelescope (homSub left right)).colimit.CohGE d := by
  have hloc : ∀ ξ : (barTensor M L).H, ∃ j : ℕ, ((homSub left right).mapH ^ j) ξ = 0 := by
    rw [homSub_mapH]
    exact end_difference_locallyNilpotent_of_stringActions M L left right hl hr
      strings hstrings actions hAction hnil
  have hsub : Subsingleton (endTelescope (homSub left right)).colimit.H :=
    (endTelescope_subsingleton_iff _).2 hloc
  have hacyc : (endTelescope (homSub left right)).colimit.Acyclic :=
    (subsingleton_H_iff_acyclic _).1 hsub
  exact ⟨hsub, hacyc, fun d => hacyc.cohGE d⟩

/-- Unified Package 4: Tensor slot-sum local nilpotence and end-telescope vanishing
(ring-general null-homotopic power and field-level versions). -/
structure TensorEndNilpotenceTelescopePackage (A B : GComplex k)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B) where
  /-- The chain-level slot-sum endomorphism `f ⊗ 1 + 1 ⊗ g`. -/
  slotSum : GComplex.Hom (A.tensor B) (A.tensor B)
  /-- Left factor telescope is acyclic. -/
  leftFactorTelescopeAcyclic : (endTelescope (f.tensorMap (Hom.id B))).colimit.Acyclic
  /-- Right factor telescope is acyclic. -/
  rightFactorTelescopeAcyclic : (endTelescope ((Hom.id A).tensorMap g)).colimit.Acyclic
  /-- Slot-sum telescope on `A ⊗ B` is acyclic and subsingleton on cohomology. -/
  slotSumTelescopeAcyclic : (endTelescope (tensorSlotSumHom f g)).colimit.Acyclic
  /-- Koszul-swapped slot-sum telescope on `B ⊗ A` is also acyclic. -/
  koszulSwappedTelescopeAcyclic : (endTelescope (tensorSlotSumHom g f)).colimit.Acyclic
  /-- Slot-sum telescope satisfies `CohGE d` for every `d : ℤ`. -/
  slotSumCohGE : ∀ d : ℤ, (endTelescope (tensorSlotSumHom f g)).colimit.CohGE d

/-- Ring-general construction of `TensorEndNilpotenceTelescopePackage` from null-homotopic
powers `sf : (f.iter m).NullHomotopy` and `sg : (g.iter n).NullHomotopy`. -/
def buildTensorEndNilpotenceTelescopePackageOfNullHomotopy
    (f : GComplex.Hom A A) (g : GComplex.Hom B B) {m n : ℕ}
    (sf : (f.iter m).NullHomotopy) (sg : (g.iter n).NullHomotopy) :
    TensorEndNilpotenceTelescopePackage A B f g where
  slotSum := tensorSlotSumHom f g
  leftFactorTelescopeAcyclic :=
    (subsingleton_H_iff_acyclic _).1 (endTelescope_tensorMap_id_subsingleton f sf B)
  rightFactorTelescopeAcyclic :=
    (subsingleton_H_iff_acyclic _).1 (endTelescope_id_tensorMap_subsingleton g sg A)
  slotSumTelescopeAcyclic :=
    (endTelescope_tensorSlotSum_of_nullHomotopy f g sf sg).2.1
  koszulSwappedTelescopeAcyclic :=
    (endTelescope_tensorSlotSum_of_nullHomotopy g f sg sf).2.1
  slotSumCohGE :=
    (endTelescope_tensorSlotSum_of_nullHomotopy f g sf sg).2.2

/-- Field-level construction of `TensorEndNilpotenceTelescopePackage` from elementwise local
nilpotence on cohomology (no uniform null-homotopy exponent required). -/
def buildTensorEndNilpotenceTelescopePackageOfField {K : Type} [Field K] {X Y : GComplex K}
    (f : GComplex.Hom X X) (g : GComplex.Hom Y Y)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0)
    (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    TensorEndNilpotenceTelescopePackage X Y f g where
  slotSum := tensorSlotSumHom f g
  leftFactorTelescopeAcyclic := (endTelescope_tensorSlotSum_of_field f g hf hg).1
  rightFactorTelescopeAcyclic := (endTelescope_tensorSlotSum_of_field f g hf hg).2.1
  slotSumTelescopeAcyclic := (endTelescope_tensorSlotSum_of_field f g hf hg).2.2
  koszulSwappedTelescopeAcyclic := (endTelescope_tensorSlotSum_of_field g f hg hf).2.2
  slotSumCohGE d := (endTelescope_tensorSlotSum_of_field f g hf hg).2.2.cohGE d

end TensorEndTelescope

/-! ## Section 5: Combined Theorems & Cross-Package Assembly -/

section MasterAssembly

/-! ### 5.1 Commutative-ring summary structure and combined theorems -/

/-- Summary structure over an arbitrary commutative ring `k` combining:
1. Bigraded cohomology transport, internal decompositions, bijective inverse, and subcomplex
   long exact sequence;
2. Ring-general Yoneda deformation retract and representable relative bound;
3. Koszul symmetry and multi-square-root sign rigidity & cohomology descent;
4. Null-homotopic tensor slot-sum local nilpotence and end-telescope vanishing on `A ⊗ B`,
   `B ⊗ A`, and `R.complex (A ⊗ B)`. -/
structure RingGeneralGComplexRetractKoszulMaster
    {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type} [DecidableEq ι] {D : ι → k} (R : MultiRootExt k S D)
    {C : DGCat k} (M : C.RightModule) (a : C.Obj)
    (A B : GComplex k) (subA : Subcomplex A)
    {W : Type} [AddCommGroup W] [Module k W] (eA : A.V ≃ₗ[k] W)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B) where
  /-- Package 1: bigraded transport, internal gradings, and subcomplex/quotient LES. -/
  transferPkg : BigradedCohomologyTransferPackage A subA eA
  /-- Package 3: Koszul symmetry, Yoneda deformation retract & bound, and root sign descent. -/
  koszulRootPkg : KoszulRelativeBoundRootPackage R M a A B
  /-- Package 4: tensor slot-sum nilpotence and endomorphism telescope vanishing. -/
  telescopePkg : TensorEndNilpotenceTelescopePackage A B f g
  /-- Cross-package bridge: root-extended slot-sum telescope is also acyclic. -/
  rootSlotSumTelescopeAcyclic :
    (endTelescope (rootMapHom R (tensorSlotSumHom f g))).colimit.Acyclic
  /-- Cross-package bridge: root-extended Yoneda deformation retract
  `R.complex (M ⊗^L Hom(a,-)) ↠ R.complex (M a)`. -/
  rootYonedaRetract :
    DeformationRetract (R.complex (barTensor M (C.yoneda a))) (R.complex (M.obj a))
  /-- Cross-package bridge: the Yoneda retract supplies an explicit null homotopy of
  `id - yonedaUnit ∘ yonedaAug`. -/
  yonedaNullHomotopy :
    (homSub (Hom.id (barTensor M (C.yoneda a)))
      ((yonedaUnit M a).comp (yonedaAug M a))).NullHomotopy

/-- **Commutative-ring combined constructor:** given a commutative ring `k`, `MultiRootExt k S D`,
a right module `M`, complexes `A, B`, and null-homotopic powers `sf : (f.iter m).NullHomotopy`
and `sg : (g.iter n).NullHomotopy`, constructs `RingGeneralGComplexRetractKoszulMaster` with
explicit comparisons between transport, subcomplex LES, Yoneda deformation retracts, Koszul
symmetry, root-extension sign descent, and endomorphism telescopes. -/
def buildRingGeneralMaster
    {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type} [DecidableEq ι] {D : ι → k} (R : MultiRootExt k S D)
    {C : DGCat k} (M : C.RightModule) (a : C.Obj)
    (A B : GComplex k) (subA : Subcomplex A)
    {W : Type} [AddCommGroup W] [Module k W] (eA : A.V ≃ₗ[k] W)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    {m n : ℕ} (sf : (f.iter m).NullHomotopy) (sg : (g.iter n).NullHomotopy) :
    RingGeneralGComplexRetractKoszulMaster R M a A B subA eA f g where
  transferPkg := buildBigradedCohomologyTransferPackage A subA eA
  koszulRootPkg := buildKoszulRelativeBoundRootPackage R M a A B
  telescopePkg := buildTensorEndNilpotenceTelescopePackageOfNullHomotopy f g sf sg
  rootSlotSumTelescopeAcyclic :=
    (endTelescope_rootMapHom_acyclic_iff R (tensorSlotSumHom f g)).2
      (endTelescope_tensorSlotSum_of_nullHomotopy f g sf sg).2.1
  rootYonedaRetract := rootDeformationRetract R (yonedaDeformationRetract M a)
  yonedaNullHomotopy := retractToNullHomotopy (yonedaDeformationRetract M a)

/-- **Relative-Bound, Cofiber Injectivity & Bar Telescope Conservation over a commutative ring:**
given `hM0 : M.CohGE 0`, a closed `(0, 0)`-element `x` with cofiber relative bound `hcof`, and
string-action end-difference hypotheses, combines representable relative bounds, cofiber-bound
injectivity, Yoneda deformation retracts, Koszul symmetry, and bar-telescope acyclicity. -/
theorem master_ring_general_relativeBound_barTelescope
    {k : Type} [CommRing k] {C : DGCat k}
    (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    (hM0 : M.CohGE 0)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0)
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right)
    {I : ℕ → Type} {V : ∀ n, I n → Type}
    [∀ n i, AddCommGroup (V n i)] [∀ n i, Module k (V n i)]
    (strings : ∀ n, (⨁ i, V n i) →ₗ[k] (barLayer M L n).H)
    (hstrings : ∀ n, Function.Surjective (strings n))
    (actions : ∀ n (i : I n), V n i →ₗ[k] V n i)
    (hAction : ∀ n, Function.Semiconj (strings n) (DirectSum.lmap (actions n))
      ((barTopMap M L left hl n).mapH - (barTopMap M L right hr n).mapH))
    (hnil : ∀ n i y, ∃ j : ℕ, ((actions n i) ^ j) y = 0) :
    (barTensor M (C.yoneda a)).CohGE 0 ∧
      (∀ ξ ∈ (M.obj a).Hδ 0, (barPairWith M L a x hx hdeg).mapH ξ = 0 → ξ = 0) ∧
      (endTelescope (homSub left right)).colimit.Acyclic ∧
      ∀ d : ℤ, (endTelescope (homSub left right)).colimit.CohGE d := by
  have htel := endTelescope_endDifference_of_stringActions M L left right hl hr
    strings hstrings actions hAction hnil
  exact ⟨(yoneda_hasRelativeBound C a).cohGE M hM0,
    fun ξ hξ h0 => L.pair_injective_of_cofiber_bound a x hx hdeg hcof M hM0 ξ hξ h0,
    htel.2.1, htel.2.2⟩

/-! ### 5.2 Field-level summary structure and combined theorems -/

/-- Field-level summary structure over a field `K` combining:
1. Canonical field-formality splittings `X ↠ cohomologyModel X` and `Y ↠ cohomologyModel Y`
   together with their tensor deformation retract `X ⊗ Y ↠ cohomologyModel X ⊗ cohomologyModel Y`;
2. Bigraded cohomology transport, internal gradings, and subcomplex/quotient long exact sequence;
3. Koszul symmetry, Yoneda retract, quasi-fully-faithful left-cofiber bounds, and root-extension
   sign-invariance cohomology descent;
4. Field-level locally nilpotent tensor slot-sum telescope vanishing across `X ⊗ Y`, `Y ⊗ X`,
   `cohomologyModel X ⊗ cohomologyModel Y`, and `R.complex (X ⊗ Y)`. -/
structure FieldGComplexRetractKoszulMaster
    {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {ι : Type} [DecidableEq ι] {D : ι → K} (R : MultiRootExt K S D)
    {C : DGCat K} (M : C.RightModule) (a : C.Obj)
    (X Y : GComplex K) (subX : Subcomplex X)
    {W : Type} [AddCommGroup W] [Module K W] (eX : X.V ≃ₗ[K] W)
    (f : GComplex.Hom X X) (g : GComplex.Hom Y Y) where
  /-- Package 1: bigraded cohomology transport & subcomplex/quotient LES on `X`. -/
  transferPkg : BigradedCohomologyTransferPackage X subX eX
  /-- Package 2: field-formality splitting packages on `X` and `Y`. -/
  formalityX : FieldFormalitySplittingPackage X
  /-- Package 2 on `Y`. -/
  formalityY : FieldFormalitySplittingPackage Y
  /-- Tensor formality retract `X ⊗ Y ↠ cohomologyModel X ⊗ cohomologyModel Y`. -/
  tensorFormalityRetract :
    DeformationRetract (X.tensor Y) ((cohomologyModel X).tensor (cohomologyModel Y))
  /-- Package 3: Koszul symmetry, Yoneda retract & bound, and root sign descent. -/
  koszulRootPkg : KoszulRelativeBoundRootPackage R M a X Y
  /-- Package 4: field-level tensor slot-sum endomorphism telescope vanishing. -/
  telescopePkg : TensorEndNilpotenceTelescopePackage X Y f g
  /-- Root-extended tensor formality retract `R.complex (X ⊗ Y) ↠ R.complex (H(X) ⊗ H(Y))`. -/
  rootTensorFormalityRetract :
    DeformationRetract (R.complex (X.tensor Y))
      (R.complex ((cohomologyModel X).tensor (cohomologyModel Y)))
  /-- Slot-sum endomorphism telescope on `cohomologyModel X ⊗ cohomologyModel Y` is acyclic. -/
  modelSlotSumTelescopeAcyclic :
    (endTelescope
      (tensorSlotSumHom (cohomologyModelMap f) (cohomologyModelMap g))).colimit.Acyclic
  /-- Root-extended slot-sum endomorphism telescope on `R.complex (X ⊗ Y)` is acyclic. -/
  rootSlotSumTelescopeAcyclic :
    (endTelescope (rootMapHom R (tensorSlotSumHom f g))).colimit.Acyclic

/-- **Field-level combined formality, Koszul, root-descent, and telescope constructor:** given a
field `K`, `MultiRootExt K S D`, bigraded complexes `X, Y`, and locally nilpotent cohomology
endomorphisms `f, g`, constructs `FieldGComplexRetractKoszulMaster`, combining formality retract
splittings, Koszul invariance, root-extension sign-invariant cohomology descent, and telescope
acyclicity on `X ⊗ Y`, `Y ⊗ X`, `cohomologyModel X ⊗ cohomologyModel Y`, and
`R.complex (X ⊗ Y)`. -/
def buildFieldMaster
    {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {ι : Type} [DecidableEq ι] {D : ι → K} (R : MultiRootExt K S D)
    {C : DGCat K} (M : C.RightModule) (a : C.Obj)
    (X Y : GComplex K) (subX : Subcomplex X)
    {W : Type} [AddCommGroup W] [Module K W] (eX : X.V ≃ₗ[K] W)
    (f : GComplex.Hom X X) (g : GComplex.Hom Y Y)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0)
    (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    FieldGComplexRetractKoszulMaster R M a X Y subX eX f g where
  transferPkg := buildBigradedCohomologyTransferPackage X subX eX
  formalityX := buildFieldFormalitySplittingPackage X
  formalityY := buildFieldFormalitySplittingPackage Y
  tensorFormalityRetract := retractTensor (formalityRetract X) (formalityRetract Y)
  koszulRootPkg := buildKoszulRelativeBoundRootPackage R M a X Y
  telescopePkg := buildTensorEndNilpotenceTelescopePackageOfField f g hf hg
  rootTensorFormalityRetract :=
    rootDeformationRetract R (retractTensor (formalityRetract X) (formalityRetract Y))
  modelSlotSumTelescopeAcyclic := by
    have hfM : ∀ x : (cohomologyModel X).H, ∃ n : ℕ,
        ((cohomologyModelMap f).mapH ^ n) x = 0 := by
      let e := zeroDiffCohomologyEquiv (cohomologyModel X) rfl
      refine locallyNilpotent_of_semiconj e.toLinearMap e.surjective ?_ hf
      intro ξ
      rfl
    have hgM : ∀ y : (cohomologyModel Y).H, ∃ n : ℕ,
        ((cohomologyModelMap g).mapH ^ n) y = 0 := by
      let e := zeroDiffCohomologyEquiv (cohomologyModel Y) rfl
      refine locallyNilpotent_of_semiconj e.toLinearMap e.surjective ?_ hg
      intro η
      rfl
    exact (endTelescope_tensorSlotSum_of_field
      (cohomologyModelMap f) (cohomologyModelMap g) hfM hgM).2.2
  rootSlotSumTelescopeAcyclic :=
    (endTelescope_rootMapHom_acyclic_iff R (tensorSlotSumHom f g)).2
      (endTelescope_tensorSlotSum_of_field f g hf hg).2.2

/-- **Combined Field Formality, Relative Bound, Sign Descent & Telescope Conjunction:**
given a field `K` with `h2 : IsUnit (2 : K)`, `R : MultiRootExt K S D`, a quasi-fully-faithful
dg functor `F`, and locally nilpotent cohomology endomorphisms `f, g` on `X, Y`, combines the
formality, relative-bound, sign-descent, and telescope acyclicity assertions in one statement. -/
theorem master_field_formality_koszul_retract_telescope
    {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {ι : Type} [DecidableEq ι] {D : ι → K} (R : MultiRootExt K S D)
    (h2 : IsUnit (2 : K))
    {C Dcat : DGCat K} (F : DGFunctor C Dcat) (hF : F.IsQuasiFullyFaithful)
    (M : C.RightModule) (a : C.Obj)
    (X Y : GComplex K)
    (f : GComplex.Hom X X) (g : GComplex.Hom Y Y)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0)
    (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    Nonempty (DeformationRetract (R.complex (X.tensor Y))
      (R.complex ((cohomologyModel X).tensor (cohomologyModel Y)))) ∧
    (koszulHom X Y).QuasiIso ∧
    (F.leftCofiber a).HasRelativeBound 1 ∧
    (C.yoneda a).HasRelativeBound 0 ∧
    (∀ ξ : (R.complex (X.tensor Y)).H,
      (∀ j, (R.signHom (X.tensor Y) j).mapH ξ = ξ) ↔
        ∃ η, (R.unitHom (X.tensor Y)).mapH η = ξ) ∧
    (endTelescope (tensorSlotSumHom f g)).colimit.Acyclic ∧
    (endTelescope (tensorSlotSumHom g f)).colimit.Acyclic ∧
    (endTelescope (rootMapHom R (tensorSlotSumHom f g))).colimit.Acyclic := by
  let master := buildFieldMaster R M a X Y (subcomplexBot X) (LinearEquiv.refl K X.V) f g hf hg
  exact ⟨⟨master.rootTensorFormalityRetract⟩,
    koszulHom_quasiIso X Y,
    leftCofiber_hasRelativeBound_of_quasiFullyFaithful F hF a 1,
    master.koszulRootPkg.yonedaBoundZero,
    (master.koszulRootPkg.rootSignDescent h2).2,
    master.telescopePkg.slotSumTelescopeAcyclic,
    master.telescopePkg.koszulSwappedTelescopeAcyclic,
    master.rootSlotSumTelescopeAcyclic⟩

end MasterAssembly

end ExoticS4.Homological.GComplexRetractKoszulAssembly

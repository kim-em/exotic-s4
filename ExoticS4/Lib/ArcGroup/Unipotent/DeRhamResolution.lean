module

public import ExoticS4.Lib.ArcGroup.Unipotent.PolynomialFormsBasis
public import ExoticS4.Lib.ArcGroup.Unipotent.PolynomialDeRham
public import ExoticS4.Lib.ArcGroup.Unipotent.FirstCE
public import ExoticS4.Lib.ArcGroup.Reduction.Standard
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The de Rham resolution for rational unipotent cohomology

The equivariant algebraic de Rham complex of a group with polynomial coordinates
is an injective resolution of the trivial comodule in characteristic zero.
This gives the rational to Chevalley–Eilenberg comparison used in the
characteristic-zero route to X Lemma 7.9 (lines 4830–4913).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero restrictScalarsIntegerGrading)
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Unipotent

universe u

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

attribute [local instance] Comodule.trivial Comodule.cofree

/-- The trivial comodule over the coordinate Hopf algebra. -/
abbrev deRhamTrivial := ComoduleCat.of k A k

/-- Algebraic forms in degree `n`, with the right translation coaction. -/
abbrev deRhamTerm (n : ℕ) := ComoduleCat.of k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))

/-- The de Rham differential as a map of comodules. -/
def deRhamDifferential (n : ℕ) : deRhamTerm k A n ⟶ deRhamTerm k A (n + 1) :=
  deRhamDiffComoduleHom k A n

/-- Two successive de Rham differentials vanish. -/
theorem deRhamDifferential_comp (n : ℕ) :
    deRhamDifferential k A n ≫ deRhamDifferential k A (n + 1) = 0 := by
  exact Comodule.Hom.ext fun x ↦ Subtype.ext (extDeriv_extDeriv x.val)

/-- The equivariant algebraic de Rham complex in nonnegative degrees. -/
def deRhamResolutionComplex : CochainComplex (ComoduleCat.{u, u, u} k A) ℕ :=
  CochainComplex.of (deRhamTerm k A) (deRhamDifferential k A) (deRhamDifferential_comp k A)

/-- The differential of the de Rham resolution in adjacent degrees. -/
theorem deRhamResolutionComplex_d (n : ℕ) :
    (deRhamResolutionComplex k A).d n (n + 1) = deRhamDifferential k A n :=
  CochainComplex.of_d _ _ n

/-- The scalar inclusion into the degree-zero de Rham module. -/
def deRhamScalarLinear : k →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] 0) :=
  (Algebra.linearMap k (ExteriorAlgebra A Ω[A⁄k])).codRestrict (restrictScalarsIntegerGrading k A Ω[A⁄k] 0) fun c ↦
    (IsScalarTower.algebraMap_apply k A (ExteriorAlgebra A Ω[A⁄k]) c).symm ▸
      algebraMap_mem_restrictScalarsIntegerGrading_zero _

/-- Inclusion of the scalars in the equivariant degree-zero forms. -/
def deRhamScalar : deRhamTrivial k A ⟶ deRhamTerm k A 0 where
  toLinearMap := deRhamScalarLinear k A
  map_coact := by
    refine LinearMap.ext fun c ↦ subtype_rTensor_injective k A 0 A ?_
    simp only [LinearMap.comp_apply, Comodule.trivial_coact_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.rTensor_tmul, deRhamGradingComodule_coact,
      Submodule.subtype_apply]
    change _ = (restrictScalarsIntegerGrading k A Ω[A⁄k] 0).subtype.rTensor A
      (deRhamGradingCoact k A 0 (deRhamScalarLinear k A c))
    rw [subtype_rTensor_deRhamGradingCoact k A 0]
    exact (AlgHom.commutes (deRhamCoactAlgHom k A) c).symm

/-- The de Rham differential kills constant scalar forms. -/
theorem deRhamScalar_comp :
    deRhamScalar k A ≫ (deRhamResolutionComplex k A).d 0 1 = 0 := by
  rw [deRhamResolutionComplex_d]
  exact Comodule.Hom.ext fun c ↦ Subtype.ext (extDeriv_algebraMap_base c)

/-- The scalar augmentation to the de Rham complex. -/
def deRhamAugmentation :
    (CochainComplex.single₀ (ComoduleCat.{u, u, u} k A)).obj (deRhamTrivial k A) ⟶
      deRhamResolutionComplex k A :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨deRhamScalar k A, deRhamScalar_comp k A⟩

/-- The augmentation is injective, with left inverse evaluation at the identity. -/
instance : Mono (deRhamScalar k A) := by
  apply ConcreteCategory.mono_of_injective
  intro c d h
  have h' := congrArg (fun x : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] 0) ↦ (deRhamCounitDG k A) x.val) h
  change (deRhamCounitDG k A).toAlgHom (algebraMap k _ c) =
    (deRhamCounitDG k A).toAlgHom (algebraMap k _ d) at h'
  simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using h'

/-- Each de Rham term is an injective comodule by cofree descent. -/
theorem deRhamTerm_injective (n : ℕ) : Injective (deRhamTerm k A n) := by
  let I : ModuleCat.{u} k := ModuleCat.of k ↥(invariantForms k A n)
  have := Reduction.Standard.moduleCat_injective k I
  let e : ComoduleCat.cofree k A I ≅ deRhamTerm k A n :=
    ComoduleCat.isoOfLinearEquiv k A (deRhamCofreeLinearEquiv k A n)
      (deRhamCofreeComoduleHom k A n).map_coact
  exact Injective.of_iso e
    (Injective.injective_of_adjoint (ComoduleCat.cofreeAdjunction.{u, u, u} k A) I)

section Polynomial

variable [CharZero k] {σ : Type*} (e : A ≃ₐ[k] MvPolynomial σ k)

include e

omit [CharZero k] in
private theorem deRhamPolynomial_leftInverse :
    Function.LeftInverse (TauCeti.KaehlerDeRham.map e.symm.toAlgHom)
      (TauCeti.KaehlerDeRham.map e.toAlgHom) := by
  intro x
  rw [← DGAlgHom.comp_apply, ← TauCeti.KaehlerDeRham.map_comp,
    AlgEquiv.symm_comp, TauCeti.KaehlerDeRham.map_id, DGAlgHom.id_apply]

private theorem deRhamPolynomial_closed_zero {x : ExteriorAlgebra A Ω[A⁄k]}
    (hx : x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 0) (hclosed : extDeriv k A x = 0) :
    ∃ c : k, algebraMap k (ExteriorAlgebra A Ω[A⁄k]) c = x := by
  let F := TauCeti.KaehlerDeRham.map e.toAlgHom
  have hd : extDeriv k (MvPolynomial σ k) (F x) = 0 :=
    (F.map_d x).trans ((congrArg F hclosed).trans (map_zero F))
  have hid := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv k σ (F x)
  have hmem : F x ∈ restrictScalarsIntegerGrading k (MvPolynomial σ k) Ω[(MvPolynomial σ k)⁄k] 0 := F.map_mem hx
  rw [radialHomotopy_eq_zero_of_mem_grading_zero k σ hmem,
    hd, map_zero, map_zero, add_zero] at hid
  obtain ⟨c, hc⟩ := radialConstantProj_mem_zero k σ (F x)
  refine ⟨c, (deRhamPolynomial_leftInverse k A e).injective ?_⟩
  exact (F.toGradedAlgHom.toAlgHom.commutes c).trans
    (hc.trans (sub_eq_zero.mp hid.symm).symm)

private theorem deRhamPolynomial_closed_succ (n : ℕ) {x : ExteriorAlgebra A Ω[A⁄k]}
    (hx : x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (n + 1 : ℕ)) (hclosed : extDeriv k A x = 0) :
    ∃ y ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ), extDeriv k A y = x := by
  let F := TauCeti.KaehlerDeRham.map e.toAlgHom
  let G := TauCeti.KaehlerDeRham.map e.symm.toAlgHom
  have hd : extDeriv k (MvPolynomial σ k) (F x) = 0 :=
    (F.map_d x).trans ((congrArg F hclosed).trans (map_zero F))
  have hmem : F x ∈ restrictScalarsIntegerGrading k (MvPolynomial σ k) Ω[(MvPolynomial σ k)⁄k] (n + 1 : ℕ) := F.map_mem hx
  have hy := radialHomotopy_mem_grading k σ hmem
  rw [Nat.cast_add_one, add_sub_cancel_right] at hy
  have hid := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv_of_pos k σ n hmem
  rw [hd, map_zero, add_zero] at hid
  refine ⟨G (radialHomotopy k σ (F x)), G.map_mem hy, ?_⟩
  rw [G.map_d, hid]
  exact deRhamPolynomial_leftInverse k A e x

private theorem deRham_exact_augmentation :
    (ShortComplex.mk (deRhamScalar k A) ((deRhamResolutionComplex k A).d 0 1)
      (deRhamScalar_comp k A)).Exact := by
  rw [ShortComplex.comoduleCat_exact_iff_function_exact]
  change Function.Exact (deRhamScalar k A) ((deRhamResolutionComplex k A).d 0 1)
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [deRhamResolutionComplex_d] at hx
    obtain ⟨c, hc⟩ := deRhamPolynomial_closed_zero k A e x.property
      (congrArg Subtype.val hx)
    exact ⟨c, Subtype.ext hc⟩
  · rw [← hc]
    exact DFunLike.congr_fun (deRhamScalar_comp k A) c

private theorem deRham_exactAt_succ (n : ℕ) :
    (deRhamResolutionComplex k A).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.comoduleCat_exact_iff_function_exact]
  change Function.Exact ((deRhamResolutionComplex k A).d n (n + 1))
    ((deRhamResolutionComplex k A).d (n + 1) (n + 2))
  rw [deRhamResolutionComplex_d, deRhamResolutionComplex_d]
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hymem, hy⟩ := deRhamPolynomial_closed_succ k A e n x.property
      (congrArg Subtype.val hx)
    exact ⟨⟨y, hymem⟩, Subtype.ext hy⟩
  · rw [← hy]
    exact DFunLike.congr_fun (deRhamDifferential_comp k A n) y

/-- In characteristic zero a polynomial presentation makes the augmentation a
quasi-isomorphism. -/
theorem deRhamAugmentation_quasiIso : QuasiIso (deRhamAugmentation k A) := by
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · exact ⟨deRham_exact_augmentation k A e, inferInstanceAs (Mono (deRhamScalar k A))⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact deRham_exactAt_succ k A e n
    · exact CochainComplex.exactAt_succ_single_obj _ _

/-- The algebraic de Rham injective resolution of the trivial comodule. -/
def deRhamInjectiveResolution : InjectiveResolution (deRhamTrivial k A) where
  cocomplex := deRhamResolutionComplex k A
  injective := deRhamTerm_injective k A
  ι := deRhamAugmentation k A
  quasiIso := deRhamAugmentation_quasiIso k A e

end Polynomial

/-- Degreewise equivalence between invariant forms and fixed vectors of the de Rham comodule. -/
def deRhamFixedTermEquiv (n : ℕ) :
    ↥(invariantForms k A n) ≃ₗ[k] (Reduction.fixedFunctor k A).obj (deRhamTerm k A n) where
  toFun x :=
    let y := invariantFormsEquivFixed k A n x
    ⟨y.val, y.property⟩
  invFun y := (invariantFormsEquivFixed k A n).symm ⟨y.val, y.property⟩
  left_inv := (invariantFormsEquivFixed k A n).left_inv
  right_inv y := Subtype.ext (congrArg Subtype.val
    ((invariantFormsEquivFixed k A n).right_inv ⟨y.val, y.property⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The isomorphism of the invariant form module with the fixed vectors in degree `n`. -/
def deRhamFixedTermIso (n : ℕ) :
    (invariantFormsCochainComplex k A).X n ≅
      (Reduction.fixedComplex k A (deRhamResolutionComplex k A)).X n :=
  (deRhamFixedTermEquiv k A n).toModuleIso

/-- Fixed vectors of the de Rham resolution are the invariant differential forms. -/
def deRhamFixedIso :
    invariantFormsCochainComplex k A ≅
      Reduction.fixedComplex k A (deRhamResolutionComplex k A) :=
  HomologicalComplex.Hom.isoOfComponents (deRhamFixedTermIso k A)
    (by
      rintro n _ rfl
      simp only [deRhamFixedTermIso, LinearEquiv.toModuleIso_hom]
      dsimp only [Reduction.fixedComplex, Functor.mapHomologicalComplex_obj_d]
      rw [deRhamResolutionComplex_d]
      simp only [invariantFormsCochainComplex, CochainComplex.of_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ Subtype.ext (Subtype.ext ?_))
      dsimp only [Reduction.fixedFunctor]
      exact congrArg Subtype.val (Comodule.Hom.fixedMap_apply (deRhamDifferential k A n)
        (deRhamFixedTermEquiv k A n ω)))

section Comparison

variable [CharZero k] {σ : Type*} [Finite σ] (e : A ≃ₐ[k] MvPolynomial σ k)

/-- Over a field of characteristic zero, a commutative Hopf algebra with finite
polynomial coordinates has homotopy equivalent Hochschild and tangent CE complexes. -/
def polynomialHopfCochainHomotopyEquiv :
    HomotopyEquiv (Comodule.hochschildComplex k A k)
      (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A)
        (TangentScalarModule k A)) := by
  haveI := isIso_invariantFormsToCECochainMap_of_mvPolynomial e
  exact (Reduction.Standard.fixedResolutionHochschildHomotopyEquiv k A k
    (deRhamInjectiveResolution k A e)).symm.trans <|
      (HomotopyEquiv.ofIso (deRhamFixedIso k A).symm).trans <|
        HomotopyEquiv.ofIso (asIso (invariantFormsToCECochainMap k A))

/-- All-degree rational cohomology comparison for coordinate Hopf algebras equipped
with a finite polynomial presentation in characteristic zero. -/
def polynomialHopfCohomologyCEIso (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅
      TauCeti.LieModule.Cohomology.cohomology k (TangentLie k A) (TangentScalarModule k A) n :=
  Reduction.Standard.homologyIsoOfHomotopyEquiv (polynomialHopfCochainHomotopyEquiv k A e) n

end Comparison

section FirstComparison

variable (K H : Type) [Field K] [CharZero K] [CommRing H] [HopfAlgebra K H]
  {σ : Type*} [Finite σ] (e : H ≃ₐ[K] MvPolynomial σ K)

include e in
private theorem polynomialPrimitiveDifferentiation_injective :
    Function.Injective (primitiveDifferentiation K H) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro p hp
  have hd : (primitiveDifferentiation K H p).val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hp)
  have hce : invariantFormToCE K H 1 (primitiveNegExactForm K H p) = 0 := by
    apply (TauCeti.LieModule.Cohomology.oneCochainEquiv K (TangentLie K H)
      (TangentScalarModule K H)).injective
    rw [oneCochainEquiv_invariantFormToCE_primitive, hd, map_zero]
  have hform : primitiveNegExactForm K H p = 0 :=
    (invariantFormToCE_bijective_of_mvPolynomial e 1).1 (by simpa only [map_zero] using hce)
  have hclosed : extDeriv K H (algebraMap H (ExteriorAlgebra H Ω[H⁄K]) p.val) = 0 :=
    neg_eq_zero.mp (congrArg Subtype.val hform)
  obtain ⟨c, hc⟩ := deRhamPolynomial_closed_zero K H e
    (algebraMap_mem_restrictScalarsIntegerGrading_zero p.val) hclosed
  have hz : c = 0 := by
    have hε := congrArg (deRhamCounitDG K H).toAlgHom hc
    change (deRhamCounitDG K H).toAlgHom (algebraMap K _ c) =
      deRhamCounitDG K H (algebraMap H _ p.val) at hε
    simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply, deRhamCounitDG_algebraMap,
      p.property.counit_eq_zero] using hε
  apply Subtype.ext
  change p.val = 0
  simpa only [hz, map_zero, ExteriorAlgebra.algebraMap_eq_zero_iff] using hc.symm

include e in
/-- Actual first-cohomology differentiation is bijective for a Hopf algebra with
finite polynomial coordinates over a characteristic-zero field. -/
theorem polynomialHopfFirstCohomologyCE_bijective :
    Function.Bijective (firstCohomologyCEDifferentiation K H) := by
  let L := TangentLie K H
  let V := TangentScalarModule K H
  have hfin : Algebra.FiniteType K H := Algebra.FiniteType.of_surjective
    e.symm.toAlgHom e.symm.surjective
  have hL : FiniteDimensional K L := FiniteDimensional.of_injective
    (Derivation.cotangentLinearEquiv (R := K) (A := H) (B := K)).symm.toLinearMap
    (Derivation.cotangentLinearEquiv (R := K) (A := H) (B := K)).symm.injective
  let coeff := TrivialLieModule.equiv K L K
  have hV : FiniteDimensional K V :=
    FiniteDimensional.of_injective coeff.toLinearMap coeff.injective
  let ce := lieFirstCohomologyEquivCocycles K L V
  have hce : FiniteDimensional K (TauCeti.LieModule.Cohomology.cohomology K L V 1) :=
    FiniteDimensional.of_injective ce.toLinearMap ce.injective
  let eqv := (polynomialHopfCohomologyCEIso K H e 1).toLinearEquiv
  have hrat : FiniteDimensional K (Comodule.Cohomology.cohomology K H K 1) :=
    FiniteDimensional.of_injective eqv.toLinearMap eqv.injective
  have hi : Function.Injective (firstCohomologyCEDifferentiation K H) := by
    apply (lieFirstCohomologyEquivLowDegree K L V).symm.injective.comp
    intro x y h
    exact (rationalFirstCohomologyIsoPrimitive K H).toLinearEquiv.injective
      (polynomialPrimitiveDifferentiation_injective K H e
        (firstLieCohomologyMk_injective K L V h))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqv.finrank_eq).mp hi⟩

end FirstComparison
end ExoticS4.ArcGroup.Unipotent

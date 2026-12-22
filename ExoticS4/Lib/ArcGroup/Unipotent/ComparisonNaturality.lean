module

public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamResolution
public import ExoticS4.Lib.ArcGroup.Reduction.CochainPullback
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Lie.Cohomology.Map

/-!
# Naturality of the finite polynomial Hopf cohomology comparison

For Step B of X Lemma 7.9 (lines 4830–4913), the standard and de Rham
resolutions pull back along coordinate bialgebra morphisms after
corestriction. The uniqueness of augmented resolution comparisons up
to homotopy gives naturality under coordinate bialgebra isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (restrictScalarsIntegerGrading)
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Unipotent

universe u

variable (k A B : Type u) [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
variable (φ : A →ₐc[k] B)

local notation "F" => ComoduleCat.corestrict φ.toCoalgHom
local notation "m" => TauCeti.KaehlerDeRham.map φ.toAlgHom

/-- Pullback of forms preserves the degree and is equivariant after corestriction. -/
def deRhamTermMap (n : ℕ) : (F).obj (deRhamTerm k A n) ⟶ deRhamTerm k B n where
  toLinearMap := ((m).toGradedAlgHom.toAlgHom.toLinearMap.comp (restrictScalarsIntegerGrading k A Ω[A⁄k] n).subtype).codRestrict
    (restrictScalarsIntegerGrading k B Ω[B⁄k] n) (fun x => (m).map_mem x.property)
  map_coact := by
    apply LinearMap.ext
    intro x
    change ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℤ)) at x
    apply subtype_rTensor_injective k B n
    let L := (m).toGradedAlgHom.toAlgHom.toLinearMap
    let Ls := (L.comp (restrictScalarsIntegerGrading k A Ω[A⁄k] n).subtype).codRestrict
      (restrictScalarsIntegerGrading k B Ω[B⁄k] n) (fun x => (m).map_mem x.property)
    change (restrictScalarsIntegerGrading k B Ω[B⁄k] n).subtype.rTensor B
      (TensorProduct.map Ls (LinearMap.id : B →ₗ[k] B)
        (TensorProduct.map (LinearMap.id : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] n) →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] n))
          φ.toCoalgHom.toLinearMap (deRhamGradingCoact k A n x))) =
      (restrictScalarsIntegerGrading k B Ω[B⁄k] n).subtype.rTensor B (deRhamGradingCoact k B n (Ls x))
    rw [subtype_rTensor_deRhamGradingCoact]
    calc
      _ = TensorProduct.map L φ.toCoalgHom.toLinearMap
          ((restrictScalarsIntegerGrading k A Ω[A⁄k] n).subtype.rTensor A (deRhamGradingCoact k A n x)) := by
        generalize deRhamGradingCoact k A n x = z
        induction z using TensorProduct.inductionOn with
        | tmul a c =>
          simp [Ls, LinearMap.rTensor_tmul]
          rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      _ = _ := by
        rw [subtype_rTensor_deRhamGradingCoact]
        exact deRhamCoactAlgHom_naturality k A φ x.val

/-- Pullback of forms is a chain map after corestriction. -/
def deRhamResolutionMap :
    ((F).mapHomologicalComplex (ComplexShape.up ℕ)).obj (deRhamResolutionComplex k A) ⟶
      deRhamResolutionComplex k B :=
  CochainComplex.ofHom (deRhamTermMap k A B φ) fun n => by
    rw [Functor.mapHomologicalComplex_obj_d, deRhamResolutionComplex_d,
      deRhamResolutionComplex_d]
    apply Comodule.Hom.ext
    intro x
    apply Subtype.ext
    exact ((m).map_d x.val).symm

attribute [local instance] Comodule.trivial

/-- Corestriction along a bialgebra map leaves the trivial comodule unchanged. -/
def corestrictTrivialIso : (F).obj (deRhamTrivial k A) ≅ deRhamTrivial k B :=
  ComoduleCat.isoOfLinearEquiv k B (LinearEquiv.refl k k) <| by
    apply LinearMap.ext
    intro c
    change k at c
    change TensorProduct.map (LinearMap.id : k →ₗ[k] k) (LinearMap.id : B →ₗ[k] B)
      (TensorProduct.map (LinearMap.id : k →ₗ[k] k) φ.toCoalgHom.toLinearMap (c ⊗ₜ[k] (1 : A))) =
      c ⊗ₜ[k] (1 : B)
    have hφ : φ.toCoalgHom.toLinearMap 1 = 1 := φ.map_one
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hφ]

/-- Pullback of forms respects the scalar augmentations. -/
theorem deRhamResolutionMap_scalar (c : k) :
    deRhamTermMap k A B φ 0 (((F).map (deRhamScalar k A)) c) =
      deRhamScalar k B c := by
  apply Subtype.ext
  exact AlgHom.commutes (m).toGradedAlgHom.toAlgHom c

section Equivalence

variable (e : A ≃ₐc[k] B)

local notation "E" => ComoduleCat.corestrict e.toBialgHom.toCoalgHom
local notation "G" => ComoduleCat.corestrict e.symm.toBialgHom.toCoalgHom

/-- Corestricting successively along a bialgebra isomorphism and its inverse
recovers the original coaction. -/
def corestrictCancelIso : (E) ⋙ (G) ≅ 𝟭 (ComoduleCat.{u, u, u} k A) :=
  NatIso.ofComponents (fun M =>
    ComoduleCat.isoOfLinearEquiv k A (LinearEquiv.refl k M) (by
      apply LinearMap.ext
      intro x
      let ρ := Comodule.coact (R := k) (C := A) (M := M)
      change TensorProduct.map (LinearMap.id : M →ₗ[k] M) (LinearMap.id : A →ₗ[k] A)
        (TensorProduct.map (LinearMap.id : M →ₗ[k] M) e.symm.toBialgHom.toCoalgHom.toLinearMap
          (TensorProduct.map (LinearMap.id : M →ₗ[k] M)
            e.toBialgHom.toCoalgHom.toLinearMap (ρ x))) =
        ρ x
      generalize ρ x = z
      induction z using TensorProduct.inductionOn with
      | tmul a c =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        exact congrArg (a ⊗ₜ[k] ·) (e.symm_apply_apply c)
      | add z w hz hw => simp only [map_add, hz, hw])) (by
    intro M N f
    apply Comodule.Hom.ext
    intro x
    rfl)

/-- Corestriction along a bialgebra isomorphism is an equivalence of comodule categories. -/
def corestrictBialgEquiv : ComoduleCat.{u, u, u} k A ≌ ComoduleCat.{u, u, u} k B :=
  CategoryTheory.Equivalence.mk (E) (G) (corestrictCancelIso k A B e).symm <|
    (corestrictCancelIso k B A e.symm)

/-- The scalar augmentation source is unchanged after corestriction. -/
def corestrictSingleTrivialIso :
    (((E).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((CochainComplex.single₀ (ComoduleCat.{u, u, u} k A)).obj (deRhamTrivial k A))) ≅
    (CochainComplex.single₀ (ComoduleCat.{u, u, u} k B)).obj (deRhamTrivial k B) :=
  ((HomologicalComplex.singleMapHomologicalComplex (E) (ComplexShape.up ℕ) 0).app
    (deRhamTrivial k A)).trans
    ((CochainComplex.single₀ _).mapIso (corestrictTrivialIso k A B e.toBialgHom))

instance : (F).Additive where
  map_add {X Y} f g := by
    apply Comodule.Hom.ext
    intro x
    rfl

/-- Transport an injective resolution of the constants along a bialgebra isomorphism. -/
def corestrictInjectiveResolution (I : InjectiveResolution (deRhamTrivial k A)) :
    InjectiveResolution (deRhamTrivial k B) where
  cocomplex := ((E).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := by
    let equivalence := corestrictBialgEquiv k A B e
    exact (equivalence.map_injective_iff _).mpr (I.injective n)
  ι := (corestrictSingleTrivialIso k A B e).inv ≫
    ((E).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    let : (E).IsEquivalence :=
      (corestrictBialgEquiv k A B e).isEquivalence_functor
    infer_instance

end Equivalence

section Standard

open Reduction Reduction.Standard Comodule.Cohomology

variable {K C D : Type} [Field K] [CommRing C] [HopfAlgebra K C] [CommRing D] [HopfAlgebra K D]
variable (f : C →ₐc[K] D)

local notation "F₀" => ComoduleCat.corestrict f.toCoalgHom
local notation "T" => trivialCochainsMap f

/-- Changing the coalgebra commutes with the cofree coaction on the last factor. -/
theorem cofreeCoact_map {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (g : U →ₗ[K] V) (z : U ⊗[K] C) :
    TensorProduct.map (TensorProduct.map g f.toLinearMap) f.toLinearMap
        (Comodule.cofreeCoact K C U z) =
      Comodule.cofreeCoact K D V (TensorProduct.map g f.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u c =>
    simp only [Comodule.cofreeCoact_tmul, TensorProduct.map_tmul]
    have hc := CoalgHomClass.map_comp_comul_apply f c
    change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul c) =
      Coalgebra.comul (f.toLinearMap c) at hc
    rw [← hc]
    generalize Coalgebra.comul (R := K) c = w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
    | add a b ha hb => simp only [TensorProduct.tmul_add, _root_.map_add, ha, hb]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Pullback along a bialgebra map commutes with the augmented cofree differential. -/
theorem augLinear_trivialCochainsMap (n : ℕ) :
    (T) (n + 1) ∘ₗ augLinear K C K n = augLinear K D K n ∘ₗ (T) n := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro c
    change TensorProduct.map (LinearMap.id : K →ₗ[K] K) f.toLinearMap (c ⊗ₜ[K] (1 : C)) =
      c ⊗ₜ[K] (1 : D)
    have hf : f.toLinearMap 1 = 1 := f.map_one
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hf]
  | succ n ih =>
    apply TensorProduct.ext'
    intro x c
    simp only [LinearMap.comp_apply, augLinear, LinearMap.add_apply, map_add, _root_.map_smul,
      LinearMap.smul_apply, LinearMap.rTensor_tmul]
    rw [trivialCochainsMap_succ_tmul f (n + 1), trivialCochainsMap_succ_tmul f n,
      LinearMap.rTensor_tmul]
    have h := LinearMap.congr_fun ih x
    change (T) (n + 1) (augLinear K C K n x) = augLinear K D K n ((T) n x) at h
    rw [h]
    congr 2
    exact cofreeCoact_map f ((T) n) (x ⊗ₜ[K] c)

/-- Pullback of a cofree resolution term after corestriction. -/
def cofreeResolutionTermMap (n : ℕ) :
    (F₀).obj (term K C K n) ⟶ term K D K n where
  toLinearMap := (T) (n + 1)
  map_coact := by
    apply LinearMap.ext
    intro x
    change TensorProduct.map ((T) (n + 1)) (LinearMap.id : D →ₗ[K] D)
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
        (Comodule.cofreeCoact K C (TauCeti.Comodule.hochschildCochains K C K n) x)) =
      Comodule.cofreeCoact K D (TauCeti.Comodule.hochschildCochains K D K n) ((T) (n + 1) x)
    have h := cofreeCoact_map f ((T) n) x
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    exact h

/-- Pullback of the standard augmented cofree resolution after corestriction. -/
def cofreeResolutionMap :
    ((F₀).mapHomologicalComplex (ComplexShape.up ℕ)).obj (complex K C K) ⟶ complex K D K :=
  CochainComplex.ofHom (cofreeResolutionTermMap f) (fun n => by
    rw [Functor.mapHomologicalComplex_obj_d, complex_d, complex_d]
    apply Comodule.Hom.ext
    intro x
    change (T) (n + 2) ((differential K C K n).toLinearMap x) =
      (differential K D K n).toLinearMap ((T) (n + 1) x)
    rw [differential_toLinearMap, differential_toLinearMap]
    exact LinearMap.congr_fun (augLinear_trivialCochainsMap f (n + 1)) x)

end Standard

section Comparison

variable (e : A ≃ₐc[k] B)

local notation "E" => ComoduleCat.corestrict e.toBialgHom.toCoalgHom
local notation "E♯" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℕ)

theorem corestrictSingleTrivialIso_inv_f_zero :
    (corestrictSingleTrivialIso k A B e).inv.f 0 =
      (corestrictTrivialIso k A B e.toBialgHom).inv := by
  change (((CochainComplex.single₀ _).map (corestrictTrivialIso k A B e.toBialgHom).inv) ≫
    ((HomologicalComplex.singleMapHomologicalComplex (E) (ComplexShape.up ℕ) 0).inv.app
      (deRhamTrivial k A))).f 0 = _
  rw [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp

/-- Two comparisons of augmented injective resolutions agree up to homotopy
after transport by a bialgebra equivalence. -/
def resolutionComparisonNaturality
    (I J : InjectiveResolution (deRhamTrivial k A))
    (I' J' : InjectiveResolution (deRhamTrivial k B))
    (s : (corestrictInjectiveResolution k A B e I).cocomplex ⟶ I'.cocomplex)
    (t : (corestrictInjectiveResolution k A B e J).cocomplex ⟶ J'.cocomplex)
    (hs : (corestrictInjectiveResolution k A B e I).ι ≫ s = I'.ι)
    (ht : (corestrictInjectiveResolution k A B e J).ι ≫ t = J'.ι) :
    Homotopy ((E♯).map (I.homotopyEquiv J).hom ≫ t)
      (s ≫ (I'.homotopyEquiv J').hom) := by
  have hmap : (corestrictInjectiveResolution k A B e I).ι ≫
      (E♯).map (I.homotopyEquiv J).hom =
      (corestrictInjectiveResolution k A B e J).ι := by
    dsimp only [corestrictInjectiveResolution]
    rw [Category.assoc, ← Functor.map_comp, InjectiveResolution.homotopyEquiv_hom_ι]
  refine InjectiveResolution.descHomotopy (𝟙 (deRhamTrivial k B))
    (I := corestrictInjectiveResolution k A B e I) (J := J') _ _ ?_ ?_
  · erw [← Category.assoc, hmap, ht, CategoryTheory.Functor.map_id, Category.id_comp]
  · erw [← Category.assoc, hs, InjectiveResolution.homotopyEquiv_hom_ι,
      CategoryTheory.Functor.map_id, Category.id_comp]

variable [CharZero k] {σ τ : Type u} [Finite σ] [Finite τ]
variable (pA : A ≃ₐ[k] MvPolynomial σ k) (pB : B ≃ₐ[k] MvPolynomial τ k)

omit [Finite σ] [Finite τ] in
/-- The transported de Rham resolution pulls back the scalar augmentation. -/
theorem deRhamResolutionMap_augmentation :
    (corestrictInjectiveResolution k A B e (deRhamInjectiveResolution k A pA)).ι ≫
      deRhamResolutionMap k A B e.toBialgHom =
    (deRhamInjectiveResolution k B pB).ι := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
    corestrictInjectiveResolution, corestrictSingleTrivialIso_inv_f_zero,
    Functor.mapHomologicalComplex_map_f, deRhamInjectiveResolution, deRhamAugmentation]
  apply Comodule.Hom.ext
  intro c
  exact deRhamResolutionMap_scalar k A B e.toBialgHom c

end Comparison

section CompareStandard

open Reduction.Standard

variable {K C D : Type} [Field K] [CommRing C] [HopfAlgebra K C] [CommRing D] [HopfAlgebra K D]
variable (e : C ≃ₐc[K] D)

/-- The transported standard resolution pulls back the scalar augmentation. -/
theorem cofreeResolutionMap_augmentation :
    (corestrictInjectiveResolution K C D e (injectiveResolution K C K)).ι ≫
      cofreeResolutionMap e.toBialgHom = (injectiveResolution K D K).ι := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
    corestrictInjectiveResolution, corestrictSingleTrivialIso_inv_f_zero,
    Functor.mapHomologicalComplex_map_f, Reduction.Standard.injectiveResolution,
    Reduction.Standard.augmentation]
  erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  apply Comodule.Hom.ext
  intro c
  change Reduction.trivialCochainsMap e.toBialgHom 1
    ((augmentationMap K C K).toLinearMap c) = (augmentationMap K D K).toLinearMap c
  rw [augmentationMap_toLinearMap, augmentationMap_toLinearMap]
  exact LinearMap.congr_fun (augLinear_trivialCochainsMap e.toBialgHom 0) c

end CompareStandard

section Fixed

open Reduction

/-- Corestriction along an injective bialgebra map preserves and reflects fixed vectors. -/
theorem mem_corestrict_fixed_iff (M : ComoduleCat.{u, u, u} k A)
    (hf : Function.Injective φ) (x : M) :
    (show (F).obj M from x) ∈ Comodule.fixedSubcomodule k B ((F).obj M) ↔
      x ∈ Comodule.fixedSubcomodule k A M := by
  rw [Comodule.mem_fixedSubcomodule, Comodule.mem_fixedSubcomodule]
  change TensorProduct.map (LinearMap.id : M →ₗ[k] M) φ.toLinearMap
      (Comodule.coact (R := k) (C := A) x) = x ⊗ₜ[k] (1 : B) ↔
    Comodule.coact (R := k) (C := A) x = x ⊗ₜ[k] (1 : A)
  rw [show x ⊗ₜ[k] (1 : B) = TensorProduct.map (LinearMap.id : M →ₗ[k] M) φ.toLinearMap
      (x ⊗ₜ[k] (1 : A)) by simp]
  exact (TensorProduct.map_injective_of_flat_flat _ _
    (fun _ _ h => h) hf).eq_iff

/-- Fixed vectors commute with corestriction along an injective bialgebra map. -/
def corestrictFixedIso (hf : Function.Injective φ) :
    fixedFunctor k A ≅ (F) ⋙ fixedFunctor k B :=
  NatIso.ofComponents (fun M =>
    let E : Comodule.fixedSubcomodule k A M ≃ₗ[k]
        Comodule.fixedSubcomodule k B ((F).obj M) :=
      { toFun := fun x => ⟨x.val, (mem_corestrict_fixed_iff k A B φ M hf x.val).2 x.property⟩
        invFun := fun x => ⟨x.val, (mem_corestrict_fixed_iff k A B φ M hf x.val).1 x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    E.toModuleIso) (by
    intro X Y g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
      CategoryTheory.Functor.comp_map]
    dsimp only [fixedFunctor]
    simp only [ModuleCat.hom_ofHom]
    erw [Comodule.Hom.fixedMap_apply, Comodule.Hom.fixedMap_apply]
    exact (ComoduleCat.corestrict_map_apply φ.toCoalgHom g x.val).symm)

local notation "A♯" => CategoryTheory.Functor.mapHomologicalComplex
  (fixedFunctor k A) (ComplexShape.up ℕ)
local notation "B♯" => CategoryTheory.Functor.mapHomologicalComplex
  (fixedFunctor k B) (ComplexShape.up ℕ)
local notation "F♯" => CategoryTheory.Functor.mapHomologicalComplex
  (F) (ComplexShape.up ℕ)

/-- Fixed vectors commute with corestriction termwise on complexes. -/
def corestrictFixedComplexIso (hf : Function.Injective φ) :
    (A♯) ≅ (F♯) ⋙ (B♯) :=
  (CategoryTheory.Functor.mapHomologicalComplexCompIso
    (corestrictFixedIso k A B φ hf).symm (ComplexShape.up ℕ)).symm

/-- A pullback of resolutions after corestriction induces a map on the fixed complexes. -/
def corestrictFixedComplexMap (hf : Function.Injective φ)
    {X : CochainComplex (ComoduleCat.{u, u, u} k A) ℕ}
    {Y : CochainComplex (ComoduleCat.{u, u, u} k B) ℕ}
    (s : (F♯).obj X ⟶ Y) : fixedComplex k A X ⟶ fixedComplex k B Y :=
  (corestrictFixedComplexIso k A B φ hf).hom.app X ≫ (B♯).map s

theorem corestrictFixedComplexMap_val (hf : Function.Injective φ)
    {X : CochainComplex (ComoduleCat.{u, u, u} k A) ℕ}
    {Y : CochainComplex (ComoduleCat.{u, u, u} k B) ℕ}
    (s : (F♯).obj X ⟶ Y) (n : ℕ) (x : (fixedComplex k A X).X n) :
    (((corestrictFixedComplexMap k A B φ hf s).f n) x :
      (fixedFunctor k B).obj (Y.X n)).val = s.f n x.val := by
  let y : Comodule.fixedSubcomodule k B ((F).obj (X.X n)) :=
    ⟨x.val, (mem_corestrict_fixed_iff k A B φ (X.X n) hf x.val).2 x.property⟩
  change (Comodule.Hom.fixedMap (s.f n) y).val = s.f n x.val
  exact Comodule.Hom.fixedMap_apply (s.f n) y

/-- Naturality of the fixed resolution comparison under bialgebra isomorphisms. -/
def fixedResolutionComparisonNaturality (e : A ≃ₐc[k] B)
    (I J : InjectiveResolution (deRhamTrivial k A))
    (I' J' : InjectiveResolution (deRhamTrivial k B))
    (s : (corestrictInjectiveResolution k A B e I).cocomplex ⟶ I'.cocomplex)
    (t : (corestrictInjectiveResolution k A B e J).cocomplex ⟶ J'.cocomplex)
    (hs : (corestrictInjectiveResolution k A B e I).ι ≫ s = I'.ι)
    (ht : (corestrictInjectiveResolution k A B e J).ι ≫ t = J'.ι) :
    Homotopy
      ((fixedResolutionHomotopyEquiv k A I J).hom ≫
        corestrictFixedComplexMap k A B e.toBialgHom e.injective t)
      (corestrictFixedComplexMap k A B e.toBialgHom e.injective s ≫
        (fixedResolutionHomotopyEquiv k B I' J').hom) := by
  let η := (corestrictFixedComplexIso k A B e.toBialgHom e.injective).hom
  have hn := η.naturality (I.homotopyEquiv J).hom
  have H := (fixedFunctor k B).mapHomotopy
    (resolutionComparisonNaturality k A B e I J I' J' s t hs ht)
  have H' := H.compLeft (η.app I.cocomplex)
  exact (Homotopy.ofEq (by
    change (A♯).map (I.homotopyEquiv J).hom ≫ η.app J.cocomplex ≫ _ = _
    erw [← Category.assoc, hn, Category.assoc, CategoryTheory.Functor.map_comp]
    rfl)).trans (H'.trans (Homotopy.ofEq (by
      change η.app I.cocomplex ≫ (B♯).map (s ≫ _) =
        (η.app I.cocomplex ≫ (B♯).map s) ≫ _
      erw [CategoryTheory.Functor.map_comp, Category.assoc]
      rfl)))

end Fixed

section Cohomology

open Reduction Reduction.Standard
open TauCeti.LieModule.Cohomology

variable {K C D : Type} [Field K] [CommRing C] [HopfAlgebra K C] [CommRing D] [HopfAlgebra K D]
variable (e : C ≃ₐc[K] D)

local notation "f" => e.toBialgHom
local notation "std" => Reduction.Standard.complex

/-- Pullback on the absolute CE complexes of intrinsic tangent Lie algebras. -/
def tangentCEPullback :
    cochainComplex K (TangentLie K C) (TangentScalarModule K C) ⟶
      cochainComplex K (TangentLie K D) (TangentScalarModule K D) :=
  cochainComplexMap
    ((TrivialLieModule.equiv K (TangentLie K D) K).symm.toLinearMap ∘ₗ
      (TrivialLieModule.equiv K (TangentLie K C) K).toLinearMap)
    (derivationCompLieHom (B := K) (f)) (fun _ _ => rfl)

local notation "st" => corestrictFixedComplexMap K C D (f) e.injective (cofreeResolutionMap (f))
local notation "dt" => corestrictFixedComplexMap K C D (f) e.injective
  (deRhamResolutionMap K C D (f))
/-- The comparison from fixed de Rham terms to tangent CE cochains. -/
def fixedDeRhamToCE (H : Type) [CommRing H] [HopfAlgebra K H] :
    fixedComplex K H (deRhamResolutionComplex K H) ⟶
      cochainComplex K (TangentLie K H) (TangentScalarModule K H) :=
  (deRhamFixedIso K H).inv ≫ invariantFormsToCECochainMap K H

local notation "mCE" H => fixedDeRhamToCE (K := K) H

/-- On the fixed cofree complex the pullback is the actual Hochschild cochain map. -/
theorem cofreeFixedResolutionMap_eq :
    (fixedComplexIso K C K).hom ≫ trivialCochainComplexMap (f) =
      (st) ≫ (fixedComplexIso K D K).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z := Comodule.cofreeCounit K C (Comodule.hochschildCochains K C K n) x.val
  have hz : z ⊗ₜ[K] (1 : C) = x.val :=
    congrArg Subtype.val ((fixedTermEquiv K C K n).left_inv x)
  have hC : (fixedComplexIso K C K).hom.f n =
      (fixedTermEquiv K C K n).toModuleIso.hom := by cases n <;> rfl
  have hD : (fixedComplexIso K D K).hom.f n =
      (fixedTermEquiv K D K n).toModuleIso.hom := by cases n <;> rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hC, hD]
  let y := ((st).f n) x
  have hy : y.val = trivialCochainsMap (f) (n + 1) x.val :=
    corestrictFixedComplexMap_val K C D (f) e.injective (cofreeResolutionMap (f)) n x
  change trivialCochainsMap (f) n (fixedTermEquiv K C K n x) = fixedTermEquiv K D K n y
  erw [fixedTermEquiv_apply K C K n x, fixedTermEquiv_apply K D K n y, hy]
  change trivialCochainsMap (f) n z =
    Comodule.cofreeCounit K D (Comodule.hochschildCochains K D K n)
      (trivialCochainsMap (f) (n + 1) x.val)
  rw [← hz, trivialCochainsMap_succ_tmul, map_one]
  simp

/-- On fixed de Rham forms the pullback induces the intrinsic tangent CE pullback. -/
theorem deRhamFixedResolutionMap_toCE :
    (mCE C) ≫ tangentCEPullback e = (dt) ≫ (mCE D) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let ω := (deRhamFixedTermEquiv K C n).symm x
  let z := ((dt).f n) x
  have hω : (deRhamFixedTermEquiv K D n).symm z = invariantFormsMap K C (f) n ω := by
    apply Subtype.ext
    change z.val.val = _
    dsimp only [z]
    erw [corestrictFixedComplexMap_val]
    rfl
  change ((tangentCEPullback e).f n) (invariantFormToCE K C n ω) =
    invariantFormToCE K D n ((deRhamFixedTermEquiv K D n).symm z)
  erw [hω]
  unfold tangentCEPullback
  erw [cochainComplexMap_f]
  let coeff :=
    (TrivialLieModule.equiv K (TangentLie K D) K).symm.toLinearMap ∘ₗ
      (TrivialLieModule.equiv K (TangentLie K C) K).toLinearMap
  change cochainMap coeff (derivationCompLieHom (B := K) (f)) n (invariantFormToCE K C n ω) = _
  apply AlternatingMap.ext
  intro v
  rw [cochainMap_apply]
  exact DFunLike.congr_fun (invariantFormToCE_map K C (f) n ω).symm v

variable [CharZero K] {σ τ : Type} [Finite σ] [Finite τ]
variable (pC : C ≃ₐ[K] MvPolynomial σ K) (pD : D ≃ₐ[K] MvPolynomial τ K)

theorem polynomialHopfCochainHomotopyEquiv_hom_factored
    {H : Type} [CommRing H] [HopfAlgebra K H] {ι : Type} [Finite ι]
    (pH : H ≃ₐ[K] MvPolynomial ι K) :
    (polynomialHopfCochainHomotopyEquiv K H pH).hom =
      (fixedComplexIso K H K).inv ≫
        (fixedResolutionHomotopyEquiv K H (Reduction.Standard.injectiveResolution K H K)
          (deRhamInjectiveResolution K H pH)).hom ≫ (mCE H) := by
  simp [polynomialHopfCochainHomotopyEquiv, fixedResolutionHochschildHomotopyEquiv,
    fixedResolutionHomotopyEquiv]
  rfl

/-- The absolute rational/CE comparison is natural up to homotopy under
isomorphisms of the coordinate Hopf algebras. -/
def polynomialHopfCochainHomotopyEquivNaturality :
    Homotopy
      (trivialCochainComplexMap (f) ≫ (polynomialHopfCochainHomotopyEquiv K D pD).hom)
      ((polynomialHopfCochainHomotopyEquiv K C pC).hom ≫ tangentCEPullback e) := by
  let I := Reduction.Standard.injectiveResolution K C K
  let I' := Reduction.Standard.injectiveResolution K D K
  let J := deRhamInjectiveResolution K C pC
  let J' := deRhamInjectiveResolution K D pD
  let hC := (fixedResolutionHomotopyEquiv K C I J).hom
  let hD := (fixedResolutionHomotopyEquiv K D I' J').hom
  have H := fixedResolutionComparisonNaturality K C D e I J I' J'
    (cofreeResolutionMap (f)) (deRhamResolutionMap K C D (f))
    (cofreeResolutionMap_augmentation e) (deRhamResolutionMap_augmentation K C D e pC pD)
  have hs : trivialCochainComplexMap (f) ≫ (fixedComplexIso K D K).inv =
    (fixedComplexIso K C K).inv ≫ (st) := by
    calc
      _ = (fixedComplexIso K C K).inv ≫
          ((fixedComplexIso K C K).hom ≫ trivialCochainComplexMap (f)) ≫
            (fixedComplexIso K D K).inv := by simp
      _ = _ := by rw [cofreeFixedResolutionMap_eq]; simp
  have hc : (polynomialHopfCochainHomotopyEquiv K C pC).hom =
      (fixedComplexIso K C K).inv ≫ hC ≫ (mCE C) :=
    polynomialHopfCochainHomotopyEquiv_hom_factored pC
  have hd : (polynomialHopfCochainHomotopyEquiv K D pD).hom =
      (fixedComplexIso K D K).inv ≫ hD ≫ (mCE D) :=
    polynomialHopfCochainHomotopyEquiv_hom_factored pD
  have H' := (H.symm.compLeft (fixedComplexIso K C K).inv).compRight (mCE D)
  refine (Homotopy.ofEq ?_).trans (H'.trans (Homotopy.ofEq ?_))
  · erw [hd, ← Category.assoc _ _ (hD ≫ (mCE D)), hs]
    erw [Category.assoc, Category.assoc]
  · rw [hc]
    erw [Category.assoc, Category.assoc, Category.assoc]
    change (fixedComplexIso K C K).inv ≫ hC ≫ ((dt) ≫ (mCE D)) =
      (fixedComplexIso K C K).inv ≫ hC ≫ ((mCE C) ≫ tangentCEPullback e)
    erw [deRhamFixedResolutionMap_toCE]
    rfl

/-- Naturality of rational and Lie algebra cohomology comparison under Hopf algebra
isomorphisms in every degree. -/
theorem polynomialHopfCohomologyCEIso_natural (n : ℕ) :
    HomologicalComplex.homologyMap (trivialCochainComplexMap (f)) n ≫
      (polynomialHopfCohomologyCEIso K D pD n).hom =
    (polynomialHopfCohomologyCEIso K C pC n).hom ≫
      HomologicalComplex.homologyMap (tangentCEPullback e) n := by
  change HomologicalComplex.homologyMap _ n ≫
      HomologicalComplex.homologyMap (polynomialHopfCochainHomotopyEquiv K D pD).hom n =
    HomologicalComplex.homologyMap (polynomialHopfCochainHomotopyEquiv K C pC).hom n ≫
      HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact (polynomialHopfCochainHomotopyEquivNaturality e pC pD).homologyMap_eq n

end Cohomology

end ExoticS4.ArcGroup.Unipotent

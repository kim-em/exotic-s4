/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import Mathlib.Tactic.Module

/-!
# The standard cofree resolution and its fixed complex

For the algebraic route to X Lemma 7.9 (lines 4830–4913), this file constructs
the standard cofree injective resolution of an arbitrary rational comodule over a
field, and identifies its fixed complex (including the differential) with the
actual Hochschild cochains `Comodule.Cohomology.cochainComplex` used by
`ArcGroup.rationalCohomology`.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]
  (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]

attribute [local instance] Comodule.cofree

/-- Underlying linear maps of the augmented cofree resolution: degree zero is the
coaction `M → M ⊗ H`, and higher degrees alternate tensoring with `H` and the
cofree coaction. Because `Cohomology.cochains k H M (n + 1)` is definitionally
`Cohomology.cochains k H M n ⊗[k] H`, both summands have the same target. -/
def augLinear : (n : ℕ) →
    Comodule.Cohomology.cochains k H M n →ₗ[k] Comodule.Cohomology.cochains k H M (n + 1)
  | 0 => Comodule.coact (R := k) (C := H) (M := M)
  | n + 1 => (augLinear n).rTensor H +
      (-1 : k) ^ (n + 1) • Comodule.cofreeCoact k H (Comodule.Cohomology.cochains k H M n)

/-- Terms of the unaugmented standard cofree resolution: `Cⁿ(H, M) ⊗ H`. -/
@[implicit_reducible] def term (n : ℕ) : ComoduleCat.{u, u, u} k H :=
  ComoduleCat.cofree k H (Comodule.Cohomology.cochains k H M n)

/-- Every vector space over a field is injective in `ModuleCat k`. -/
lemma moduleCat_injective (N : ModuleCat.{u} k) : Injective N where
  factors {X Y} g f hf := by
    obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom r ≫ g, ?_⟩
    have hfr : f ≫ ModuleCat.ofHom r = 𝟙 X := ModuleCat.hom_ext hr
    rw [← Category.assoc, hfr, Category.id_comp]

/-- Every term of the standard cofree resolution over a field is injective. -/
instance term_injective (n : ℕ) : Injective (term k H M n) :=
  letI := moduleCat_injective k (Comodule.Cohomology.cochains k H M n)
  Injective.injective_of_adjoint (ComoduleCat.cofreeAdjunction.{u, u, u} k H)
    (Comodule.Cohomology.cochains k H M n)

/-- Equivariant augmentation `M ⟶ M ⊗ H` of the standard cofree resolution. -/
def augmentationMap : ComoduleCat.of k H M ⟶ term k H M 0 :=
  Comodule.Hom.cofreeUnit M

/-- Equivariant differentials `Cⁿ(H, M) ⊗ H ⟶ Cⁿ⁺¹(H, M) ⊗ H` of the standard
cofree resolution. -/
def differential (n : ℕ) : term k H M n ⟶ term k H M (n + 1) :=
  Comodule.Hom.cofreeMap (augLinear k H M n) +
    (-1 : k) ^ (n + 1) •
      Comodule.Hom.cofreeUnit (Comodule.Cohomology.cochains k H M n ⊗[k] H)

/-- Underlying linear map of the cofree augmentation. -/
@[simp]
theorem augmentationMap_toLinearMap :
    (augmentationMap k H M : Comodule.Hom k H (ComoduleCat.of k H M) (term k H M 0)).toLinearMap =
      augLinear k H M 0 :=
  rfl

/-- Underlying linear map of the standard cofree differential. -/
@[simp]
theorem differential_toLinearMap (n : ℕ) :
    (differential k H M n : Comodule.Hom k H (term k H M n) (term k H M (n + 1))).toLinearMap =
      augLinear k H M (n + 1) := by
  ext x
  rfl

/-- Applying the counit projection to the augmentation recovers the identity on `M`. -/
theorem cofreeCounit_comp_augLinear_zero :
    Comodule.cofreeCounit k H M ∘ₗ augLinear k H M 0 = LinearMap.id := by
  simpa only [augLinear, Comodule.Hom.cofreeLift_toLinearMap, LinearMap.rTensor_id,
    LinearMap.id_comp] using
    (Comodule.Hom.cofreeCounit_comp_cofreeLift (R := k) (C := H)
      (g := (LinearMap.id : M →ₗ[k] M)))

/-- Counit projections form a contracting homotopy for `augLinear`. -/
theorem cofreeCounit_comp_augLinear_succ (n : ℕ) :
    Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M (n + 1)) ∘ₗ
        augLinear k H M (n + 1) =
      augLinear k H M n ∘ₗ Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n) +
        (-1 : k) ^ (n + 1) • LinearMap.id := by
  have hcounit :
      Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n ⊗[k] H) ∘ₗ
        Comodule.cofreeCoact k H (Comodule.Cohomology.cochains k H M n) = LinearMap.id := by
    simpa only [Comodule.Hom.cofreeLift_toLinearMap, LinearMap.rTensor_id, LinearMap.id_comp,
      Comodule.cofree_coact, ← Comodule.cofreeCoact_def] using
      (Comodule.Hom.cofreeCounit_comp_cofreeLift (R := k) (C := H)
        (g := (LinearMap.id : Comodule.Cohomology.cochains k H M n ⊗[k] H →ₗ[k]
          Comodule.Cohomology.cochains k H M n ⊗[k] H)))
  dsimp only [augLinear]
  rw [LinearMap.comp_add, LinearMap.comp_smul, Comodule.cofreeCounit_comp_rTensor]
  congr 2

/-- Successive maps of the augmented cofree resolution compose to zero. -/
theorem augLinear_comp_augLinear (n : ℕ) :
    augLinear k H M (n + 1) ∘ₗ augLinear k H M n = 0 := by
  induction n with
  | zero =>
    let compHom : Comodule.Hom k H M (Comodule.Cohomology.cochains k H M 1 ⊗[k] H) :=
      (differential k H M 0 : Comodule.Hom k H _ _).comp (augmentationMap k H M)
    have hlin : compHom.toLinearMap = augLinear k H M 1 ∘ₗ augLinear k H M 0 := by
      rw [Comodule.Hom.comp_toLinearMap, differential_toLinearMap, augmentationMap_toLinearMap]
    have hhom : compHom = 0 := by
      rw [Comodule.Hom.eq_zero_iff_counit, hlin, ← LinearMap.comp_assoc,
        cofreeCounit_comp_augLinear_succ, LinearMap.add_comp, LinearMap.comp_assoc,
        cofreeCounit_comp_augLinear_zero, pow_one, neg_one_smul, LinearMap.neg_comp,
        LinearMap.id_comp, LinearMap.comp_id, add_neg_cancel]
    exact hlin.symm.trans (congrArg Comodule.Hom.toLinearMap hhom)
  | succ n ih =>
    let compHom : Comodule.Hom k H (term k H M n)
        (Comodule.Cohomology.cochains k H M (n + 2) ⊗[k] H) :=
      (differential k H M (n + 1) : Comodule.Hom k H _ _).comp (differential k H M n)
    have hlin : compHom.toLinearMap = augLinear k H M (n + 2) ∘ₗ augLinear k H M (n + 1) := by
      rw [Comodule.Hom.comp_toLinearMap, differential_toLinearMap, differential_toLinearMap]
    have hhom : compHom = 0 := by
      rw [Comodule.Hom.eq_zero_iff_counit, hlin, ← LinearMap.comp_assoc,
        cofreeCounit_comp_augLinear_succ, LinearMap.add_comp, LinearMap.comp_assoc,
        cofreeCounit_comp_augLinear_succ, LinearMap.comp_add,
        ← LinearMap.comp_assoc, ih, LinearMap.zero_comp, zero_add,
        LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp,
        pow_succ (-1 : k) (n + 1)]
      module
    exact hlin.symm.trans (congrArg Comodule.Hom.toLinearMap hhom)

/-- Exactness of the underlying linear augmented sequence in every positive degree. -/
theorem exact_augLinear (n : ℕ) :
    Function.Exact (augLinear k H M n) (augLinear k H M (n + 1)) := by
  refine LinearMap.exact_of_comp_of_mem_range (augLinear_comp_augLinear k H M n) fun y hy => ?_
  refine ⟨(-1 : k) ^ n •
    Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n) y, ?_⟩
  have h := LinearMap.congr_fun (cofreeCounit_comp_augLinear_succ k H M n) y
  simp only [LinearMap.comp_apply, hy, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  rw [map_smul]
  have hpow : (-1 : k) ^ n * (-1 : k) ^ (n + 1) = -1 := by
    rw [pow_succ (-1 : k) n, ← mul_assoc, ← sq, ← pow_mul, mul_comm n 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hmul := congrArg ((-1 : k) ^ n • ·) h.symm
  simp only [smul_add, smul_zero, smul_smul, hpow, neg_one_smul, ← sub_eq_add_neg] at hmul
  exact eq_of_sub_eq_zero hmul

/-- Two successive differentials of the standard cofree resolution compose to zero. -/
theorem differential_comp (n : ℕ) :
    differential k H M n ≫ differential k H M (n + 1) = 0 := by
  apply Comodule.Hom.toLinearMap_injective
  change ((differential k H M (n + 1) : Comodule.Hom k H _ _).comp
    (differential k H M n)).toLinearMap = 0
  rw [Comodule.Hom.comp_toLinearMap, differential_toLinearMap, differential_toLinearMap]
  exact augLinear_comp_augLinear k H M (n + 1)

/-- The augmentation is annihilated by the zeroth differential. -/
theorem augmentation_comp_differential :
    augmentationMap k H M ≫ differential k H M 0 = 0 := by
  apply Comodule.Hom.toLinearMap_injective
  change ((differential k H M 0 : Comodule.Hom k H _ _).comp
    (augmentationMap k H M)).toLinearMap = 0
  rw [Comodule.Hom.comp_toLinearMap, differential_toLinearMap, augmentationMap_toLinearMap]
  exact augLinear_comp_augLinear k H M 0

/-- The unaugmented standard cofree cochain complex in `ComoduleCat k H`. -/
def complex : CochainComplex (ComoduleCat.{u, u, u} k H) ℕ :=
  CochainComplex.of (term k H M) (differential k H M) (differential_comp k H M)

/-- Adjacent differentials of the standard cofree complex. -/
@[simp]
theorem complex_d (n : ℕ) :
    (complex k H M).d n (n + 1) = differential k H M n :=
  CochainComplex.of_d _ _ n

/-- Equivariant augmentation from `M[0]` into the standard cofree complex. -/
def augmentation :
    (CochainComplex.single₀ (ComoduleCat.{u, u, u} k H)).obj (ComoduleCat.of k H M) ⟶
      complex k H M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨augmentationMap k H M, by
      change augmentationMap k H M ≫ (complex k H M).d 0 1 = 0
      rw [complex_d]
      exact augmentation_comp_differential k H M⟩

/-- The cofree augmentation is a monomorphism in `ComoduleCat k H`. -/
instance augmentationMap_mono : Mono (augmentationMap k H M) := by
  apply ConcreteCategory.mono_of_injective
  change Function.Injective (augLinear k H M 0)
  intro x y h
  have hc := LinearMap.congr_fun (cofreeCounit_comp_augLinear_zero k H M)
  have hx := hc x
  have hy := hc y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  exact hx.symm.trans ((congrArg (Comodule.cofreeCounit k H M) h).trans hy)

/-- Exactness of the standard cofree resolution at degree zero. -/
theorem exact_augmentation :
    (ShortComplex.mk (augmentationMap k H M) ((complex k H M).d 0 1)
      (by
        change augmentationMap k H M ≫ (complex k H M).d 0 1 = 0
        rw [complex_d]
        exact augmentation_comp_differential k H M)).Exact := by
  rw [ShortComplex.comoduleCat_exact_iff_function_exact]
  change Function.Exact (augmentationMap k H M) ((complex k H M).d 0 1)
  rw [complex_d]
  change Function.Exact (augmentationMap k H M : Comodule.Hom k H _ _).toLinearMap
    (differential k H M 0 : Comodule.Hom k H _ _).toLinearMap
  rw [augmentationMap_toLinearMap, differential_toLinearMap]
  exact exact_augLinear k H M 0

/-- Exactness of the standard cofree resolution in all positive degrees. -/
theorem exactAt_succ (n : ℕ) : (complex k H M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.comoduleCat_exact_iff_function_exact]
  change Function.Exact ((complex k H M).d n (n + 1)) ((complex k H M).d (n + 1) (n + 2))
  rw [complex_d, complex_d]
  change Function.Exact (differential k H M n : Comodule.Hom k H _ _).toLinearMap
    (differential k H M (n + 1) : Comodule.Hom k H _ _).toLinearMap
  rw [differential_toLinearMap, differential_toLinearMap]
  exact exact_augLinear k H M (n + 1)

/-- The cofree augmentation is a quasi-isomorphism in `ComoduleCat k H`. -/
instance augmentation_quasiIso : QuasiIso (augmentation k H M) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · change (ShortComplex.mk (augmentationMap k H M) ((complex k H M).d 0 1) _).Exact ∧
        Mono (augmentationMap k H M)
      exact ⟨exact_augmentation k H M, inferInstance⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact exactAt_succ k H M n
    · exact CochainComplex.exactAt_succ_single_obj _ _

/-- The standard cofree resolution packaged as a genuine `InjectiveResolution` in
`ComoduleCat k H`. -/
def injectiveResolution : InjectiveResolution (ComoduleCat.of k H M) where
  cocomplex := complex k H M
  injective := term_injective k H M
  ι := augmentation k H M

/-- The Hochschild differential differs from `augLinear` only by the final
unit-appending coface `(-1)^(n+1) • (· ⊗ 1)`. -/
theorem d_eq_augLinear_add (n : ℕ) :
    Comodule.Cohomology.d k H M n =
      augLinear k H M n +
        (-1 : k) ^ (n + 1) •
          (TensorProduct.mk k (Comodule.Cohomology.cochains k H M n) H).flip 1 := by
  induction n with
  | zero =>
    rw [Comodule.Cohomology.d_zero, augLinear, pow_one, neg_one_smul, sub_eq_add_neg]
  | succ n ih =>
    refine TensorProduct.ext' fun x h => ?_
    have hd := Comodule.Cohomology.d_succ_tmul k H M n x h
    rw [ih] at hd
    rw [hd]
    dsimp only [augLinear]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul,
      LinearMap.flip_apply, TensorProduct.mk_apply, Comodule.cofreeCoact_tmul,
      TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_sub,
      pow_succ (-1 : k) (n + 1), mul_neg_one, neg_smul, LinearMap.neg_apply]
    abel

/-- Evaluating `augLinear (n + 1)` on a fixed vector `x ⊗ 1` produces `(d n x) ⊗ 1`. -/
theorem augLinear_succ_tmul_one (n : ℕ) (x : Comodule.Cohomology.cochains k H M n) :
    augLinear k H M (n + 1) (x ⊗ₜ[k] (1 : H)) =
      Comodule.Cohomology.d k H M n x ⊗ₜ[k] (1 : H) := by
  rw [d_eq_augLinear_add]
  simp only [augLinear, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul,
    LinearMap.flip_apply, TensorProduct.mk_apply, Comodule.cofreeCoact_tmul,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.assoc_symm_tmul,
    TensorProduct.add_tmul, TensorProduct.smul_tmul']

/-- Explicit linear equivalence between fixed vectors of `term k H M n` (using
its `ComoduleCat` carrier structure) and `Cohomology.cochains k H M n`. -/
def fixedTermEquiv (n : ℕ) :
    Comodule.fixedSubcomodule k H (term k H M n) ≃ₗ[k]
      Comodule.Cohomology.cochains k H M n where
  toFun z := Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n) z.val
  map_add' z₁ z₂ := map_add (Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n))
    (z₁.val : Comodule.Cohomology.cochains k H M n ⊗[k] H)
    (z₂.val : Comodule.Cohomology.cochains k H M n ⊗[k] H)
  map_smul' r z := map_smul (Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n))
    r (z.val : Comodule.Cohomology.cochains k H M n ⊗[k] H)
  invFun x := ⟨x ⊗ₜ[k] (1 : H), by
    rw [Comodule.mem_fixedSubcomodule]
    change Comodule.cofreeCoact k H (Comodule.Cohomology.cochains k H M n) (x ⊗ₜ[k] (1 : H)) =
      (x ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)
    rw [Comodule.cofreeCoact_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.assoc_symm_tmul]⟩
  left_inv z := Subtype.ext <| by
    let zv : Comodule.Cohomology.cochains k H M n ⊗[k] H := z.val
    have hz : zv ∈ Comodule.fixedSubcomodule k H
        (Comodule.Cohomology.cochains k H M n ⊗[k] H) := by
      rw [Comodule.mem_fixedSubcomodule]
      exact Comodule.mem_fixedSubcomodule.mp z.property
    simpa only [zv, Comodule.cofreeCounit_def, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using
        (Comodule.mem_fixedSubcomodule_cofree_iff zv).mp hz
  right_inv x := by simp

omit [Comodule k H M] in
/-- Evaluation of `fixedTermEquiv` by `cofreeCounit`. -/
@[simp]
theorem fixedTermEquiv_apply (n : ℕ) (z : Comodule.fixedSubcomodule k H (term k H M n)) :
    fixedTermEquiv k H M n z =
      Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n) z.val :=
  rfl

/-- Degreewise module isomorphism between the fixed vectors of `term k H M n` and
the Hochschild cochain object `(cochainComplex k H M).X n`. -/
def fixedTermIso : (n : ℕ) →
    (fixedComplex k H (complex k H M)).X n ≅ (Comodule.Cohomology.cochainComplex k H M).X n
  | 0 => (fixedTermEquiv k H M 0).toModuleIso
  | n + 1 => (fixedTermEquiv k H M (n + 1)).toModuleIso

/-- The fixed complex of the standard cofree resolution is isomorphic (with its
differential) to the actual Hochschild complex `Comodule.Cohomology.cochainComplex`. -/
def fixedComplexIso :
    fixedComplex k H (complex k H M) ≅ Comodule.Cohomology.cochainComplex k H M :=
  HomologicalComplex.Hom.isoOfComponents (fixedTermIso k H M)
    (by
      rintro n _ rfl
      dsimp only [fixedComplex, Functor.mapHomologicalComplex_obj_d, fixedFunctor]
      rw [complex_d, Comodule.Cohomology.cochainComplex_d_succ]
      have hcomm :
          (fixedTermEquiv k H M n).toModuleIso.hom ≫
            ModuleCat.ofHom (Comodule.Cohomology.d k H M n) =
          ModuleCat.ofHom ((differential k H M n : Comodule.Hom k H _ _).fixedMap) ≫
            (fixedTermEquiv k H M (n + 1)).toModuleIso.hom := by
        apply ModuleCat.hom_ext
        ext z
        have hz : Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n) z.val ⊗ₜ[k]
            (1 : H) = z.val :=
          congrArg Subtype.val ((fixedTermEquiv k H M n).left_inv z)
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearEquiv.toModuleIso_hom,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fixedTermEquiv_apply]
        rw [fixedTermEquiv_apply, Comodule.Hom.fixedMap_apply]
        change Comodule.Cohomology.d k H M n
            (Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M n) z.val) =
          Comodule.cofreeCounit k H (Comodule.Cohomology.cochains k H M (n + 1))
            ((differential k H M n : Comodule.Hom k H _ _).toLinearMap z.val)
        rw [differential_toLinearMap, ← hz, augLinear_succ_tmul_one]
        simp
      cases n with
      | zero => exact hcomm
      | succ n => exact hcomm)

/-- Any genuine injective resolution of `M` has fixed complex homotopy equivalent
to the actual Hochschild complex `Comodule.Cohomology.cochainComplex k H M`. -/
def fixedResolutionHochschildHomotopyEquiv (I : InjectiveResolution (ComoduleCat.of k H M)) :
    HomotopyEquiv (fixedComplex k H I.cocomplex) (Comodule.Cohomology.cochainComplex k H M) :=
  (fixedResolutionHomotopyEquiv k H I (injectiveResolution k H M)).trans
    (HomotopyEquiv.ofIso (fixedComplexIso k H M))

section HomotopyToHomology

variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex C ℕ}

/-- Homology isomorphism induced in degree `n` by a homotopy equivalence of cochain complexes. -/
def homologyIsoOfHomotopyEquiv (e : HomotopyEquiv K L) (n : ℕ) :
    K.homology n ≅ L.homology n where
  hom := HomologicalComplex.homologyMap e.hom n
  inv := HomologicalComplex.homologyMap e.inv n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, e.homotopyHomInvId.homologyMap_eq,
      HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, e.homotopyInvHomId.homologyMap_eq,
      HomologicalComplex.homologyMap_id]

/-- Forward chain map of a homotopy equivalence is a quasi-isomorphism. -/
theorem quasiIso_of_homotopyEquiv (e : HomotopyEquiv K L) : QuasiIso e.hom :=
  ⟨fun n => by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (homologyIsoOfHomotopyEquiv e n).isIso_hom⟩

end HomotopyToHomology

end ExoticS4.ArcGroup.Reduction.Standard

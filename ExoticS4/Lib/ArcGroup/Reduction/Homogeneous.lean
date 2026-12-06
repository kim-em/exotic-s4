/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.LinearlyReductive
public import ExoticS4.Lib.ArcGroup.Reduction.Fixed
public import ExoticS4.Lib.ArcGroup.Reduction.Standard
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.RingTheory.Flat.Amitsur.Complex
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Equivariant homogeneous resolution

For the alternative characteristic-zero route to X Lemma 7.9 (lines 4830–4913),
functions on powers of a homogeneous space form an augmented Amitsur complex.
This file constructs that complex with its diagonal comodule structure. The
augmentation is equivariant, whereas an evaluation used to contract the underlying
complex need not be equivariant. Exactness is proved in the comodule category.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction.Homogeneous

universe u

variable (k : Type u) [Field k] (H A : Type u)
  [Ring H] [Bialgebra k H] [Ring A] [Algebra k A] [Comodule k H A]
  (hOne : Comodule.coact (R := k) (C := H) (1 : A) = 1 ⊗ₜ[k] (1 : H))

attribute [local instance] Comodule.tensor

variable {k H A} in
/-- Inserting the invariant unit is an equivariant map for every coefficient. -/
def insertUnit (N : Type u) [AddCommGroup N] [Module k N] [Comodule k H N] :
    Comodule.Hom k H N (A ⊗[k] N) where
  toLinearMap := TensorProduct.mk k A N 1
  map_coact := by
    ext x
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, Comodule.tensor_coact,
      Comodule.tensorCoact_tmul, hOne]
    generalize Comodule.coact (R := k) (C := H) x = z
    induction z with
    | tmul n h => simp [Comodule.tensorCombine_tmul_tmul]
    | add z w hz hw => simp [TensorProduct.tmul_add, hz, hw]

attribute [local instance] Comodule.trivial

/-- The diagonal coaction on functions on `n + 1` copies of the homogeneous space.
The final scalar tensor factor retains the existing Amitsur coordinates. -/
@[implicit_reducible] def termCoaction : (n : ℕ) → Comodule k H (Amitsur.cochain (R := k) A k n)
  | 0 => Comodule.tensor k H A k
  | n + 1 => letI := termCoaction n; Comodule.tensor k H A (Amitsur.cochain (R := k) A k n)

attribute [local instance] termCoaction

/-- The homogeneous resolution terms, in the category of rational comodules. -/
@[implicit_reducible] def term (n : ℕ) : ComoduleCat.{u, u, u} k H :=
  ComoduleCat.of k H (Amitsur.cochain (R := k) A k n)

/-- Alternating unit insertion, as an equivariant morphism. -/
def differential : (n : ℕ) → Comodule.Hom k H
    (Amitsur.cochain (R := k) A k n) (Amitsur.cochain (R := k) A k (n + 1))
  | 0 => insertUnit hOne (Amitsur.cochain (R := k) A k 0) + (-1 : k) •
      Comodule.Hom.tensorMap (Comodule.Hom.id k H A) (insertUnit hOne k)
  | n + 1 => insertUnit hOne (Amitsur.cochain (R := k) A k (n + 1)) + (-1 : k) •
      Comodule.Hom.tensorMap (Comodule.Hom.id k H A) (differential n)

/-- Forgetting equivariance gives precisely the Amitsur differential. -/
theorem differential_toLinearMap (n : ℕ) :
    (differential k H A hOne n).toLinearMap = Amitsur.differential (R := k) A k n := by
  induction n with
  | zero =>
    refine TensorProduct.ext' fun a r => ?_
    simp only [differential, Comodule.Hom.add_toLinearMap, Comodule.Hom.smul_toLinearMap,
      Comodule.Hom.tensorMap_toLinearMap, Comodule.Hom.id_toLinearMap, insertUnit,
      LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      TensorProduct.mk_apply, LinearMap.id_apply]
    simp [Amitsur.differential_zero, Amitsur.d₀_tmul, sub_eq_add_neg]
  | succ n ih =>
    refine TensorProduct.ext' fun a x => ?_
    simp only [differential, Comodule.Hom.add_toLinearMap, Comodule.Hom.smul_toLinearMap,
      Comodule.Hom.tensorMap_toLinearMap, Comodule.Hom.id_toLinearMap, insertUnit,
      LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      TensorProduct.mk_apply, LinearMap.id_apply, ih]
    erw [Amitsur.differential_succ_tmul (R := k) A k n a x]
    simp [sub_eq_add_neg]

/-- Two successive homogeneous differentials compose to zero. -/
theorem differential_comp (n : ℕ) :
    (differential k H A hOne (n + 1)).comp (differential k H A hOne n) = 0 := by
  apply Comodule.Hom.toLinearMap_injective
  simpa only [Comodule.Hom.comp_toLinearMap, Comodule.Hom.zero_toLinearMap,
    differential_toLinearMap] using Amitsur.differential_comp (R := k) A k n

/-- The equivariant homogeneous complex, with `A^{⊗(n+1)}` as its terms. -/
def complex : CochainComplex (ComoduleCat.{u, u, u} k H) ℕ :=
  CochainComplex.of (term k H A) (differential k H A hOne)
    (fun n => differential_comp k H A hOne n)

/-- Adjacent arrows of the equivariant complex are the unit-insertion maps. -/
theorem complex_d (n : ℕ) :
    (complex k H A hOne).d n (n + 1) = differential k H A hOne n :=
  CochainComplex.of_d _ _ n

/-- The equivariant augmentation sends a scalar to the constant function. -/
def augmentationMap : ComoduleCat.trivial k H ⟶ term k H A 0 :=
  insertUnit hOne k

/-- The augmentation is a cocycle. -/
theorem augmentation_comp_d :
    augmentationMap k H A hOne ≫ (complex k H A hOne).d 0 1 = 0 := by
  apply Comodule.Hom.toLinearMap_injective
  change (differential k H A hOne 0).toLinearMap ∘ₗ
    TensorProduct.mk k A k 1 = 0
  rw [differential_toLinearMap, Amitsur.differential_zero,
    LinearMap.neg_comp, Amitsur.d₀_comp_mk_one]
  change (-1 : k) • (0 : k →ₗ[k] A ⊗[k] (A ⊗[k] k)) = 0
  simp

/-- The augmented homogeneous complex as a map from the trivial coefficient. -/
def augmentation : (CochainComplex.single₀ (ComoduleCat.{u, u, u} k H)).obj
    (ComoduleCat.trivial k H) ⟶ complex k H A hOne :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨augmentationMap k H A hOne, augmentation_comp_d k H A hOne⟩

variable [Module.FaithfullyFlat k A]

/-- Positive exactness holds in the comodule category, before taking invariants. -/
theorem exactAt_succ (n : ℕ) : (complex k H A hOne).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.comoduleCat_exact_iff_function_exact]
  change Function.Exact ((complex k H A hOne).d n (n + 1))
    ((complex k H A hOne).d (n + 1) (n + 2))
  rw [complex_d, complex_d]
  change Function.Exact (differential k H A hOne n).toLinearMap
    (differential k H A hOne (n + 1)).toLinearMap
  simpa only [differential_toLinearMap] using Amitsur.exact_differential (R := k) A k n

/-- Exactness at the first homogeneous term. -/
theorem exact_augmentation : (ShortComplex.mk (augmentationMap k H A hOne)
    ((complex k H A hOne).d 0 1) (augmentation_comp_d k H A hOne)).Exact := by
  rw [ShortComplex.comoduleCat_exact_iff_function_exact]
  change Function.Exact (TensorProduct.mk k A k 1) (differential k H A hOne 0).toLinearMap
  simpa only [differential_toLinearMap] using Amitsur.exact_augmentation (R := k) A k

/-- Constants embed into the homogeneous degree-zero term. -/
instance augmentationMap_mono : Mono (augmentationMap k H A hOne) := by
  apply ConcreteCategory.mono_of_injective
  change Function.Injective (TensorProduct.mk k A k 1)
  intro x y h
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff k k (A := A) (x - y)).mp
  simpa only [TensorProduct.tmul_sub, TensorProduct.mk_apply] using sub_eq_zero.mpr h

/-- The homogeneous augmented complex resolves the trivial coefficient. -/
instance augmentation_quasiIso : QuasiIso (augmentation k H A hOne) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · change (ShortComplex.mk (augmentationMap k H A hOne)
        ((complex k H A hOne).d 0 1) _).Exact ∧ Mono (augmentationMap k H A hOne)
      exact ⟨exact_augmentation k H A hOne, inferInstance⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact exactAt_succ k H A hOne n
    · exact CochainComplex.exactAt_succ_single_obj _ _

/-- Once the homogeneous terms are shown injective (by induction from a linearly
reductive stabilizer in the intended application), this is a genuine injective
resolution. No exactness or quasi-isomorphism is supplied as a hypothesis. -/
def injectiveResolution (hInjective : ∀ n, Injective (term k H A n)) :
    InjectiveResolution (ComoduleCat.trivial k H) where
  cocomplex := complex k H A hOne
  injective := hInjective
  ι := augmentation k H A hOne

omit [Module.FaithfullyFlat k A] in
/-- Identifying a homogeneous term with induction from a linearly reductive
stabilizer proves that term injective. The required identification is explicit. -/
theorem term_injective_of_induced {D : Type u} [Ring D] [Bialgebra k D]
    (f : H →ₗc[k] D) (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (N : ComoduleCat.{u, u, u} k D) (n : ℕ)
    (e : term k H A n ≅ (ComoduleCat.inducedFunctor f).obj N) :
    Injective (term k H A n) := by
  let _ := injective_of_linearlyReductive hD N
  exact Injective.of_iso e.symm (injective_induced f N)

/-- The actual fixed homogeneous complex compares by homotopy equivalence with
any injective resolution of the trivial coefficient, once its terms are injective.
This does not assume a comparison map or the exactness of this resolution. -/
def fixedComparison (hInjective : ∀ n, Injective (term k H A n))
    (I : InjectiveResolution (ComoduleCat.trivial k H)) :
    HomotopyEquiv (fixedComplex k H (complex k H A hOne))
      (fixedComplex k H I.cocomplex) :=
  fixedResolutionHomotopyEquiv k H (injectiveResolution k H A hOne hInjective) I

/-- Once the homogeneous terms are injective, the fixed homogeneous complex is
homotopy equivalent to the actual trivial-coefficient Hochschild complex used by
`ArcGroup.rationalCohomology`. -/
def fixedHochschildComparison (hInjective : ∀ n, Injective (term k H A n)) :
    HomotopyEquiv (fixedComplex k H (complex k H A hOne))
      (Comodule.Cohomology.cochainComplex k H k) :=
  (fixedComparison k H A hOne hInjective
    (Standard.injectiveResolution k H k)).trans
    (HomotopyEquiv.ofIso (Standard.fixedComplexIso k H k))

end ExoticS4.ArcGroup.Reduction.Homogeneous

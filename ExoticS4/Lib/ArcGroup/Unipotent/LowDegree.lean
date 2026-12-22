/-
Degree-one differentiation for the algebraic route to X Lemma 7.9.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import Mathlib.RingTheory.Bialgebra.Primitive

/-!
# Primitive functions and degree-one differentiation

For step B of the alternative characteristic-zero route to X Lemma 7.9
(X lines 4830–4832), regular one-cocycles with trivial coefficients are primitive
functions. Differentiating such a function at the identity annihilates Lie brackets.
This construction is valid for every commutative bialgebra, in any characteristic;
unipotence and characteristic zero enter the higher-degree comparison, not this map.

This file does not assert the unipotent comparison theorem or finite-jet vanishing.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Unipotent

variable (R H : Type*) [CommRing R] [CommRing H] [Bialgebra R H]

/-- Tangent vectors at the identity, with TauCeti's convolution-commutator bracket. -/
abbrev TangentLie := Derivation R H (Bialgebra.CounitAlgebra R H R)

/-- Primitive regular functions on an affine group. These are the regular additive
characters, identified below with trivial-coefficient Hochschild one-cocycles. -/
abbrev PrimitiveFunctions := Coalgebra.skewPrimitive R (1 : H) 1

/-- A primitive function has zero derivative on the bracket of tangent vectors.
This is the degree-one cocycle identity needed for X Lemma 7.9, step B. -/
theorem primitive_bracket_apply (p : PrimitiveFunctions R H) (d e : TangentLie R H) :
    ⁅d, e⁆ (p : H) = 0 := by
  simp [Derivation.bracket_apply, p.property.comul_eq_tmul_add_tmul]

/-- Differentiation of a regular function at the identity, as a linear functional
on the tangent Lie algebra with trivial coefficients. -/
def differentiate (p : H) :
    TangentLie R H →ₗ[R] TrivialLieModule R (TangentLie R H) R where
  toFun d := (TrivialLieModule.equiv R (TangentLie R H) R).symm
    (Bialgebra.CounitAlgebra.algEquivSelf R H R (d p))
  map_add' d e := by simp only [add_apply, map_add]
  map_smul' r d := by
    simpa only [algEquivSelf_derivation_smul_apply, smul_eq_mul, RingHom.id_apply] using
      (TrivialLieModule.equiv R (TangentLie R H) R).symm.map_smul r
        (Bialgebra.CounitAlgebra.algEquivSelf R H R (d p))

/-- A primitive function differentiates to a Chevalley–Eilenberg one-cocycle. -/
def primitiveToLieCocycle (p : PrimitiveFunctions R H) :
    LieModule.Cohomology.oneCocycle R (TangentLie R H)
      (TrivialLieModule R (TangentLie R H) R) :=
  ⟨differentiate R H p, by
    apply (LieModule.Cohomology.mem_oneCocycle_iff R _ _).2
    intro d e
    simp only [differentiate, LinearMap.coe_mk, AddHom.coe_mk,
      primitive_bracket_apply, map_zero, LieModule.IsTrivial.trivial, sub_zero]⟩

/-- Differentiation of primitive functions is linear. -/
def primitiveDifferentiation : PrimitiveFunctions R H →ₗ[R]
    LieModule.Cohomology.oneCocycle R (TangentLie R H)
      (TrivialLieModule R (TangentLie R H) R) where
  toFun := primitiveToLieCocycle R H
  map_add' p q := by
    ext d
    simp only [primitiveToLieCocycle, differentiate, Submodule.coe_add, map_add,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' r p := by
    ext d
    simp only [primitiveToLieCocycle, differentiate, Submodule.coe_smul,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Derivation.map_smul]
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact (TrivialLieModule.equiv R (TangentLie R H) R).symm.map_smul r
      (Bialgebra.CounitAlgebra.algEquivSelf R H R (d (p : H)))

/-- Primitive functions determine classes in first Lie algebra cohomology. -/
def primitiveToFirstLieCohomology : PrimitiveFunctions R H →ₗ[R]
    LieModule.Cohomology.firstCohomology R (TangentLie R H)
      (TrivialLieModule R (TangentLie R H) R) :=
  (LieModule.Cohomology.firstCohomologyMk R _ _).comp (primitiveDifferentiation R H)

/-- Evaluate the differentiated function in the original coefficient ring. -/
@[simp]
theorem differentiate_apply (p : H) (d : TangentLie R H) :
    TrivialLieModule.equiv R (TangentLie R H) R (differentiate R H p d) =
      Bialgebra.CounitAlgebra.algEquivSelf R H R (d p) :=
  (TrivialLieModule.equiv R (TangentLie R H) R).apply_symm_apply _

variable {H' : Type*} [CommRing H'] [Bialgebra R H']

/-- Pullback of an additive character along an affine group morphism, written
covariantly on coordinate bialgebras. -/
def primitiveMap (f : H →ₐc[R] H') : PrimitiveFunctions R H →ₗ[R] PrimitiveFunctions R H' :=
  ((f : H →ₗ[R] H').comp (PrimitiveFunctions R H).subtype).codRestrict _ fun p => by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, map_one, PrimitiveFunctions,
      Coalgebra.mem_skewPrimitive, BialgHom.coe_toLinearMap] using p.property.map f

/-- Differentiation is natural for every bialgebra morphism. In particular this
applies to jet truncations and to automorphisms giving conjugation or rotation;
no equivariance assertion is assumed separately. -/
theorem differentiate_naturality (f : H →ₐc[R] H') (p : H) (d : TangentLie R H') :
    TrivialLieModule.equiv R (TangentLie R H') R (differentiate R H' (f p) d) =
      TrivialLieModule.equiv R (TangentLie R H) R
        (differentiate R H p (derivationCompLieHom (B := R) f d)) := by
  simp only [differentiate_apply, derivationCompLieHom_apply, derivationComp_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply]
  exact (Bialgebra.CounitAlgebra.algEquivSelf_apply R H R (d (f p))).symm

section Hochschild

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]

/-- The scalar comodule with trivial coaction, used for Hochschild cohomology. -/
local instance trivialScalarComodule : Comodule k A k := Comodule.trivial

/-- The trivial-coefficient Hochschild complex has zero differential in degree zero. -/
theorem hochschild_d_zero (a : k) : Comodule.hochschildDifferential k A k 0 a = 0 := by
  rw [Comodule.hochschildDifferential_zero_apply k A k a]
  simp only [Comodule.trivial_coact_apply, sub_self]

/-- Under the tensor unitors, the Hochschild differential on a regular function
is its defect of additivity. This fixes the sign convention for differentiation. -/
theorem hochschild_d_one (p : A) :
    ((TensorProduct.assoc k k A A).trans (TensorProduct.lid k (A ⊗[k] A)))
      (Comodule.hochschildDifferential k A k 1 (1 ⊗ₜ[k] p)) =
        1 ⊗ₜ[k] p - Coalgebra.comul p + p ⊗ₜ[k] 1 := by
  rw [Comodule.hochschildDifferential_succ_tmul k A k 0 1 p]
  simp only [hochschild_d_zero k A, TensorProduct.zero_tmul, zero_add, pow_one,
    neg_smul, one_smul, map_neg, map_sub, LinearEquiv.trans_apply,
    TensorProduct.assoc_tmul,
    LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul]
  abel

/-- Trivial-coefficient Hochschild one-cocycles are precisely primitive functions.
Since `hochschild_d_zero` is zero, these cocycles have no degree-one coboundaries. -/
theorem hochschild_one_cocycle_iff (p : A) :
    Comodule.hochschildDifferential k A k 1 (1 ⊗ₜ[k] p) = 0 ↔ Bialgebra.IsPrimitiveElem k p := by
  rw [← ((TensorProduct.assoc k k A A).trans
    (TensorProduct.lid k (A ⊗[k] A))).map_eq_zero_iff, hochschild_d_one k A,
    Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
  rw [sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- The cocycle criterion for an arbitrary tensor representative of a one-cochain. -/
theorem hochschild_one_cocycle_iff' (c : k ⊗[k] A) :
    Comodule.hochschildDifferential k A k 1 c = 0 ↔
      Bialgebra.IsPrimitiveElem k (TensorProduct.lid k A c) := by
  simpa only [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply] using
    hochschild_one_cocycle_iff k A (TensorProduct.lid k A c)

/-- The linear equivalence between actual TauCeti Hochschild one-cocycles and
primitive regular functions; this does not use unipotence or characteristic zero. -/
def hochschildOneCocyclesEquivPrimitive :
    LinearMap.ker (Comodule.hochschildDifferential k A k 1) ≃ₗ[k] PrimitiveFunctions k A where
  toFun c := ⟨TensorProduct.lid k A c, (hochschild_one_cocycle_iff' k A c).mp c.property⟩
  invFun p := ⟨(TensorProduct.lid k A).symm p, by
    simpa only [TensorProduct.lid_symm_apply, LinearMap.mem_ker] using
      (hochschild_one_cocycle_iff k A p).mpr p.property⟩
  left_inv c := Subtype.ext ((TensorProduct.lid k A).symm_apply_apply c)
  right_inv p := Subtype.ext ((TensorProduct.lid k A).apply_symm_apply p)
  map_add' c c' := Subtype.ext ((TensorProduct.lid k A).map_add c c')
  map_smul' r c := Subtype.ext ((TensorProduct.lid k A).map_smul r c)

/-- Degree-one differentiation on the kernel of TauCeti's Hochschild differential. -/
def hochschildOneDifferentiation :
    LinearMap.ker (Comodule.hochschildDifferential k A k 1) →ₗ[k]
      LieModule.Cohomology.oneCocycle k (TangentLie k A)
        (TrivialLieModule k (TangentLie k A) k) :=
  (primitiveDifferentiation k A).comp (hochschildOneCocyclesEquivPrimitive k A).toLinearMap

/-- The incoming arrow to degree one of the rational complex is zero. -/
theorem hochschild_incoming_one_eq_zero :
    (Comodule.hochschildComplex k A k).d 0 1 = 0 := by
  rw [Comodule.hochschildComplex_d k A k 0]
  ext
  exact hochschild_d_zero k A 1

/-- The kernel presentation using the categorical differential. -/
def hochschildKernelOneEquivPrimitive :
    LinearMap.ker ((Comodule.hochschildComplex k A k).d 1 (1 + 1)).hom ≃ₗ[k]
      PrimitiveFunctions k A :=
  (LinearEquiv.ofEq _ _ (by
    rw [Comodule.hochschildComplex_d k A k 1]
    rfl)).trans
      (hochschildOneCocyclesEquivPrimitive k A)

/-- Actual first rational cohomology is the module of additive characters,
with no hypotheses of smoothness, finite type, or characteristic zero. -/
def rationalFirstCohomologyIsoPrimitive :
    Comodule.Cohomology.cohomology k A k 1 ≅ ModuleCat.of k (PrimitiveFunctions k A) :=
  ((Comodule.hochschildComplex k A k).isoHomologyπ 0 1 (by simp)
    (hochschild_incoming_one_eq_zero k A)).symm ≪≫
  Limits.IsLimit.conePointUniqueUpToIso
    ((Comodule.hochschildComplex k A k).cyclesIsKernel 1 2 (by simp))
    (ModuleCat.kernelIsLimit _) ≪≫
  (hochschildKernelOneEquivPrimitive k A).toModuleIso

/-- Differentiation from first rational cohomology to first Lie cohomology.
Proving this map is bijective for finite-type unipotent groups in characteristic
zero is still open, as is its extension to higher degrees. -/
def firstCohomologyDifferentiation :
    Comodule.Cohomology.cohomology k A k 1 →ₗ[k]
      LieModule.Cohomology.firstCohomology k (TangentLie k A)
        (TrivialLieModule k (TangentLie k A) k) :=
  (primitiveToFirstLieCohomology k A).comp (rationalFirstCohomologyIsoPrimitive k A).hom.hom

end Hochschild

end ExoticS4.ArcGroup.Unipotent

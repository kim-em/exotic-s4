/-
Maurer–Cartan evaluation from right-invariant de Rham forms to Chevalley–Eilenberg cochains.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.HopfDeRham
public import ExoticS4.Lib.ArcGroup.Unipotent.LowDegree
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Right-invariant derivations and the Maurer–Cartan cochain map

For a commutative bialgebra `A` over `k`, each tangent vector `x : TangentLie k A` at the identity
extends to a right-invariant derivation `rightInvariantDerivation k A x : Derivation k A A` via
`a ↦ -∑ x(a₍₁₎) a₍₂₎`. The minus sign cancels the convolution-order reversal of right translation,
making `rightInvariantDerivation k A` a Lie algebra homomorphism without any antipode assumption.

Contracting right-invariant algebraic de Rham forms along `rightInvariantDerivation k A` defines
a natural cochain map `invariantFormToCE` from `(invariantForms k A •, invariantFormsDiff)` to the
Chevalley–Eilenberg cochain complex of `TangentLie k A` with trivial scalar coefficients `k`.
On primitive functions `p`, the invariant `1`-form `-dp` maps to `primitiveDifferentiation k A p`,
matching the sign convention of `LowDegree.lean`.

This file is part of step B for X Lemma 7.9 (lines 4830–4913; ledger III.10).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open CategoryTheory CliffordAlgebra TensorProduct TauCeti TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero)

namespace ExoticS4.ArcGroup.Unipotent

section RightInvariantDerivation

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]

/-- Scalar-valued linear functional underlying a tangent vector `d : TangentLie k A`. -/
def tangentLinearForm (d : TangentLie k A) : A →ₗ[k] k :=
  (Bialgebra.CounitAlgebra.algEquivSelf k A k).toLinearMap ∘ₗ d.toLinearMap

theorem tangentLinearForm_apply (d : TangentLie k A) (a : A) :
    tangentLinearForm k A d a = Bialgebra.CounitAlgebra.algEquivSelf k A k (d a) := rfl

theorem tangentLinearForm_mul (d : TangentLie k A) (a b : A) :
    tangentLinearForm k A d (a * b) =
      Coalgebra.counit (R := k) a * tangentLinearForm k A d b +
        Coalgebra.counit (R := k) b * tangentLinearForm k A d a := by
  have hsmul : ∀ (x : A) (m : Bialgebra.CounitAlgebra k A k),
      Bialgebra.CounitAlgebra.algEquivSelf k A k (x • m) =
        Coalgebra.counit (R := k) x * Bialgebra.CounitAlgebra.algEquivSelf k A k m := by
    intro x m
    rw [Algebra.smul_def, map_mul]
    congr 1
    rw [Bialgebra.CounitAlgebra.algEquivSelf_apply, Bialgebra.CounitAlgebra.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  simp only [tangentLinearForm_apply, Derivation.leibniz, map_add, hsmul]

/-- Unsigned right-invariant linear endomorphism `a ↦ ∑ d(a₍₁₎) a₍₂₎`. -/
def rightInvariantLinear (d : TangentLie k A) : A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ
    ((tangentLinearForm k A d).rTensor A ∘ₗ Coalgebra.comul (R := k) (A := A))

theorem rightInvariantLinear_leibniz (d : TangentLie k A) (a b : A) :
    rightInvariantLinear k A d (a * b) =
      a • rightInvariantLinear k A d b + b • rightInvariantLinear k A d a := by
  have hcomul : Coalgebra.comul (R := k) (a * b) =
      Coalgebra.comul (R := k) a * Coalgebra.comul (R := k) b :=
    map_mul (Bialgebra.comulAlgHom k A) a b
  let ev : (A →ₗ[k] k) → (A ⊗[k] A →ₗ[k] A) := fun φ ↦
    (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A
  have hcounit : ∀ x : A,
      ev (Coalgebra.counit (R := k) (A := A)) (Coalgebra.comul (R := k) x) = x :=
    fun x ↦ by
      simpa only [ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
        one_smul] using
        congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) x)
  let lhsMap : (A ⊗[k] A) ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    ev (tangentLinearForm k A d) ∘ₗ LinearMap.mul' k (A ⊗[k] A)
  let rhsMap : (A ⊗[k] A) ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    LinearMap.mul' k A ∘ₗ
      TensorProduct.map (ev (Coalgebra.counit (R := k) (A := A))) (ev (tangentLinearForm k A d)) +
    LinearMap.mul' k A ∘ₗ
      (TensorProduct.comm k A A).toLinearMap ∘ₗ
      TensorProduct.map (ev (tangentLinearForm k A d)) (ev (Coalgebra.counit (R := k) (A := A)))
  have hbilin : lhsMap = rhsMap :=
    TensorProduct.ext_fourfold' fun u₁ v₁ u₂ v₂ ↦ by
      simp only [lhsMap, rhsMap, ev, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, TensorProduct.map_tmul,
        TensorProduct.comm_tmul, tangentLinearForm_mul, Algebra.smul_def, map_add, map_mul]
      ring
  have happ := LinearMap.congr_fun hbilin
    (Coalgebra.comul (R := k) a ⊗ₜ[k] Coalgebra.comul (R := k) b)
  change ev (tangentLinearForm k A d)
      (Coalgebra.comul (R := k) a * Coalgebra.comul (R := k) b) =
    ev (Coalgebra.counit (R := k) (A := A)) (Coalgebra.comul (R := k) a) *
      ev (tangentLinearForm k A d) (Coalgebra.comul (R := k) b) +
    ev (Coalgebra.counit (R := k) (A := A)) (Coalgebra.comul (R := k) b) *
      ev (tangentLinearForm k A d) (Coalgebra.comul (R := k) a) at happ
  rw [hcounit a, hcounit b] at happ
  simpa only [ev, rightInvariantLinear, LinearMap.comp_apply, hcomul, smul_eq_mul] using happ

theorem counit_rightInvariantLinear (d : TangentLie k A) (a : A) :
    Coalgebra.counit (R := k) (rightInvariantLinear k A d a) = tangentLinearForm k A d a := by
  let lhsMap : A ⊗[k] A →ₗ[k] k :=
    Coalgebra.counit (R := k) (A := A) ∘ₗ
      (TensorProduct.lid k A).toLinearMap ∘ₗ (tangentLinearForm k A d).rTensor A
  let rhsMap : A ⊗[k] A →ₗ[k] k :=
    tangentLinearForm k A d ∘ₗ
      (TensorProduct.rid k A).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor A
  have hlin : lhsMap = rhsMap :=
    TensorProduct.ext' fun u v ↦ by
      simp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
        TensorProduct.rid_tmul, _root_.map_smul, smul_eq_mul]
      ring
  have happ := LinearMap.congr_fun hlin (Coalgebra.comul (R := k) a)
  have hc := congrArg (TensorProduct.rid k A) (Coalgebra.lTensor_counit_comul (R := k) a)
  rw [TensorProduct.rid_tmul, one_smul] at hc
  simpa only [lhsMap, rhsMap, rightInvariantLinear, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hc] using happ

theorem comul_rightInvariantLinear (d : TangentLie k A) (a : A) :
    Coalgebra.comul (R := k) (rightInvariantLinear k A d a) =
      (rightInvariantLinear k A d).rTensor A (Coalgebra.comul (R := k) a) := by
  let mid : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
    (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ (tangentLinearForm k A d).rTensor (A ⊗[k] A)
  have hL : Coalgebra.comul (R := k) (A := A) ∘ₗ
      ((TensorProduct.lid k A).toLinearMap ∘ₗ (tangentLinearForm k A d).rTensor A) =
      mid ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor A :=
    TensorProduct.ext' fun u v ↦ by
      simp only [mid, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, _root_.map_smul]
  have hR :
      ((TensorProduct.lid k A).toLinearMap ∘ₗ
        (tangentLinearForm k A d).rTensor A).rTensor A ∘ₗ
        (TensorProduct.assoc k A A A).symm.toLinearMap = mid :=
    TensorProduct.ext_threefold' fun u v w ↦ by
      simp only [mid, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.smul_tmul']
  have hvL := LinearMap.congr_fun hL (Coalgebra.comul (R := k) a)
  have hvR := LinearMap.congr_fun hR
    ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a))
  have hcoassoc : (TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a)) =
      (Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a) := by
    rw [← Coalgebra.coassoc_symm_apply]
  change Coalgebra.comul (R := k) (rightInvariantLinear k A d a) =
    mid ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a)) at hvL
  rw [hvL, ← hvR]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoassoc,
    ← LinearMap.rTensor_comp_apply, rightInvariantLinear, LinearMap.comp_assoc]

theorem rightInvariantLinear_commutator (d₁ d₂ : TangentLie k A) (a : A) :
    rightInvariantLinear k A d₁ (rightInvariantLinear k A d₂ a) -
      rightInvariantLinear k A d₂ (rightInvariantLinear k A d₁ a) =
      -rightInvariantLinear k A ⁅d₁, d₂⁆ a := by
  have hcomp : ∀ e₁ e₂ : TangentLie k A, ∀ x : A,
      rightInvariantLinear k A e₁ (rightInvariantLinear k A e₂ x) =
        ((TensorProduct.lid k A).toLinearMap ∘ₗ
          (tangentLinearForm k A e₁ ∘ₗ rightInvariantLinear k A e₂).rTensor A)
          (Coalgebra.comul (R := k) x) := by
    intro e₁ e₂ x
    have h2 := comul_rightInvariantLinear k A e₂ x
    change (TensorProduct.lid k A)
        ((tangentLinearForm k A e₁).rTensor A
          (Coalgebra.comul (R := k) (rightInvariantLinear k A e₂ x))) = _
    rw [h2, ← LinearMap.rTensor_comp_apply]
    rfl
  rw [hcomp d₁ d₂ a, hcomp d₂ d₁ a]
  have hform : tangentLinearForm k A d₁ ∘ₗ rightInvariantLinear k A d₂ -
      tangentLinearForm k A d₂ ∘ₗ rightInvariantLinear k A d₁ =
      -tangentLinearForm k A ⁅d₁, d₂⁆ := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      tangentLinearForm_apply, Derivation.bracket_apply, map_sub]
    let pairForm : TangentLie k A → TangentLie k A → (A ⊗[k] A →ₗ[k] k) := fun e₁ e₂ ↦
      LinearMap.mul' k k ∘ₗ TensorProduct.map (tangentLinearForm k A e₁) (tangentLinearForm k A e₂)
    have hpair1 : ∀ e₁ e₂ : TangentLie k A,
        tangentLinearForm k A e₁ (rightInvariantLinear k A e₂ x) =
          pairForm e₂ e₁ (Coalgebra.comul (R := k) x) := by
      intro e₁ e₂
      have hl : tangentLinearForm k A e₁ ∘ₗ
          ((TensorProduct.lid k A).toLinearMap ∘ₗ (tangentLinearForm k A e₂).rTensor A) =
          pairForm e₂ e₁ :=
        TensorProduct.ext' fun u v ↦ by
          simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
            TensorProduct.lid_tmul, _root_.map_smul, smul_eq_mul, pairForm,
            TensorProduct.map_tmul, LinearMap.mul'_apply]
      exact LinearMap.congr_fun hl (Coalgebra.comul (R := k) x)
    have hpair2 : ∀ e₁ e₂ : TangentLie k A,
        Bialgebra.CounitAlgebra.algEquivSelf k A k
          (LinearMap.mul' k (Bialgebra.CounitAlgebra k A k)
            (TensorProduct.map e₁.toLinearMap e₂.toLinearMap (Coalgebra.comul (R := k) x))) =
          pairForm e₁ e₂ (Coalgebra.comul (R := k) x) := by
      intro e₁ e₂
      have hr : (Bialgebra.CounitAlgebra.algEquivSelf k A k).toLinearMap ∘ₗ
          (LinearMap.mul' k (Bialgebra.CounitAlgebra k A k) ∘ₗ
            TensorProduct.map e₁.toLinearMap e₂.toLinearMap) =
          pairForm e₁ e₂ :=
        TensorProduct.ext' fun u v ↦ by
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
            AlgEquiv.toLinearMap_apply, map_mul, pairForm, tangentLinearForm,
            Derivation.coeFn_coe]
      exact LinearMap.congr_fun hr (Coalgebra.comul (R := k) x)
    change tangentLinearForm k A d₁ (rightInvariantLinear k A d₂ x) -
        tangentLinearForm k A d₂ (rightInvariantLinear k A d₁ x) = _
    rw [hpair1 d₁ d₂, hpair1 d₂ d₁, hpair2 d₁ d₂, hpair2 d₂ d₁]
    ring
  have hsub : ((TensorProduct.lid k A).toLinearMap ∘ₗ
        (tangentLinearForm k A d₁ ∘ₗ rightInvariantLinear k A d₂).rTensor A)
        (Coalgebra.comul (R := k) a) -
      ((TensorProduct.lid k A).toLinearMap ∘ₗ
        (tangentLinearForm k A d₂ ∘ₗ rightInvariantLinear k A d₁).rTensor A)
        (Coalgebra.comul (R := k) a) =
      ((TensorProduct.lid k A).toLinearMap ∘ₗ
        (tangentLinearForm k A d₁ ∘ₗ rightInvariantLinear k A d₂ -
          tangentLinearForm k A d₂ ∘ₗ rightInvariantLinear k A d₁).rTensor A)
        (Coalgebra.comul (R := k) a) := by
    rw [LinearMap.rTensor_sub, LinearMap.comp_sub, LinearMap.sub_apply]
  rw [hsub, hform, LinearMap.rTensor_neg, LinearMap.comp_neg, LinearMap.neg_apply]
  rfl

/-- Underlying derivation `-∑ d(a₍₁₎) a₍₂₎` before bundling Lie-algebra linearity. -/
def rightInvariantDerivAux (d : TangentLie k A) : Derivation k A A :=
  -Derivation.mk' (rightInvariantLinear k A d) (rightInvariantLinear_leibniz k A d)

@[simp]
theorem rightInvariantDerivAux_apply (d : TangentLie k A) (a : A) :
    rightInvariantDerivAux k A d a = -rightInvariantLinear k A d a := rfl

/-- Right-invariant derivation `a ↦ -∑ d(a₍₁₎) a₍₂₎` associated to `d : TangentLie k A`,
packaged as a Lie algebra homomorphism into `Derivation k A A`. -/
def rightInvariantDerivation : TangentLie k A →ₗ⁅k⁆ Derivation k A A where
  toFun := rightInvariantDerivAux k A
  map_add' d₁ d₂ := by
    ext a
    have hlin : tangentLinearForm k A (d₁ + d₂) =
        tangentLinearForm k A d₁ + tangentLinearForm k A d₂ := by
      ext b
      simp only [tangentLinearForm_apply, add_apply, map_add, LinearMap.add_apply]
    simp only [rightInvariantDerivAux_apply, add_apply, rightInvariantLinear,
      LinearMap.comp_apply, hlin, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
    abel
  map_smul' c d := by
    ext a
    simp only [rightInvariantDerivAux_apply, smul_apply, RingHom.id_apply, smul_neg, neg_inj]
    have h1 : ∀ x : TangentLie k A, (∀ b, Bialgebra.CounitAlgebra.algEquivSelf k A k (x b) =
        c * Bialgebra.CounitAlgebra.algEquivSelf k A k (d b)) →
        tangentLinearForm k A x = c • tangentLinearForm k A d := by
      intro x hx
      ext b
      exact hx b
    rw [rightInvariantLinear, rightInvariantLinear, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← LinearEquiv.map_smul, ← LinearMap.smul_apply, ← LinearMap.rTensor_smul]
    refine congrArg
      (fun φ : A →ₗ[k] k ↦ (TensorProduct.lid k A) (φ.rTensor A (Coalgebra.comul (R := k) a)))
      (h1 _ fun b ↦ ?_)
    change Bialgebra.CounitAlgebra.algEquivSelf k A k (c • d b) =
      c * Bialgebra.CounitAlgebra.algEquivSelf k A k (d b)
    rw [Bialgebra.CounitAlgebra.algEquivSelf_apply, Bialgebra.CounitAlgebra.algEquivSelf_apply]
    exact smul_eq_mul c (d b)
  map_lie' {d₁ d₂} := by
    ext a
    simp only [Derivation.commutator_apply, rightInvariantDerivAux_apply, map_neg, neg_neg]
    exact (rightInvariantLinear_commutator k A d₁ d₂ a).symm

theorem rightInvariantDerivation_apply (d : TangentLie k A) (a : A) :
    rightInvariantDerivation k A d a = -rightInvariantLinear k A d a := rfl

@[simp]
theorem counit_rightInvariantDerivation (d : TangentLie k A) (a : A) :
    Coalgebra.counit (R := k) (rightInvariantDerivation k A d a) =
      -tangentLinearForm k A d a := by
  rw [rightInvariantDerivation_apply, map_neg, counit_rightInvariantLinear]

@[simp]
theorem comul_rightInvariantDerivation (d : TangentLie k A) (a : A) :
    Coalgebra.comul (R := k) (rightInvariantDerivation k A d a) =
      (rightInvariantDerivation k A d).toLinearMap.rTensor A (Coalgebra.comul (R := k) a) := by
  have hcoe : (rightInvariantDerivation k A d).toLinearMap = -rightInvariantLinear k A d :=
    LinearMap.ext (rightInvariantDerivation_apply k A d)
  rw [rightInvariantDerivation_apply, map_neg, comul_rightInvariantLinear, hcoe,
    LinearMap.rTensor_neg, LinearMap.neg_apply]

/-- Naturality of `rightInvariantDerivation` along any bialgebra morphism `f : A →ₐc[k] B`. -/
theorem map_rightInvariantDerivation {B : Type u} [CommRing B] [Bialgebra k B]
    (f : A →ₐc[k] B) (d : TangentLie k B) (a : A) :
    f (rightInvariantDerivation k A (derivationCompLieHom (B := k) f d) a) =
      rightInvariantDerivation k B d (f a) := by
  rw [rightInvariantDerivation_apply, rightInvariantDerivation_apply, map_neg, neg_inj]
  have hform : tangentLinearForm k A (derivationCompLieHom (B := k) f d) =
      tangentLinearForm k B d ∘ₗ f.toLinearMap := by
    ext x
    simp only [tangentLinearForm_apply, LinearMap.comp_apply, derivationCompLieHom_apply,
      derivationComp_apply]
    exact (Bialgebra.CounitAlgebra.algEquivSelf_apply k A k _).trans
      (Bialgebra.CounitAlgebra.algEquivSelf_apply k B k (d (f x))).symm
  let lhsMap : A ⊗[k] A →ₗ[k] B :=
    f.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
      (tangentLinearForm k B d ∘ₗ f.toLinearMap).rTensor A
  let rhsMap : A ⊗[k] A →ₗ[k] B :=
    ((TensorProduct.lid k B).toLinearMap ∘ₗ (tangentLinearForm k B d).rTensor B) ∘ₗ
      TensorProduct.map f.toLinearMap f.toLinearMap
  have hlin : lhsMap = rhsMap :=
    TensorProduct.ext' fun u v ↦ by
      simp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, _root_.map_smul,
        TensorProduct.map_tmul]
  have happ := LinearMap.congr_fun hlin (Coalgebra.comul (R := k) a)
  have hcomul : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
      Coalgebra.comul (R := k) (f a) := LinearMap.congr_fun f.map_comp_comul a
  change f ((TensorProduct.lid k A)
      ((tangentLinearForm k A (derivationCompLieHom (B := k) f d)).rTensor A
        (Coalgebra.comul (R := k) a))) =
    (TensorProduct.lid k B) ((tangentLinearForm k B d).rTensor B (Coalgebra.comul (R := k) (f a)))
  rw [hform, ← hcomul]
  exact happ

end RightInvariantDerivation

section InvariantOperations

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]

local notation "Ω" => ExteriorAlgebra A Ω[A⁄k]

/-- Grade involution on `Ω` commutes with `deRhamCoactAlgHom`. -/
theorem deRhamCoactAlgHom_involute (x : Ω) :
    deRhamCoactAlgHom k A (involute x) =
      ((involute (Q := (0 : QuadraticForm A Ω[A⁄k]))).toLinearMap.restrictScalars k).rTensor A
        (deRhamCoactAlgHom k A x) := by
  let invAlg : Ω →ₐ[k] Ω := (involute (Q := (0 : QuadraticForm A Ω[A⁄k]))).restrictScalars k
  have hlin :
      ((involute (Q := (0 : QuadraticForm A Ω[A⁄k]))).toLinearMap.restrictScalars k).rTensor A =
        (Algebra.TensorProduct.map invAlg (AlgHom.id k A)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [hlin]
  let lhs : Ω →+* Ω ⊗[k] A := ((deRhamCoactAlgHom k A).comp invAlg).toRingHom
  let rhs : Ω →+* Ω ⊗[k] A :=
    ((Algebra.TensorProduct.map invAlg (AlgHom.id k A)).comp (deRhamCoactAlgHom k A)).toRingHom
  suffices lhs = rhs from RingHom.congr_fun this x
  refine TauCeti.KaehlerDeRham.ringHom_ext (fun a ↦ ?_) (fun b ↦ ?_)
  · change deRhamCoactAlgHom k A (involute (algebraMap A Ω a)) =
      (Algebra.TensorProduct.map invAlg (AlgHom.id k A))
        (deRhamCoactAlgHom k A (algebraMap A Ω a))
    rw [AlgHom.commutes, deRhamCoactAlgHom_algebraMap]
    have hid : ((Algebra.TensorProduct.map invAlg (AlgHom.id k A)).toLinearMap.comp
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap) =
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap :=
      TensorProduct.ext' fun u v ↦ by
        change invAlg (algebraMap A Ω u) ⊗ₜ[k] v = algebraMap A Ω u ⊗ₜ[k] v
        simp [invAlg]
    exact (LinearMap.congr_fun hid (Coalgebra.comul (R := k) a)).symm
  · change deRhamCoactAlgHom k A (involute (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b))) =
      (Algebra.TensorProduct.map invAlg (AlgHom.id k A))
        (deRhamCoactAlgHom k A (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b)))
    rw [involute_ι, map_neg, ← extDeriv_algebraMap, deRhamCoactAlgHom_extDeriv]
    have hd : (Algebra.TensorProduct.map invAlg (AlgHom.id k A)).toLinearMap.comp
        ((extDeriv k A).rTensor A ∘ₗ
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap) =
        -((extDeriv k A).rTensor A ∘ₗ
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω)
            (AlgHom.id k A)).toLinearMap) :=
      TensorProduct.ext' fun u v ↦ by
        change invAlg (extDeriv k A (algebraMap A Ω u)) ⊗ₜ[k] v =
          -((extDeriv k A (algebraMap A Ω u)) ⊗ₜ[k] v)
        rw [extDeriv_algebraMap]
        simp [invAlg, TensorProduct.neg_tmul]
    rw [deRhamCoactAlgHom_algebraMap]
    exact (LinearMap.congr_fun hd (Coalgebra.comul (R := k) b)).symm

/-- Interior multiplication by a right-invariant derivation commutes with the de Rham coaction. -/
theorem deRhamCoactAlgHom_contraction (d : TangentLie k A) (x : Ω) :
    deRhamCoactAlgHom k A (deRhamContraction (rightInvariantDerivation k A d) x) =
      ((deRhamContraction (rightInvariantDerivation k A d)).rTensor A)
        (deRhamCoactAlgHom k A x) := by
  let δ := rightInvariantDerivation k A d
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a =>
    rw [deRhamContraction_algebraMap, map_zero, deRhamCoactAlgHom_algebraMap]
    have h0 : ((deRhamContraction δ).rTensor A).comp
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap =
        0 :=
      TensorProduct.ext' fun u v ↦ by simp
    exact (LinearMap.congr_fun h0 (Coalgebra.comul (R := k) a)).symm
  | ι_D a =>
    rw [deRhamContraction_ι_D, deRhamCoactAlgHom_algebraMap, comul_rightInvariantDerivation,
      ← extDeriv_algebraMap, deRhamCoactAlgHom_extDeriv, deRhamCoactAlgHom_algebraMap]
    have h1 : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω)
          (AlgHom.id k A)).toLinearMap.comp (δ.toLinearMap.rTensor A) =
        ((deRhamContraction δ).rTensor A).comp
          ((extDeriv k A).rTensor A ∘ₗ
            (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω)
              (AlgHom.id k A)).toLinearMap) :=
      TensorProduct.ext' fun u v ↦ by simp
    exact LinearMap.congr_fun h1 (Coalgebra.comul (R := k) a)
  | mul x y ihx ihy =>
    rw [deRhamContraction_mul, map_add, map_mul, map_mul, ihx, ihy, deRhamCoactAlgHom_involute,
      map_mul]
    let mulT := LinearMap.mul' k (Ω ⊗[k] A)
    let cMap := (deRhamContraction δ).rTensor A
    let iMap :=
      ((involute (Q := (0 : QuadraticForm A Ω[A⁄k]))).toLinearMap.restrictScalars k).rTensor A
    have hbilin : cMap ∘ₗ mulT =
        mulT ∘ₗ TensorProduct.map cMap LinearMap.id +
        mulT ∘ₗ TensorProduct.map iMap cMap :=
      TensorProduct.ext_fourfold' fun u₁ a₁ u₂ a₂ ↦ by
        simp [mulT, cMap, iMap, deRhamContraction_mul, add_tmul]
    simpa only [mulT, cMap, iMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mul'_apply,
      TensorProduct.map_tmul, LinearMap.id_apply] using
      (LinearMap.congr_fun hbilin
        (deRhamCoactAlgHom k A x ⊗ₜ[k] deRhamCoactAlgHom k A y)).symm
  | add x y ihx ihy =>
    simp [ihx, ihy]

/-- Lie derivative along a right-invariant derivation commutes with the de Rham coaction. -/
theorem deRhamCoactAlgHom_lieDeriv (d : TangentLie k A) (x : Ω) :
    deRhamCoactAlgHom k A ((rightInvariantDerivation k A d).deRhamLieDeriv (fun _ ↦ by simp) x) =
      (((rightInvariantDerivation k A d).deRhamLieDeriv (fun _ ↦ by simp)).rTensor A)
        (deRhamCoactAlgHom k A x) := by
  have hcartan : ((rightInvariantDerivation k A d).deRhamLieDeriv (fun _ ↦ by simp)) =
      (extDeriv k A).comp (deRhamContraction (rightInvariantDerivation k A d)) +
        (deRhamContraction (rightInvariantDerivation k A d)).comp (extDeriv k A) :=
    LinearMap.ext fun y ↦ (deRham_cartan (rightInvariantDerivation k A d) y).symm
  rw [hcartan]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, LinearMap.rTensor_add,
    LinearMap.rTensor_comp, deRhamCoactAlgHom_extDeriv, deRhamCoactAlgHom_contraction]

/-- Contraction of right-invariant `(n + 1)`-forms along `x : TangentLie k A`. -/
def invariantFormsContraction (n : ℕ) (x : TangentLie k A) :
    ↥(invariantForms k A (n + 1)) →ₗ[k] ↥(invariantForms k A n) where
  toFun ω := ⟨deRhamContraction (rightInvariantDerivation k A x) ω.val, by
    rw [mem_invariantForms]
    refine ⟨?_, ?_⟩
    · have h := deRhamContraction_mem_grading (rightInvariantDerivation k A x) ω.property.1
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h
    · rw [deRhamCoactAlgHom_contraction, invariantForms_coact, LinearMap.rTensor_tmul]⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' c ω := Subtype.ext ((deRhamContraction _).map_smul c ω.val)

@[simp]
theorem invariantFormsContraction_val (n : ℕ) (x : TangentLie k A)
    (ω : ↥(invariantForms k A (n + 1))) :
    (invariantFormsContraction k A n x ω).val =
      deRhamContraction (rightInvariantDerivation k A x) ω.val := rfl

/-- Contraction of right-invariant forms as a bilinear map in `(ω, x)`. -/
def invariantFormsContractionBilin (n : ℕ) :
    ↥(invariantForms k A (n + 1)) →ₗ[k] TangentLie k A →ₗ[k] ↥(invariantForms k A n) where
  toFun ω :=
    { toFun x := invariantFormsContraction k A n x ω
      map_add' x y := by
        apply Subtype.ext
        simp only [invariantFormsContraction_val, Submodule.coe_add]
        have hadd : ∀ z : Ω,
            deRhamContraction (rightInvariantDerivation k A x + rightInvariantDerivation k A y) z =
              deRhamContraction (rightInvariantDerivation k A x) z +
                deRhamContraction (rightInvariantDerivation k A y) z := by
          intro z
          induction z using TauCeti.KaehlerDeRham.inductionOn with
          | algebraMap s => simp
          | ι_D s => simp
          | mul u v ihu ihv =>
            simp only [deRhamContraction_mul, ihu, ihv, add_mul, mul_add]
            abel
          | add u v ihu ihv =>
            simpa only [map_add, add_add_add_comm] using congrArg₂ (· + ·) ihu ihv
        exact (congrArg (fun δ ↦ deRhamContraction δ ω.val)
          (map_add (rightInvariantDerivation k A) x y)).trans (hadd ω.val)
      map_smul' c x := by
        apply Subtype.ext
        simp only [invariantFormsContraction_val, RingHom.id_apply, SetLike.val_smul]
        have hsmul : ∀ z : Ω,
            deRhamContraction (c • rightInvariantDerivation k A x) z =
              c • deRhamContraction (rightInvariantDerivation k A x) z := by
          intro z
          induction z using TauCeti.KaehlerDeRham.inductionOn with
          | algebraMap s => simp
          | ι_D s =>
            simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k A Ω]
          | mul u v ihu ihv =>
            simp [deRhamContraction_mul, ihu, ihv, smul_add]
          | add u v ihu ihv => simp [ihu, ihv, smul_add]
        have hmap : rightInvariantDerivation k A (c • x) =
            c • rightInvariantDerivation k A x :=
          (rightInvariantDerivation k A).toLinearMap.map_smul c x
        exact (congrArg (fun δ ↦ deRhamContraction δ ω.val) hmap).trans (hsmul ω.val) }
  map_add' ω η := LinearMap.ext fun x ↦ map_add (invariantFormsContraction k A n x) ω η
  map_smul' c ω := LinearMap.ext fun x ↦ (invariantFormsContraction k A n x).map_smul c ω

@[simp]
theorem invariantFormsContractionBilin_apply (n : ℕ) (ω : ↥(invariantForms k A (n + 1)))
    (x : TangentLie k A) :
    invariantFormsContractionBilin k A n ω x = invariantFormsContraction k A n x ω := rfl

@[simp]
theorem invariantFormsContraction_self (n : ℕ) (x : TangentLie k A)
    (ω : ↥(invariantForms k A (n + 2))) :
    invariantFormsContraction k A n x (invariantFormsContraction k A (n + 1) x ω) = 0 :=
  Subtype.ext (deRhamContraction_self _ ω.val)

/-- Lie derivative on right-invariant `n`-forms along `x : TangentLie k A`. -/
def invariantFormsLieDeriv (n : ℕ) (x : TangentLie k A) :
    ↥(invariantForms k A n) →ₗ[k] ↥(invariantForms k A n) where
  toFun ω := ⟨(rightInvariantDerivation k A x).deRhamLieDeriv (fun _ ↦ by simp) ω.val, by
    rw [mem_invariantForms]
    refine ⟨Derivation.deRhamLieDeriv_mem_grading _ _ ω.property.1, ?_⟩
    rw [deRhamCoactAlgHom_lieDeriv, invariantForms_coact, LinearMap.rTensor_tmul]⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' c ω :=
    Subtype.ext (((rightInvariantDerivation k A x).deRhamLieDeriv _).map_smul c ω.val)

@[simp]
theorem invariantFormsLieDeriv_val (n : ℕ) (x : TangentLie k A) (ω : ↥(invariantForms k A n)) :
    (invariantFormsLieDeriv k A n x ω).val =
      (rightInvariantDerivation k A x).deRhamLieDeriv (fun _ ↦ by simp) ω.val := rfl

end InvariantOperations

section MaurerCartanMap

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]

/-- Trivial `TangentLie k A`-module with carrier `k`. -/
abbrev TangentScalarModule := TrivialLieModule k (TangentLie k A) k

/-- Degree-zero Maurer–Cartan evaluation on right-invariant `0`-forms via `deRhamCounitDG`. -/
def invariantFormToCEZero :
    ↥(invariantForms k A 0) →ₗ[k] (TangentLie k A [⋀^Fin 0]→ₗ[k] TangentScalarModule k A) :=
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := k) (ι := Fin 0)
    (M'' := TangentLie k A) (N'' := TangentScalarModule k A)).toLinearMap ∘ₗ
    (TrivialLieModule.equiv k (TangentLie k A) k).symm.toLinearMap ∘ₗ
    (deRhamCounitDG k A).toGradedAlgHom.toAlgHom.toLinearMap.comp (invariantForms k A 0).subtype

@[simp]
theorem invariantFormToCEZero_apply_nil (ω : ↥(invariantForms k A 0)) :
    invariantFormToCEZero k A ω ![] =
      (TrivialLieModule.equiv k (TangentLie k A) k).symm (deRhamCounitDG k A ω.val) := by
  simp [invariantFormToCEZero]

/-- Degree-one Maurer–Cartan evaluation on right-invariant `1`-forms. -/
def invariantFormToCEOne :
    ↥(invariantForms k A 1) →ₗ[k] (TangentLie k A [⋀^Fin 1]→ₗ[k] TangentScalarModule k A) :=
  (TauCeti.LieModule.Cohomology.oneCochainEquiv k (TangentLie k A)
    (TangentScalarModule k A)).symm.toLinearMap ∘ₗ
    (LinearMap.llcomp k (TangentLie k A) ↥(invariantForms k A 0) (TangentScalarModule k A)
      ((AlternatingMap.constLinearEquivOfIsEmpty (R' := k) (ι := Fin 0)
        (M'' := TangentLie k A) (N'' := TangentScalarModule k A)).symm.toLinearMap ∘ₗ
        invariantFormToCEZero k A)) ∘ₗ
    invariantFormsContractionBilin k A 0

@[simp]
theorem curryLeft_invariantFormToCEOne (ω : ↥(invariantForms k A 1)) (x : TangentLie k A) :
    (invariantFormToCEOne k A ω).curryLeft x =
      invariantFormToCEZero k A (invariantFormsContraction k A 0 x ω) := by
  ext v
  rw [Subsingleton.elim v ![]]
  simp [invariantFormToCEOne]

/-- Step map lifting a degree-`(n + 1)` Maurer–Cartan map to degree `n + 2` via `uncurryLeft`. -/
def uncurryInvariantFormToCE (n : ℕ)
    (φ : ↥(invariantForms k A (n + 1)) →ₗ[k]
      (TangentLie k A [⋀^Fin (n + 1)]→ₗ[k] TangentScalarModule k A))
    (hφ : ∀ (ω : ↥(invariantForms k A (n + 2))) (x : TangentLie k A),
      ((φ ∘ₗ invariantFormsContractionBilin k A (n + 1) ω) x).curryLeft x = 0) :
    ↥(invariantForms k A (n + 2)) →ₗ[k]
      (TangentLie k A [⋀^Fin (n + 2)]→ₗ[k] TangentScalarModule k A) where
  toFun ω := AlternatingMap.uncurryLeft
    (φ ∘ₗ invariantFormsContractionBilin k A (n + 1) ω) (hφ ω)
  map_add' ω η := by
    ext v
    simp [AlternatingMap.uncurryLeft_apply]
  map_smul' c ω := by
    ext v
    simp [AlternatingMap.uncurryLeft_apply]

@[simp]
theorem curryLeft_uncurryInvariantFormToCE (n : ℕ)
    (φ : ↥(invariantForms k A (n + 1)) →ₗ[k]
      (TangentLie k A [⋀^Fin (n + 1)]→ₗ[k] TangentScalarModule k A))
    (hφ : ∀ (ω : ↥(invariantForms k A (n + 2))) (x : TangentLie k A),
      ((φ ∘ₗ invariantFormsContractionBilin k A (n + 1) ω) x).curryLeft x = 0)
    (ω : ↥(invariantForms k A (n + 2))) (x : TangentLie k A) :
    (uncurryInvariantFormToCE k A n φ hφ ω).curryLeft x =
      φ (invariantFormsContraction k A (n + 1) x ω) :=
  DFunLike.congr_fun
    (AlternatingMap.curryLeft_uncurryLeft
      (φ ∘ₗ invariantFormsContractionBilin k A (n + 1) ω) (hφ ω)) x

/-- Inductive construction of `invariantFormToCE` in degrees `n + 1`, carrying the
alternation witness needed for the next degree. -/
def invariantFormToCESuccAux :
    (n : ℕ) →
      { φ : ↥(invariantForms k A (n + 1)) →ₗ[k]
          (TangentLie k A [⋀^Fin (n + 1)]→ₗ[k] TangentScalarModule k A) //
        ∀ (ω : ↥(invariantForms k A (n + 2))) (x : TangentLie k A),
          ((φ ∘ₗ invariantFormsContractionBilin k A (n + 1) ω) x).curryLeft x = 0 }
  | 0 =>
    ⟨invariantFormToCEOne k A, fun ω x ↦ by
      simp only [LinearMap.comp_apply, invariantFormsContractionBilin_apply]
      rw [curryLeft_invariantFormToCEOne, invariantFormsContraction_self, map_zero]⟩
  | m + 1 =>
    let prev := invariantFormToCESuccAux m
    ⟨uncurryInvariantFormToCE k A m prev.val prev.property, fun ω x ↦ by
      simp only [LinearMap.comp_apply, invariantFormsContractionBilin_apply]
      rw [curryLeft_uncurryInvariantFormToCE, invariantFormsContraction_self, map_zero]⟩

/-- All-degree Maurer–Cartan evaluation from right-invariant `n`-forms to Chevalley–Eilenberg
`n`-cochains of `TangentLie k A` with trivial scalar coefficients. -/
def invariantFormToCE :
    (n : ℕ) → ↥(invariantForms k A n) →ₗ[k]
      (TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A)
  | 0 => invariantFormToCEZero k A
  | n + 1 => (invariantFormToCESuccAux k A n).val

/-- Currying `invariantFormToCE (n + 1)` corresponds to interior multiplication by `x`. -/
@[simp]
theorem curryLeft_invariantFormToCE_succ (n : ℕ) (ω : ↥(invariantForms k A (n + 1)))
    (x : TangentLie k A) :
    (invariantFormToCE k A (n + 1) ω).curryLeft x =
      invariantFormToCE k A n (invariantFormsContraction k A n x ω) := by
  cases n with
  | zero => exact curryLeft_invariantFormToCEOne k A ω x
  | succ m =>
    exact curryLeft_uncurryInvariantFormToCE k A m
      (invariantFormToCESuccAux k A m).val (invariantFormToCESuccAux k A m).property ω x

/-- `invariantFormToCE` intertwines the de Rham Lie derivative with the Chevalley–Eilenberg
Lie action in every degree. -/
theorem invariantFormToCE_lieDeriv (n : ℕ) (x : TangentLie k A) (ω : ↥(invariantForms k A n)) :
    invariantFormToCE k A n (invariantFormsLieDeriv k A n x ω) =
      ⁅x, invariantFormToCE k A n ω⁆ := by
  induction n with
  | zero =>
    ext v
    rw [Subsingleton.elim v ![]]
    have hconst : ω.val = algebraMap k (ExteriorAlgebra A Ω[A⁄k]) (deRhamCounitDG k A ω.val) :=
      mem_invariantForms_zero_eq k A ω.property
    have hlie0 : invariantFormsLieDeriv k A 0 x ω = 0 := by
      apply Subtype.ext
      rw [invariantFormsLieDeriv_val, hconst,
        IsScalarTower.algebraMap_apply k A (ExteriorAlgebra A Ω[A⁄k]),
        Derivation.deRhamLieDeriv_algebraMap,
        Derivation.map_algebraMap (rightInvariantDerivation k A x) (deRhamCounitDG k A ω.val),
        map_zero]
      rfl
    rw [hlie0, map_zero]
    simp [LieModule.IsTrivial.trivial]
  | succ m ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    rw [curryLeft_invariantFormToCE_succ, AlternatingMap.curryLeft_lie,
      curryLeft_invariantFormToCE_succ, curryLeft_invariantFormToCE_succ, ← ih]
    have hcomm : invariantFormsContraction k A m y (invariantFormsLieDeriv k A (m + 1) x ω) =
        invariantFormsLieDeriv k A m x (invariantFormsContraction k A m y ω) -
          invariantFormsContraction k A m ⁅x, y⁆ ω := by
      apply Subtype.ext
      have hc := deRhamLieDeriv_deRhamContraction
        (rightInvariantDerivation k A x) (rightInvariantDerivation k A y) ω.val
      have hbr : ⁅rightInvariantDerivation k A x, rightInvariantDerivation k A y⁆ =
          rightInvariantDerivation k A ⁅x, y⁆ :=
        ((rightInvariantDerivation k A).map_lie x y).symm
      rw [hbr] at hc
      simpa only [invariantFormsContraction_val, Submodule.coe_sub, invariantFormsLieDeriv_val]
        using eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hc).symm
    rw [hcomm, map_sub]

/-- `invariantFormToCE` commutes with the de Rham and Chevalley–Eilenberg differentials in all
degrees. -/
theorem invariantFormToCE_diff (n : ℕ) (ω : ↥(invariantForms k A n)) :
    invariantFormToCE k A (n + 1) (invariantFormsDiff k A n ω) =
      TauCeti.LieModule.Cohomology.d k (TangentLie k A) (TangentScalarModule k A) n
        (invariantFormToCE k A n ω) := by
  refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
  rw [curryLeft_invariantFormToCE_succ]
  cases n with
  | zero =>
    rw [TauCeti.LieModule.Cohomology.curryLeft_d_zero, ← invariantFormToCE_lieDeriv]
    congr 1
    apply Subtype.ext
    have hcartan := deRham_cartan (rightInvariantDerivation k A x) ω.val
    have h0 := deRhamContraction_eq_zero_of_mem_grading_zero
      (rightInvariantDerivation k A x) ω.property.1
    rw [h0, map_zero, zero_add] at hcartan
    exact hcartan
  | succ m =>
    rw [TauCeti.LieModule.Cohomology.curryLeft_d_succ, ← invariantFormToCE_lieDeriv,
      curryLeft_invariantFormToCE_succ, ← invariantFormToCE_diff m]
    rw [← map_sub]
    congr 1
    apply Subtype.ext
    have hcartan := deRham_cartan (rightInvariantDerivation k A x) ω.val
    exact eq_sub_of_add_eq' hcartan

/-- Cochain complex of right-invariant de Rham forms
`(invariantForms k A •, invariantFormsDiff)`. -/
def invariantFormsCochainComplex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k ↥(invariantForms k A n))
    (fun n ↦ ModuleCat.ofHom (invariantFormsDiff k A n))
    (fun n ↦ by
      rw [← ModuleCat.ofHom_comp, invariantFormsDiff_comp_invariantFormsDiff,
        ModuleCat.ofHom_zero])

/-- `invariantFormToCE` packaged as a morphism of cochain complexes into the Chevalley–Eilenberg
complex of `TangentLie k A`. -/
def invariantFormsToCECochainMap :
    invariantFormsCochainComplex k A ⟶
      TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A) where
  f n := ModuleCat.ofHom (invariantFormToCE k A n)
  comm' i j hij := by
    obtain rfl : j = i + 1 := by simpa using hij.symm
    simp only [invariantFormsCochainComplex, CochainComplex.of_d,
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ (invariantFormToCE_diff k A i ω).symm)

/-- Naturality of `invariantFormToCE` along any bialgebra morphism `f : A →ₐc[k] B`. -/
theorem invariantFormToCE_map {B : Type u} [CommRing B] [Bialgebra k B]
    (f : A →ₐc[k] B) (n : ℕ) (ω : ↥(invariantForms k A n)) :
    invariantFormToCE k B n (invariantFormsMap k A f n ω) =
      ((TrivialLieModule.equiv k (TangentLie k B) k).symm.toLinearMap ∘ₗ
        (TrivialLieModule.equiv k (TangentLie k A) k).toLinearMap).compAlternatingMap
        ((invariantFormToCE k A n ω).compLinearMap
          (derivationCompLieHom (B := k) f).toLinearMap) := by
  have hcounit_map : ∀ z : ExteriorAlgebra A Ω[A⁄k],
      deRhamCounitDG k B (TauCeti.KaehlerDeRham.map f.toAlgHom z) = deRhamCounitDG k A z := by
    intro z
    induction z using TauCeti.KaehlerDeRham.inductionOn with
    | algebraMap a =>
      rw [map_algebraMap, deRhamCounitDG_algebraMap, deRhamCounitDG_algebraMap]
      exact LinearMap.congr_fun f.counit_comp a
    | ι_D a =>
      rw [← extDeriv_algebraMap (R := k) (S := A),
        ← (TauCeti.KaehlerDeRham.map f.toAlgHom).map_d, map_algebraMap,
        extDeriv_algebraMap, extDeriv_algebraMap, deRhamCounitDG_ι_D, deRhamCounitDG_ι_D]
    | mul x y ihx ihy =>
      simp [ihx, ihy]
    | add x y ihx ihy =>
      simp [ihx, ihy]
  induction n with
  | zero =>
    ext v
    rw [Subsingleton.elim v ![]]
    simp only [invariantFormToCE, invariantFormToCEZero_apply_nil, invariantFormsMap_val,
      hcounit_map, LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 1
  | succ m ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    rw [curryLeft_invariantFormToCE_succ]
    have hcontr : invariantFormsContraction k B m y (invariantFormsMap k A f (m + 1) ω) =
        invariantFormsMap k A f m
          (invariantFormsContraction k A m (derivationCompLieHom (B := k) f y) ω) := by
      apply Subtype.ext
      exact (map_deRhamContraction f.toAlgHom (map_rightInvariantDerivation k A f y) ω.val).symm
    rw [hcontr, ih]
    ext v
    simp

/-- For a primitive function `p ∈ A`, the exact `1`-form `-dp` is right-invariant. -/
def primitiveNegExactForm (p : PrimitiveFunctions k A) : ↥(invariantForms k A 1) :=
  ⟨-extDeriv k A (algebraMap A (ExteriorAlgebra A Ω[A⁄k]) p.val), by
    rw [mem_invariantForms]
    refine ⟨neg_mem ?_, ?_⟩
    · simpa using extDeriv_mem_grading (algebraMap_mem_restrictScalarsIntegerGrading_zero (S := k) p.val)
    · rw [map_neg, deRhamCoactAlgHom_extDeriv, deRhamCoactAlgHom_algebraMap,
        p.property.comul_eq_tmul_add_tmul, map_add]
      simp [extDeriv_one, TensorProduct.neg_tmul]⟩

/-- Evaluating `invariantFormToCE` in degree `1` on `-dp` recovers `primitiveDifferentiation p`,
matching the sign convention of `LowDegree.lean`. -/
@[simp]
theorem oneCochainEquiv_invariantFormToCE_primitive (p : PrimitiveFunctions k A) :
    TauCeti.LieModule.Cohomology.oneCochainEquiv k (TangentLie k A) (TangentScalarModule k A)
        (invariantFormToCE k A 1 (primitiveNegExactForm k A p)) =
      (primitiveDifferentiation k A p).val := by
  ext x
  rw [TauCeti.LieModule.Cohomology.oneCochainEquiv_apply]
  have hcur := congrArg (fun α ↦ α ![])
    (curryLeft_invariantFormToCE_succ k A 0 (primitiveNegExactForm k A p) x)
  simp only [AlternatingMap.curryLeft_apply_apply] at hcur
  have hvec : Matrix.vecCons x ![] = ![x] := by ext i; fin_cases i; rfl
  rw [← hvec, hcur, invariantFormToCE, invariantFormToCEZero_apply_nil]
  have hval : (invariantFormsContraction k A 0 x (primitiveNegExactForm k A p)).val =
      -algebraMap A (ExteriorAlgebra A Ω[A⁄k]) (rightInvariantDerivation k A x p.val) := by
    simp [primitiveNegExactForm, extDeriv_algebraMap]
  rw [hval, map_neg, deRhamCounitDG_algebraMap, counit_rightInvariantDerivation, neg_neg]
  rfl

end MaurerCartanMap

end ExoticS4.ArcGroup.Unipotent

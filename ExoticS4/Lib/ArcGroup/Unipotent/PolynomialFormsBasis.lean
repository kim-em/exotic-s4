/-
Basis bijectivity of the Maurer–Cartan cochain map for polynomial coordinate Hopf algebras.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.InvariantFormsCE
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Bijectivity of `invariantFormToCE` on polynomial coordinate models

Let `A` be a commutative Hopf algebra over a commutative ring `k` whose underlying `k`-algebra is
isomorphic to `MvPolynomial σ k` on a finite variable set `σ`. Using Hopf–Galois evaluation at the
counit (`evalAtIdentity`) together with coordinate derivations on `MvPolynomial σ k`, we prove that
the Maurer–Cartan evaluation `invariantFormToCE k A n` from right-invariant `n`-forms to
Chevalley–Eilenberg `n`-cochains of `TangentLie k A` is a `k`-linear isomorphism in every degree `n`
(and hence `invariantFormsToCECochainMap k A` is an isomorphism of cochain complexes).

No field or characteristic-zero hypothesis is needed in this file: `MvPolynomial σ k` is free,
hence flat, over every commutative ring `k`.

This file is part of step B for X Lemma 7.9 (lines 4830–4913; ledger III.10).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open CategoryTheory CliffordAlgebra TensorProduct TauCeti TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero mem_restrictScalarsIntegerGrading_natCast restrictScalarsIntegerGrading)

namespace ExoticS4.ArcGroup.Unipotent

section CounitEvaluation

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]

local notation "Ω" => ExteriorAlgebra A Ω[A⁄k]

/-- Iterated interior multiplication along an `n`-tuple of derivations of `A`. -/
def iterDeRhamContraction : (n : ℕ) → (Fin n → Derivation k A A) → Ω → Ω
  | 0, _, z => z
  | m + 1, δ, z => iterDeRhamContraction m (Fin.tail δ) (deRhamContraction (δ 0) z)

@[simp]
theorem iterDeRhamContraction_zero (δ : Fin 0 → Derivation k A A) (z : Ω) :
    iterDeRhamContraction k A 0 δ z = z := rfl

@[simp]
theorem iterDeRhamContraction_succ (m : ℕ) (δ : Fin (m + 1) → Derivation k A A) (z : Ω) :
    iterDeRhamContraction k A (m + 1) δ z =
      iterDeRhamContraction k A m (Fin.tail δ) (deRhamContraction (δ 0) z) := rfl

theorem iterDeRhamContraction_add (n : ℕ) (δ : Fin n → Derivation k A A) (x y : Ω) :
    iterDeRhamContraction k A n δ (x + y) =
      iterDeRhamContraction k A n δ x + iterDeRhamContraction k A n δ y := by
  induction n generalizing x y with
  | zero => rfl
  | succ m ih =>
    simp only [iterDeRhamContraction_succ, map_add, ih]

theorem iterDeRhamContraction_neg (n : ℕ) (δ : Fin n → Derivation k A A) (x : Ω) :
    iterDeRhamContraction k A n δ (-x) = -iterDeRhamContraction k A n δ x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [iterDeRhamContraction_succ, map_neg, ih]

theorem iterDeRhamContraction_sub (n : ℕ) (δ : Fin n → Derivation k A A) (x y : Ω) :
    iterDeRhamContraction k A n δ (x - y) =
      iterDeRhamContraction k A n δ x - iterDeRhamContraction k A n δ y := by
  rw [sub_eq_add_neg, iterDeRhamContraction_add, iterDeRhamContraction_neg, ← sub_eq_add_neg]

theorem iterDeRhamContraction_smul (n : ℕ) (δ : Fin n → Derivation k A A) (a : A) (x : Ω) :
    iterDeRhamContraction k A n δ (a • x) = a • iterDeRhamContraction k A n δ x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [iterDeRhamContraction_succ, deRhamContraction_smul, ih]

/-- Value of `invariantFormToCE` in terms of `iterDeRhamContraction` and `deRhamCounitDG`. -/
theorem equiv_invariantFormToCE_apply (n : ℕ) (ω : ↥(invariantForms k A n))
    (v : Fin n → TangentLie k A) :
    TrivialLieModule.equiv k (TangentLie k A) k (invariantFormToCE k A n ω v) =
      deRhamCounitDG k A
        (iterDeRhamContraction k A n (fun s ↦ rightInvariantDerivation k A (v s)) ω.val) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim v ![]]
    simp [invariantFormToCE]
  | succ m ih =>
    have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    conv_lhs => rw [hv, ← AlternatingMap.curryLeft_apply_apply, curryLeft_invariantFormToCE_succ]
    rw [ih]
    rfl

/-- Forms in `Ω` with `A`-coefficients in `ker ε`; preserved by contractions and killed by
`deRhamCounitDG`. -/
def augIdealForms : Submodule A Ω :=
  Submodule.span A { w : Ω | ∃ a : A, Coalgebra.counit (R := k) a = 0 ∧ ∃ z : Ω, w = a • z }

theorem smul_mem_augIdealForms {a : A} (ha : Coalgebra.counit (R := k) a = 0) (z : Ω) :
    a • z ∈ augIdealForms k A :=
  Submodule.subset_span ⟨a, ha, z, rfl⟩

theorem mul_left_mem_augIdealForms (u : Ω) {w : Ω} (hw : w ∈ augIdealForms k A) :
    u * w ∈ augIdealForms k A := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by rw [mul_zero]; exact zero_mem _)
    (fun x y _ _ ihx ihy ↦ by rw [mul_add]; exact add_mem ihx ihy)
    (fun a x _ ihx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ a ihx) hw
  rcases hx with ⟨a, ha, z, rfl⟩
  rw [mul_smul_comm]
  exact smul_mem_augIdealForms k A ha (u * z)

theorem deRhamContraction_mem_augIdealForms (δ : Derivation k A A) {w : Ω}
    (hw : w ∈ augIdealForms k A) :
    deRhamContraction δ w ∈ augIdealForms k A := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun x y _ _ ihx ihy ↦ by rw [map_add]; exact add_mem ihx ihy)
    (fun a x _ ihx ↦ by rw [deRhamContraction_smul]; exact Submodule.smul_mem _ a ihx) hw
  rcases hx with ⟨a, ha, z, rfl⟩
  rw [deRhamContraction_smul]
  exact smul_mem_augIdealForms k A ha (deRhamContraction δ z)

theorem iterDeRhamContraction_mem_augIdealForms (n : ℕ) (δ : Fin n → Derivation k A A) {w : Ω}
    (hw : w ∈ augIdealForms k A) :
    iterDeRhamContraction k A n δ w ∈ augIdealForms k A := by
  induction n generalizing w with
  | zero => exact hw
  | succ m ih =>
    exact ih (Fin.tail δ) (deRhamContraction_mem_augIdealForms k A (δ 0) hw)

theorem deRhamCounitDG_eq_zero_of_mem_augIdealForms {w : Ω} (hw : w ∈ augIdealForms k A) :
    deRhamCounitDG k A w = 0 := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (map_zero _)
    (fun x y _ _ ihx ihy ↦ by rw [map_add, ihx, ihy, add_zero])
    (fun a x _ ihx ↦ by rw [Algebra.smul_def, map_mul, ihx, mul_zero]) hw
  rcases hx with ⟨a, ha, z, rfl⟩
  rw [Algebra.smul_def, map_mul, deRhamCounitDG_algebraMap, ha, zero_mul]

section Flat

variable [Module.Flat k A]

attribute [local instance] deRhamNatModule deRhamNatIsScalarTower

theorem deRhamCofreeLinearEquiv_lTensor_mulLeft (n : ℕ) (a : A)
    (z : ↥(invariantForms k A n) ⊗[k] A) :
    deRhamCofreeLinearEquiv k A n ((LinearMap.mulLeft k a).lTensor _ z) =
      a • deRhamCofreeLinearEquiv k A n z := by
  let smulA : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) :=
    { toFun x := a • x
      map_add' x y := smul_add a x y
      map_smul' c x := smul_comm a c x }
  let lhs : ↥(invariantForms k A n) ⊗[k] A →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) :=
    (deRhamCofreeLinearEquiv k A n).toLinearMap ∘ₗ (LinearMap.mulLeft k a).lTensor _
  let rhs : ↥(invariantForms k A n) ⊗[k] A →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) :=
    smulA ∘ₗ (deRhamCofreeLinearEquiv k A n).toLinearMap
  have hlin : lhs = rhs :=
    TensorProduct.ext' fun ω b ↦ by
      simp [lhs, rhs, smulA, mul_smul]
  simpa only [lhs, rhs, smulA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk] using LinearMap.congr_fun hlin z

/-- Retraction `restrictScalarsIntegerGrading k A Ω[A⁄k] n →ₗ[k] invariantForms k A n` evaluating coefficients at `ε`. -/
def evalAtIdentity (n : ℕ) : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) →ₗ[k] ↥(invariantForms k A n) :=
  (TensorProduct.rid k ↥(invariantForms k A n)).toLinearMap ∘ₗ
    ((Coalgebra.counit (R := k) (A := A)).lTensor _ ∘ₗ
      (deRhamCofreeLinearEquiv k A n).symm.toLinearMap)

theorem evalAtIdentity_smul_A (n : ℕ) (a : A) (y : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) :
    evalAtIdentity k A n (a • y) =
      Coalgebra.counit (R := k) a • evalAtIdentity k A n y := by
  obtain ⟨z, rfl⟩ := (deRhamCofreeLinearEquiv k A n).surjective y
  have hsymm : (deRhamCofreeLinearEquiv k A n).symm
      (a • deRhamCofreeLinearEquiv k A n z) = (LinearMap.mulLeft k a).lTensor _ z := by
    rw [← deRhamCofreeLinearEquiv_lTensor_mulLeft, LinearEquiv.symm_apply_apply]
  let ev : ↥(invariantForms k A n) ⊗[k] A →ₗ[k] ↥(invariantForms k A n) :=
    (TensorProduct.rid k ↥(invariantForms k A n)).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := A)).lTensor _
  change ev ((deRhamCofreeLinearEquiv k A n).symm (a • deRhamCofreeLinearEquiv k A n z)) =
    Coalgebra.counit (R := k) a •
      ev ((deRhamCofreeLinearEquiv k A n).symm (deRhamCofreeLinearEquiv k A n z))
  rw [hsymm, LinearEquiv.symm_apply_apply]
  have hev : ev ∘ₗ (LinearMap.mulLeft k a).lTensor _ = Coalgebra.counit (R := k) a • ev :=
    TensorProduct.ext' fun ω b ↦ by
      simp only [ev, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, LinearMap.smul_apply]
      rw [show Coalgebra.counit (R := k) (a * b) =
        Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b from
          map_mul (Bialgebra.counitAlgHom k A) a b, mul_smul]
  exact LinearMap.congr_fun hev z

@[simp]
theorem evalAtIdentity_invariant (n : ℕ) (ω : ↥(invariantForms k A n)) :
    evalAtIdentity k A n ⟨ω.val, ω.property.1⟩ = ω := by
  have h1 : deRhamCofreeLinearEquiv k A n (ω ⊗ₜ[k] (1 : A)) = ⟨ω.val, ω.property.1⟩ := by
    rw [deRhamCofreeLinearEquiv_tmul, one_smul]
  have hc1 : Coalgebra.counit (R := k) (1 : A) = 1 := map_one (Bialgebra.counitAlgHom k A)
  change (TensorProduct.rid k ↥(invariantForms k A n))
      ((Coalgebra.counit (R := k) (A := A)).lTensor _
        ((deRhamCofreeLinearEquiv k A n).symm ⟨ω.val, ω.property.1⟩)) = ω
  rw [← h1, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, hc1, TensorProduct.rid_tmul,
    one_smul]

/-- Evaluating `invariantFormToCE` on `evalAtIdentity n y` computes the counit of the iterated
contraction of `y` itself. -/
theorem equiv_invariantFormToCE_evalAtIdentity (n : ℕ) (y : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)))
    (v : Fin n → TangentLie k A) :
    TrivialLieModule.equiv k (TangentLie k A) k
        (invariantFormToCE k A n (evalAtIdentity k A n y) v) =
      deRhamCounitDG k A
        (iterDeRhamContraction k A n (fun s ↦ rightInvariantDerivation k A (v s)) y.val) := by
  obtain ⟨z, rfl⟩ := (deRhamCofreeLinearEquiv k A n).surjective y
  induction z with
  | tmul ω a =>
    have hsmul : evalAtIdentity k A n (deRhamCofreeLinearEquiv k A n (ω ⊗ₜ[k] a)) =
        Coalgebra.counit (R := k) a • ω := by
      rw [deRhamCofreeLinearEquiv_tmul, evalAtIdentity_smul_A, evalAtIdentity_invariant]
    rw [hsmul, _root_.map_smul, smul_apply, _root_.map_smul,
      equiv_invariantFormToCE_apply, smul_eq_mul]
    have hval : (deRhamCofreeLinearEquiv k A n (ω ⊗ₜ[k] a)).val = a • ω.val := by
      rw [deRhamCofreeLinearEquiv_tmul]
      rfl
    rw [hval, iterDeRhamContraction_smul, Algebra.smul_def, map_mul, deRhamCounitDG_algebraMap]
  | add z₁ z₂ ih₁ ih₂ =>
    have hval : (deRhamCofreeLinearEquiv k A n (z₁ + z₂)).val =
        (deRhamCofreeLinearEquiv k A n z₁).val + (deRhamCofreeLinearEquiv k A n z₂).val := by
      rw [map_add]; rfl
    rw [hval, iterDeRhamContraction_add, map_add (deRhamCounitDG k A), ← ih₁, ← ih₂]
    simp only [map_add, add_apply]

end Flat

end CounitEvaluation

section FinModel

universe u

variable {k A : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
variable {r : ℕ} (e : A ≃ₐ[k] MvPolynomial (Fin r) k)

local notation "Ω" => ExteriorAlgebra A Ω[A⁄k]

/-- Coordinate functions `x_i = e⁻¹(X_i)` on `A`. -/
def polyCoord (i : Fin r) : A := e.symm (MvPolynomial.X i)

/-- Coordinate tangent vector `∂ / ∂x_i|_e` in `TangentLie k A`. -/
def polyCoordTangent (i : Fin r) : TangentLie k A :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf k A k).symm.toLinearMap ∘ₗ
      ((Bialgebra.counitAlgHom k A).comp e.symm.toAlgHom).toLinearMap ∘ₗ
      (MvPolynomial.pderiv i).toLinearMap ∘ₗ e.toLinearMap)
    (fun a b ↦ by
      apply (Bialgebra.CounitAlgebra.algEquivSelf k A k).injective
      have hsmul : ∀ (x : A) (m : Bialgebra.CounitAlgebra k A k),
          Bialgebra.CounitAlgebra.algEquivSelf k A k (x • m) =
            Coalgebra.counit (R := k) x * Bialgebra.CounitAlgebra.algEquivSelf k A k m := by
        intro x m
        rw [Algebra.smul_def, map_mul]
        congr 1
        rw [Bialgebra.CounitAlgebra.algEquivSelf_apply, Bialgebra.CounitAlgebra.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe, AlgEquiv.apply_symm_apply, map_mul,
        Derivation.leibniz, map_add, smul_eq_mul, AlgHom.comp_apply,
        Bialgebra.counitAlgHom_apply, hsmul, AlgEquiv.coe_toAlgHom, e.symm_apply_apply])

theorem tangentLinearForm_polyCoordTangent (i j : Fin r) :
    tangentLinearForm k A (polyCoordTangent e i) (polyCoord e j) =
      (Pi.single i (1 : k) : Fin r → k) j := by
  simp only [tangentLinearForm, polyCoordTangent, polyCoord, LinearMap.comp_apply,
    Derivation.coe_mk'_linearMap, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    MvPolynomial.pderiv_X, Derivation.coeFn_coe, AlgHom.toLinearMap_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]

/-- Every tangent vector in `TangentLie k A` expands in the coordinate derivations. -/
theorem eq_sum_polyCoordTangent (d : TangentLie k A) :
    d = ∑ i : Fin r, tangentLinearForm k A d (polyCoord e i) • polyCoordTangent e i := by
  have hext : ∀ d₁ d₂ : TangentLie k A,
      (∀ j : Fin r, tangentLinearForm k A d₁ (polyCoord e j) =
        tangentLinearForm k A d₂ (polyCoord e j)) → d₁ = d₂ := by
    intro d₁ d₂ h
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf k A k).injective
    rw [← e.symm_apply_apply a]
    have hP : ∀ p : MvPolynomial (Fin r) k,
        Bialgebra.CounitAlgebra.algEquivSelf k A k (d₁ (e.symm p)) =
          Bialgebra.CounitAlgebra.algEquivSelf k A k (d₂ (e.symm p)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.C_eq_algebraMap, e.symm.commutes c, d₁.map_algebraMap, d₂.map_algebraMap]
      | add p q ihp ihq =>
        simp only [map_add, ihp, ihq]
      | mul_X p j ihp =>
        rw [map_mul]
        change tangentLinearForm k A d₁ (e.symm p * polyCoord e j) =
          tangentLinearForm k A d₂ (e.symm p * polyCoord e j)
        rw [tangentLinearForm_mul, tangentLinearForm_mul, h j]
        change Coalgebra.counit (e.symm p) * _ +
            Coalgebra.counit (polyCoord e j) *
              Bialgebra.CounitAlgebra.algEquivSelf k A k (d₁ (e.symm p)) =
          Coalgebra.counit (e.symm p) * _ +
            Coalgebra.counit (polyCoord e j) *
              Bialgebra.CounitAlgebra.algEquivSelf k A k (d₂ (e.symm p))
        rw [ihp]
    exact hP (e a)
  refine hext _ _ fun j ↦ ?_
  have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → k),
      tangentLinearForm k A (∑ i ∈ s, f i • polyCoordTangent e i) (polyCoord e j) =
        ∑ i ∈ s, f i * tangentLinearForm k A (polyCoordTangent e i) (polyCoord e j) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [tangentLinearForm]
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hadd : tangentLinearForm k A
          (f i • polyCoordTangent e i + ∑ m ∈ s, f m • polyCoordTangent e m) (polyCoord e j) =
          tangentLinearForm k A (f i • polyCoordTangent e i) (polyCoord e j) +
            tangentLinearForm k A (∑ m ∈ s, f m • polyCoordTangent e m) (polyCoord e j) := by
        simp only [tangentLinearForm_apply, add_apply, map_add]
      have hsm : tangentLinearForm k A (f i • polyCoordTangent e i) (polyCoord e j) =
          f i * tangentLinearForm k A (polyCoordTangent e i) (polyCoord e j) := by
        rw [tangentLinearForm_apply, tangentLinearForm_apply, smul_apply,
          Bialgebra.CounitAlgebra.algEquivSelf_apply, Bialgebra.CounitAlgebra.algEquivSelf_apply]
        exact smul_eq_mul (f i) _
      rw [hadd, hsm, ih]
  rw [hsum]
  simp only [tangentLinearForm_polyCoordTangent]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Negative coordinate `1`-form `- d(x_i)` in `Ω`. -/
def negCoordOneForm (i : Fin r) : Ω :=
  -ExteriorAlgebra.ι A (KaehlerDifferential.D k A (polyCoord e i))

theorem negCoordOneForm_mem_grading (i : Fin r) :
    negCoordOneForm e i ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (1 : ℕ) :=
  neg_mem (by
    rw [← extDeriv_algebraMap]
    simpa using extDeriv_mem_grading (algebraMap_mem_restrictScalarsIntegerGrading_zero (S := k) (polyCoord e i)))

theorem negCoordOneForm_mul_self (i : Fin r) :
    negCoordOneForm e i * negCoordOneForm e i = 0 := by
  simp [negCoordOneForm]

theorem negCoordOneForm_anticomm (i j : Fin r) :
    negCoordOneForm e i * negCoordOneForm e j = -(negCoordOneForm e j * negCoordOneForm e i) := by
  simp only [negCoordOneForm, neg_mul_neg]
  have h := ExteriorAlgebra.ι_sq_zero (R := A)
    (KaehlerDifferential.D k A (polyCoord e i) + KaehlerDifferential.D k A (polyCoord e j))
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem involute_negCoordOneForm (i : Fin r) :
    involute (Q := (0 : QuadraticForm A Ω[A⁄k])) (negCoordOneForm e i) = -negCoordOneForm e i := by
  rw [negCoordOneForm, map_neg]
  exact congrArg (-·) (CliffordAlgebra.involute_ι (Q := (0 : QuadraticForm A Ω[A⁄k])) _)

/-- Wedge product of negative coordinate `1`-forms along an `n`-tuple `f : Fin n → Fin r`. -/
def coordFormProd : {n : ℕ} → (Fin n → Fin r) → Ω
  | 0, _ => 1
  | _ + 1, f => negCoordOneForm e (f 0) * coordFormProd (Fin.tail f)

theorem coordFormProd_mem_grading {n : ℕ} (f : Fin n → Fin r) :
    coordFormProd e f ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ) := by
  induction n with
  | zero => exact SetLike.one_mem_graded (restrictScalarsIntegerGrading k A Ω[A⁄k])
  | succ m ih =>
    simpa only [coordFormProd, Nat.cast_add, Nat.cast_one, add_comm (m : ℤ) 1] using
      SetLike.mul_mem_graded (negCoordOneForm_mem_grading e (f 0)) (ih (Fin.tail f))

/-- Strictly increasing index tuples `Fin n → Fin r`. -/
abbrev StrictTuple (n r : ℕ) := { f : Fin n → Fin r // StrictMono f }

/-- Submodule of `Ω` spanned over `A` by strictly increasing coordinate form products. -/
def strictCoordSpan (n : ℕ) : Submodule A Ω :=
  Submodule.span A (Set.range fun I : StrictTuple n r ↦ coordFormProd e I.val)

/-- Multiplying a strictly increasing `coordFormProd` on the left by `negCoordOneForm e i`
stays in the `A`-span of strictly increasing `coordFormProd`s supported in `{i} ∪ range J`. -/
theorem mul_coordFormProd_mem_supported_span :
    ∀ {m : ℕ} (i : Fin r) (J : StrictTuple m r),
      negCoordOneForm e i * coordFormProd e J.val ∈
        Submodule.span A { x : Ω | ∃ K : StrictTuple (m + 1) r,
          (∀ s, K.val s = i ∨ ∃ t, K.val s = J.val t) ∧ x = coordFormProd e K.val }
  | 0, i, _ => by
    have hstrict0 : StrictMono (![i] : Fin 1 → Fin r) := Subsingleton.strictMono _
    refine Submodule.subset_span ⟨⟨![i], hstrict0⟩, ?_, ?_⟩
    · intro s; fin_cases s; exact Or.inl rfl
    · simp [coordFormProd]
  | p + 1, i, J => by
    let j := J.val 0
    let J' : StrictTuple p r :=
      ⟨Fin.tail J.val, fun a b hab ↦ J.property (Fin.succ_lt_succ_iff.mpr hab)⟩
    rcases lt_trichotomy i j with hij | hij | hji
    · have hstrict : StrictMono (Fin.cons i J.val) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun s ↦ ?_
        cases s using Fin.cases with
        | zero => simpa [j] using hij
        | succ t => exact J.property Fin.castSucc_lt_succ
      refine Submodule.subset_span ⟨⟨Fin.cons i J.val, hstrict⟩, ?_, ?_⟩
      · intro s
        cases s using Fin.cases with
        | zero => exact Or.inl rfl
        | succ t => exact Or.inr ⟨t, rfl⟩
      · simp [coordFormProd]
    · change negCoordOneForm e i * (negCoordOneForm e j * coordFormProd e J'.val) ∈ _
      rw [← hij, ← mul_assoc, negCoordOneForm_mul_self, zero_mul]
      exact Submodule.zero_mem _
    · change negCoordOneForm e i * (negCoordOneForm e j * coordFormProd e J'.val) ∈ _
      rw [← mul_assoc, negCoordOneForm_anticomm e i j, neg_mul, mul_assoc]
      refine neg_mem ?_
      have ih := mul_coordFormProd_mem_supported_span i J'
      refine Submodule.span_induction (fun x hx ↦ ?_) (by rw [mul_zero]; exact zero_mem _)
        (fun x y _ _ ihx ihy ↦ by rw [mul_add]; exact add_mem ihx ihy)
        (fun a x _ ihx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ a ihx) ih
      rcases hx with ⟨K, hKsupp, rfl⟩
      have hstrict : StrictMono (Fin.cons j K.val) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun s ↦ ?_
        cases s using Fin.cases with
        | zero =>
          rcases hKsupp 0 with h0 | ⟨t, ht⟩
          · simp [h0, hji]
          · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ht]
            exact J.property (Fin.succ_pos t)
        | succ t =>
          exact K.property Fin.castSucc_lt_succ
      refine Submodule.subset_span ⟨⟨Fin.cons j K.val, hstrict⟩, ?_, ?_⟩
      · intro s
        cases s using Fin.cases with
        | zero => exact Or.inr ⟨0, rfl⟩
        | succ t =>
          rcases hKsupp t with ht | ⟨u, hu⟩
          · exact Or.inl ht
          · exact Or.inr ⟨u.succ, hu⟩
      · simp [coordFormProd]

theorem mul_coordFormProd_mem_strictCoordSpan {m : ℕ} (i : Fin r) (J : StrictTuple m r) :
    negCoordOneForm e i * coordFormProd e J.val ∈ strictCoordSpan e (m + 1) := by
  refine Submodule.span_mono ?_ (mul_coordFormProd_mem_supported_span e i J)
  rintro x ⟨K, -, rfl⟩
  exact ⟨K, rfl⟩

/-- The `A`-module `Ω[A⁄k]` is spanned by `D k A (polyCoord e i)`. -/
theorem range_iota_le_span_negCoordOneForm :
    LinearMap.range (ExteriorAlgebra.ι A : Ω[A⁄k] →ₗ[A] Ω) ≤
      Submodule.span A (Set.range (negCoordOneForm e)) := by
  rintro _ ⟨ω, rfl⟩
  have hD : ∀ a : A, ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) ∈
      Submodule.span A (Set.range (negCoordOneForm e)) := by
    intro a
    rw [← e.symm_apply_apply a]
    have hP : ∀ p : MvPolynomial (Fin r) k,
        ExteriorAlgebra.ι A (KaehlerDifferential.D k A (e.symm p)) ∈
          Submodule.span A (Set.range (negCoordOneForm e)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.C_eq_algebraMap, e.symm.commutes c,
          (KaehlerDifferential.D k A).map_algebraMap c, map_zero]
        exact zero_mem _
      | add p q ihp ihq =>
        rw [map_add, map_add, map_add]
        exact add_mem ihp ihq
      | mul_X p i ihp =>
        rw [map_mul]
        change ExteriorAlgebra.ι A (KaehlerDifferential.D k A (e.symm p * polyCoord e i)) ∈ _
        rw [Derivation.leibniz, map_add, _root_.map_smul, _root_.map_smul]
        refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ihp)
        have hmem : negCoordOneForm e i ∈ Submodule.span A (Set.range (negCoordOneForm e)) :=
          Submodule.subset_span ⟨i, rfl⟩
        simpa [negCoordOneForm] using neg_mem hmem
    exact hP (e a)
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  refine Submodule.span_induction (fun x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun x y _ _ ihx ihy ↦ by rw [map_add]; exact add_mem ihx ihy)
    (fun a x _ ihx ↦ by rw [_root_.map_smul]; exact Submodule.smul_mem _ a ihx) hω
  rcases hx with ⟨a, rfl⟩
  exact hD a

/-- Every `n`-th exterior power `⋀[A]^n Ω[A⁄k]` is spanned over `A` by strictly increasing
coordinate form products. -/
theorem exteriorPower_le_strictCoordSpan (n : ℕ) :
    ⋀[A]^n Ω[A⁄k] ≤ strictCoordSpan e n := by
  rw [_root_.ExteriorAlgebra.exteriorPower]
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨rfl⟩
    exact Submodule.subset_span ⟨⟨![], Subsingleton.strictMono _⟩, by simp [coordFormProd]⟩
  | succ m ih =>
    rw [pow_succ']
    refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    have hx' := range_iota_le_span_negCoordOneForm e hx
    have hy' := ih hy
    refine Submodule.span_induction (fun u hu ↦ ?_)
      (by rw [zero_mul]; exact zero_mem _)
      (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact add_mem ih₁ ih₂)
      (fun a u _ ihu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ihu) hx'
    rcases hu with ⟨i, rfl⟩
    refine Submodule.span_induction (fun v hv ↦ ?_)
      (by rw [mul_zero]; exact zero_mem _)
      (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact add_mem ih₁ ih₂)
      (fun a v _ ihv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ a ihv) hy'
    rcases hv with ⟨J, rfl⟩
    exact mul_coordFormProd_mem_strictCoordSpan e i J

/-- If `i` does not appear among `g 0, …, g (m - 1)`, then contracting `negCoordOneForm e i * z`
along the right-invariant coordinate derivations indexed by `g` vanishes at the counit. -/
theorem counit_iterContraction_negCoordOneForm_mul_eq_zero :
    ∀ {m : ℕ} (i : Fin r) (g : Fin m → Fin r) (_ : ∀ t, g t ≠ i) (z : Ω),
      deRhamCounitDG k A
        (iterDeRhamContraction k A m
          (fun t ↦ rightInvariantDerivation k A (polyCoordTangent e (g t)))
          (negCoordOneForm e i * z)) = 0
  | 0, i, _, _, z => by
    simp [negCoordOneForm]
  | p + 1, i, g, hg, z => by
    rw [iterDeRhamContraction_succ, deRhamContraction_mul, involute_negCoordOneForm, neg_mul]
    have h1 : deRhamContraction (rightInvariantDerivation k A (polyCoordTangent e (g 0)))
        (negCoordOneForm e i) =
        algebraMap A Ω
          (-rightInvariantDerivation k A (polyCoordTangent e (g 0)) (polyCoord e i)) := by
      simp [negCoordOneForm]
    rw [h1, ← Algebra.smul_def, ← sub_eq_add_neg, iterDeRhamContraction_sub,
      iterDeRhamContraction_smul, map_sub, Algebra.smul_def, map_mul, deRhamCounitDG_algebraMap,
      map_neg, counit_rightInvariantDerivation, neg_neg, tangentLinearForm_polyCoordTangent,
      Pi.single_eq_of_ne (Ne.symm (hg 0)), zero_mul, zero_sub, neg_eq_zero]
    exact counit_iterContraction_negCoordOneForm_mul_eq_zero i (Fin.tail g)
      (fun t ↦ hg t.succ) _

/-- If `j` does not appear in `f`, contracting `coordFormProd e f` along `j` lands in
`augIdealForms k A`. -/
theorem contraction_coordFormProd_mem_augIdealForms :
    ∀ {m : ℕ} (j : Fin r) (f : Fin m → Fin r) (_ : ∀ s, f s ≠ j),
      deRhamContraction (rightInvariantDerivation k A (polyCoordTangent e j))
        (coordFormProd e f) ∈ augIdealForms k A
  | 0, j, _, _ => by
    change deRhamContraction _ (algebraMap A Ω 1) ∈ _
    rw [deRhamContraction_algebraMap]
    exact zero_mem _
  | p + 1, j, f, hf => by
    change deRhamContraction _ (negCoordOneForm e (f 0) * coordFormProd e (Fin.tail f)) ∈ _
    rw [deRhamContraction_mul, involute_negCoordOneForm, neg_mul]
    have h1 : deRhamContraction (rightInvariantDerivation k A (polyCoordTangent e j))
        (negCoordOneForm e (f 0)) =
        algebraMap A Ω
          (-rightInvariantDerivation k A (polyCoordTangent e j) (polyCoord e (f 0))) := by
      simp [negCoordOneForm]
    rw [h1, ← Algebra.smul_def]
    refine add_mem (smul_mem_augIdealForms k A ?_ _)
      (neg_mem (mul_left_mem_augIdealForms k A _
        (contraction_coordFormProd_mem_augIdealForms j (Fin.tail f) (fun s ↦ hf s.succ))))
    rw [map_neg, counit_rightInvariantDerivation, neg_neg, tangentLinearForm_polyCoordTangent,
      Pi.single_eq_of_ne (hf 0)]

/-- Kronecker-delta pairing between strictly increasing coordinate form products and strictly
increasing tuples of coordinate derivations. -/
theorem counit_iterContraction_strictTuple :
    ∀ {n : ℕ} (I J : StrictTuple n r),
      deRhamCounitDG k A
        (iterDeRhamContraction k A n
          (fun s ↦ rightInvariantDerivation k A (polyCoordTangent e (J.val s)))
          (coordFormProd e I.val)) = if I = J then 1 else 0
  | 0, I, J => by
    have hIJ : I = J := Subtype.ext (Subsingleton.elim _ _)
    simp only [hIJ, ↓reduceIte]
    exact map_one (deRhamCounitDG k A)
  | p + 1, I, J => by
    rcases lt_trichotomy (J.val 0) (I.val 0) with hJI | h0eq | hIJ
    · have hneIJ : I ≠ J := fun h ↦ ne_of_lt hJI (congrArg (fun K ↦ K.val 0) h.symm)
      simp only [hneIJ, ↓reduceIte, iterDeRhamContraction_succ]
      apply deRhamCounitDG_eq_zero_of_mem_augIdealForms
      apply iterDeRhamContraction_mem_augIdealForms
      refine contraction_coordFormProd_mem_augIdealForms e (J.val 0) I.val fun s ↦ ?_
      have hle : I.val 0 ≤ I.val s := I.property.monotone (Fin.zero_le s)
      exact ne_of_gt (lt_of_lt_of_le hJI hle)
    · let I' : StrictTuple p r :=
        ⟨Fin.tail I.val, fun a b hab ↦ I.property (Fin.succ_lt_succ_iff.mpr hab)⟩
      let J' : StrictTuple p r :=
        ⟨Fin.tail J.val, fun a b hab ↦ J.property (Fin.succ_lt_succ_iff.mpr hab)⟩
      change deRhamCounitDG k A
        (iterDeRhamContraction k A (p + 1) _
          (negCoordOneForm e (I.val 0) * coordFormProd e I'.val)) = _
      rw [iterDeRhamContraction_succ, deRhamContraction_mul, involute_negCoordOneForm, neg_mul]
      have h1 : deRhamContraction (rightInvariantDerivation k A (polyCoordTangent e (J.val 0)))
          (negCoordOneForm e (I.val 0)) =
          algebraMap A Ω
            (-rightInvariantDerivation k A (polyCoordTangent e (J.val 0))
              (polyCoord e (I.val 0))) := by
        simp [negCoordOneForm]
      rw [h1, ← Algebra.smul_def, ← sub_eq_add_neg, iterDeRhamContraction_sub,
        iterDeRhamContraction_smul, map_sub, Algebra.smul_def, map_mul, deRhamCounitDG_algebraMap,
        map_neg, counit_rightInvariantDerivation, neg_neg, tangentLinearForm_polyCoordTangent,
        h0eq, Pi.single_eq_same, one_mul]
      have hsecond : deRhamCounitDG k A
          (iterDeRhamContraction k A p
            (Fin.tail fun s ↦ rightInvariantDerivation k A (polyCoordTangent e (J.val s)))
            (negCoordOneForm e (I.val 0) *
              deRhamContraction (rightInvariantDerivation k A (polyCoordTangent e (I.val 0)))
                (coordFormProd e I'.val))) = 0 := by
        rw [← h0eq]
        exact counit_iterContraction_negCoordOneForm_mul_eq_zero e (J.val 0) J'.val
          (fun k ↦ ne_of_gt (J.property (Fin.succ_pos k))) _
      rw [hsecond, sub_zero]
      have htail :
          (Fin.tail fun s ↦ rightInvariantDerivation k A (polyCoordTangent e (J.val s))) =
            fun s ↦ rightInvariantDerivation k A (polyCoordTangent e (J'.val s)) := rfl
      rw [htail, counit_iterContraction_strictTuple I' J']
      have heq_iff : (I' = J') ↔ (I = J) := by
        constructor
        · intro h'
          apply Subtype.ext
          rw [← Fin.cons_self_tail I.val, ← Fin.cons_self_tail J.val, h0eq]
          have hval : I'.val = J'.val := congrArg (fun K : StrictTuple p r ↦ K.val) h'
          exact congrArg (@Fin.cons p (fun _ ↦ Fin r) (I.val 0)) hval
        · intro h
          exact Subtype.ext (congrArg Fin.tail (congrArg (fun K : StrictTuple (p + 1) r ↦ K.val) h))
      by_cases hIJ' : I = J
      · have hIJ'' : I' = J' := heq_iff.mpr hIJ'
        simp only [hIJ', hIJ'', ↓reduceIte]
      · have hIJ'' : I' ≠ J' := mt heq_iff.mp hIJ'
        simp only [hIJ', hIJ'', ↓reduceIte]
    · have hneIJ : I ≠ J := fun h ↦ ne_of_lt hIJ (congrArg (fun K ↦ K.val 0) h)
      simp only [hneIJ, ↓reduceIte]
      change deRhamCounitDG k A
        (iterDeRhamContraction k A (p + 1) _
          (negCoordOneForm e (I.val 0) * coordFormProd e (Fin.tail I.val))) = 0
      exact counit_iterContraction_negCoordOneForm_mul_eq_zero e (I.val 0) J.val
        (fun s ↦ ne_of_gt (lt_of_lt_of_le hIJ (J.property.monotone (Fin.zero_le s)))) _

/-- An alternating map on `TangentLie k A` vanishing on all strictly increasing coordinate
derivation tuples is identically zero. -/
theorem alternatingMap_eq_zero_of_strictTuple {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (β : TangentLie k A [⋀^Fin n]→ₗ[k] M)
    (hβ : ∀ I : StrictTuple n r, β (fun s ↦ polyCoordTangent e (I.val s)) = 0) :
    β = 0 := by
  have htuple : ∀ f : Fin n → Fin r, β (fun s ↦ polyCoordTangent e (f s)) = 0 := by
    intro f
    by_cases hf : Function.Injective f
    · let π : Equiv.Perm (Fin n) := Tuple.sort f
      have hstrict : StrictMono (f ∘ π) :=
        (Tuple.monotone_sort f).strictMono_of_injective (hf.comp π.injective)
      let K : StrictTuple n r := ⟨f ∘ π, hstrict⟩
      have h0 : β ((fun s ↦ polyCoordTangent e (f s)) ∘ π) = 0 := hβ K
      have hperm := β.map_perm (fun s ↦ polyCoordTangent e (f s)) π
      rw [← one_smul ℤˣ (β (fun s ↦ polyCoordTangent e (f s))),
        ← inv_mul_cancel (Equiv.Perm.sign π), mul_smul, ← hperm, h0, smul_zero]
    · simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, hij, hne⟩ := hf
      exact β.map_eq_zero_of_eq _ (congrArg (polyCoordTangent e) hij) hne
  have hexpand : ∀ (m : ℕ) (γ : TangentLie k A [⋀^Fin m]→ₗ[k] M),
      (∀ g : Fin m → Fin r, γ (fun s ↦ polyCoordTangent e (g s)) = 0) → γ = 0 := by
    intro m
    induction m with
    | zero =>
      intro γ hγ
      ext v
      rw [Subsingleton.elim v (fun s ↦ polyCoordTangent e (![] s)), hγ ![], zero_apply]
    | succ p ih =>
      intro γ hγ
      refine AlternatingMap.curryLeft_injective (LinearMap.ext fun d ↦ ?_)
      change γ.curryLeft d = 0
      rw [eq_sum_polyCoordTangent e d, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [_root_.map_smul]
      suffices γ.curryLeft (polyCoordTangent e i) = 0 by rw [this, smul_zero]
      refine ih _ fun g ↦ ?_
      rw [AlternatingMap.curryLeft_apply_apply]
      have hcons : Matrix.vecCons (polyCoordTangent e i) (fun s ↦ polyCoordTangent e (g s)) =
          fun s ↦ polyCoordTangent e (@Fin.cons p (fun _ ↦ Fin r) i g s) := by
        ext s
        cases s using Fin.cases <;> rfl
      rw [hcons]
      exact hγ (@Fin.cons p (fun _ ↦ Fin r) i g)
  exact hexpand n β htuple

include e in
/-- `invariantFormToCE k A n` is bijective in every degree `n` when
`A ≃ₐ[k] MvPolynomial (Fin r) k`. -/
theorem invariantFormToCE_bijective_of_finPoly (n : ℕ) :
    Function.Bijective (invariantFormToCE k A n) := by
  have : Module.Free k (MvPolynomial (Fin r) k) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials (Fin r) k)
  have : Module.Flat k A := Module.Flat.of_linearEquiv e.toLinearEquiv
  let _ := deRhamNatModule k A n
  let _ := deRhamNatIsScalarTower k A n
  let η : StrictTuple n r → ↥(invariantForms k A n) := fun I ↦
    evalAtIdentity k A n ⟨coordFormProd e I.val, coordFormProd_mem_grading e I.val⟩
  let evalAtJ : StrictTuple n r →
      (TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A) →ₗ[k] k := fun J ↦
    (TrivialLieModule.equiv k (TangentLie k A) k).toLinearMap ∘ₗ
      { toFun γ := γ (fun s ↦ polyCoordTangent e (J.val s))
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hpair : ∀ I J : StrictTuple n r,
      evalAtJ J (invariantFormToCE k A n (η I)) = if I = J then 1 else 0 := by
    intro I J
    exact (equiv_invariantFormToCE_evalAtIdentity k A n _ _).trans
      (counit_iterContraction_strictTuple e I J)
  have hspan_A : ∀ x ∈ strictCoordSpan e n, ∃ a : StrictTuple n r → A,
      x = ∑ I : StrictTuple n r, a I • coordFormProd e I.val := by
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
      (fun y₁ y₂ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦
        ⟨a₁ + a₂, by simp [ha₁, ha₂, add_smul, Finset.sum_add_distrib]⟩)
      (fun b y _ ⟨a, ha⟩ ↦
        ⟨b • a, by simp [ha, mul_smul, Finset.smul_sum]⟩) hx
    rcases hy with ⟨I, rfl⟩
    classical
    refine ⟨Pi.single I 1, ?_⟩
    rw [Finset.sum_eq_single I (fun J _ hJI ↦ by rw [Pi.single_eq_of_ne hJI, zero_smul])
      (fun hImem ↦ absurd (Finset.mem_univ I) hImem), Pi.single_eq_same, one_smul]
  have hspan : ∀ ω : ↥(invariantForms k A n), ∃ c : StrictTuple n r → k,
      ω = ∑ I : StrictTuple n r, c I • η I := by
    intro ω
    obtain ⟨a, ha⟩ := hspan_A ω.val
      (exteriorPower_le_strictCoordSpan e n (mem_restrictScalarsIntegerGrading_natCast.mp ω.property.1))
    refine ⟨fun I ↦ Coalgebra.counit (R := k) (a I), ?_⟩
    have hy : (⟨ω.val, ω.property.1⟩ : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) =
        ∑ I : StrictTuple n r,
          a I • (⟨coordFormProd e I.val, coordFormProd_mem_grading e I.val⟩ :
            ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact ha
    have heval := congrArg (evalAtIdentity k A n) hy
    rw [evalAtIdentity_invariant, map_sum] at heval
    refine heval.trans (Finset.sum_congr rfl fun I _ ↦ ?_)
    exact evalAtIdentity_smul_A k A n (a I) _
  constructor
  · intro ω₁ ω₂ h
    have h0 : invariantFormToCE k A n (ω₁ - ω₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨c, hc⟩ := hspan (ω₁ - ω₂)
    suffices ω₁ - ω₂ = 0 from sub_eq_zero.mp this
    rw [hc] at h0 ⊢
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hJ := congrArg (evalAtJ J) h0
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hpair, map_zero] at hJ
    rw [Finset.sum_eq_single J (fun I _ hIJ ↦ by simp [hIJ])
      (fun hJmem ↦ absurd (Finset.mem_univ J) hJmem)] at hJ
    simp only [↓reduceIte, mul_one] at hJ
    rw [hJ, zero_smul]
  · intro α
    let c : StrictTuple n r → k := fun I ↦ evalAtJ I α
    refine ⟨∑ I : StrictTuple n r, c I • η I, ?_⟩
    rw [← sub_eq_zero]
    refine alternatingMap_eq_zero_of_strictTuple e _ fun J ↦ ?_
    apply (TrivialLieModule.equiv k (TangentLie k A) k).injective
    change evalAtJ J (invariantFormToCE k A n (∑ I : StrictTuple n r, c I • η I) - α) =
      TrivialLieModule.equiv k (TangentLie k A) k 0
    simp only [map_sub, map_sum, _root_.map_smul, smul_eq_mul, hpair, map_zero]
    rw [Finset.sum_eq_single J (fun I _ hIJ ↦ by simp [hIJ])
      (fun hJmem ↦ absurd (Finset.mem_univ J) hJmem)]
    simp [c]

end FinModel

section FintypeModel

universe u

variable {k A : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
variable {σ : Type*} [Finite σ] (e : A ≃ₐ[k] MvPolynomial σ k)

include e in
/-- `invariantFormToCE k A n` is bijective in every degree `n` for any commutative Hopf algebra `A`
whose underlying `k`-algebra is isomorphic to `MvPolynomial σ k` with `[Finite σ]`. -/
theorem invariantFormToCE_bijective_of_mvPolynomial (n : ℕ) :
    Function.Bijective (invariantFormToCE k A n) := by
  let _ := Fintype.ofFinite σ
  exact invariantFormToCE_bijective_of_finPoly
    (e.trans (MvPolynomial.renameEquiv k (Fintype.equivFin σ))) n

/-- Degreewise `k`-linear isomorphism between right-invariant `n`-forms on `A` and
Chevalley–Eilenberg `n`-cochains of `TangentLie k A` when `A ≃ₐ[k] MvPolynomial σ k`. -/
def invariantFormToCEEquivOfMvPolynomial (n : ℕ) :
    ↥(invariantForms k A n) ≃ₗ[k]
      (TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A) :=
  LinearEquiv.ofBijective (invariantFormToCE k A n)
    (invariantFormToCE_bijective_of_mvPolynomial e n)

include e in
/-- `invariantFormsToCECochainMap k A` is an isomorphism of cochain complexes when
`A ≃ₐ[k] MvPolynomial σ k` with `[Fintype σ]`. -/
theorem isIso_invariantFormsToCECochainMap_of_mvPolynomial :
    IsIso (invariantFormsToCECochainMap k A) := by
  let invF : ∀ n : ℕ,
      (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A)
        (TangentScalarModule k A)).X n ⟶
        (invariantFormsCochainComplex k A).X n :=
    fun n ↦ ModuleCat.ofHom (invariantFormToCEEquivOfMvPolynomial e n).symm.toLinearMap
  have hhom_inv : ∀ n, (invariantFormsToCECochainMap k A).f n ≫ invF n = 𝟙 _ := fun n ↦
    ModuleCat.hom_ext (LinearMap.ext fun ω ↦
      (invariantFormToCEEquivOfMvPolynomial e n).symm_apply_apply ω)
  have hinv_hom : ∀ n, invF n ≫ (invariantFormsToCECochainMap k A).f n = 𝟙 _ := fun n ↦
    ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (invariantFormToCEEquivOfMvPolynomial e n).apply_symm_apply α)
  refine ⟨⟨{
    f := invF
    comm' := fun i j hij ↦ by
      have hcomm := (invariantFormsToCECochainMap k A).comm i j
      calc invF i ≫ (invariantFormsCochainComplex k A).d i j
        _ = invF i ≫ (invariantFormsCochainComplex k A).d i j ≫
              ((invariantFormsToCECochainMap k A).f j ≫ invF j) := by
            rw [hhom_inv j, Category.comp_id]
        _ = invF i ≫ ((invariantFormsToCECochainMap k A).f i ≫
              (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A)
                (TangentScalarModule k A)).d i j) ≫ invF j := by
            rw [← Category.assoc ((invariantFormsCochainComplex k A).d i j), ← hcomm]
        _ = (invF i ≫ (invariantFormsToCECochainMap k A).f i) ≫
              (TauCeti.LieModule.Cohomology.cochainComplex k (TangentLie k A)
                (TangentScalarModule k A)).d i j ≫ invF j := by
            simp only [Category.assoc]
        _ = _ := by rw [hinv_hom i, Category.id_comp] }, ?_, ?_⟩⟩
  · exact HomologicalComplex.hom_ext _ _ hhom_inv
  · exact HomologicalComplex.hom_ext _ _ hinv_hom

end FintypeModel

end ExoticS4.ArcGroup.Unipotent

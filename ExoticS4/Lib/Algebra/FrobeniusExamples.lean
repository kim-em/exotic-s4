/-
Functorial closure (twists, products, tensors, base change) and classical examples
(matrix algebras and finite group algebras) of symmetric Frobenius algebras.
-/
module

public import ExoticS4.Lib.Algebra.FrobeniusReciprocity

/-!
# Functorial Closure and Classical Examples of Symmetric Frobenius Algebras

Continuing `ExoticS4.Lib.Algebra.FrobeniusReciprocity`: constructs trivial, twisted, product,
tensor, base-change, matrix (`matrixFrob`), and finite group algebra (`groupAlgebraFrob`)
symmetric Frobenius structures, recovering Maschke's theorem.
-/

@[expose] public noncomputable section

namespace ExoticS4.FrobeniusKhovanovAlgebra

open TensorProduct LinearMap
open scoped Polynomial

/-! ### Section 7: Functorial closure and classical examples -/

namespace SymmetricFrobeniusAlgebra

section TrivialAndTwist

variable (R : Type*) [CommRing R]

/-- The trivial 1-dimensional symmetric Frobenius algebra on the base ring `R`, with
`counit = id` and `casimirElem = 1 ⊗ₜ 1`. -/
def trivial : SymmetricFrobeniusAlgebra R R where
  counit := LinearMap.id
  casimirElem := (1 : R) ⊗ₜ[R] (1 : R)
  counit_mul_comm x y := mul_comm x y
  leftContract_leftAct_casimir x := by simp
  rightContract_rightAct_casimir x := by simp

@[simp]
theorem trivial_counit : (trivial R).counit = LinearMap.id := rfl

@[simp]
theorem trivial_casimirElem : (trivial R).casimirElem = (1 : R) ⊗ₜ[R] (1 : R) := rfl

@[simp]
theorem trivial_handleElem : (trivial R).handleElem = 1 := by
  simp [handleElem]

@[simp]
theorem trivial_genusEval (g : ℕ) : (trivial R).genusEval g = 1 := by
  simp [genusEval]

variable {R}
variable {A : Type*} [Ring A] [Algebra R A]

/-- **Central-unit twist** of a symmetric Frobenius algebra `F`: replacing `ε` by
`x ↦ ε (u * x)` for a central unit `u : Aˣ` preserves the symmetric Frobenius structure,
multiplying `casimirElem` and `handleElem` by `u⁻¹`. -/
def twist (F : SymmetricFrobeniusAlgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ Subalgebra.center R A) : SymmetricFrobeniusAlgebra R A where
  counit := F.counit ∘ₗ LinearMap.mulLeft R (u : A)
  casimirElem := leftAct (R := R) (↑u⁻¹ : A) F.casimirElem
  counit_mul_comm x y := by
    have hcu : (u : A) * x = x * (u : A) := (Subalgebra.mem_center_iff.mp hu x).symm
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc, hcu, mul_assoc, F.counit_mul_comm, ← mul_assoc]
  leftContract_leftAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        leftContract (F.counit ∘ₗ LinearMap.mulLeft R (u : A)) z =
          leftContract F.counit (leftAct (R := R) (u : A) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have hcu : (u : A) * x = x * (u : A) := (Subalgebra.mem_center_iff.mp hu x).symm
    rw [hstep, ← leftAct_mul, ← leftAct_mul, hcu, mul_assoc, Units.mul_inv, mul_one]
    exact F.leftContract_leftAct_casimir x
  rightContract_rightAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        rightContract (F.counit ∘ₗ LinearMap.mulLeft R (u : A)) z =
          rightContract F.counit (rightAct (R := R) (u : A) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [rightContract_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          rightAct_tmul]
        rw [F.counit_mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have hcu : (u : A) * x = x * (u : A) := (Subalgebra.mem_center_iff.mp hu x).symm
    rw [hstep, ← rightAct_mul, ← hcu, ← leftAct_rightAct_comm,
      ← F.leftAct_casimirElem_eq_rightAct ((u : A) * x), ← leftAct_mul, ← mul_assoc,
      Units.inv_mul, one_mul, F.leftAct_casimirElem_eq_rightAct x]
    exact F.rightContract_rightAct_casimir x

@[simp]
theorem twist_counit_apply (F : SymmetricFrobeniusAlgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ Subalgebra.center R A) (x : A) :
    (F.twist u hu).counit x = F.counit ((u : A) * x) :=
  rfl

@[simp]
theorem twist_handleElem (F : SymmetricFrobeniusAlgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ Subalgebra.center R A) :
    (F.twist u hu).handleElem = (↑u⁻¹ : A) * F.handleElem := by
  simp [twist, handleElem, mul'_leftAct]

/-- **Scalar unit rescaling** of a symmetric Frobenius algebra `F` by `u : Rˣ`:
`counit' = (u : R) • counit`, `casimirElem' = (↑u⁻¹ : R) • casimirElem`,
`handleElem' = (↑u⁻¹ : R) • handleElem`. -/
def scale (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) : SymmetricFrobeniusAlgebra R A where
  counit := (u : R) • F.counit
  casimirElem := (↑u⁻¹ : R) • F.casimirElem
  counit_mul_comm x y := by simp [F.counit_mul_comm]
  leftContract_leftAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        leftContract ((u : R) • F.counit) z = (u : R) • leftContract F.counit z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [mul_smul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, smul_add]
    rw [map_smul, hstep, map_smul, smul_smul, Units.mul_inv, one_smul]
    exact F.leftContract_leftAct_casimir x
  rightContract_rightAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        rightContract ((u : R) • F.counit) z = (u : R) • rightContract F.counit z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [mul_smul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, smul_add]
    rw [map_smul, hstep, map_smul, smul_smul, Units.mul_inv, one_smul]
    exact F.rightContract_rightAct_casimir x

@[simp]
theorem scale_counit_apply (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) (x : A) :
    (F.scale u).counit x = (u : R) * F.counit x :=
  rfl

@[simp]
theorem scale_casimirElem (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) :
    (F.scale u).casimirElem = (↑u⁻¹ : R) • F.casimirElem :=
  rfl

@[simp]
theorem scale_handleElem (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) :
    (F.scale u).handleElem = (↑u⁻¹ : R) • F.handleElem := by
  simp [scale, handleElem]

theorem scale_genusEval (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) (g : ℕ) :
    (F.scale u).genusEval g = (u : R) * (↑u⁻¹ : R) ^ g * F.genusEval g := by
  simp only [genusEval, scale_counit_apply, scale_handleElem, smul_pow, map_smul, smul_eq_mul]
  ring

/-- The torus invariant `genusEval 1` is invariant under scalar rescaling of the counit. -/
theorem scale_genusEval_one (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) :
    (F.scale u).genusEval 1 = F.genusEval 1 := by
  rw [scale_genusEval, pow_one, Units.mul_inv, one_mul]

end TrivialAndTwist

section Products

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Binary product** of symmetric Frobenius algebras `A × B`, with counit
`(a, b) ↦ ε₁ a + ε₂ b` and Casimir element `(inl ⊗ inl) c₁ + (inr ⊗ inr) c₂`. -/
def prod (F₁ : SymmetricFrobeniusAlgebra R A) (F₂ : SymmetricFrobeniusAlgebra R B) :
    SymmetricFrobeniusAlgebra R (A × B) where
  counit := F₁.counit.comp (LinearMap.fst R A B) + F₂.counit.comp (LinearMap.snd R A B)
  casimirElem :=
    TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) F₁.casimirElem +
      TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) F₂.casimirElem
  counit_mul_comm x y := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Prod.fst_mul, Prod.snd_mul]
    rw [F₁.counit_mul_comm, F₂.counit_mul_comm]
  leftContract_leftAct_casimir x := by
    let ε := F₁.counit.comp (LinearMap.fst R A B) + F₂.counit.comp (LinearMap.snd R A B)
    have h1 : ∀ z : A ⊗[R] A,
        leftContract ε (leftAct (R := R) x
          (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) z)) =
          (leftContract F₁.counit (leftAct (R := R) x.1 z), 0) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have h2 : ∀ z : B ⊗[R] B,
        leftContract ε (leftAct (R := R) x
          (TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) z)) =
          (0, leftContract F₂.counit (leftAct (R := R) x.2 z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change leftContract ε (leftAct (R := R) x
      (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) F₁.casimirElem +
        TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) F₂.casimirElem)) = x
    rw [map_add, map_add, h1, h2, F₁.leftContract_leftAct_casimir, F₂.leftContract_leftAct_casimir]
    ext <;> simp
  rightContract_rightAct_casimir x := by
    let ε := F₁.counit.comp (LinearMap.fst R A B) + F₂.counit.comp (LinearMap.snd R A B)
    have h1 : ∀ z : A ⊗[R] A,
        rightContract ε (rightAct (R := R) x
          (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) z)) =
          (rightContract F₁.counit (rightAct (R := R) x.1 z), 0) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have h2 : ∀ z : B ⊗[R] B,
        rightContract ε (rightAct (R := R) x
          (TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) z)) =
          (0, rightContract F₂.counit (rightAct (R := R) x.2 z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change rightContract ε (rightAct (R := R) x
      (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) F₁.casimirElem +
        TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) F₂.casimirElem)) = x
    rw [map_add, map_add, h1, h2, F₁.rightContract_rightAct_casimir,
      F₂.rightContract_rightAct_casimir]
    ext <;> simp

@[simp]
theorem prod_counit_apply (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (x : A × B) :
    (F₁.prod F₂).counit x = F₁.counit x.1 + F₂.counit x.2 :=
  rfl

@[simp]
theorem prod_handleElem (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) :
    (F₁.prod F₂).handleElem = (F₁.handleElem, F₂.handleElem) := by
  have h1 : ∀ z : A ⊗[R] A,
      LinearMap.mul' R (A × B)
        (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) z) =
        (LinearMap.mul' R A z, 0) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  have h2 : ∀ z : B ⊗[R] B,
      LinearMap.mul' R (A × B)
        (TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) z) =
        (0, LinearMap.mul' R B z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  simp only [prod, handleElem, map_add, h1, h2]
  ext <;> simp

/-- **Additivity of genus evaluation under product**:
`Z_{A × B}(Σ_g) = Z_A(Σ_g) + Z_B(Σ_g)`. -/
@[simp]
theorem prod_genusEval (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (g : ℕ) :
    (F₁.prod F₂).genusEval g = F₁.genusEval g + F₂.genusEval g := by
  simp [genusEval]

/-- **Finite product** of symmetric Frobenius algebras `∀ i : ι, A i`. -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) :
    SymmetricFrobeniusAlgebra R (∀ i : ι, A i) where
  counit := ∑ i : ι, (F i).counit.comp (LinearMap.proj i)
  casimirElem :=
    ∑ i : ι, TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) (F i).casimirElem
  counit_mul_comm x y := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.mul_apply]
    congr 1; ext i; exact (F i).counit_mul_comm (x i) (y i)
  leftContract_leftAct_casimir x := by
    let ε : (∀ i, A i) →ₗ[R] R := ∑ i : ι, (F i).counit.comp (LinearMap.proj i)
    have hcomp : ∀ (i : ι) (z : A i ⊗[R] A i),
        leftContract ε (leftAct (R := R) x
          (TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) z)) =
          Pi.single i (leftContract (F i).counit (leftAct (R := R) (x i) z)) := by
      intro i z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.single_apply, leftAct_tmul,
          leftContract_tmul]
        have hε : ε (x * Pi.single i u) = (F i).counit (x i * u) := by
          simp only [ε, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Pi.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hε]
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, Pi.single_add]
    change leftContract ε (leftAct (R := R) x
      (∑ i : ι, TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i)
        (F i).casimirElem)) = x
    rw [map_sum, map_sum]
    ext j
    simp only [hcomp, Finset.sum_apply, (F _).leftContract_leftAct_casimir]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rightContract_rightAct_casimir x := by
    let ε : (∀ i, A i) →ₗ[R] R := ∑ i : ι, (F i).counit.comp (LinearMap.proj i)
    have hcomp : ∀ (i : ι) (z : A i ⊗[R] A i),
        rightContract ε (rightAct (R := R) x
          (TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) z)) =
          Pi.single i (rightContract (F i).counit (rightAct (R := R) (x i) z)) := by
      intro i z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.single_apply, rightAct_tmul,
          rightContract_tmul]
        have hε : ε (Pi.single i v * x) = (F i).counit (v * x i) := by
          simp only [ε, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Pi.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hε]
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, Pi.single_add]
    change rightContract ε (rightAct (R := R) x
      (∑ i : ι, TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i)
        (F i).casimirElem)) = x
    rw [map_sum, map_sum]
    ext j
    simp only [hcomp, Finset.sum_apply, (F _).rightContract_rightAct_casimir]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem pi_counit_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) (x : ∀ i, A i) :
    (pi F).counit x = ∑ i : ι, (F i).counit (x i) := by
  simp [pi]

@[simp]
theorem pi_handleElem_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) (j : ι) :
    (pi F).handleElem j = (F j).handleElem := by
  have hcomp : ∀ (i : ι) (z : A i ⊗[R] A i),
      LinearMap.mul' R (∀ k, A k)
        (TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) z) =
        Pi.single i (LinearMap.mul' R (A i) z) := by
    intro i z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, Pi.single_add]
  simp only [pi, handleElem, map_sum, hcomp, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem pi_genusEval {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) (g : ℕ) :
    (pi F).genusEval g = ∑ i : ι, (F i).genusEval g := by
  simp [genusEval]

end Products

section TensorAndBaseChange

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Tensor product** of two symmetric Frobenius algebras `A ⊗[R] B`, corresponding to the
disjoint-union product of 2D TQFTs. -/
def tensor (F₁ : SymmetricFrobeniusAlgebra R A) (F₂ : SymmetricFrobeniusAlgebra R B) :
    SymmetricFrobeniusAlgebra R (A ⊗[R] B) where
  counit :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
  casimirElem :=
    TensorProduct.tensorTensorTensorComm R A A B B (F₁.casimirElem ⊗ₜ[R] F₂.casimirElem)
  counit_mul_comm x y := by
    let ε : A ⊗[R] B →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
    have htmul : ∀ a₁ a₂ : A, ∀ b₁ b₂ : B,
        ε ((a₁ ⊗ₜ[R] b₁) * (a₂ ⊗ₜ[R] b₂)) = ε ((a₂ ⊗ₜ[R] b₂) * (a₁ ⊗ₜ[R] b₁)) := by
      intro a₁ a₂ b₁ b₂
      simp [ε, Algebra.TensorProduct.tmul_mul_tmul, F₁.counit_mul_comm, F₂.counit_mul_comm]
    change ε (x * y) = ε (y * x)
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ => exact htmul a₁ a₂ b₁ b₂
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [mul_add, add_mul, hx₁, hx₂]
  leftContract_leftAct_casimir x := by
    let ε : A ⊗[R] B →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
    have hstep : ∀ (a : A) (b : B) (z₁ : A ⊗[R] A) (z₂ : B ⊗[R] B),
        leftContract ε
          (leftAct (R := R) (a ⊗ₜ[R] b)
            (TensorProduct.tensorTensorTensorComm R A A B B (z₁ ⊗ₜ[R] z₂))) =
          leftContract F₁.counit (leftAct (R := R) a z₁) ⊗ₜ[R]
            leftContract F₂.counit (leftAct (R := R) b z₂) := by
      intro a b z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | tmul u₁ v₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul u₂ v₂ =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, leftAct_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, leftContract_tmul, ε, LinearMap.comp_apply,
            TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
            smul_eq_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
          rw [smul_comm]
        | add w₁ w₂ hw₁ hw₂ =>
          simp [TensorProduct.tmul_add, hw₁, hw₂]
      | add w₁ w₂ hw₁ hw₂ =>
        simp [TensorProduct.add_tmul, hw₁, hw₂]
    change leftContract ε
      (leftAct (R := R) x
        (TensorProduct.tensorTensorTensorComm R A A B B (F₁.casimirElem ⊗ₜ[R] F₂.casimirElem))) =
      x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [hstep, F₁.leftContract_leftAct_casimir, F₂.leftContract_leftAct_casimir]
    | add x₁ x₂ h₁ h₂ =>
      rw [leftAct_add, map_add, h₁, h₂]
  rightContract_rightAct_casimir x := by
    let ε : A ⊗[R] B →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
    have hstep : ∀ (a : A) (b : B) (z₁ : A ⊗[R] A) (z₂ : B ⊗[R] B),
        rightContract ε
          (rightAct (R := R) (a ⊗ₜ[R] b)
            (TensorProduct.tensorTensorTensorComm R A A B B (z₁ ⊗ₜ[R] z₂))) =
          rightContract F₁.counit (rightAct (R := R) a z₁) ⊗ₜ[R]
            rightContract F₂.counit (rightAct (R := R) b z₂) := by
      intro a b z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | tmul u₁ v₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul u₂ v₂ =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, rightAct_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, rightContract_tmul, ε, LinearMap.comp_apply,
            TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
            smul_eq_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
          rw [smul_comm]
        | add w₁ w₂ hw₁ hw₂ =>
          simp [TensorProduct.tmul_add, hw₁, hw₂]
      | add w₁ w₂ hw₁ hw₂ =>
        simp [TensorProduct.add_tmul, hw₁, hw₂]
    change rightContract ε
      (rightAct (R := R) x
        (TensorProduct.tensorTensorTensorComm R A A B B (F₁.casimirElem ⊗ₜ[R] F₂.casimirElem))) =
      x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [hstep, F₁.rightContract_rightAct_casimir, F₂.rightContract_rightAct_casimir]
    | add x₁ x₂ h₁ h₂ =>
      rw [rightAct_add, map_add, h₁, h₂]

@[simp]
theorem tensor_counit_tmul (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (a : A) (b : B) :
    (F₁.tensor F₂).counit (a ⊗ₜ[R] b) = F₁.counit a * F₂.counit b :=
  rfl

@[simp]
theorem tensor_handleElem (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) :
    (F₁.tensor F₂).handleElem = F₁.handleElem ⊗ₜ[R] F₂.handleElem := by
  have hstep : ∀ (z₁ : A ⊗[R] A) (z₂ : B ⊗[R] B),
      LinearMap.mul' R (A ⊗[R] B)
        (TensorProduct.tensorTensorTensorComm R A A B B (z₁ ⊗ₜ[R] z₂)) =
        LinearMap.mul' R A z₁ ⊗ₜ[R] LinearMap.mul' R B z₂ := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | tmul u₁ v₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul u₂ v₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, hw₁, hw₂]
    | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.add_tmul, hw₁, hw₂]
  exact hstep F₁.casimirElem F₂.casimirElem

/-- **Multiplicativity of genus evaluation under tensor product**:
`Z_{A ⊗ B}(Σ_g) = Z_A(Σ_g) * Z_B(Σ_g)`. -/
@[simp]
theorem tensor_genusEval (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (g : ℕ) :
    (F₁.tensor F₂).genusEval g = F₁.genusEval g * F₂.genusEval g := by
  rw [genusEval, tensor_handleElem, Algebra.TensorProduct.tmul_pow, tensor_counit_tmul]
  rfl

/-- Canonical `R`-linear map pushing a tensor `A ⊗[R] A` along scalar extension `R → S`
into `(S ⊗[R] A) ⊗[S] (S ⊗[R] A)`. -/
def baseChangeCasimirMap (S : Type*) [CommRing S] [Algebra R S] :
    A ⊗[R] A →ₗ[R] (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => ((1 : S) ⊗ₜ[R] u) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] v)
          map_add' := fun v₁ v₂ => by simp [TensorProduct.tmul_add]
          map_smul' := fun r v => by
            simp only [RingHom.id_apply, TensorProduct.tmul_smul, ← algebraMap_smul S r] }
      map_add' := fun u₁ u₂ => by ext v; simp [TensorProduct.tmul_add, TensorProduct.add_tmul]
      map_smul' := fun r u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          TensorProduct.tmul_smul, ← algebraMap_smul S r, TensorProduct.smul_tmul'] }

@[simp]
theorem baseChangeCasimirMap_tmul (S : Type*) [CommRing S] [Algebra R S] (u v : A) :
    baseChangeCasimirMap (R := R) S (u ⊗ₜ[R] v) = ((1 : S) ⊗ₜ[R] u) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] v) :=
  rfl

/-- The underlying `R`-linear base-change counit on `S ⊗[R] A`, sending `s ⊗ₜ a` to
`s * algebraMap R S (F.counit a)`. -/
def baseChangeCounitR (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) : S ⊗[R] A →ₗ[R] S :=
  TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun a => s * algebraMap R S (F.counit a)
          map_add' := fun a₁ a₂ => by simp [mul_add]
          map_smul' := fun r a => by
            rw [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun s₁ s₂ => by ext a; simp [add_mul]
      map_smul' := fun r s => by
        ext a
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, LinearMap.smul_apply,
          RingHom.id_apply]
        ring }

@[simp]
theorem baseChangeCounitR_tmul (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (s : S) (a : A) :
    baseChangeCounitR S F (s ⊗ₜ[R] a) = s * algebraMap R S (F.counit a) :=
  rfl

/-- The `S`-linear base-change counit on `S ⊗[R] A`, sending `s ⊗ₜ a` to
`s * algebraMap R S (F.counit a)`. -/
def baseChangeCounit (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) : S ⊗[R] A →ₗ[S] S where
  toFun := baseChangeCounitR S F
  map_add' := map_add (baseChangeCounitR S F)
  map_smul' s x := by
    induction x using TensorProduct.inductionOn with
    | tmul s' a =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply,
        baseChangeCounitR_tmul, mul_assoc]
    | add x₁ x₂ h₁ h₂ =>
      simp only [smul_add, map_add, h₁, h₂, RingHom.id_apply, smul_eq_mul, mul_add]

@[simp]
theorem baseChangeCounit_tmul (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (s : S) (a : A) :
    baseChangeCounit S F (s ⊗ₜ[R] a) = s * algebraMap R S (F.counit a) :=
  rfl

/-- **Base change** of a symmetric Frobenius algebra `F` along a commutative `R`-algebra `S`:
`S ⊗[R] A` is a symmetric Frobenius `S`-algebra with
`counit (s ⊗ₜ a) = s * algebraMap R S (ε a)`. -/
def baseChange (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) :
    SymmetricFrobeniusAlgebra S (S ⊗[R] A) where
  counit := baseChangeCounit S F
  casimirElem := baseChangeCasimirMap S F.casimirElem
  counit_mul_comm x y := by
    have htmul : ∀ (s₁ s₂ : S) (a₁ a₂ : A),
        (s₁ * s₂) * algebraMap R S (F.counit (a₁ * a₂)) =
          (s₂ * s₁) * algebraMap R S (F.counit (a₂ * a₁)) := by
      intro s₁ s₂ a₁ a₂
      rw [mul_comm s₁ s₂, F.counit_mul_comm]
    induction x using TensorProduct.inductionOn with
    | tmul s₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ a₂ =>
        simpa [Algebra.TensorProduct.tmul_mul_tmul] using htmul s₁ s₂ a₁ a₂
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [mul_add, add_mul, hx₁, hx₂]
  leftContract_leftAct_casimir x := by
    have hstep : ∀ (s : S) (a : A) (z : A ⊗[R] A),
        leftContract (baseChangeCounit S F)
          (leftAct (R := S) (s ⊗ₜ[R] a) (baseChangeCasimirMap S z)) =
          s ⊗ₜ[R] leftContract F.counit (leftAct (R := R) a z) := by
      intro s a z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [baseChangeCasimirMap_tmul, leftAct_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, leftContract_tmul, baseChangeCounit_tmul]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm s, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
      | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    induction x using TensorProduct.inductionOn with
    | tmul s a => rw [hstep, F.leftContract_leftAct_casimir]
    | add x₁ x₂ h₁ h₂ => rw [leftAct_add, map_add, h₁, h₂]
  rightContract_rightAct_casimir x := by
    have hstep : ∀ (s : S) (a : A) (z : A ⊗[R] A),
        rightContract (baseChangeCounit S F)
          (rightAct (R := S) (s ⊗ₜ[R] a) (baseChangeCasimirMap S z)) =
          s ⊗ₜ[R] rightContract F.counit (rightAct (R := R) a z) := by
      intro s a z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [baseChangeCasimirMap_tmul, rightAct_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, rightContract_tmul, baseChangeCounit_tmul]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm s, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
      | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    induction x using TensorProduct.inductionOn with
    | tmul s a => rw [hstep, F.rightContract_rightAct_casimir]
    | add x₁ x₂ h₁ h₂ => rw [rightAct_add, map_add, h₁, h₂]

@[simp]
theorem baseChange_counit_tmul (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (s : S) (a : A) :
    (F.baseChange S).counit (s ⊗ₜ[R] a) = s * algebraMap R S (F.counit a) :=
  rfl

@[simp]
theorem baseChange_handleElem (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) :
    (F.baseChange S).handleElem = (1 : S) ⊗ₜ[R] F.handleElem := by
  have hstep : ∀ z : A ⊗[R] A,
      LinearMap.mul' S (S ⊗[R] A) (baseChangeCasimirMap S z) =
        (1 : S) ⊗ₜ[R] LinearMap.mul' R A z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
  exact hstep F.casimirElem

/-- **Base-change compatibility of genus evaluation**:
`Z_{S ⊗_R A}(Σ_g) = algebraMap R S (Z_A(Σ_g))`. -/
@[simp]
theorem baseChange_genusEval (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (g : ℕ) :
    (F.baseChange S).genusEval g = algebraMap R S (F.genusEval g) := by
  rw [genusEval, baseChange_handleElem, Algebra.TensorProduct.tmul_pow, one_pow,
    baseChange_counit_tmul, one_mul]
  rfl

end TensorAndBaseChange

section MatrixAndGroupAlgebras

variable (R : Type*) [CommRing R]

/-- **Matrix algebra symmetric Frobenius structure** on `Matrix n n R`, with trace counit
`Matrix.traceLinearMap n R R` and Casimir element `∑ i, ∑ j, E_{i,j} ⊗ₜ E_{j,i}`. -/
def matrixFrob (n : Type*) [Fintype n] [DecidableEq n] :
    SymmetricFrobeniusAlgebra R (Matrix n n R) :=
  ofDualCoords (Finset.univ : Finset (n × n))
    (fun p => Matrix.single p.1 p.2 (1 : R))
    (fun p => Matrix.single p.2 p.1 (1 : R))
    (Matrix.traceLinearMap n R R)
    (fun X Y => Matrix.trace_mul_comm X Y)
    (fun X => by
      ext a b
      simp only [Matrix.traceLinearMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j : n,
          (X * Matrix.single i j (1 : R)).trace * Matrix.single j i (1 : R) a b =
            if j = a ∧ i = b then X a b else 0 := by
        intro i j
        rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul, Matrix.single_apply]
        by_cases h : j = a ∧ i = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro i _ hib
        apply Finset.sum_eq_zero
        intro j _
        simp [hib]
      · intro hb; exact absurd (Finset.mem_univ b) hb)
    (fun X => by
      ext a b
      simp only [Matrix.traceLinearMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j : n,
          (Matrix.single j i (1 : R) * X).trace * Matrix.single i j (1 : R) a b =
            if i = a ∧ j = b then X a b else 0 := by
        intro i j
        rw [Matrix.trace_single_mul, one_smul, Matrix.single_apply]
        by_cases h : i = a ∧ j = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia
        apply Finset.sum_eq_zero
        intro j _
        simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha)

@[simp]
theorem matrixFrob_counit (n : Type*) [Fintype n] [DecidableEq n] :
    (matrixFrob R n).counit = Matrix.traceLinearMap n R R :=
  rfl

/-- The handle element of `Matrix n n R` is `(Fintype.card n : R) • 1`. -/
@[simp]
theorem matrixFrob_handleElem (n : Type*) [Fintype n] [DecidableEq n] :
    (matrixFrob R n).handleElem = (Fintype.card n : R) • (1 : Matrix n n R) := by
  change LinearMap.mul' R (Matrix n n R)
    (∑ p : n × n, Matrix.single p.1 p.2 (1 : R) ⊗ₜ[R] Matrix.single p.2 p.1 (1 : R)) = _
  rw [map_sum, Fintype.sum_prod_type]
  ext a b
  simp only [LinearMap.mul'_apply, Matrix.sum_apply, Matrix.single_mul_single_same, one_mul,
    Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      apply Finset.sum_eq_zero
      intro j _
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]

/-- The closed genus-`g` 2D TQFT invariant of `Matrix n n R` is `n ^ (g + 1)`. -/
@[simp]
theorem matrixFrob_genusEval (n : Type*) [Fintype n] [DecidableEq n] (g : ℕ) :
    (matrixFrob R n).genusEval g = (Fintype.card n : R) ^ (g + 1) := by
  simp [genusEval, smul_pow, pow_succ]

/-- **Unconditional separability of matrix algebras**: for any nonempty finite index type `n`
with basepoint `i₀ : n`, `e = ∑ i : n, E_{i, i₀} ⊗ₜ E_{i₀, i}` is a separability idempotent of
`Matrix n n R` over ANY commutative ring `R` (without requiring `n` to be invertible!). -/
theorem matrix_separabilityIdempotent (n : Type*) [Fintype n] [DecidableEq n] (i₀ : n) :
    IsSeparabilityIdempotent R (Matrix n n R)
      (∑ i : n, Matrix.single i i₀ (1 : R) ⊗ₜ[R] Matrix.single i₀ i (1 : R)) where
  mul'_eq_one := by
    rw [map_sum]
    ext a b
    simp only [LinearMap.mul'_apply, Matrix.single_mul_single_same, one_mul, Matrix.sum_apply,
      Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hia : i = a
      · subst hia; simp [hab]
      · simp [hia]
  leftAct_eq_rightAct X := by
    rw [map_sum, map_sum]
    have hmulL : ∀ i : n,
        X * Matrix.single i i₀ (1 : R) = ∑ k : n, X k i • Matrix.single k i₀ (1 : R) := by
      intro i
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hb : i₀ = b
      · subst hb
        rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp [hb]
    have hmulR : ∀ k : n,
        Matrix.single i₀ k (1 : R) * X = ∑ i : n, X k i • Matrix.single i₀ i (1 : R) := by
      intro k
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases ha : i₀ = a
      · subst ha
        rw [Finset.sum_eq_single k, Finset.sum_eq_single b]
        · simp
        · intro i _ hib; simp [hib]
        · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [ha]
    simp only [leftAct_tmul, rightAct_tmul, hmulL, hmulR, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    exact Finset.sum_comm

/-- The canonical counit `f ↦ f.coeff 1` on a finite group algebra `MonoidAlgebra R G`. -/
def groupAlgebraCounit (G : Type*) [Group G] : MonoidAlgebra R G →ₗ[R] R where
  toFun f := f.coeff 1
  map_add' f g := by simp
  map_smul' r f := by simp

@[simp]
theorem groupAlgebraCounit_apply (G : Type*) [Group G] (f : MonoidAlgebra R G) :
    groupAlgebraCounit R G f = f.coeff 1 :=
  rfl

/-- **Group algebra symmetric Frobenius structure** on `MonoidAlgebra R G` for a finite group `G`,
with trace `ε(f) = f.coeff 1` and Casimir element `∑ g : G, single g 1 ⊗ₜ single g⁻¹ 1`. -/
def groupAlgebraFrob (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    SymmetricFrobeniusAlgebra R (MonoidAlgebra R G) :=
  ofDualCoords (Finset.univ : Finset G)
    (fun g => MonoidAlgebra.single g (1 : R))
    (fun g => MonoidAlgebra.single g⁻¹ (1 : R))
    (groupAlgebraCounit R G)
    (fun f₁ f₂ => by
      simp only [groupAlgebraCounit_apply, MonoidAlgebra.coeff_mul]
      have h1 : ∀ x y : MonoidAlgebra R G,
          (x.coeff.sum fun m₁ r₁ => y.coeff.sum fun m₂ r₂ =>
            if m₁ * m₂ = (1 : G) then r₁ * r₂ else 0) =
            ∑ g : G, x.coeff g * y.coeff g⁻¹ := by
        intro x y
        rw [Finsupp.sum_fintype _ _ (by intro g; simp)]
        congr 1; ext g
        rw [Finsupp.sum_fintype _ _ (by intro h; simp)]
        rw [Finset.sum_eq_single g⁻¹]
        · simp
        · intro h _ hne
          have hmul : g * h ≠ 1 := fun h1 => hne (eq_inv_of_mul_eq_one_right h1)
          simp [hmul]
        · intro hg; exact absurd (Finset.mem_univ g⁻¹) hg
      rw [h1, h1]
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
      simp [mul_comm])
    (fun f => by
      simp only [groupAlgebraCounit_apply]
      have hcoeff : ∀ g : G,
          (f * MonoidAlgebra.single g (1 : R)).coeff 1 = f.coeff g⁻¹ := by
        intro g
        have h := MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := f) (m := g) (r := (1 : R))
          (m₁ := (1 : G)) g⁻¹ (by intro m' _; simp [mul_eq_one_iff_eq_inv])
        simp [h]
      simp_rw [hcoeff]
      ext h
      rw [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom h)
        (∑ g : G, (f.coeff g⁻¹ • MonoidAlgebra.single g⁻¹ (1 : R)).coeff) = f.coeff h
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      rw [Finset.sum_eq_single h⁻¹]
      · simp
      · intro g _ hne
        have hne' : g⁻¹ ≠ h := fun heq => hne (by rw [← heq, inv_inv])
        simp [Ne.symm hne']
      · intro hh; exact absurd (Finset.mem_univ h⁻¹) hh)
    (fun f => by
      simp only [groupAlgebraCounit_apply]
      have hcoeff : ∀ g : G,
          (MonoidAlgebra.single g⁻¹ (1 : R) * f).coeff 1 = f.coeff g := by
        intro g
        rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (by intro a; simp)]
        rw [Finset.sum_eq_single g⁻¹]
        · rw [Finsupp.sum_fintype _ _ (by intro b; simp)]
          rw [Finset.sum_eq_single g]
          · simp
          · intro b _ hbg
            have hne : g⁻¹ * b ≠ 1 := fun h1 => hbg (inv_mul_eq_one.mp h1).symm
            simp [hne]
          · intro hg; exact absurd (Finset.mem_univ g) hg
        · intro a _ ha
          simp [MonoidAlgebra.coeff_single, ha.symm]
        · intro hg; exact absurd (Finset.mem_univ g⁻¹) hg
      simp_rw [hcoeff]
      ext h
      rw [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom h)
        (∑ g : G, (f.coeff g • MonoidAlgebra.single g (1 : R)).coeff) = f.coeff h
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      rw [Finset.sum_eq_single h]
      · simp
      · intro g _ hgh; simp [Ne.symm hgh]
      · intro hh; exact absurd (Finset.mem_univ h) hh)

@[simp]
theorem groupAlgebraFrob_counit_apply (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (f : MonoidAlgebra R G) :
    (groupAlgebraFrob R G).counit f = f.coeff 1 :=
  rfl

/-- The handle element of `MonoidAlgebra R G` is `(Fintype.card G : R) • 1`. -/
@[simp]
theorem groupAlgebraFrob_handleElem (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (groupAlgebraFrob R G).handleElem = (Fintype.card G : R) • (1 : MonoidAlgebra R G) := by
  simp only [groupAlgebraFrob, handleElem, ofDualCoords_casimirElem, map_sum, LinearMap.mul'_apply,
    MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, Finset.sum_const, Finset.card_univ,
    ← MonoidAlgebra.one_def]
  rw [Nat.cast_smul_eq_nsmul]

/-- The closed genus-`g` 2D TQFT invariant of `MonoidAlgebra R G` is `|G| ^ g`. -/
@[simp]
theorem groupAlgebraFrob_genusEval (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : ℕ) :
    (groupAlgebraFrob R G).genusEval g = (Fintype.card G : R) ^ g := by
  simp [genusEval, MonoidAlgebra.one_def]

/-- **Maschke's separability idempotent** for `MonoidAlgebra R G`: when `|G|` is a unit `u : Rˣ`,
`(↑u⁻¹ : R) • ∑ g : G, single g 1 ⊗ₜ single g⁻¹ 1` is a separability idempotent. -/
theorem groupAlgebra_separabilityIdempotent (G : Type*) [Group G] [Fintype G]
    (u : Rˣ) (hu : (u : R) = (Fintype.card G : R)) :
    IsSeparabilityIdempotent R (MonoidAlgebra R G)
      ((↑u⁻¹ : R) •
        ∑ g : G, MonoidAlgebra.single g (1 : R) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R)) := by
  classical
  let uA : (MonoidAlgebra R G)ˣ := Units.map (algebraMap R (MonoidAlgebra R G)).toMonoidHom u
  have huA : (uA : MonoidAlgebra R G) = (groupAlgebraFrob R G).handleElem := by
    change algebraMap R (MonoidAlgebra R G) (u : R) = (groupAlgebraFrob R G).handleElem
    rw [groupAlgebraFrob_handleElem, hu, Algebra.algebraMap_eq_smul_one]
  have hsep := separabilityIdempotent_of_isUnit_handle (groupAlgebraFrob R G) uA huA
  have heq : leftAct (R := R) (↑uA⁻¹ : MonoidAlgebra R G) (groupAlgebraFrob R G).casimirElem =
      (↑u⁻¹ : R) •
        ∑ g : G, MonoidAlgebra.single g (1 : R) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R) := by
    have hinv : (↑uA⁻¹ : MonoidAlgebra R G) = (↑u⁻¹ : R) • (1 : MonoidAlgebra R G) := by
      change algebraMap R (MonoidAlgebra R G) (↑u⁻¹ : R) = _
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hinv, leftAct_smul, leftAct_one, LinearMap.id_apply]
    rfl
  rwa [heq] at hsep

/-- **Maschke's splitting theorem** for finite group algebras via Frobenius separability:
if `IsUnit (Fintype.card G : R)`, every `R`-split surjection of `MonoidAlgebra R G`-modules
splits `MonoidAlgebra R G`-linearly. -/
theorem maschke_splitting {G M N : Type*} [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R G) M]
    [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup N] [Module R N] [Module (MonoidAlgebra R G) N]
    [IsScalarTower R (MonoidAlgebra R G) N]
    (hG : IsUnit (Fintype.card G : R))
    (π : M →ₗ[MonoidAlgebra R G] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[MonoidAlgebra R G] M, π ∘ₗ s' = LinearMap.id := by
  obtain ⟨u, hu⟩ := hG
  exact (groupAlgebra_separabilityIdempotent R G u hu).exists_linearMap_section π hs

end MatrixAndGroupAlgebras

end SymmetricFrobeniusAlgebra

end ExoticS4.FrobeniusKhovanovAlgebra

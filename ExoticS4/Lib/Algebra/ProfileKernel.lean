/-
Paper X, Proposition 14.2: kernel of the differential on the length-zero cable piece.
-/
module

public import ExoticS4.Lib.Algebra.SignIdempotents

/-!
# Kernel of the differential on the length-zero cable piece (X l.≈8356-8364)

In the proof of Proposition 14.2 of paper X, the bidegree-`(0, 0)` length-zero part of the joint
cable side is `A₀₀ ⊗_k ⨂_{(i,j) ∈ I × J} k[v_ij]/(v_ij² − 1)` (X l.≈8356-8358). The paper then
argues: "Every sign idempotent in this expression is nonzero and horizontal" (X l.≈8359), "each
sign idempotent detects the differential of its scalar coefficient separately" (X l.≈8361-8362),
and "the universal tangent-vector test above gives exactly `k^{Ω^I}`" (X l.≈8362-8363).

This file proves the commutative algebra behind these three sentences, for a commutative ring
`k`, a `k`-algebra `A` and the profile algebra `P = ProfileAlgebra k σ` of
`ExoticS4.SignIdempotents`.

**Results.**
* `derivation_apply_eq_zero_of_isIdempotentElem`: a derivation of a commutative algebra vanishes
  on idempotents (`D e = 2 e D e` forces `e D e = 0`, hence `D e = 0`; no hypothesis on `2` is
  needed). `derivation_apply_eq_zero_of_mul_self_eq_one`: if `2` is invertible, a derivation
  vanishes on square roots of `1`.
* `derivation_apply_algHom`, `derivation_eq_zero`, `derivation_signIdempotent`: if `2` is
  invertible in `k`, every `k`-derivation kills the image of the profile algebra under any algebra
  map; in particular every `k`-derivation of `P` is zero, and every derivation of `A ⊗_k P` kills
  `1 ⊗ e_ω`. This is the precise sense in which the sign idempotents are horizontal.
* `derivation_eq_rTensor`: a `k`-derivation `D` of `A ⊗_k P` with `D (a ⊗ 1) = ∂ a ⊗ 1` is
  `∂ ⊗ id_P`, so each sign idempotent sees the differential of its coefficient separately.
* `ker_rTensor`, `kerBasis`, `finrank_ker_rTensor`: if `ker ∂ = k · 1`, then
  `ker (∂ ⊗ id_P) = 1 ⊗ P`; if moreover `k → A` is injective, the classes `1 ⊗ e_ω`,
  `ω : σ → ℤˣ`, form a basis of the kernel, which is free of rank `2 ^ |σ|`.
  `ker_derivation` combines this with `derivation_eq_rTensor`.

**Scope.** The hypothesis `ker ∂ = k · 1` is the conclusion of the universal tangent-vector test
of X l.≈8325-8327 (a function on the product killed by its differential at a universal arc is
constant); it stays a hypothesis here. The identification of the length-zero part with
`A₀₀ ⊗_k P` (X l.≈8345-8358) is not treated here.
-/

@[expose] public noncomputable section

namespace ExoticS4.ProfileKernel

open SignIdempotents SignIdempotents.ProfileAlgebra TensorProduct

/-! ### Derivations vanish on idempotents -/

section Derivation

variable {R B M : Type*} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M]
  [Module R M] (D : Derivation R B M)

/-- A derivation of a commutative algebra vanishes on idempotents: `D e = 2 e D e` forces
`e D e = 0` and hence `D e = 0`. -/
theorem derivation_apply_eq_zero_of_isIdempotentElem {e : B} (he : IsIdempotentElem e) :
    D e = 0 := by
  have h : D e = e • D e + e • D e := by
    conv_lhs => rw [← he.eq]
    exact D.leibniz e e
  have h' : e • D e = e • D e + e • D e := by
    conv_lhs => rw [h]
    rw [smul_add, smul_smul, he.eq]
  rw [h, left_eq_add.1 h', add_zero]

/-- If `2` is invertible, a derivation vanishes on every `x` with `x * x = 1`. -/
theorem derivation_apply_eq_zero_of_mul_self_eq_one [Invertible (2 : R)] {x : B}
    (hx : x * x = 1) : D x = 0 := by
  have h1 : x • D x + x • D x = 0 := by rw [← D.leibniz, hx, D.map_one_eq_zero]
  have h : D x + D x = 0 := by
    simpa only [smul_add, smul_smul, hx, one_smul, smul_zero] using congrArg (x • ·) h1
  rw [← one_smul R (D x), ← invOf_mul_self (2 : R), mul_smul, two_smul, h, smul_zero]

end Derivation

/-! ### Derivations kill the profile algebra -/

section Profile

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {σ : Type*}

/-- If `2` is invertible in `k`, every `k`-derivation kills the image of the profile algebra
under any algebra map. -/
theorem derivation_apply_algHom {B M : Type*} [CommRing B] [Algebra k B] [AddCommGroup M]
    [Module B M] [Module k M] (D : Derivation k B M) (f : ProfileAlgebra k σ →ₐ[k] B)
    (x : ProfileAlgebra k σ) : D (f x) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk _ (MvPolynomial.C a) = algebraMap k (ProfileAlgebra k σ) a from rfl,
      AlgHom.commutes, D.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, D.map_add, hp, hq, add_zero]
  | mul_X p s hp =>
    have hv : D (f (v s)) = 0 :=
      derivation_apply_eq_zero_of_mul_self_eq_one D (by rw [← map_mul, ← sq, v_sq, map_one])
    rw [map_mul, map_mul, D.leibniz, hp,
      show Ideal.Quotient.mk _ (MvPolynomial.X s) = v (k := k) s from rfl, hv, smul_zero,
      smul_zero, add_zero]

/-- If `2` is invertible in `k`, every `k`-derivation of the profile algebra is zero. -/
theorem derivation_eq_zero {M : Type*} [AddCommGroup M] [Module (ProfileAlgebra k σ) M]
    [Module k M] (D : Derivation k (ProfileAlgebra k σ) M) : D = 0 :=
  Derivation.ext fun x => by
    simpa using derivation_apply_algHom D (AlgHom.id k _) x

/-- Every `k`-derivation of the profile algebra kills the sign idempotents, since they are
idempotent (X l.≈8359). -/
theorem derivation_signIdempotent [Fintype σ] {M : Type*} [AddCommGroup M]
    [Module (ProfileAlgebra k σ) M] [Module k M] (D : Derivation k (ProfileAlgebra k σ) M)
    (ω : σ → ℤˣ) : D (signIdempotent ω) = 0 :=
  derivation_apply_eq_zero_of_isIdempotentElem D (isIdempotentElem_signIdempotent ω)

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Every `k`-derivation of `A ⊗_k P` kills `1 ⊗ P`; in particular the sign idempotents
`1 ⊗ e_ω` are horizontal (X l.≈8359). -/
theorem derivation_one_tmul {M : Type*} [AddCommGroup M]
    [Module (A ⊗[k] ProfileAlgebra k σ) M] [Module k M]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) M) (p : ProfileAlgebra k σ) :
    D (1 ⊗ₜ p) = 0 :=
  derivation_apply_algHom D Algebra.TensorProduct.includeRight p

/-- A `k`-derivation `D` of `A ⊗_k P` with `D (a ⊗ 1) = ∂ a ⊗ 1` equals `∂ ⊗ id_P`: each sign
idempotent detects the differential of its coefficient separately (X l.≈8361-8362). -/
theorem derivation_eq_rTensor
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1) :
    (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ) =
      δ.rTensor (ProfileAlgebra k σ) := by
  refine TensorProduct.ext' fun a p => ?_
  have h : a ⊗ₜ[k] p = (a ⊗ₜ 1) * (1 ⊗ₜ p) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [LinearMap.rTensor_tmul, Derivation.coeFn_coe, h, D.leibniz, derivation_one_tmul, hD,
    smul_zero, zero_add, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end Profile

/-! ### The kernel of `∂ ⊗ id_P` -/

section Kernel

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {σ : Type*} [Finite σ]

/-- The profile algebra is a free `k`-module, with basis the sign idempotents. -/
instance : Module.Free k (ProfileAlgebra k σ) :=
  Module.Free.of_basis (signBasis k σ)

variable {A : Type*} [Ring A] [Algebra k A] {N : Type*} [AddCommGroup N] [Module k N]

omit [Invertible (2 : k)] [Finite σ] in
/-- `(k → A) ⊗ id_P` is `includeRight` after the identification `k ⊗_k P ≅ P`. -/
theorem rTensor_linearMap :
    (Algebra.linearMap k A).rTensor (ProfileAlgebra k σ) =
      (Algebra.TensorProduct.includeRight : ProfileAlgebra k σ →ₐ[k] A ⊗[k] _).toLinearMap ∘ₗ
        (TensorProduct.lid k (ProfileAlgebra k σ)).toLinearMap := by
  refine TensorProduct.ext' fun r p => ?_
  rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- If the differential `∂ : A → N` has kernel `k · 1` (the conclusion of the universal
tangent-vector test, X l.≈8325-8327, which is a hypothesis here), then the kernel of `∂ ⊗ id_P`
is `1 ⊗ P` (X l.≈8362-8363). -/
theorem ker_rTensor (δ : A →ₗ[k] N)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A)) :
    LinearMap.ker (δ.rTensor (ProfileAlgebra k σ)) =
      LinearMap.range
        (Algebra.TensorProduct.includeRight : ProfileAlgebra k σ →ₐ[k] A ⊗[k] _).toLinearMap := by
  rw [LinearMap.exact_iff.1 (Module.Flat.rTensor_exact _ (LinearMap.exact_iff.2 hδ)),
    rTensor_linearMap, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- If `k → A` is injective, so is `includeRight : P → A ⊗_k P`. -/
theorem includeRight_injective (h : Function.Injective (algebraMap k A)) :
    Function.Injective
      (Algebra.TensorProduct.includeRight : ProfileAlgebra k σ →ₐ[k] A ⊗[k] _) := by
  have := Module.Flat.rTensor_preserves_injective_linearMap (M := ProfileAlgebra k σ)
    (Algebra.linearMap k A) h
  rw [rTensor_linearMap, LinearMap.coe_comp] at this
  exact this.of_comp_right (TensorProduct.lid k (ProfileAlgebra k σ)).surjective

variable (σ) in
/-- If `ker ∂ = k · 1` and `k → A` is injective, the classes `1 ⊗ e_ω`, `ω : σ → ℤˣ`, form a
basis of the kernel of `∂ ⊗ id_P`: the kernel is `k^{Ω^I}` (X l.≈8362-8363). -/
def kerBasis (δ : A →ₗ[k] N) (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A))
    (h : Function.Injective (algebraMap k A)) :
    Module.Basis (σ → ℤˣ) k (LinearMap.ker (δ.rTensor (ProfileAlgebra k σ))) :=
  ((signBasis k σ).map (LinearEquiv.ofInjective _ (includeRight_injective h))).map
    (LinearEquiv.ofEq _ _ (ker_rTensor δ hδ).symm)

@[simp]
theorem kerBasis_apply [Fintype σ] (δ : A →ₗ[k] N)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A))
    (h : Function.Injective (algebraMap k A)) (ω : σ → ℤˣ) :
    (kerBasis σ δ hδ h ω : A ⊗[k] ProfileAlgebra k σ) = 1 ⊗ₜ signIdempotent ω := by
  rw [kerBasis, Module.Basis.map_apply, Module.Basis.map_apply, signBasis_apply]
  rfl

/-- If `ker ∂ = k · 1` and `k → A` is injective, the kernel of `∂ ⊗ id_P` has rank
`2 ^ |σ|` (X l.≈8362-8363). -/
theorem finrank_ker_rTensor [Nontrivial k] (δ : A →ₗ[k] N)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A))
    (h : Function.Injective (algebraMap k A)) :
    Module.finrank k (LinearMap.ker (δ.rTensor (ProfileAlgebra k σ))) = 2 ^ Nat.card σ := by
  rw [Module.finrank_eq_nat_card_basis (kerBasis σ δ hδ h), Nat.card_fun,
    Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int]

end Kernel

/-- Over a field `k`, a nonzero `k`-algebra `A` with `ker ∂ = k · 1` gives a kernel of
`∂ ⊗ id_P` of dimension `2 ^ |σ|` (X l.≈8362-8363). -/
theorem finrank_ker_rTensor_of_field {k : Type*} [Field k] [Invertible (2 : k)] {σ : Type*}
    [Finite σ] {A : Type*} [Ring A] [Nontrivial A] [Algebra k A] {N : Type*} [AddCommGroup N]
    [Module k N] (δ : A →ₗ[k] N)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A)) :
    Module.finrank k (LinearMap.ker (δ.rTensor (ProfileAlgebra k σ))) = 2 ^ Nat.card σ :=
  finrank_ker_rTensor δ hδ (algebraMap k A).injective

/-! ### Horizontal classes of the length-zero cable piece -/

/-- The horizontal classes of `A ⊗_k P`: if `D` is a `k`-derivation of `A ⊗_k P` with
`D (a ⊗ 1) = ∂ a ⊗ 1` and `ker ∂ = k · 1` (the conclusion of the universal tangent-vector test,
X l.≈8325-8327, a hypothesis here), then `ker D = 1 ⊗ P`, spanned by the sign idempotents
`1 ⊗ e_ω` (X l.≈8359-8363). -/
theorem ker_derivation {k : Type*} [CommRing k] [Invertible (2 : k)] {σ : Type*} [Finite σ]
    {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A)) :
    LinearMap.ker (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ) =
      LinearMap.range
        (Algebra.TensorProduct.includeRight : ProfileAlgebra k σ →ₐ[k] A ⊗[k] _).toLinearMap := by
  rw [derivation_eq_rTensor D δ hD, ker_rTensor δ hδ]

end ExoticS4.ProfileKernel

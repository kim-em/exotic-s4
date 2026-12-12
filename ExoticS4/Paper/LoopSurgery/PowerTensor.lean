/-
Paper F, Theorem 6.1: power maps on tensor products and group algebras.
-/
module

public import ExoticS4.Lib.Algebra.ChargeSplitting
public import ExoticS4.Paper.LoopSurgery.HopfPower
public import ExoticS4.Paper.LoopSurgery.SmithChanges

/-!
# Power maps on tensor products and group algebras (F l.≈4055-4058)

In the proof of Theorem F:6.1 the Smith divisors `d₁, …, d_r > 0` of the surgery matrix act on
the factors of `E^{⊗r}`, where `E = k[t, t⁻¹] ⊗ H` is the meridian sphere algebra: "On the `i`th
factor, Lemma 6.5 makes the `dᵢ`th power an automorphism of `H`, while on the Laurent factor it
sends `t` to `t^{dᵢ}`" (F l.≈4055-4057). The `d`th power on the abelian group functor represented
by a commutative cocommutative bialgebra is the `d`th convolution power of the identity
(`powerMap`, F l.≈3891-3893). This file records how it interacts with the decomposition of `E`.

* `powerMap_tensorProduct`: the power map of `A ⊗ B` is the tensor product of the power maps of
  `A` and `B`.
* `powerMap_apply_of_isGroupLikeElem`: the power map sends a group-like element `g` to `g ^ d`.
* `powerMap_single`, `powerMap_eq_mapDomainBialgHom`: on the group algebra `k[G]` of a
  commutative monoid it sends `t^v` to `t^{d v}`, so it is induced by multiplication by `d` on
  `G`; on `k[ℤ^r]` it is the pullback `[d · 1]^*` (`powerMap_eq_pullback`), and on
  `k[t, t⁻¹]` it sends `t^n` to `t^{d n} = (t^n)^d` (`powerMap_T`, `powerMap_T_eq_pow`).
* `BialgHom.comp_powerMap`, `BialgEquiv.powerMap_apply`: power maps commute with bialgebra
  homomorphisms.
* `ChargeSplitting.IsLaurentUnit.powerMap_splittingBialgEquiv`,
  `ChargeSplitting.IsLaurentUnit.powerMap_zpow_mul`: for a commutative cocommutative bialgebra
  `E` with charge splitting `k[t, t⁻¹] ⊗ H ≃ E`, the power map of `E` is the tensor product of the
  power maps of `k[t, t⁻¹]` and of `H` (`isCocomm_chargeZero` makes `H` cocommutative); in
  particular it sends `t^b h` to `t^{d b} · id_H^{*d}(h)`.

**Scope.** Not formalized here: the Hopf algebra `E` of meridian spheres itself (its Koszul signs,
the bigrading) and the computation of the Tor page from these power maps. Only natural powers
`d ≥ 0` are treated (the power map is defined for `d : ℕ`); the paper uses the positive Smith
divisors.
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open WithConv

open scoped TensorProduct

/-! ### Power maps, group-like elements and tensor products -/

section General

variable {k A B : Type*} [Field k] [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A]
  [CommRing B] [Bialgebra k B] [Coalgebra.IsCocomm k B]

/-- The power map as a linear map is the `d`th convolution power of the identity. -/
lemma toConv_powerMap_eq_pow (d : ℕ) :
    toConv (powerMap k A d : A →ₗ[k] A) = toConv (LinearMap.id : A →ₗ[k] A) ^ d :=
  BialgHom.toLinearMap_convPow _ d

/-- The power map as a linear map is the `d`th convolution power of the identity. -/
lemma powerMap_toLinearMap (d : ℕ) :
    (powerMap k A d : A →ₗ[k] A) = ofConv (toConv (LinearMap.id : A →ₗ[k] A) ^ d) := by
  rw [← toConv_powerMap_eq_pow]

/-- The `d`th power map sends a group-like element `g` (`Δ g = g ⊗ g`, `ε g = 1`) to `g ^ d`
(F l.≈4056-4057: on the Laurent factor the `d`th power "sends `t` to `t^d`"). -/
theorem powerMap_apply_of_isGroupLikeElem {g : A} (hg : IsGroupLikeElem k g) (d : ℕ) :
    powerMap k A d g = g ^ d := by
  have key : ∀ n : ℕ, ofConv (toConv (LinearMap.id : A →ₗ[k] A) ^ n) g = g ^ n := by
    intro n
    induction n with
    | zero => simp [hg.counit_eq_one]
    | succ n ih =>
      rw [pow_succ, LinearMap.convMul_apply, hg.comul_eq_tmul_self]
      simp [ih, pow_succ]
  exact (LinearMap.congr_fun (powerMap_toLinearMap (k := k) d) g).trans (key d)

omit [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k B] in
/-- The convolution powers of the identity of `A ⊗ B` are the tensor products of those of `A`
and of `B`. -/
private lemma toConv_id_pow_tensorProduct (n : ℕ) :
    toConv (LinearMap.id : A ⊗[k] B →ₗ[k] A ⊗[k] B) ^ n =
      toConv (TensorProduct.map (ofConv (toConv (LinearMap.id : A →ₗ[k] A) ^ n))
        (ofConv (toConv (LinearMap.id : B →ₗ[k] B) ^ n))) := by
  induction n with
  | zero =>
    refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      ← TensorProduct.smul_tmul', mul_smul]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, ← TensorProduct.map_convMul_map]
    congr 2
    exact TensorProduct.map_id.symm

/-- **Power maps on tensor products** (F l.≈4055-4057): the `d`th power map of `A ⊗ B` is the
tensor product of the `d`th power maps of `A` and of `B`. -/
theorem powerMap_tensorProduct (d : ℕ) :
    powerMap k (A ⊗[k] B) d =
      Bialgebra.TensorProduct.map (powerMap k A d) (powerMap k B d) := by
  refine BialgHom.coe_linearMap_injective (toConv_injective ?_)
  change toConv (powerMap k (A ⊗[k] B) d : A ⊗[k] B →ₗ[k] A ⊗[k] B) =
    toConv (TensorProduct.map (powerMap k A d : A →ₗ[k] A) (powerMap k B d : B →ₗ[k] B))
  rw [toConv_powerMap_eq_pow, powerMap_toLinearMap, powerMap_toLinearMap,
    toConv_id_pow_tensorProduct]

/-- **Naturality of power maps**: a bialgebra homomorphism `e` commutes with the `d`th power
maps, `e ∘ id^{*d} = id^{*d} ∘ e`. -/
theorem _root_.BialgHom.comp_powerMap (e : A →ₐc[k] B) (d : ℕ) :
    e.comp (powerMap k A d) = (powerMap k B d).comp e := by
  refine BialgHom.coe_linearMap_injective (toConv_injective ?_)
  have h₁ : toConv (e.comp (powerMap k A d) : A →ₗ[k] B) =
      AlgHom.convPostcomp (e : A →ₐ[k] B) (toConv (powerMap k A d : A →ₗ[k] A)) := rfl
  have h₂ : toConv ((powerMap k B d).comp e : A →ₗ[k] B) =
      CoalgHom.convPrecomp e.toCoalgHom (toConv (powerMap k B d : B →ₗ[k] B)) := rfl
  rw [h₁, h₂, toConv_powerMap_eq_pow, toConv_powerMap_eq_pow, map_pow, map_pow]
  rfl

/-- **Naturality of power maps**, pointwise for a bialgebra equivalence `e`. -/
theorem _root_.BialgEquiv.powerMap_apply (e : A ≃ₐc[k] B) (d : ℕ) (x : A) :
    e (powerMap k A d x) = powerMap k B d (e x) :=
  DFunLike.congr_fun (e.toBialgHom.comp_powerMap d) x

end General

/-! ### Group algebras -/

section GroupAlgebra

variable {k G : Type*} [Field k] [AddCommMonoid G]

/-- On a group algebra the `d`th power map sends the monomial `t^v` to `t^{d v}`. -/
theorem powerMap_single (d : ℕ) (v : G) (a : k) :
    powerMap k (AddMonoidAlgebra k G) d (AddMonoidAlgebra.single v a) =
      AddMonoidAlgebra.single (d • v) a := by
  have h₁ : AddMonoidAlgebra.single v a = a • AddMonoidAlgebra.single v (1 : k) := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h₁, map_smul, powerMap_apply_of_isGroupLikeElem
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) v),
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- On a group algebra the `d`th power map is induced by multiplication by `d` on the
group. -/
theorem powerMap_eq_mapDomainBialgHom (d : ℕ) :
    powerMap k (AddMonoidAlgebra k G) d =
      AddMonoidAlgebra.mapDomainBialgHom k (d • AddMonoidHom.id G) :=
  BialgHom.coe_toAlgHom_injective <|
    AddMonoidAlgebra.algHom_ext (fun v => by
      change powerMap k (AddMonoidAlgebra k G) d (AddMonoidAlgebra.single v 1) =
        AddMonoidAlgebra.mapDomainBialgHom k (d • AddMonoidHom.id G) (AddMonoidAlgebra.single v 1)
      simp [powerMap_single]) (Subsingleton.elim _ _)

/-- On `k[ℤ^r]` the `d`th power map is the pullback `[d · 1]^*` along the scalar matrix `d · 1`
(F l.≈4056-4057). -/
theorem powerMap_eq_pullback {r : ℕ} (d : ℕ) :
    (powerMap k (AddMonoidAlgebra k (Fin r → ℤ)) d :
        AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)) =
      pullback k ((d : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) :=
  AddMonoidAlgebra.algHom_ext (fun v => by
    change powerMap k (AddMonoidAlgebra k (Fin r → ℤ)) d (AddMonoidAlgebra.single v 1) =
      pullback k ((d : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) (AddMonoidAlgebra.single v 1)
    rw [powerMap_single, pullback_single, exponentMap_apply]
    congr 1
    simp) (Subsingleton.elim _ _)

/-- On `k[t, t⁻¹]` the `d`th power map sends `t^n` to `t^{d n}` (F l.≈4056-4057: "on the Laurent
factor it sends `t` to `t^d`"). -/
theorem powerMap_T (d : ℕ) (n : ℤ) :
    powerMap k (LaurentPolynomial k) d (LaurentPolynomial.T n) =
      LaurentPolynomial.T ((d : ℤ) * n) := by
  rw [← smul_eq_mul, natCast_zsmul]
  exact powerMap_single (G := ℤ) d n 1

/-- On `k[t, t⁻¹]` the `d`th power map sends `t^n` to `(t^n)^d`. -/
theorem powerMap_T_eq_pow (d : ℕ) (n : ℤ) :
    powerMap k (LaurentPolynomial k) d (LaurentPolynomial.T n) = LaurentPolynomial.T n ^ d := by
  rw [powerMap_T, LaurentPolynomial.T_pow, mul_comm]

end GroupAlgebra

end ExoticS4.LoopSurgery

/-! ### Power maps on the meridian sphere algebra `E = k[t, t⁻¹] ⊗ H` -/

namespace ExoticS4.ChargeSplitting

open ExoticS4.LoopSurgery

open scoped TensorProduct

variable {k E : Type*} [Field k] [CommRing E] [Bialgebra k E] {𝓔 : ℤ → Submodule k E}
  [SetLike.GradedMonoid 𝓔] [DirectSum.Decomposition 𝓔]

/-- If `E` is cocommutative, so is the charge-zero factor `H = E₀` with its restricted coalgebra
structure. -/
theorem isCocomm_chargeZero [Coalgebra.IsCocomm k E] (hΔ : ComulMemZero 𝓔) :
    letI := chargeZeroCoalgebra 𝓔 hΔ
    Coalgebra.IsCocomm k (chargeZero 𝓔) := by
  let := chargeZeroCoalgebra 𝓔 hΔ
  refine ⟨LinearMap.ext fun x => map_val_injective 𝓔 ?_⟩
  change TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap
      (TensorProduct.comm k _ _ (chargeZeroComul 𝓔 x)) =
    TensorProduct.map (chargeZero 𝓔).val.toLinearMap (chargeZero 𝓔).val.toLinearMap
      (chargeZeroComul 𝓔 x)
  rw [TensorProduct.map_comm, map_val_chargeZeroComul hΔ, Coalgebra.comm_comul]

namespace IsLaurentUnit

variable [Coalgebra.IsCocomm k E] {t : Eˣ}

/-- **Power maps on `E = k[t, t⁻¹] ⊗ H`** (F l.≈4055-4057): under the charge splitting, the
`d`th power map of `E` is the tensor product of the `d`th power maps of `k[t, t⁻¹]` and of the
charge-zero factor `H`. -/
theorem powerMap_splittingBialgEquiv (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) (d : ℕ) :
    letI := chargeZeroBialgebra 𝓔 hΔ
    haveI := isCocomm_chargeZero hΔ
    ∀ x, powerMap k E d (h.splittingBialgEquiv t hΔ ht x) =
      h.splittingBialgEquiv t hΔ ht
        (Bialgebra.TensorProduct.map (powerMap k (LaurentPolynomial k) d)
          (powerMap k (chargeZero 𝓔) d) x) := by
  let := chargeZeroBialgebra 𝓔 hΔ
  have := isCocomm_chargeZero hΔ
  intro x
  rw [← powerMap_tensorProduct, BialgEquiv.powerMap_apply]

/-- **Power maps on `E = k[t, t⁻¹] ⊗ H`**, explicitly (F l.≈4055-4057): the `d`th power map of `E`
sends `t^b h`, for `h` in the charge-zero factor `H`, to `t^{d b} · id_H^{*d}(h)`. -/
theorem powerMap_zpow_mul (h : IsLaurentUnit 𝓔 t) (hΔ : ComulMemZero 𝓔)
    (ht : IsGroupLikeElem k (t : E)) (d : ℕ) (b : ℤ) (x : chargeZero 𝓔) :
    letI := chargeZeroBialgebra 𝓔 hΔ
    haveI := isCocomm_chargeZero hΔ
    powerMap k E d (((t ^ b : Eˣ) : E) * x) =
      ((t ^ ((d : ℤ) * b) : Eˣ) : E) * (powerMap k (chargeZero 𝓔) d x : E) := by
  let := chargeZeroBialgebra 𝓔 hΔ
  have := isCocomm_chargeZero hΔ
  rw [← h.splittingEquiv_tmul, ← h.coe_splittingBialgEquiv hΔ ht,
    powerMap_splittingBialgEquiv h hΔ ht d, Bialgebra.TensorProduct.map_tmul, powerMap_T,
    h.coe_splittingBialgEquiv hΔ ht, h.splittingEquiv_tmul]

end IsLaurentUnit

end ExoticS4.ChargeSplitting

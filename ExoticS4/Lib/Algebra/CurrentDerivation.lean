/-
Paper X, §8.3: first-order automorphisms of the current algebra `g[u]` are multiples of `d/du`.
-/
module

public import Mathlib

/-!
# Derivations of the current algebra lowering loop order (X l.5123-5127)

In §8.3 of paper X (X l.5123-5127) the first-order part of a graded endomorphism `α` of the
loop group is a derivation `δ` of the current Lie algebra `g[u] = g ⊗ k[u]` (with `g = sl₂`)
which kills the constants and lowers loop order by one with a coefficient independent of the
Lie algebra element:
`α⁎ (u ^ l Y) = u ^ l Y + c_l η u ^ (l - 1) Y` for `l ≥ 1`, and `α⁎ Y = Y`,
i.e. `δ (u ^ l Y) = c_l u ^ (l - 1) Y` and `δ Y = 0`. The paper then applies the Lie bracket to
`u ^ i Y` and `u ^ j Z` with `[Y, Z] ≠ 0` to get `c_{i+j} = c_i + c_j`, hence `c_l = l c_1`,
so that `δ = c_1 d/du`, which the substitution `g(u) ↦ g(u + c_1 η)` integrates.

We formalize this for an arbitrary Lie algebra `L` over a field `k`. The current algebra is
`k[X] ⊗[k] L` with the Lie bracket `⁅s ⊗ x, t ⊗ y⁆ = s t ⊗ ⁅x, y⁆` of
`LieAlgebra.ExtendScalars`, regarded as a Lie algebra over `k`. A first-order automorphism is
recorded by its first-order part, a `LieDerivation k (k[X] ⊗[k] L) (k[X] ⊗[k] L)`. The
hypothesis that `δ` lowers loop order with coefficients independent of `Y` (which the paper
derives from the commutation with the adjoint action of `PGL₂`) is
`∀ l y, δ (X ^ (l + 1) ⊗ₜ y) = c (l + 1) • (X ^ l ⊗ₜ y)` for a function `c : ℕ → k`.

## Main results

* `CurrentAlgebra.derivativeLieDerivation`: `d/du ⊗ id` as a Lie derivation of `k[X] ⊗[k] L`.
* `CurrentAlgebra.coeff_add_of_lie_ne_zero`: `c (i + j) = c i + c j` for `i, j ≥ 1` when some
  bracket `⁅y, z⁆` is nonzero.
* `CurrentAlgebra.coeff_eq_mul_of_lie_ne_zero`: `c l = l * c 1` for `l ≥ 1`.
* `CurrentAlgebra.eq_smul_derivativeLieDerivation`: if moreover `δ` kills the constants, then
  `δ = c 1 • d/du`.

The integration step and the uniqueness argument of the paper are not formalized here.
-/

@[expose] public section

open Polynomial TensorProduct

namespace CurrentAlgebra

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

variable (k L) in
/-- The derivative `d/du ⊗ id` of the current algebra `k[u] ⊗[k] L`, as a Lie derivation over
`k`. -/
noncomputable def derivativeLieDerivation : LieDerivation k (k[X] ⊗[k] L) (k[X] ⊗[k] L) where
  toLinearMap := (derivative : k[X] →ₗ[k] k[X]).rTensor L
  leibniz' a b := by
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ => simp only [add_lie, map_add, h₁, h₂, lie_add]; abel
    | tmul s x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂, add_lie]; abel
      | tmul t y =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
          derivative_mul, add_tmul]
        rw [← lie_skew y x, tmul_neg, sub_neg_eq_add, mul_comm t (derivative s), add_comm]

@[simp]
theorem derivativeLieDerivation_tmul (p : k[X]) (y : L) :
    derivativeLieDerivation k L (p ⊗ₜ y) = derivative p ⊗ₜ y :=
  rfl

/-- The coefficient map `k[X] ⊗[k] L → L` extracting the coefficient of `X ^ n`. -/
noncomputable def coeffMap (n : ℕ) : k[X] ⊗[k] L →ₗ[k] L :=
  (TensorProduct.lid k L).toLinearMap ∘ₗ (lcoeff k n).rTensor L

theorem coeffMap_X_pow_tmul (n : ℕ) (y : L) : coeffMap n ((X ^ n : k[X]) ⊗ₜ[k] y) = y := by
  simp [coeffMap]

/-- A Lie derivation of the current algebra that lowers loop order by one with coefficients
`c` independent of the Lie algebra element satisfies `c (i + j) = c i + c j` for `i, j ≥ 1`,
provided some bracket `⁅y, z⁆` is nonzero (X l.5125-5126). -/
theorem coeff_add_of_lie_ne_zero (δ : LieDerivation k (k[X] ⊗[k] L) (k[X] ⊗[k] L))
    (c : ℕ → k)
    (hδ : ∀ (l : ℕ) (y : L), δ ((X ^ (l + 1) : k[X]) ⊗ₜ y) = c (l + 1) • ((X ^ l : k[X]) ⊗ₜ y))
    {y z : L} (hyz : ⁅y, z⁆ ≠ 0) (i j : ℕ) :
    c (i + 1 + (j + 1)) = c (i + 1) + c (j + 1) := by
  have key := δ.apply_lie_eq_add ((X ^ (i + 1) : k[X]) ⊗ₜ y) ((X ^ (j + 1) : k[X]) ⊗ₜ z)
  have hij : i + 1 + (j + 1) = (i + j + 1) + 1 := by omega
  rw [LieAlgebra.ExtendScalars.bracket_tmul, ← pow_add, hij, hδ, hδ, hδ] at key
  simp only [smul_tmul', LieAlgebra.ExtendScalars.bracket_tmul, mul_smul_comm, smul_mul_assoc,
    ← pow_add, show i + 1 + j = i + j + 1 by omega, show i + (j + 1) = i + j + 1 by omega] at key
  have := congrArg (coeffMap (i + j + 1)) key
  simp only [map_add, coeffMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearMap.rTensor_tmul, lcoeff_apply, smul_eq_C_mul, coeff_C_mul,
    coeff_X_pow_self, TensorProduct.lid_tmul, mul_one, ← add_smul] at this
  rw [hij, add_comm (c (i + 1))]
  exact smul_left_injective k hyz this

/-- Under the hypotheses of `coeff_add_of_lie_ne_zero`, `c l = l * c 1` for `l ≥ 1`
(X l.5126). -/
theorem coeff_eq_mul_of_lie_ne_zero (δ : LieDerivation k (k[X] ⊗[k] L) (k[X] ⊗[k] L))
    (c : ℕ → k)
    (hδ : ∀ (l : ℕ) (y : L), δ ((X ^ (l + 1) : k[X]) ⊗ₜ y) = c (l + 1) • ((X ^ l : k[X]) ⊗ₜ y))
    {y z : L} (hyz : ⁅y, z⁆ ≠ 0) (l : ℕ) :
    c (l + 1) = (l + 1 : ℕ) * c 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [coeff_add_of_lie_ne_zero δ c hδ hyz l 0, ih]
    push_cast
    ring

/-- A Lie derivation of the current algebra which kills the constants and lowers loop order by
one with coefficients independent of the Lie algebra element is `c 1 • d/du`, provided some
bracket `⁅y, z⁆` is nonzero (X l.5123-5127). -/
theorem eq_smul_derivativeLieDerivation (δ : LieDerivation k (k[X] ⊗[k] L) (k[X] ⊗[k] L))
    (c : ℕ → k) (hδ₀ : ∀ y : L, δ ((1 : k[X]) ⊗ₜ y) = 0)
    (hδ : ∀ (l : ℕ) (y : L), δ ((X ^ (l + 1) : k[X]) ⊗ₜ y) = c (l + 1) • ((X ^ l : k[X]) ⊗ₜ y))
    {y z : L} (hyz : ⁅y, z⁆ ≠ 0) :
    δ = c 1 • derivativeLieDerivation k L := by
  have hmon : ∀ (n : ℕ) (w : L),
      δ ((X ^ n : k[X]) ⊗ₜ w) = c 1 • derivativeLieDerivation k L ((X ^ n : k[X]) ⊗ₜ w) := by
    intro n w
    cases n with
    | zero => simp only [pow_zero, hδ₀, derivativeLieDerivation_tmul, derivative_one, zero_tmul,
        smul_zero]
    | succ n =>
      rw [hδ, coeff_eq_mul_of_lie_ne_zero δ c hδ hyz, derivativeLieDerivation_tmul,
        derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul, ← smul_tmul', smul_smul,
        mul_comm]
  apply LieDerivation.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul p w =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_tmul, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, ← smul_tmul', map_smul, map_smul, hmon]
      rfl

end CurrentAlgebra

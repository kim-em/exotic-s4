/-
The cobracket of `𝔰𝔩₂[u]` dual to the bracket of `u⁻¹ 𝔰𝔩₂[u⁻¹]`, and its codifferential.
-/
module

public import ExoticS4.Lib.ArcGroup.Codifferential
public import ExoticS4.Lib.ArcGroup.CurrentCohomology
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The cobracket of the polynomial current algebra of `𝔰𝔩₂`

The residue pairing with the trace form identifies the restricted dual of `u 𝔰𝔩₂[u]` with
`u⁻¹ 𝔰𝔩₂[u⁻¹]`. The bracket of the latter dualises to the cobracket

  `δ(z uᵐ) = ½ ∑_{i=1}^{m-1} ∑_a (x_a uⁱ) ⊗ (⁅z, x^a⁆ u^{m-i})`

on `𝔰𝔩₂[u]`, where `x_a`, `x^a` are dual bases of `𝔰𝔩₂` for the trace form: `(e, f)`, `(f, e)`,
`(h, h/2)`. It kills constants and linear currents. Its codifferential
`ExoticS4.ArcGroup.currentCodiff` is the operator `∂` of the Laplacian identity

  `d ∂ + ∂ d = 2 E - ½ Ω`

of `ExoticS4/Lib/ArcGroup/STATUS.md` (step C), where `E = u d/du`. The identity is not proved
here.

## Main definitions

* `ExoticS4.ArcGroup.splitPow`: `uᵐ ↦ ∑_{i=1}^{m-1} uⁱ ⊗ u^{m-i}`.
* `ExoticS4.ArcGroup.casimirBracket`: `z ↦ ∑_a x_a ⊗ ⁅z, x^a⁆`.
* `ExoticS4.ArcGroup.cobracket`: the cobracket `δ` of `𝔰𝔩₂[u]`.
* `ExoticS4.ArcGroup.currentCodiff`: its codifferential on alternating forms.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear

namespace ExoticS4.ArcGroup

variable (k : Type) [Field k]

/-- The raising element `e` of `𝔰𝔩₂`. -/
def slE : sl (Fin 2) k := single 0 1 (by decide) 1

/-- The lowering element `f` of `𝔰𝔩₂`. -/
def slF : sl (Fin 2) k := single 1 0 (by decide) 1

/-- The Cartan element `h` of `𝔰𝔩₂`. -/
def slH : sl (Fin 2) k := singleSubSingle 0 1 1

/-- `uᵐ ↦ ∑_{i=1}^{m-1} uⁱ ⊗ u^{m-i}`: the dual of multiplication on `u⁻¹ k[u⁻¹]`. -/
def splitPow : k[X] →ₗ[k] k[X] ⊗[k] k[X] :=
  (Polynomial.basisMonomials k).constr k fun m =>
    ∑ i ∈ Finset.Ico 1 m, (monomial i (1 : k)) ⊗ₜ[k] (monomial (m - i) (1 : k))

theorem splitPow_monomial (m : ℕ) :
    splitPow k (monomial m 1) =
      ∑ i ∈ Finset.Ico 1 m, (monomial i (1 : k)) ⊗ₜ[k] (monomial (m - i) (1 : k)) := by
  have h : monomial m (1 : k) = Polynomial.basisMonomials k m := by simp
  rw [splitPow, h, Module.Basis.constr_basis]

/-- `z ↦ ∑_a x_a ⊗ ⁅z, x^a⁆ = e ⊗ ⁅z, f⁆ + f ⊗ ⁅z, e⁆ + ½ h ⊗ ⁅z, h⁆`: the bracket of `1 ⊗ z`
with the Casimir tensor of the trace form. -/
def casimirBracket : sl (Fin 2) k →ₗ[k] sl (Fin 2) k ⊗[k] sl (Fin 2) k where
  toFun z := slE k ⊗ₜ[k] ⁅z, slF k⁆ + slF k ⊗ₜ[k] ⁅z, slE k⁆ +
    (2⁻¹ : k) • (slH k ⊗ₜ[k] ⁅z, slH k⁆)
  map_add' z z' := by simp only [add_lie, TensorProduct.tmul_add, smul_add]; abel
  map_smul' c z := by
    simp only [smul_lie, TensorProduct.tmul_smul, smul_add, RingHom.id_apply, smul_comm c]

/-- **The cobracket** of `𝔰𝔩₂[u]`:
`δ(z uᵐ) = ½ ∑_{i=1}^{m-1} ∑_a (x_a uⁱ) ⊗ (⁅z, x^a⁆ u^{m-i})`. -/
def cobracket : PolyCurrents k →ₗ[k] PolyCurrents k ⊗[k] PolyCurrents k :=
  (2⁻¹ : k) • ((TensorProduct.tensorTensorTensorComm k k[X] k[X]
      (sl (Fin 2) k) (sl (Fin 2) k)).toLinearMap ∘ₗ
    TensorProduct.map (splitPow k) (casimirBracket k))

/-- The cobracket kills constant currents. -/
theorem cobracket_const (z : sl (Fin 2) k) : cobracket k ((1 : k[X]) ⊗ₜ[k] z) = 0 := by
  have h : splitPow k (1 : k[X]) = 0 := by
    rw [← monomial_zero_one, splitPow_monomial]
    simp
  simp [cobracket, h]

/-- **The codifferential** `∂` on alternating forms on `𝔰𝔩₂[u]`, dual to the Koszul boundary of
`u⁻¹ 𝔰𝔩₂[u⁻¹]`. -/
def currentCodiff (n : ℕ) :
    (PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] k) →ₗ[k] PolyCurrents k [⋀^Fin n]→ₗ[k] k :=
  codiff (cobracket k) n

end ExoticS4.ArcGroup

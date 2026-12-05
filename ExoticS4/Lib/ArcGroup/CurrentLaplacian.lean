/-
The Laplacian identity for `𝔰𝔩₂[u]`: operators and the degree-one case.
-/
module

public import ExoticS4.Lib.ArcGroup.LaplacianOperators
public import ExoticS4.Lib.ArcGroup.Sl2Casimir
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The Laplacian identity for `𝔰𝔩₂[u]` in degree one

For `L = 𝔰𝔩₂[u]` (`PolyCurrents k`) with its cobracket `δ` (`cobracket k`), this file sets up the
right-hand side `T = 2 L_E - ½ Ω` of the Laplacian identity, with `E = u d/du` (`euler`) and
`Ω` the Casimir operator of the constant currents, and proves identity (a) of
`ExoticS4/Lib/ArcGroup/STATUS.md`:

* `bracket_cobracket_monomial`: `bracket (δ (z uᵐ)) = -2 (m - 1) z uᵐ`;
* `laplacian_one_eq`: `d ∂ + ∂ d = T` on `1`-forms vanishing on constant currents.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear AlternatingMap TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup

section Generic

variable {R L N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N] [LieModule.IsTrivial L N]

/-- For trivial coefficients, `ι_{a ⊗ b} d ω = -ω ⁅a, b⁆` on `1`-forms. -/
theorem contract₂_d_one (t : L ⊗[R] L) (ω : L [⋀^Fin 1]→ₗ[R] N) :
    contract₂ t (d R L N 1 ω) = -ω.curryLeft (LieModule.toModuleHom R L L t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp [curryLeft_sub, curryLeft_lie, lie_zeroForm]
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht', neg_add]

end Generic

variable (k : Type) [Field k]

/-- The Euler operator `u d/du` on polynomials. -/
def eulerPoly : k[X] →ₗ[k] k[X] := LinearMap.mulLeft k X ∘ₗ Polynomial.derivative

@[simp]
theorem eulerPoly_monomial (m : ℕ) (a : k) :
    eulerPoly k (monomial m a) = (m : k) • monomial m a := by
  rcases m with _ | m
  · simp [eulerPoly]
  · simp [eulerPoly, ← monomial_one_one_eq_X, monomial_mul_monomial,
      smul_monomial, mul_comm]

/-- The Euler derivation `E = u d/du` of `𝔰𝔩₂[u]`. -/
def euler : PolyCurrents k →ₗ[k] PolyCurrents k := (eulerPoly k).rTensor _

/-- The constant currents `e, f, h`. -/
def constE : PolyCurrents k := 1 ⊗ₜ[k] slE k

@[inherit_doc constE]
def constF : PolyCurrents k := 1 ⊗ₜ[k] slF k

@[inherit_doc constE]
def constH : PolyCurrents k := 1 ⊗ₜ[k] slH k

/-- The adjoint Casimir of the constant currents acts on `𝔰𝔩₂[u]` by `4`. -/
theorem casAd_polyCurrents [CharZero k] (x : PolyCurrents k) :
    casAd (constE k) (constF k) (constH k) (2⁻¹ : k) x = (4 : k) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul p z =>
    simp only [casAd_apply, constE, constF, constH, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_smul, casAd_sl2]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- The bracket of a reordered tensor `(p ⊗ a) ⊗ (q ⊗ b)`. -/
theorem toModuleHom_tensorTensorTensorComm (p q : k[X])
    (τ : sl (Fin 2) k ⊗[k] sl (Fin 2) k) :
    LieModule.toModuleHom k (PolyCurrents k) (PolyCurrents k)
        (TensorProduct.tensorTensorTensorComm k k[X] k[X] _ _ ((p ⊗ₜ[k] q) ⊗ₜ[k] τ)) =
      (p * q) ⊗ₜ[k] LieModule.toModuleHom k (sl (Fin 2) k) (sl (Fin 2) k) τ := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b => simp [LieAlgebra.ExtendScalars.bracket_tmul]
  | add τ τ' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']

/-- The bracket of `casimirBracket z` is `-4 z`. -/
theorem toModuleHom_casimirBracket [CharZero k] (z : sl (Fin 2) k) :
    LieModule.toModuleHom k (sl (Fin 2) k) (sl (Fin 2) k) (casimirBracket k z) =
      -((4 : k) • z) := by
  have h := casAd_sl2 k z
  simp only [casimirBracket, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    LieModule.toModuleHom_apply]
  rw [← h, ← lie_skew z (slF k), ← lie_skew z (slE k), ← lie_skew z (slH k)]
  simp only [lie_neg]
  module

/-- **Identity (a)**: `bracket (δ (z uᵐ)) = -2 (m - 1) z uᵐ` (and `0` for `m = 0`). -/
theorem bracket_cobracket_monomial [CharZero k] (m : ℕ) (z : sl (Fin 2) k) :
    LieModule.toModuleHom k (PolyCurrents k) (PolyCurrents k)
        (cobracket k (monomial m (1 : k) ⊗ₜ[k] z)) =
      -((2 * ((m - 1 : ℕ) : k)) • (monomial m (1 : k) ⊗ₜ[k] z)) := by
  simp only [cobracket, LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    splitPow_monomial, TensorProduct.sum_tmul, map_sum, map_smul, LinearEquiv.coe_toLinearMap,
    toModuleHom_tensorTensorTensorComm, toModuleHom_casimirBracket, monomial_mul_monomial, mul_one]
  rw [Finset.sum_congr rfl (g := fun _ => monomial m (1 : k) ⊗ₜ[k] (-((4 : k) • z)))
    (fun i hi => by rw [Nat.add_sub_cancel' (Finset.mem_Ico.mp hi).2.le])]
  simp only [Finset.sum_const, Nat.card_Ico, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
    smul_neg, ← Nat.cast_smul_eq_nsmul k]
  module

/-- The coefficient module: `k` with the trivial action of `𝔰𝔩₂[u]`. -/
abbrev Coeff : Type := TrivialLieModule k (PolyCurrents k) k

/-- The forms on `𝔰𝔩₂[u]` that vanish as soon as one argument is a constant current. -/
def vanishOnConst (n : ℕ) : Submodule k (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :=
  (constCurrents k).toLieSubmodule.toSubmodule.conormalForms (Fin n) (Coeff k)

variable {k}

theorem curryLeft_mem_vanishOnConst {n : ℕ} {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k (n + 1)) (x : PolyCurrents k) :
    ω.curryLeft x ∈ vanishOnConst k n := by
  rw [vanishOnConst, Submodule.mem_conormalForms] at hω ⊢
  intro v j hv
  rw [curryLeft_apply_apply]
  exact hω _ j.succ (by simpa using hv)

theorem curryLeft_const_eq_zero {n : ℕ} {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k (n + 1)) (z : sl (Fin 2) k) :
    ω.curryLeft ((1 : k[X]) ⊗ₜ[k] z) = 0 := by
  rw [vanishOnConst, Submodule.mem_conormalForms] at hω
  ext w
  rw [curryLeft_apply_apply]
  have hz : (1 : k[X]) ⊗ₜ[k] z ∈ constCurrents k := ⟨z, rfl⟩
  exact hω _ 0 (by simpa using hz)

variable (k)

/-- The right-hand side `T = 2 L_E - ½ Ω` of the Laplacian identity for `𝔰𝔩₂[u]`. -/
def currentRHS (n : ℕ) :
    (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k] PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k :=
  laplacianRHS (euler k) (constE k) (constF k) (constH k) (2⁻¹ : k) n

/-- **The Laplacian identity in degree one**: `d ∂ + ∂ d = 2 L_E - ½ Ω` on `1`-forms on `𝔰𝔩₂[u]`
vanishing on constant currents. -/
theorem laplacian_one_eq [CharZero k] (ω : PolyCurrents k [⋀^Fin 1]→ₗ[k] Coeff k)
    (hω : ω ∈ vanishOnConst k 1) :
    laplacian (cobracket k) 1 ω = currentRHS k 1 ω := by
  refine curryLeft_injective (TensorProduct.ext' fun p z ↦ ?_)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | monomial m a =>
    have hma : monomial m a ⊗ₜ[k] z = a • (monomial m (1 : k) ⊗ₜ[k] z) := by
      rw [TensorProduct.smul_tmul', smul_monomial, smul_eq_mul, mul_one]
    rw [hma, map_smul, map_smul]
    congr 1
    have hE : euler k (monomial m (1 : k) ⊗ₜ[k] z) = (m : k) • (monomial m (1 : k) ⊗ₜ[k] z) := by
      simp [euler, TensorProduct.smul_tmul']
    have hR : (currentRHS k 1 ω).curryLeft (monomial m (1 : k) ⊗ₜ[k] z) =
        ω.curryLeft ((2 * (m : k) - 2) • (monomial m (1 : k) ⊗ₜ[k] z)) := by
      rw [currentRHS, curryLeft_laplacianRHS, laplacianRHS_zero, zero_add]
      simp only [rhsDefect, LinearMap.add_apply, LinearMap.flip_apply, curryLeftLinearMap_apply,
        LinearMap.smul_apply, vOp_apply, lie_zeroForm, smul_zero, add_zero, casAd_polyCurrents, hE]
      congr 1
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      norm_num
    have hL : (laplacian (cobracket k) 1 ω).curryLeft (monomial m (1 : k) ⊗ₜ[k] z) =
        ω.curryLeft ((2 * ((m - 1 : ℕ) : k)) • (monomial m (1 : k) ⊗ₜ[k] z)) := by
      rw [curryLeft_laplacian_one, contract₂_d_one, bracket_cobracket_monomial, map_neg, neg_neg]
    rw [hL, hR]
    rcases m with _ | m
    · have h0 := curryLeft_const_eq_zero hω z
      rw [← monomial_zero_one] at h0
      rw [map_smul, map_smul, h0, smul_zero, smul_zero]
    · congr 2
      simp
      ring

end ExoticS4.ArcGroup

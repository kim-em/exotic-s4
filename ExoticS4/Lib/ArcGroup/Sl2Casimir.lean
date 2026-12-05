/-
Structure constants and the Casimir tensor of `𝔰𝔩₂`.
-/
module

public import ExoticS4.Lib.ArcGroup.Cobracket
public import Mathlib.Algebra.Lie.TensorProduct

/-!
# The Casimir tensor of `𝔰𝔩₂`

The facts about `𝔤 = 𝔰𝔩₂` used in the Laplacian identity for `𝔰𝔩₂[u]` (step C of
`ExoticS4/Lib/ArcGroup/STATUS.md`): the brackets of `e, f, h`, that they span, and for the
Casimir tensor `t = e ⊗ f + f ⊗ e + ½ h ⊗ h` of the trace form:

* `lie_casimirTensor`: `t` is `𝔤`-invariant;
* `casimirBracket_eq`: `casimirBracket z = (1 ⊗ ad z) t`;
* `casAd_sl2`: the adjoint Casimir `ad f ad e + ad e ad f + ½ ad h ad h` is `4`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open LieAlgebra.SpecialLinear

namespace ExoticS4.ArcGroup

variable (k : Type) [Field k]

theorem lie_slH_slE : ⁅slH k, slE k⁆ = (2 : k) • slE k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slH, slE, Matrix.mul_apply, Matrix.single]
  norm_num

theorem lie_slH_slF : ⁅slH k, slF k⁆ = -((2 : k) • slF k) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slH, slF, Matrix.mul_apply, Matrix.single]
  norm_num

theorem lie_slE_slF : ⁅slE k, slF k⁆ = slH k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slH, slE, slF, Matrix.mul_apply, Matrix.single]

/-- Every element of `𝔰𝔩₂` is a combination of `e, f, h`. -/
theorem sl2_decomp (z : sl (Fin 2) k) :
    z = z.val 0 1 • slE k + z.val 1 0 • slF k + z.val 0 0 • slH k := by
  have htr : z.val 0 0 + z.val 1 1 = 0 := by
    have := z.property
    simpa [sl, Matrix.trace, Fin.sum_univ_two] using this
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slH, slE, slF, Matrix.single]
  linear_combination htr

theorem lie_slE_slH : ⁅slE k, slH k⁆ = -((2 : k) • slE k) := by
  rw [← lie_skew, lie_slH_slE]

theorem lie_slF_slH : ⁅slF k, slH k⁆ = (2 : k) • slF k := by
  rw [← lie_skew, lie_slH_slF, neg_neg]

theorem lie_slF_slE : ⁅slF k, slE k⁆ = -slH k := by
  rw [← lie_skew, lie_slE_slF]

/-- The adjoint Casimir of `𝔰𝔩₂` is `4`:
`⁅f, ⁅e, z⁆⁆ + ⁅e, ⁅f, z⁆⁆ + ½ ⁅h, ⁅h, z⁆⁆ = 4 z`. -/
theorem casAd_sl2 [CharZero k] (z : sl (Fin 2) k) :
    ⁅slF k, ⁅slE k, z⁆⁆ + ⁅slE k, ⁅slF k, z⁆⁆ + (2⁻¹ : k) • ⁅slH k, ⁅slH k, z⁆⁆ = (4 : k) • z := by
  rw [sl2_decomp k z]
  simp only [lie_add, lie_smul, lie_self, lie_slE_slF, lie_slF_slE, lie_slH_slE, lie_slH_slF,
    lie_slE_slH, lie_slF_slH, lie_neg, smul_neg, smul_zero, add_zero, zero_add, neg_neg]
  module

/-- The Casimir tensor `t = e ⊗ f + f ⊗ e + ½ h ⊗ h` of the trace form of `𝔰𝔩₂`. -/
def casimirTensor : sl (Fin 2) k ⊗[k] sl (Fin 2) k :=
  slE k ⊗ₜ[k] slF k + slF k ⊗ₜ[k] slE k + (2⁻¹ : k) • (slH k ⊗ₜ[k] slH k)

/-- `casimirBracket z = (1 ⊗ ad z) t`. -/
theorem casimirBracket_eq (z : sl (Fin 2) k) :
    casimirBracket k z = (LieModule.toEnd k _ (sl (Fin 2) k) z).lTensor _ (casimirTensor k) := by
  simp [casimirBracket, casimirTensor]

/-- The Casimir tensor is invariant. -/
theorem lie_casimirTensor [CharZero k] (z : sl (Fin 2) k) : ⁅z, casimirTensor k⁆ = 0 := by
  rw [sl2_decomp k z]
  simp only [casimirTensor, add_lie, smul_lie, lie_add, lie_smul,
    TensorProduct.LieModule.lie_tmul_right, lie_self, lie_slE_slF, lie_slF_slE, lie_slH_slE,
    lie_slH_slF, lie_slE_slH, lie_slF_slH, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_zero,
    TensorProduct.zero_tmul]
  module

/-- The Casimir tensor is symmetric. -/
theorem comm_casimirTensor :
    TensorProduct.comm k _ _ (casimirTensor k) = casimirTensor k := by
  simp [casimirTensor]
  abel

end ExoticS4.ArcGroup

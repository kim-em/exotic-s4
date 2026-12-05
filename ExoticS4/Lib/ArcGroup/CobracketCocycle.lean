/-
The cocycle identity for the cobracket of `𝔰𝔩₂[u]`, up to symmetric and constant tensors.
-/
module

public import ExoticS4.Lib.ArcGroup.CurrentLaplacian

/-!
# The cobracket of `𝔰𝔩₂[u]` is a cocycle up to symmetric tensors

Identity (b) of `ExoticS4/Lib/ArcGroup/STATUS.md`: for the cobracket `δ` of `L = 𝔰𝔩₂[u]`, the
tensors

  `s(x, y) = x · δ y - δ ⁅x, y⁆ - y · δ x - u(x, y)`,

with `u(x, y) = rhsTensor` the tensor of the right-hand side `2 L_E - ½ Ω`, contract to zero
against every alternating form vanishing on constant currents. For modes `x = z uᵐ`,
`y = z' uⁿ` with `m, n ≥ 1`, `s(x, y)` is a symmetric tensor; when `x` or `y` is constant the
contraction vanishes because `δ` is equivariant for constant currents.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear AlternatingMap

namespace ExoticS4.ArcGroup

section Generic

variable {R L N : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]

/-- Contraction with a symmetric tensor `t + swap t` vanishes. -/
theorem contract₂_add_comm {n : ℕ} (t : L ⊗[R] L) (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) :
    contract₂ (t + TensorProduct.comm R L L t) ω = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.comm_tmul, map_add, LinearMap.add_apply, contract₂_tmul, contract₂_tmul,
      curryLeft_curryLeft_eq_neg ω a b, neg_add_cancel]
  | add t t' ht ht' =>
    have : t + t' + TensorProduct.comm R L L (t + t') =
        (t + TensorProduct.comm R L L t) + (t' + TensorProduct.comm R L L t') := by
      rw [map_add]; abel
    rw [this, map_add, LinearMap.add_apply, ht, ht', add_zero]

end Generic

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

/-- `Φ(P, τ)`: the element of `L ⊗ L` with polynomial part `P` and Lie algebra part `τ`;
`Φ(p ⊗ q, a ⊗ b) = (p ⊗ a) ⊗ (q ⊗ b)`. -/
def place : k[X] ⊗[k] k[X] →ₗ[k] 𝔤 ⊗[k] 𝔤 →ₗ[k] PolyCurrents k ⊗[k] PolyCurrents k :=
  LinearMap.compr₂ (TensorProduct.mk k (k[X] ⊗[k] k[X]) (𝔤 ⊗[k] 𝔤))
    (TensorProduct.tensorTensorTensorComm k k[X] k[X] 𝔤 𝔤).toLinearMap

@[simp]
theorem place_tmul_tmul (p q : k[X]) (a b : 𝔤) :
    place k (p ⊗ₜ[k] q) (a ⊗ₜ[k] b) = (p ⊗ₜ[k] a) ⊗ₜ[k] (q ⊗ₜ[k] b) := by
  simp [place]

/-- `1 ⊗ ad z` on `𝔤 ⊗ 𝔤`. -/
abbrev lT (z : 𝔤) : 𝔤 ⊗[k] 𝔤 →ₗ[k] 𝔤 ⊗[k] 𝔤 := (LieModule.toEnd k 𝔤 𝔤 z).lTensor 𝔤

/-- `ad z ⊗ 1` on `𝔤 ⊗ 𝔤`. -/
abbrev rT (z : 𝔤) : 𝔤 ⊗[k] 𝔤 →ₗ[k] 𝔤 ⊗[k] 𝔤 := (LieModule.toEnd k 𝔤 𝔤 z).rTensor 𝔤

theorem cobracket_tmul (p : k[X]) (z : 𝔤) :
    cobracket k (p ⊗ₜ[k] z) = (2⁻¹ : k) • place k (splitPow k p) (lT k z (casimirTensor k)) := by
  simp [cobracket, place, casimirBracket_eq]

/-- The action of a current on a placed tensor. -/
theorem lie_place (p : k[X]) (z : 𝔤) (P : k[X] ⊗[k] k[X]) (τ : 𝔤 ⊗[k] 𝔤) :
    ⁅(p ⊗ₜ[k] z : PolyCurrents k), place k P τ⁆ =
      place k ((LinearMap.mulLeft k p).rTensor _ P) (rT k z τ) +
        place k ((LinearMap.mulLeft k p).lTensor _ P) (lT k z τ) := by
  induction P using TensorProduct.inductionOn with
  | tmul q r =>
    induction τ using TensorProduct.inductionOn with
    | tmul a b =>
      simp [TensorProduct.LieModule.lie_tmul_right, LieAlgebra.ExtendScalars.bracket_tmul]
    | add τ τ' h h' => simp only [map_add, lie_add, h, h']; abel
  | add P P' h h' => simp only [map_add, LinearMap.add_apply, lie_add, h, h']; abel

/-! ### The tensors `P(z, z') = (1 ⊗ ad z ad z') t` -/

theorem lie_eq_rT_add_lT (z : 𝔤) (τ : 𝔤 ⊗[k] 𝔤) : ⁅z, τ⁆ = rT k z τ + lT k z τ := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b => simp [TensorProduct.LieModule.lie_tmul_right]
  | add τ τ' h h' => simp only [lie_add, map_add, h, h']; abel

theorem rT_lT_comm (z z' : 𝔤) (τ : 𝔤 ⊗[k] 𝔤) : rT k z (lT k z' τ) = lT k z' (rT k z τ) := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b => simp
  | add τ τ' h h' => simp only [map_add, h, h']

theorem lT_lie (z z' : 𝔤) (τ : 𝔤 ⊗[k] 𝔤) :
    lT k ⁅z, z'⁆ τ = lT k z (lT k z' τ) - lT k z' (lT k z τ) := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b => simp [TensorProduct.tmul_sub]
  | add τ τ' h h' => simp only [map_add, h, h']; abel

theorem comm_lT (z : 𝔤) (τ : 𝔤 ⊗[k] 𝔤) :
    TensorProduct.comm k 𝔤 𝔤 (lT k z τ) = rT k z (TensorProduct.comm k 𝔤 𝔤 τ) := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b => simp
  | add τ τ' h h' => simp only [map_add, h, h']

/-- `P(z, z') = (1 ⊗ ad z ad z') t` for the Casimir tensor `t`. -/
def pTensor (z z' : 𝔤) : 𝔤 ⊗[k] 𝔤 := lT k z (lT k z' (casimirTensor k))

variable [CharZero k]

theorem rT_casimirTensor (z : 𝔤) : rT k z (casimirTensor k) = -lT k z (casimirTensor k) := by
  have h := lie_casimirTensor k z
  rw [lie_eq_rT_add_lT] at h
  exact eq_neg_of_add_eq_zero_left h

theorem rT_lT_casimirTensor (z z' : 𝔤) :
    rT k z (lT k z' (casimirTensor k)) = -pTensor k z' z := by
  rw [rT_lT_comm, rT_casimirTensor, map_neg, pTensor]

/-- Swapping the factors of `P(z, z')` gives `P(z', z)`. -/
theorem comm_pTensor (z z' : 𝔤) :
    TensorProduct.comm k 𝔤 𝔤 (pTensor k z z') = pTensor k z' z := by
  rw [pTensor, comm_lT, comm_lT, comm_casimirTensor, rT_casimirTensor, map_neg,
    rT_lT_casimirTensor, neg_neg]

omit [CharZero k] in
theorem comm_place (P : k[X] ⊗[k] k[X]) (τ : 𝔤 ⊗[k] 𝔤) :
    TensorProduct.comm k _ _ (place k P τ) =
      place k (TensorProduct.comm k _ _ P) (TensorProduct.comm k _ _ τ) := by
  induction P using TensorProduct.inductionOn with
  | tmul q r =>
    induction τ using TensorProduct.inductionOn with
    | tmul a b => simp
    | add τ τ' h h' => simp only [map_add, h, h']
  | add P P' h h' => simp only [map_add, LinearMap.add_apply, h, h']

/-! ### The three terms of the cocycle identity -/

/-- `x · δ y` for `x = p ⊗ z`, `y = q ⊗ z'`. -/
theorem lie_cobracket_tmul (p q : k[X]) (z z' : 𝔤) :
    ⁅(p ⊗ₜ[k] z : PolyCurrents k), cobracket k (q ⊗ₜ[k] z')⁆ =
      (2⁻¹ : k) • (place k ((LinearMap.mulLeft k p).lTensor _ (splitPow k q)) (pTensor k z z') -
        place k ((LinearMap.mulLeft k p).rTensor _ (splitPow k q)) (pTensor k z' z)) := by
  rw [cobracket_tmul, lie_smul, lie_place, rT_lT_casimirTensor, map_neg, pTensor]
  congr 1
  abel

omit [CharZero k] in
/-- `δ ⁅x, y⁆` for `x = p ⊗ z`, `y = q ⊗ z'`. -/
theorem cobracket_lie_tmul (p q : k[X]) (z z' : 𝔤) :
    cobracket k ⁅(p ⊗ₜ[k] z : PolyCurrents k), q ⊗ₜ[k] z'⁆ =
      (2⁻¹ : k) • (place k (splitPow k (p * q)) (pTensor k z z') -
        place k (splitPow k (p * q)) (pTensor k z' z)) := by
  rw [LieAlgebra.ExtendScalars.bracket_tmul, cobracket_tmul, lT_lie, map_sub, pTensor, pTensor]

/-- The tensor of the right-hand side, for `x = p ⊗ z`, `y = q ⊗ z'`. -/
theorem rhsTensor_tmul (p q : k[X]) (z z' : 𝔤) :
    rhsTensor (constE k) (constF k) (constH k) (2⁻¹ : k) (p ⊗ₜ[k] z) (q ⊗ₜ[k] z') =
      place k (p ⊗ₜ[k] q) (pTensor k z' z) := by
  have h : place k (p ⊗ₜ[k] q) (rT k z (lT k z' (casimirTensor k))) =
      (p ⊗ₜ[k] ⁅slF k, z⁆) ⊗ₜ[k] (q ⊗ₜ[k] ⁅slE k, z'⁆) +
        (p ⊗ₜ[k] ⁅slE k, z⁆) ⊗ₜ[k] (q ⊗ₜ[k] ⁅slF k, z'⁆) +
        (2⁻¹ : k) • ((p ⊗ₜ[k] ⁅slH k, z⁆) ⊗ₜ[k] (q ⊗ₜ[k] ⁅slH k, z'⁆)) := by
    simp only [casimirTensor, map_add, map_smul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LieModule.toEnd_apply_apply, place_tmul_tmul]
    rw [← lie_skew z (slE k), ← lie_skew z (slF k), ← lie_skew z (slH k),
      ← lie_skew z' (slE k), ← lie_skew z' (slF k), ← lie_skew z' (slH k)]
    simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
    abel
  rw [rT_lT_casimirTensor, map_neg] at h
  rw [rhsTensor, constE, constF, constH]
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  rw [← h]
  have h2 : (2 * 2⁻¹ : k) = 1 := by norm_num
  rw [h2, one_smul, neg_neg]

/-! ### Splitting sums -/

omit [CharZero k] in
/-- `∑_{i<n} uⁱ ⊗ u^{m+n-i} + ∑_{i<m} u^{n+i} ⊗ u^{m-i} + uⁿ ⊗ uᵐ = ∑_{j<m+n} uʲ ⊗ u^{m+n-j}`
(sums over positive indices). -/
theorem splitPow_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (LinearMap.mulLeft k (monomial m (1 : k))).lTensor _ (splitPow k (monomial n 1)) +
        (LinearMap.mulLeft k (monomial n (1 : k))).rTensor _ (splitPow k (monomial m 1)) +
        monomial n (1 : k) ⊗ₜ[k] monomial m (1 : k) =
      splitPow k (monomial (m + n) 1) := by
  simp only [splitPow_monomial, map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearMap.mulLeft_apply, monomial_mul_monomial, mul_one]
  rw [← Finset.sum_Ico_consecutive _ hn (Nat.le_add_left n m),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : n < m + n), Nat.add_sub_cancel,
    add_comm n 1, ← Finset.sum_Ico_add' _ 1 m n]
  have h1 : ∀ i ∈ Finset.Ico 1 n, monomial i (1 : k) ⊗ₜ[k] monomial (m + (n - i)) (1 : k) =
      monomial i (1 : k) ⊗ₜ[k] monomial (m + n - i) (1 : k) := fun i hi => by
    rw [Nat.add_sub_assoc (Finset.mem_Ico.mp hi).2.le]
  have h2 : ∀ i ∈ Finset.Ico 1 m, monomial (n + i) (1 : k) ⊗ₜ[k] monomial (m - i) (1 : k) =
      monomial (i + n) (1 : k) ⊗ₜ[k] monomial (m + n - (i + n)) (1 : k) := fun i hi => by
    rw [add_comm n i, Nat.add_sub_add_right]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  abel

/-! ### The cocycle identity -/

/-- The bilinear map `s(x, y) = x · δ y - δ ⁅x, y⁆ - y · δ x - u(x, y)`. -/
def sTensor (x y : PolyCurrents k) : PolyCurrents k ⊗[k] PolyCurrents k :=
  cocycleDefect (cobracket k) x y - ⁅y, cobracket k x⁆ -
    rhsTensor (constE k) (constF k) (constH k) (2⁻¹ : k) x y

/-- For modes of positive order, `s(x, y)` is a symmetric tensor. -/
theorem sTensor_modes {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (z z' : 𝔤) :
    sTensor k (monomial m (1 : k) ⊗ₜ[k] z) (monomial n (1 : k) ⊗ₜ[k] z') =
      -((2⁻¹ : k) •
        (place k (monomial n (1 : k) ⊗ₜ[k] monomial m (1 : k)) (pTensor k z z') +
          TensorProduct.comm k _ _
            (place k (monomial n (1 : k) ⊗ₜ[k] monomial m (1 : k)) (pTensor k z z')))) := by
  have h1 := splitPow_add k hm hn
  have h2 := splitPow_add k hn hm
  rw [add_comm n m] at h2
  rw [sTensor, cocycleDefect_apply, lie_cobracket_tmul, cobracket_lie_tmul, lie_cobracket_tmul,
    rhsTensor_tmul, comm_place, comm_pTensor, TensorProduct.comm_tmul, monomial_mul_monomial,
    mul_one]
  conv_lhs =>
    enter [1, 1, 2, 2, 1, 1, 2]
    rw [← h1]
  conv_lhs =>
    enter [1, 1, 2, 2, 2, 1, 2]
    rw [← h2]
  simp only [map_add, LinearMap.add_apply]
  module

/-- The cobracket is equivariant for constant currents. -/
theorem cocycleDefect_const (z : 𝔤) (y : PolyCurrents k) :
    cocycleDefect (cobracket k) ((1 : k[X]) ⊗ₜ[k] z) y = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul q z' =>
    rw [cocycleDefect_apply, lie_cobracket_tmul, cobracket_lie_tmul, one_mul,
      LinearMap.mulLeft_one, LinearMap.lTensor_id, LinearMap.rTensor_id, LinearMap.id_apply,
      sub_self]
  | add y y' h h' => rw [map_add, h, h', add_zero]

omit [CharZero k] in
theorem sTensor_add_left (x x' y : PolyCurrents k) :
    sTensor k (x + x') y = sTensor k x y + sTensor k x' y := by
  simp only [sTensor, cocycleDefect_apply, rhsTensor, add_lie, lie_add, map_add,
    TensorProduct.add_tmul, smul_add, neg_add]
  abel

omit [CharZero k] in
theorem sTensor_add_right (x y y' : PolyCurrents k) :
    sTensor k x (y + y') = sTensor k x y + sTensor k x y' := by
  simp only [sTensor, cocycleDefect_apply, rhsTensor, add_lie, lie_add, map_add,
    TensorProduct.tmul_add, smul_add, neg_add]
  abel

omit [CharZero k] in
theorem sTensor_smul_left (a : k) (x y : PolyCurrents k) :
    sTensor k (a • x) y = a • sTensor k x y := by
  simp only [sTensor, cocycleDefect_apply, rhsTensor, smul_lie, lie_smul, map_smul,
    ← TensorProduct.smul_tmul', smul_sub, smul_neg, smul_add, smul_comm a]

omit [CharZero k] in
theorem sTensor_smul_right (a : k) (x y : PolyCurrents k) :
    sTensor k x (a • y) = a • sTensor k x y := by
  simp only [sTensor, cocycleDefect_apply, rhsTensor, smul_lie, lie_smul, map_smul,
    TensorProduct.tmul_smul, smul_sub, smul_neg, smul_add, smul_comm a]

variable {k}

omit [CharZero k] in
/-- Placed tensors with a constant first polynomial factor contract to zero against forms
vanishing on constants. -/
theorem contract₂_place_one_left {n : ℕ} {ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k (n + 2)) (q : k[X]) (τ : 𝔤 ⊗[k] 𝔤) :
    contract₂ (place k ((1 : k[X]) ⊗ₜ[k] q) τ) ω = 0 := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b =>
    rw [place_tmul_tmul, contract₂_tmul, curryLeft_const_eq_zero hω, AlternatingMap.curryLeft_zero,
      LinearMap.zero_apply]
  | add τ τ' h h' => rw [map_add, map_add, LinearMap.add_apply, h, h', add_zero]

omit [CharZero k] in
/-- Placed tensors with a constant second polynomial factor contract to zero against forms
vanishing on constants. -/
theorem contract₂_place_one_right {n : ℕ} {ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k (n + 2)) (p : k[X]) (τ : 𝔤 ⊗[k] 𝔤) :
    contract₂ (place k (p ⊗ₜ[k] (1 : k[X])) τ) ω = 0 := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b =>
    rw [place_tmul_tmul, contract₂_tmul,
      curryLeft_const_eq_zero (curryLeft_mem_vanishOnConst hω _)]
  | add τ τ' h h' => rw [map_add, map_add, LinearMap.add_apply, h, h', add_zero]

/-- **Identity (b)**: the tensors `s(x, y)` contract to zero against forms vanishing on constant
currents. -/
theorem contract₂_sTensor {n : ℕ} {ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k (n + 2)) (x y : PolyCurrents k) :
    contract₂ (sTensor k x y) ω = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => rw [sTensor_add_left, map_add, LinearMap.add_apply, h, h', add_zero]
  | tmul p z =>
  induction p using Polynomial.induction_on' with
  | add p p' h h' =>
    rw [TensorProduct.add_tmul, sTensor_add_left, map_add, LinearMap.add_apply, h, h', add_zero]
  | monomial m a =>
  have hma : monomial m a ⊗ₜ[k] z = a • (monomial m (1 : k) ⊗ₜ[k] z) := by
    rw [TensorProduct.smul_tmul', smul_monomial, smul_eq_mul, mul_one]
  rw [hma, sTensor_smul_left, map_smul, LinearMap.smul_apply]
  suffices h : contract₂ (sTensor k (monomial m (1 : k) ⊗ₜ[k] z) y) ω = 0 by rw [h, smul_zero]
  induction y using TensorProduct.inductionOn with
  | add y y' h h' => rw [sTensor_add_right, map_add, LinearMap.add_apply, h, h', add_zero]
  | tmul q z' =>
  induction q using Polynomial.induction_on' with
  | add q q' h h' =>
    rw [TensorProduct.add_tmul, sTensor_add_right, map_add, LinearMap.add_apply, h, h',
      add_zero]
  | monomial n b =>
  have hnb : monomial n b ⊗ₜ[k] z' = b • (monomial n (1 : k) ⊗ₜ[k] z') := by
    rw [TensorProduct.smul_tmul', smul_monomial, smul_eq_mul, mul_one]
  rw [hnb, sTensor_smul_right, map_smul, LinearMap.smul_apply]
  suffices h : contract₂ (sTensor k (monomial m (1 : k) ⊗ₜ[k] z)
      (monomial n (1 : k) ⊗ₜ[k] z')) ω = 0 by rw [h, smul_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `x` is constant
    rw [monomial_zero_one, sTensor, cocycleDefect_const, cobracket_const, lie_zero, sub_zero,
      zero_sub, rhsTensor_tmul, map_neg, LinearMap.neg_apply, contract₂_place_one_left hω,
      neg_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `y` is constant
    have h := cocycleDefect_const k z' (monomial m (1 : k) ⊗ₜ[k] z)
    rw [cocycleDefect_apply, ← lie_skew, map_neg, sub_neg_eq_add, add_comm] at h
    rw [monomial_zero_one, sTensor, cocycleDefect_apply, cobracket_const, lie_zero, zero_sub,
      ← neg_add', h, neg_zero, zero_sub, rhsTensor_tmul, map_neg, LinearMap.neg_apply,
      contract₂_place_one_right hω, neg_zero]
  · rw [sTensor_modes k hm hn, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      contract₂_add_comm, smul_zero, neg_zero]

variable (k) in
/-- **The Laplacian identity for `𝔰𝔩₂[u]`**: on alternating forms of any degree vanishing on
constant currents, `d ∂ + ∂ d = 2 L_E - ½ Ω`, where `∂` is the codifferential of the cobracket,
`L_E` the Euler derivation and `Ω` the Casimir of the constant `𝔰𝔩₂`. -/
theorem currentLaplacian_eq (n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k)
    (hω : ω ∈ vanishOnConst k n) :
    laplacian (cobracket k) n ω = currentRHS k n ω :=
  laplacian_eq_of (cobracket k) (vanishOnConst k)
    (fun _ _ hω x => curryLeft_mem_vanishOnConst hω x)
    (currentRHS k)
    (rhsDefect (euler k) (constE k) (constF k) (constH k) (2⁻¹ : k))
    (rhsTensor (constE k) (constF k) (constH k) (2⁻¹ : k))
    (laplacianRHS_zero _ _ _ _ _)
    (fun _ ω x => curryLeft_laplacianRHS _ _ _ _ _ ω x)
    (fun _ ω x y => curryLeft_rhsDefect _ _ _ _ _ ω x y)
    (fun ω hω => laplacian_one_eq k ω hω)
    (fun _ _ hω x y => contract₂_sTensor hω x y) n ω hω

end ExoticS4.ArcGroup

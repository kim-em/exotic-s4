/-
Tensor-power `sl₂`-representation theory, weight-space decomposition, ballot multiplicities,
Catalan invariants, adjoint intertwiners, top symmetric space, and the Clebsch–Gordan character
identity (Paper X §4 l. 1786–1806, §7.2 l. 4442–4470, Lem. 11.4; `notes-B-sec6-7.md` §C.5).
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# `sl₂` Tensor-Power Weight Theory, Ballot Multiplicities, and Catalan Invariants

This self-contained pure-Mathlib module develops the finite-dimensional `sl₂`-representation
theory of the tensor power `V^{⊗ n}` of the standard 2-dimensional representation `V`, modeled
explicitly on functions `(Fin n → Bool) → k` where `false` corresponds to the weight `+1` basis
vector `v₊` and `true` corresponds to the weight `-1` basis vector `v₋`.

## Main definitions and results

1. **Ballot numbers (`ballot`)**:
   `ballot n 0 = 1`, `ballot n (r + 1) = n.choose (r + 1) - n.choose r`, with telescoping sum
   `sum_ballot_eq_choose` and Catalan specialization `ballot_two_mul_eq_catalan`.
2. **Abstract `sl₂`-representations (`SL2Rep`, `sl2Hom`)**:
   Chevalley triples `(opE, opF, opH)` satisfying `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`,
   the universal power-commutator identities `SL2Rep.comm_H_F_pow` and
   `SL2Rep.comm_E_F_pow_succ`, and the submodule `sl2Hom` of `sl₂`-intertwiners.
3. **Tensor-power action (`TensorPower`, `opE`, `opF`, `opH`, `tensorPowerRep`)**:
   Explicit sum of single-site operators over any `CommRing k`, with exact `sl₂` commutation
   relations (`comm_opH_opE`, `comm_opH_opF`, `comm_opE_opF`).
4. **Weight-space decomposition (`weightSpace`, `isInternal_weightSpace`, `finrank_weightSpace`)**:
   `weightSpace k n r` consists of functions supported on words with `r` entries equal to `true`
   (weight `n - 2r`), gives an internal direct sum of `TensorPower k n`, and has exact dimension
   `n.choose r`.
5. **Surjectivity and exact ballot dimensions (`opE_surjective_weightSpace`,
   `finrank_highestWeight`, `opF_pow_succ_eq_zero_of_mem_highestWeightSpace`)**:
   Over a characteristic-zero field `k`, `opE` restricts to a surjection
   `weightSpace k n r → weightSpace k n (r - 1)` whenever `1 ≤ r` and `2 * r ≤ n + 1`, the
   highest-weight space `highestWeightSpace k n r = ker opE ⊓ weightSpace k n r` has dimension
   `ballot n r` for `2 * r ≤ n` (and vanishes for `n < 2 * r`), and every
   `v ∈ highestWeightSpace k n r` satisfies `(opF ^ (n - 2 * r + 1)) v = 0`.
6. **Catalan invariants, adjoint intertwiners, and top symmetric space**:
   * `homIrrepEquivHighestWeight`, `finrank_hom_irrep_eq_ballot`:
     `Hom_{sl₂}(L(m), V^{⊗ n}) ≃ₗ[k] highestWeightSpace k n r` when `n - 2 * r = m` (`2 * r ≤ n`).
   * `finrank_invariants_eq_catalan`, `finrank_sl2Invariants_eq_catalan` (Paper X §4):
     `dim (ker E ⊓ ker F ⊓ W(e)) = catalan e` on `V^{⊗ 2e}`.
   * `homAdjointEquivHighestWeight`, `finrank_hom_adjoint_eq_ballot` (Paper X §7.2):
     `Hom_{sl₂}(Ad, V^{⊗ 2e}) ≃ₗ[k] highestWeightSpace k (2 * e) (e - 1)` of dimension
     `ballot (2 * e) (e - 1)` for `e ≥ 1`.
   * `finrank_hom_symTop_eq_one` (Paper X Lem. 11.4): `dim Hom_{sl₂}(L(n), V^{⊗ n}) = 1`.
7. **Clebsch–Gordan character identity (`clebschGordan_char_unit`, `clebschGordan_char_laurent`,
   `clebschGordan_dim_sum`)**:
   `∑ r ∈ range (n / 2 + 1), ballot n r * χ_{n - 2r}(z) = (z + z⁻¹)^n` and at `z = 1`:
   `∑ r ∈ range (n / 2 + 1), ballot n r * (n - 2r + 1) = 2^n`.
-/

@[expose] public section

open Finset LaurentPolynomial

namespace ExoticS4.ClebschGordanSL2

/-! ### Section 1: Ballot Numbers and Combinatorial Identities -/

section Ballot

/-- The ballot multiplicity `f(n, r)` of the irreducible `sl₂`-module `L(n - 2r)` inside
`V^{⊗ n}`: `1` when `r = 0`, and `n.choose r - n.choose (r - 1)` when `r ≥ 1`. -/
def ballot (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => n.choose (r + 1) - n.choose r

@[simp]
theorem ballot_zero (n : ℕ) : ballot n 0 = 1 := rfl

@[simp]
theorem ballot_succ (n r : ℕ) : ballot n (r + 1) = n.choose (r + 1) - n.choose r := rfl

theorem ballot_eq_choose_sub {n r : ℕ} (hr : 1 ≤ r) :
    ballot n r = n.choose r - n.choose (r - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Binomial coefficients are weakly increasing up to the middle: if `2 * r + 1 ≤ n`, then
`n.choose r ≤ n.choose (r + 1)`. -/
theorem choose_le_choose_succ_of_two_mul_lt {n r : ℕ} (h : 2 * r + 1 ≤ n) :
    n.choose r ≤ n.choose (r + 1) := by
  have hmul : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) :=
    Nat.choose_succ_right_eq n r
  have h1 : n.choose r * (r + 1) ≤ n.choose (r + 1) * (r + 1) := by
    rw [hmul]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos r)

/-- Telescoping sum of ballot numbers up to `t` with `2 * t ≤ n`. -/
theorem sum_ballot_eq_choose {n t : ℕ} (ht : 2 * t ≤ n) :
    ∑ r ∈ range (t + 1), ballot n r = n.choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih (by omega), ballot_succ]
    have hle : n.choose t ≤ n.choose (t + 1) :=
      choose_le_choose_succ_of_two_mul_lt (by omega)
    omega

/-- The middle ballot number `ballot (2 * e) e` equals the `e`-th Catalan number `catalan e`. -/
theorem ballot_two_mul_eq_catalan (e : ℕ) : ballot (2 * e) e = catalan e := by
  cases e with
  | zero => simp [catalan_zero]
  | succ m =>
    rw [ballot_succ]
    have hcat : (m + 2) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom (m + 1)
    have hrel : (2 * (m + 1)).choose (m + 1) * (m + 1) =
        (2 * (m + 1)).choose m * (m + 2) := by
      have h := Nat.choose_succ_right_eq (2 * (m + 1)) m
      have hsub : 2 * (m + 1) - m = m + 2 := by omega
      rwa [hsub] at h
    have hmul : (m + 2) * ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m) =
        (m + 2) * catalan (m + 1) := by
      rw [Nat.mul_sub, hcat]
      have hcomm : (m + 2) * (2 * (m + 1)).choose m =
          (m + 1) * (2 * (m + 1)).choose (m + 1) := by linarith
      rw [hcomm, ← Nat.sub_mul]
      simp
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

end Ballot

/-! ### Section 2: Abstract `sl₂`-Representations, Commutators, and Intertwiners -/

section AbstractSL2

variable {k : Type*} [CommRing k]

/-- An `sl₂`-representation on a `k`-module `M`, given by three endomorphisms `opE`, `opF`, `opH`
satisfying `[H, E] = 2E`, `[H, F] = -2F`, and `[E, F] = H`. -/
structure SL2Rep (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] [Module k M] where
  /-- The raising operator `E`. -/
  opE : Module.End k M
  /-- The lowering operator `F`. -/
  opF : Module.End k M
  /-- The Cartan operator `H`. -/
  opH : Module.End k M
  /-- `[H, E] = 2 • E`. -/
  comm_HE : opH * opE - opE * opH = (2 : k) • opE
  /-- `[H, F] = (-2) • F`. -/
  comm_HF : opH * opF - opF * opH = (-2 : k) • opF
  /-- `[E, F] = H`. -/
  comm_EF : opE * opF - opF * opE = opH

section SL2RepLemmas

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- `[H, F^m] = -(2m) • F^m` in any `sl₂`-representation. -/
theorem SL2Rep.comm_H_F_pow (ρ : SL2Rep k M) (m : ℕ) :
    ρ.opH * ρ.opF ^ m - ρ.opF ^ m * ρ.opH = -((2 * m : ℕ) : k) • ρ.opF ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hHF : ρ.opH * ρ.opF = ρ.opF * ρ.opH + (-2 : k) • ρ.opF :=
      eq_add_of_sub_eq' ρ.comm_HF
    calc
      ρ.opH * ρ.opF ^ (m + 1) - ρ.opF ^ (m + 1) * ρ.opH
          = (ρ.opH * ρ.opF) * ρ.opF ^ m - ρ.opF * (ρ.opF ^ m * ρ.opH) := by
            rw [pow_succ', mul_assoc, mul_assoc]
      _ = (ρ.opF * ρ.opH + (-2 : k) • ρ.opF) * ρ.opF ^ m -
            ρ.opF * (ρ.opF ^ m * ρ.opH) := by rw [hHF]
      _ = ρ.opF * (ρ.opH * ρ.opF ^ m - ρ.opF ^ m * ρ.opH) +
            (-2 : k) • (ρ.opF * ρ.opF ^ m) := by
            rw [add_mul, mul_sub, mul_assoc, smul_mul_assoc]; abel
      _ = ρ.opF * (-((2 * m : ℕ) : k) • ρ.opF ^ m) + (-2 : k) • ρ.opF ^ (m + 1) := by
            rw [ih, ← pow_succ']
      _ = -((2 * m : ℕ) : k) • ρ.opF ^ (m + 1) + (-2 : k) • ρ.opF ^ (m + 1) := by
            rw [mul_smul_comm, ← pow_succ']
      _ = -((2 * (m + 1) : ℕ) : k) • ρ.opF ^ (m + 1) := by
            rw [← add_smul]; congr 1; push_cast; ring

/-- `[E, F^(m+1)] = (m + 1) • F^m * (H - m • 1)` in any `sl₂`-representation. -/
theorem SL2Rep.comm_E_F_pow_succ (ρ : SL2Rep k M) (m : ℕ) :
    ρ.opE * ρ.opF ^ (m + 1) - ρ.opF ^ (m + 1) * ρ.opE =
      ((m + 1 : ℕ) : k) • (ρ.opF ^ m * (ρ.opH - (m : k) • 1)) := by
  induction m with
  | zero => simp [ρ.comm_EF]
  | succ m ih =>
    have hHF : ρ.opH * ρ.opF = ρ.opF * ρ.opH + (-2 : k) • ρ.opF :=
      eq_add_of_sub_eq' ρ.comm_HF
    have hshift : (ρ.opH - (m : k) • 1) * ρ.opF =
        ρ.opF * (ρ.opH - ((m + 2 : ℕ) : k) • 1) := by
      rw [sub_mul, hHF, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one,
        add_sub_assoc, sub_eq_add_neg (ρ.opF * ρ.opH)]
      congr 1
      rw [sub_eq_add_neg, ← neg_smul, ← add_smul, ← neg_smul]
      congr 1
      push_cast
      ring
    have hdecomp : ρ.opE * ρ.opF ^ (m + 2) - ρ.opF ^ (m + 2) * ρ.opE =
        (ρ.opE * ρ.opF ^ (m + 1) - ρ.opF ^ (m + 1) * ρ.opE) * ρ.opF +
          ρ.opF ^ (m + 1) * (ρ.opE * ρ.opF - ρ.opF * ρ.opE) := by
      have h1 : ρ.opF ^ (m + 2) = ρ.opF ^ (m + 1) * ρ.opF := pow_succ ρ.opF (m + 1)
      rw [h1, sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
      abel
    rw [hdecomp, ih, ρ.comm_EF, smul_mul_assoc, mul_assoc, hshift, ← mul_assoc, ← pow_succ]
    simp only [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
    have hH : ((m + 1 : ℕ) : k) • (ρ.opF ^ (m + 1) * ρ.opH) + ρ.opF ^ (m + 1) * ρ.opH =
        ((m + 2 : ℕ) : k) • (ρ.opF ^ (m + 1) * ρ.opH) := by
      conv_lhs => rhs; rw [← one_smul k (ρ.opF ^ (m + 1) * ρ.opH)]
      rw [← add_smul]
      congr 1
      push_cast
      ring
    have hscalar : ((m + 1 : ℕ) : k) * ((m + 2 : ℕ) : k) =
        ((m + 2 : ℕ) : k) * ((m + 1 : ℕ) : k) := mul_comm _ _
    rw [hscalar, ← hH]
    abel

/-- Pointwise evaluation of `H (F^m v)`. -/
theorem SL2Rep.opH_opF_pow_apply (ρ : SL2Rep k M) (m : ℕ) (v : M) :
    ρ.opH ((ρ.opF ^ m) v) = (ρ.opF ^ m) (ρ.opH v) - ((2 * m : ℕ) : k) • (ρ.opF ^ m) v := by
  have h := LinearMap.congr_fun (ρ.comm_H_F_pow m) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, neg_smul] at h
  rw [sub_eq_add_neg]
  exact eq_add_of_sub_eq' h

/-- Pointwise evaluation of `E (F^(m+1) v)`. -/
theorem SL2Rep.opE_opF_pow_succ_apply (ρ : SL2Rep k M) (m : ℕ) (v : M) :
    ρ.opE ((ρ.opF ^ (m + 1)) v) - (ρ.opF ^ (m + 1)) (ρ.opE v) =
      ((m + 1 : ℕ) : k) • (ρ.opF ^ m) (ρ.opH v - (m : k) • v) := by
  have h := LinearMap.congr_fun (ρ.comm_E_F_pow_succ m) v
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] using h

/-- The `k`-submodule of `sl₂`-equivariant linear maps (`M →ₗ[k] N`) between two
`sl₂`-representations. -/
def sl2Hom (ρM : SL2Rep k M) (ρN : SL2Rep k N) : Submodule k (M →ₗ[k] N) where
  carrier := {φ | φ.comp ρM.opE = ρN.opE.comp φ ∧
                  φ.comp ρM.opF = ρN.opF.comp φ ∧
                  φ.comp ρM.opH = ρN.opH.comp φ}
  add_mem' {φ ψ} hφ hψ := by
    rcases hφ with ⟨hφE, hφF, hφH⟩
    rcases hψ with ⟨hψE, hψF, hψH⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearMap.add_comp, LinearMap.comp_add, hφE, hψE]
    · rw [LinearMap.add_comp, LinearMap.comp_add, hφF, hψF]
    · rw [LinearMap.add_comp, LinearMap.comp_add, hφH, hψH]
  zero_mem' := by simp
  smul_mem' c {φ} hφ := by
    rcases hφ with ⟨hφE, hφF, hφH⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearMap.smul_comp, LinearMap.comp_smul, hφE]
    · rw [LinearMap.smul_comp, LinearMap.comp_smul, hφF]
    · rw [LinearMap.smul_comp, LinearMap.comp_smul, hφH]

theorem mem_sl2Hom {ρM : SL2Rep k M} {ρN : SL2Rep k N} {φ : M →ₗ[k] N} :
    φ ∈ sl2Hom ρM ρN ↔
      φ.comp ρM.opE = ρN.opE.comp φ ∧
      φ.comp ρM.opF = ρN.opF.comp φ ∧
      φ.comp ρM.opH = ρN.opH.comp φ :=
  Iff.rfl

/-- An `sl₂`-intertwiner commutes with every power of `opF`. -/
theorem sl2Hom_map_opF_pow {ρM : SL2Rep k M} {ρN : SL2Rep k N} {φ : M →ₗ[k] N}
    (hφ : φ ∈ sl2Hom ρM ρN) (j : ℕ) (v : M) :
    φ ((ρM.opF ^ j) v) = (ρN.opF ^ j) (φ v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hF : ∀ x, φ (ρM.opF x) = ρN.opF (φ x) :=
      fun x ↦ LinearMap.congr_fun hφ.right.left x
    rw [pow_succ', mul_apply_eq_comp, hF, ih, pow_succ', mul_apply_eq_comp]

/-- An `sl₂`-equivariant linear equivalence `M₁ ≃ₗ[k] M₂` induces a linear equivalence between
intertwiner spaces `sl2Hom ρ₂ ρN ≃ₗ[k] sl2Hom ρ₁ ρN` by precomposition. -/
def sl2HomEquivOfEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k M₁]
    [AddCommGroup M₂] [Module k M₂]
    (ρ₁ : SL2Rep k M₁) (ρ₂ : SL2Rep k M₂) (ρN : SL2Rep k N)
    (e : M₁ ≃ₗ[k] M₂)
    (hE : e.toLinearMap.comp ρ₁.opE = ρ₂.opE.comp e.toLinearMap)
    (hF : e.toLinearMap.comp ρ₁.opF = ρ₂.opF.comp e.toLinearMap)
    (hH : e.toLinearMap.comp ρ₁.opH = ρ₂.opH.comp e.toLinearMap) :
    sl2Hom ρ₂ ρN ≃ₗ[k] sl2Hom ρ₁ ρN where
  toFun φ :=
    ⟨φ.val.comp e.toLinearMap, by
      rcases φ.property with ⟨hφE, hφF, hφH⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [LinearMap.comp_assoc, hE, ← LinearMap.comp_assoc, hφE, LinearMap.comp_assoc]
      · rw [LinearMap.comp_assoc, hF, ← LinearMap.comp_assoc, hφF, LinearMap.comp_assoc]
      · rw [LinearMap.comp_assoc, hH, ← LinearMap.comp_assoc, hφH, LinearMap.comp_assoc]⟩
  invFun ψ :=
    ⟨ψ.val.comp e.symm.toLinearMap, by
      rcases ψ.property with ⟨hψE, hψF, hψH⟩
      have hE' : e.symm.toLinearMap.comp ρ₂.opE = ρ₁.opE.comp e.symm.toLinearMap := by
        refine LinearMap.ext fun x ↦ e.injective ?_
        simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hE (e.symm x)).symm
      have hF' : e.symm.toLinearMap.comp ρ₂.opF = ρ₁.opF.comp e.symm.toLinearMap := by
        refine LinearMap.ext fun x ↦ e.injective ?_
        simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hF (e.symm x)).symm
      have hH' : e.symm.toLinearMap.comp ρ₂.opH = ρ₁.opH.comp e.symm.toLinearMap := by
        refine LinearMap.ext fun x ↦ e.injective ?_
        simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hH (e.symm x)).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [LinearMap.comp_assoc, hE', ← LinearMap.comp_assoc, hψE, LinearMap.comp_assoc]
      · rw [LinearMap.comp_assoc, hF', ← LinearMap.comp_assoc, hψF, LinearMap.comp_assoc]
      · rw [LinearMap.comp_assoc, hH', ← LinearMap.comp_assoc, hψH, LinearMap.comp_assoc]⟩
  map_add' φ ψ := by apply Subtype.ext; refine LinearMap.ext fun x ↦ by simp
  map_smul' c φ := by apply Subtype.ext; refine LinearMap.ext fun x ↦ by simp
  left_inv φ := by apply Subtype.ext; refine LinearMap.ext fun x ↦ by simp
  right_inv ψ := by apply Subtype.ext; refine LinearMap.ext fun x ↦ by simp

end SL2RepLemmas

end AbstractSL2

/-! ### Section 3: Tensor-Power `sl₂`-Action and Commutation Relations -/

section TensorPowerAction

/-- Explicit coordinate model of the `n`-fold tensor power `V^{⊗ n}` of the standard
2-dimensional `sl₂`-representation `V = span{v₊, v₋}`. A word `w : Fin n → Bool` represents the
pure tensor whose `i`-th factor is `v₊` if `w i = false` and `v₋` if `w i = true`. -/
abbrev TensorPower (k : Type*) (n : ℕ) := (Fin n → Bool) → k

/-- The number of `true` (`v₋`) entries in a binary word `w : Fin n → Bool`.
Its `sl₂`-weight is `n - 2 * negCount w`. -/
def negCount {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ w i = true).card

theorem negCount_le {n : ℕ} (w : Fin n → Bool) : negCount w ≤ n := by
  simpa [negCount] using card_filter_le (univ : Finset (Fin n)) (fun i ↦ w i = true)

theorem negCount_update_true {n : ℕ} (w : Fin n → Bool) (i : Fin n) (hw : w i = false) :
    negCount (Function.update w i true) = negCount w + 1 := by
  unfold negCount
  have hset : (univ.filter fun j : Fin n ↦ Function.update w i true j = true) =
      insert i (univ.filter fun j : Fin n ↦ w j = true) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hnotmem : i ∉ univ.filter (fun j : Fin n ↦ w j = true) := by
    simp [hw]
  rw [hset, card_insert_of_notMem hnotmem]

theorem negCount_update_false {n : ℕ} (w : Fin n → Bool) (i : Fin n) (hw : w i = true) :
    negCount (Function.update w i false) + 1 = negCount w := by
  have h := negCount_update_true (Function.update w i false) i (by simp)
  have hback : Function.update (Function.update w i false) i true = w := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hw]
    · simp [Function.update_of_ne hji]
  rw [hback] at h
  exact h.symm

variable (k : Type*) [CommRing k]

/-- Single-site raising operator `E_i` acting on tensor factor `i : Fin n`. -/
def siteE (n : ℕ) (i : Fin n) : Module.End k (TensorPower k n) where
  toFun f u := if u i = false then f (Function.update u i true) else 0
  map_add' f g := funext fun u ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := funext fun u ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

/-- Single-site lowering operator `F_i` acting on tensor factor `i : Fin n`. -/
def siteF (n : ℕ) (i : Fin n) : Module.End k (TensorPower k n) where
  toFun f u := if u i = true then f (Function.update u i false) else 0
  map_add' f g := funext fun u ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := funext fun u ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

/-- Single-site Cartan operator `H_i` acting on tensor factor `i : Fin n`. -/
def siteH (n : ℕ) (i : Fin n) : Module.End k (TensorPower k n) where
  toFun f u := (if u i = false then (1 : k) else (-1 : k)) * f u
  map_add' f g := funext fun u ↦ by simp [mul_add]
  map_smul' c f := funext fun u ↦ by simp [mul_left_comm]

/-- Global `sl₂` raising operator `E = ∑ i, E_i` on `TensorPower k n`. -/
def opE (n : ℕ) : Module.End k (TensorPower k n) :=
  ∑ i : Fin n, siteE k n i

/-- Global `sl₂` lowering operator `F = ∑ i, F_i` on `TensorPower k n`. -/
def opF (n : ℕ) : Module.End k (TensorPower k n) :=
  ∑ i : Fin n, siteF k n i

/-- Global `sl₂` Cartan operator `H = ∑ i, H_i` on `TensorPower k n`. -/
def opH (n : ℕ) : Module.End k (TensorPower k n) :=
  ∑ i : Fin n, siteH k n i

theorem opE_apply (n : ℕ) (f : TensorPower k n) (u : Fin n → Bool) :
    opE k n f u = ∑ i : Fin n, if u i = false then f (Function.update u i true) else 0 := by
  simp [opE, siteE]

theorem opF_apply (n : ℕ) (f : TensorPower k n) (u : Fin n → Bool) :
    opF k n f u = ∑ i : Fin n, if u i = true then f (Function.update u i false) else 0 := by
  simp [opF, siteF]

theorem opH_apply (n : ℕ) (f : TensorPower k n) (u : Fin n → Bool) :
    opH k n f u = (((n : ℤ) - 2 * (negCount u : ℤ) : ℤ) : k) * f u := by
  have hsum : (∑ i : Fin n, if u i = false then (1 : k) else (-1 : k)) =
      (((n : ℤ) - 2 * (negCount u : ℤ) : ℤ) : k) := by
    have hsplit : (∑ i : Fin n, if u i = false then (1 : k) else (-1 : k)) =
        ((univ.filter fun i : Fin n ↦ u i = false).card : k) - (negCount u : k) := by
      rw [sum_ite]
      have hneg : (univ.filter fun i : Fin n ↦ ¬u i = false) =
          (univ.filter fun i : Fin n ↦ u i = true) := by
        ext i; cases u i <;> simp
      rw [hneg]
      simp [negCount, sub_eq_add_neg]
    have hcompl : (univ.filter fun i : Fin n ↦ u i = false).card + negCount u = n := by
      unfold negCount
      have hdisj : Disjoint (univ.filter fun i : Fin n ↦ u i = false)
          (univ.filter fun i : Fin n ↦ u i = true) :=
        disjoint_filter.mpr fun i _ h1 h2 ↦ by rw [h1] at h2; exact Bool.false_ne_true h2
      have hunion : (univ.filter fun i : Fin n ↦ u i = false) ∪
          (univ.filter fun i : Fin n ↦ u i = true) = univ := by
        ext i; cases u i <;> simp
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hcast : ((univ.filter fun i : Fin n ↦ u i = false).card : k) + (negCount u : k) =
        (n : k) := by
      rw [← Nat.cast_add, hcompl]
    rw [hsplit]
    push_cast
    linear_combination hcast
  simp only [opH, LinearMap.sum_apply, Finset.sum_apply, siteH, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sum_mul, hsum]

private theorem site_comm_HE_same (n : ℕ) (i : Fin n) :
    siteH k n i * siteE k n i - siteE k n i * siteH k n i = (2 : k) • siteE k n i := by
  refine LinearMap.ext fun f ↦ funext fun u ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, siteH, siteE, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : u i
  · simp [Function.update_self]; ring
  · simp

private theorem site_comm_HE_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    siteH k n i * siteE k n j - siteE k n j * siteH k n i = 0 := by
  refine LinearMap.ext fun f ↦ funext fun u ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, siteH, siteE, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : u j
  · simp [Function.update_of_ne hij]
  · simp

private theorem site_comm_HF_same (n : ℕ) (i : Fin n) :
    siteH k n i * siteF k n i - siteF k n i * siteH k n i = (-2 : k) • siteF k n i := by
  refine LinearMap.ext fun f ↦ funext fun u ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, siteH, siteF, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : u i
  · simp
  · simp [Function.update_self]; ring

private theorem site_comm_HF_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    siteH k n i * siteF k n j - siteF k n j * siteH k n i = 0 := by
  refine LinearMap.ext fun f ↦ funext fun u ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, siteH, siteF, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : u j
  · simp
  · simp [Function.update_of_ne hij]

private theorem site_comm_EF_same (n : ℕ) (i : Fin n) :
    siteE k n i * siteF k n i - siteF k n i * siteE k n i = siteH k n i := by
  refine LinearMap.ext fun f ↦ funext fun u ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, siteE, siteF, siteH,
    LinearMap.coe_mk, AddHom.coe_mk]
  cases h : u i
  · have hback : Function.update (Function.update u i true) i false = u := by
      ext j; by_cases hji : j = i <;> simp [hji, h]
    simp [hback]
  · have hback : Function.update (Function.update u i false) i true = u := by
      ext j; by_cases hji : j = i <;> simp [hji, h]
    simp [hback]

private theorem site_comm_EF_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    siteE k n i * siteF k n j - siteF k n j * siteE k n i = 0 := by
  refine LinearMap.ext fun f ↦ funext fun u ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, siteE, siteF, LinearMap.coe_mk, AddHom.coe_mk]
  cases hi : u i <;> cases hj : u j <;>
    simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_comm hij]

/-- `[opH, opE] = 2 • opE` on `TensorPower k n` over any commutative ring `k`. -/
theorem comm_opH_opE (n : ℕ) :
    opH k n * opE k n - opE k n * opH k n = (2 : k) • opE k n := by
  unfold opH opE
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  have hinner : ∀ i : Fin n,
      (siteH k n i * ∑ j : Fin n, siteE k n j) - (∑ j : Fin n, siteE k n j) * siteH k n i =
        (2 : k) • siteE k n i := by
    intro i
    rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_eq_single i]
    · exact site_comm_HE_same k n i
    · intro j _ hji; exact site_comm_HE_ne k n hji.symm
    · intro hi; exact absurd (mem_univ i) hi
  simp_rw [hinner, smul_sum]

/-- `[opH, opF] = (-2) • opF` on `TensorPower k n` over any commutative ring `k`. -/
theorem comm_opH_opF (n : ℕ) :
    opH k n * opF k n - opF k n * opH k n = (-2 : k) • opF k n := by
  unfold opH opF
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  have hinner : ∀ i : Fin n,
      (siteH k n i * ∑ j : Fin n, siteF k n j) - (∑ j : Fin n, siteF k n j) * siteH k n i =
        (-2 : k) • siteF k n i := by
    intro i
    rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_eq_single i]
    · exact site_comm_HF_same k n i
    · intro j _ hji; exact site_comm_HF_ne k n hji.symm
    · intro hi; exact absurd (mem_univ i) hi
  simp_rw [hinner, smul_sum]

/-- `[opE, opF] = opH` on `TensorPower k n` over any commutative ring `k`. -/
theorem comm_opE_opF (n : ℕ) :
    opE k n * opF k n - opF k n * opE k n = opH k n := by
  unfold opE opF opH
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_eq_single i]
  · exact site_comm_EF_same k n i
  · intro j _ hji; exact site_comm_EF_ne k n hji.symm
  · intro hi; exact absurd (mem_univ i) hi

/-- The `sl₂`-representation structure on `TensorPower k n`. -/
def tensorPowerRep (n : ℕ) : SL2Rep k (TensorPower k n) where
  opE := opE k n
  opF := opF k n
  opH := opH k n
  comm_HE := comm_opH_opE k n
  comm_HF := comm_opH_opF k n
  comm_EF := comm_opE_opF k n

end TensorPowerAction

/-! ### Section 4: Weight-Space Decomposition and Dimensions -/

section WeightSpaces

variable (k : Type*) [CommRing k]

/-- The `r`-th weight subspace of `TensorPower k n`, consisting of functions supported on words
with exactly `r` entries equal to `true` (so `opH` acts by the scalar `n - 2r`). -/
def weightSpace (n r : ℕ) : Submodule k (TensorPower k n) where
  carrier := {f | ∀ w : Fin n → Bool, negCount w ≠ r → f w = 0}
  add_mem' {f g} hf hg w hw := by simp [hf w hw, hg w hw]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf w hw := by simp [hf w hw]

theorem mem_weightSpace {n r : ℕ} {f : TensorPower k n} :
    f ∈ weightSpace k n r ↔ ∀ w : Fin n → Bool, negCount w ≠ r → f w = 0 :=
  Iff.rfl

theorem weightSpace_eq_bot_of_gt {n r : ℕ} (hr : n < r) : weightSpace k n r = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  ext w
  exact hf w (ne_of_lt (lt_of_le_of_lt (negCount_le w) hr))

/-- On `weightSpace k n r`, the Cartan operator `opH` acts as multiplication by `n - 2r`. -/
theorem opH_apply_of_mem_weightSpace {n r : ℕ} {f : TensorPower k n}
    (hf : f ∈ weightSpace k n r) :
    opH k n f = (((n : ℤ) - 2 * (r : ℤ) : ℤ) : k) • f := by
  ext w
  rw [opH_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : negCount w = r
  · rw [hw]
  · simp [hf w hw]

/-- Linear projection from `TensorPower k n` onto `weightSpace k n r`. -/
def weightProj (n r : ℕ) : Module.End k (TensorPower k n) where
  toFun f w := if negCount w = r then f w else 0
  map_add' f g := funext fun w ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := funext fun w ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

theorem weightProj_mem_weightSpace (n r : ℕ) (f : TensorPower k n) :
    weightProj k n r f ∈ weightSpace k n r := by
  intro w hw
  simp [weightProj, hw]

theorem sum_weightProj (n : ℕ) (f : TensorPower k n) :
    ∑ i : Fin (n + 1), weightProj k n i.val f = f := by
  ext w
  simp only [Finset.sum_apply, weightProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single ⟨negCount w, Nat.lt_succ_of_le (negCount_le w)⟩]
  · simp
  · intro i _ hi
    have hne : negCount w ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- Internal direct-sum decomposition of `TensorPower k n` into its weight spaces
`weightSpace k n 0, ..., weightSpace k n n`. -/
theorem isInternal_weightSpace (n : ℕ) :
    DirectSum.IsInternal (fun i : Fin (n + 1) ↦ weightSpace k n i.val) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y hxy
    ext i w
    change (x i : TensorPower k n) w = (y i : TensorPower k n) w
    by_cases hw : negCount w = i.val
    · have hval : ∀ z : DirectSum (Fin (n + 1)) (fun j : Fin (n + 1) ↦ weightSpace k n j.val),
          (DirectSum.coeAddMonoidHom (fun j : Fin (n + 1) ↦ weightSpace k n j.val) z) w =
            (z i : TensorPower k n) w := by
        intro z
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        have hsub : (∑ j ∈ z.support, (z j : TensorPower k n)) =
            ∑ j : Fin (n + 1), (z j : TensorPower k n) :=
          sum_subset (subset_univ _) fun j _ hj ↦ by
            simp [DFinsupp.notMem_support_iff.mp hj]
        rw [hsub]
        simp only [Finset.sum_apply]
        rw [sum_eq_single i]
        · intro j _ hji
          exact (z j).property w (by rw [hw]; exact fun h ↦ hji (Fin.ext h.symm))
        · intro hi; exact absurd (mem_univ i) hi
      rw [← hval x, ← hval y, hxy]
    · rw [(x i).property w hw, (y i).property w hw]
  · intro f
    refine ⟨∑ i : Fin (n + 1),
      DirectSum.of (fun j : Fin (n + 1) ↦ ↥(weightSpace k n j.val)) i
        ⟨weightProj k n i.val f, weightProj_mem_weightSpace k n i.val f⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact sum_weightProj k n f

/-- Linear equivalence between `weightSpace k n r` and functions on words with `r` entries
equal to `true`. -/
def weightSpaceEquiv (n r : ℕ) :
    weightSpace k n r ≃ₗ[k] ({w : Fin n → Bool // negCount w = r} → k) where
  toFun f w := f.val w.val
  invFun g :=
    ⟨fun w ↦ if h : negCount w = r then g ⟨w, h⟩ else 0,
     fun w hw ↦ by simp [hw]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Subtype.ext
    ext w
    by_cases h : negCount w = r
    · simp [h]
    · simp [h, f.property w h]
  right_inv g := by
    ext ⟨w, hw⟩
    simp [hw]

/-- Bijection between binary words of length `n` with `r` entries equal to `true` and
`r`-element subsets of `Fin n`. -/
def wordsWithNegCountEquiv (n r : ℕ) :
    {w : Fin n → Bool // negCount w = r} ≃ {s : Finset (Fin n) // s.card = r} where
  toFun w := ⟨univ.filter fun i ↦ w.val i = true, w.property⟩
  invFun s :=
    ⟨fun i ↦ decide (i ∈ s.val), by
      unfold negCount
      have hset : (univ.filter fun i : Fin n ↦ decide (i ∈ s.val) = true) = s.val := by
        ext i; simp
      rw [hset, s.property]⟩
  left_inv w := by apply Subtype.ext; ext i; simp
  right_inv s := by apply Subtype.ext; ext i; simp

/-- The exact dimension of `weightSpace K n r` over a field `K` is `n.choose r`. -/
theorem finrank_weightSpace {K : Type*} [Field K] (n r : ℕ) :
    Module.finrank K (weightSpace K n r) = n.choose r := by
  rw [(weightSpaceEquiv K n r).finrank_eq, Module.finrank_pi,
    Fintype.card_congr (wordsWithNegCountEquiv n r)]
  have hcard : Fintype.card {s : Finset (Fin n) // s.card = r} =
      (powersetCard r (univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s ↦ ⟨s.val, mem_powersetCard.mpr ⟨subset_univ _, s.property⟩⟩
        invFun := fun s ↦ ⟨s.val, (mem_powersetCard.mp s.property).right⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, card_powersetCard, card_univ, Fintype.card_fin]

/-- `opE` maps `weightSpace k n (r + 1)` into `weightSpace k n r`. -/
theorem opE_maps_weightSpace {n r : ℕ} {f : TensorPower k n}
    (hf : f ∈ weightSpace k n (r + 1)) :
    opE k n f ∈ weightSpace k n r := by
  intro u hu
  rw [opE_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · refine hf (Function.update u i true) ?_
    rw [negCount_update_true u i hi]
    omega
  · rfl

/-- `opE` vanishes identically on the top weight space `weightSpace k n 0`. -/
theorem opE_eq_zero_of_mem_weightSpace_zero {n : ℕ} {f : TensorPower k n}
    (hf : f ∈ weightSpace k n 0) :
    opE k n f = 0 := by
  ext u
  rw [opE_apply, Pi.zero_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · refine hf (Function.update u i true) ?_
    rw [negCount_update_true u i hi]
    omega
  · rfl

/-- `opF` maps `weightSpace k n r` into `weightSpace k n (r + 1)`. -/
theorem opF_maps_weightSpace {n r : ℕ} {f : TensorPower k n}
    (hf : f ∈ weightSpace k n r) :
    opF k n f ∈ weightSpace k n (r + 1) := by
  intro u hu
  rw [opF_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · refine hf (Function.update u i false) ?_
    have hcnt := negCount_update_false u i hi
    omega
  · rfl

/-- `opF ^ j` maps `weightSpace k n r` into `weightSpace k n (r + j)`. -/
theorem opF_pow_maps_weightSpace {n r : ℕ} (j : ℕ) {f : TensorPower k n}
    (hf : f ∈ weightSpace k n r) :
    (opF k n ^ j) f ∈ weightSpace k n (r + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc]
    exact opF_maps_weightSpace k ih

/-- Restriction of `opE` to `weightSpace k n (r + 1) →ₗ[k] weightSpace k n r`. -/
def opERestrict (n r : ℕ) : weightSpace k n (r + 1) →ₗ[k] weightSpace k n r where
  toFun f := ⟨opE k n f.val, opE_maps_weightSpace k f.property⟩
  map_add' f g := by apply Subtype.ext; simp
  map_smul' c f := by apply Subtype.ext; simp

/-- Restriction of `opF` to `weightSpace k n r →ₗ[k] weightSpace k n (r + 1)`. -/
def opFRestrict (n r : ℕ) : weightSpace k n r →ₗ[k] weightSpace k n (r + 1) where
  toFun f := ⟨opF k n f.val, opF_maps_weightSpace k f.property⟩
  map_add' f g := by apply Subtype.ext; simp
  map_smul' c f := by apply Subtype.ext; simp

/-- Over a characteristic-zero field, any eigenvector of `opH` with eigenvalue `n - 2r` lies in
`weightSpace K n r`. -/
theorem mem_weightSpace_of_opH_apply {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} {f : TensorPower K n}
    (hf : opH K n f = (((n : ℤ) - 2 * (r : ℤ) : ℤ) : K) • f) :
    f ∈ weightSpace K n r := by
  intro w hw
  have h1 := congr_fun hf w
  rw [opH_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hdiff :
      ((((n : ℤ) - 2 * (negCount w : ℤ)) - ((n : ℤ) - 2 * (r : ℤ)) : ℤ) : K) * f w = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  have hscalar : ((((n : ℤ) - 2 * (negCount w : ℤ)) - ((n : ℤ) - 2 * (r : ℤ)) : ℤ) : K) ≠ 0 := by
    rw [Int.cast_ne_zero]
    omega
  exact (mul_eq_zero.mp hdiff).resolve_left hscalar

/-- Over a characteristic-zero field, if `opH f = m • f` for an integer `m` not of the form
`n - 2r` (`r : ℕ`), then `f = 0`. -/
theorem eq_zero_of_opH_apply_not_weight {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {m : ℤ} {f : TensorPower K n}
    (hf : opH K n f = (m : K) • f)
    (hm : ∀ r : ℕ, (n : ℤ) - 2 * (r : ℤ) ≠ m) :
    f = 0 := by
  ext w
  have h1 := congr_fun hf w
  rw [opH_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hdiff : ((((n : ℤ) - 2 * (negCount w : ℤ)) - m : ℤ) : K) * f w = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  have hscalar : ((((n : ℤ) - 2 * (negCount w : ℤ)) - m : ℤ) : K) ≠ 0 := by
    rw [Int.cast_ne_zero]
    have hne := hm (negCount w)
    omega
  exact (mul_eq_zero.mp hdiff).resolve_left hscalar

end WeightSpaces

/-! ### Section 5: Surjectivity of `opE`, Highest-Weight Dimensions, and Nilpotency of `opF` -/

section HighestWeight

variable (k : Type*) [CommRing k]

/-- The highest-weight (singular) subspace of weight `n - 2r` in `TensorPower k n`:
`ker opE ⊓ weightSpace k n r`. -/
def highestWeightSpace (n r : ℕ) : Submodule k (TensorPower k n) :=
  LinearMap.ker (opE k n) ⊓ weightSpace k n r

theorem mem_highestWeightSpace {n r : ℕ} {f : TensorPower k n} :
    f ∈ highestWeightSpace k n r ↔ opE k n f = 0 ∧ f ∈ weightSpace k n r :=
  Iff.rfl

/-- The top weight space `weightSpace k n 0` equals `ker opE ⊓ weightSpace k n 0`. -/
theorem highestWeightSpace_zero_eq_weightSpace_zero (n : ℕ) :
    highestWeightSpace k n 0 = weightSpace k n 0 := by
  ext f
  simp only [mem_highestWeightSpace, and_iff_right_iff_imp]
  exact opE_eq_zero_of_mem_weightSpace_zero k

/-- The top weight space `weightSpace K n 0` is 1-dimensional. -/
theorem finrank_weightSpace_zero {K : Type*} [Field K] (n : ℕ) :
    Module.finrank K (weightSpace K n 0) = 1 := by
  rw [finrank_weightSpace, Nat.choose_zero_right]

/-- The kernel of `opERestrict k n r` is linearly equivalent to `highestWeightSpace k n (r + 1)`. -/
def kerOpERestrictEquiv (n r : ℕ) :
    LinearMap.ker (opERestrict k n r) ≃ₗ[k] highestWeightSpace k n (r + 1) where
  toFun f :=
    ⟨f.val.val, by
      refine ⟨?_, f.val.property⟩
      have h : opERestrict k n r f.val = 0 := f.property
      exact congrArg Subtype.val h⟩
  invFun f :=
    ⟨⟨f.val, f.property.right⟩, by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      exact f.property.left⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem opE_opF_pow_succ_of_mem_weightSpace {n s : ℕ} (j : ℕ) {w : TensorPower K n}
    (hw : w ∈ weightSpace K n s) :
    opE K n ((opF K n ^ (j + 1)) w) - (opF K n ^ (j + 1)) (opE K n w) =
      (((j + 1 : ℤ) * ((n : ℤ) - 2 * (s : ℤ) - (j : ℤ)) : ℤ) : K) • (opF K n ^ j) w := by
  have h := (tensorPowerRep K n).opE_opF_pow_succ_apply j w
  change opE K n ((opF K n ^ (j + 1)) w) - (opF K n ^ (j + 1)) (opE K n w) =
    ((j + 1 : ℕ) : K) • (opF K n ^ j) (opH K n w - (j : K) • w) at h
  rw [opH_apply_of_mem_weightSpace K hw, ← sub_smul, map_smul, smul_smul] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- Core induction for `sl₂` surjectivity: whenever `2 * s + j < n` and `w ∈ weightSpace K n s`,
`(opF ^ j) w` lies in the image of `opE` restricted to `weightSpace K n (s + j + 1)`. -/
private theorem exists_opE_eq_opF_pow (n : ℕ) :
    ∀ s j : ℕ, ∀ w : TensorPower K n, w ∈ weightSpace K n s → 2 * s + j < n →
      ∃ u ∈ weightSpace K n (s + j + 1), opE K n u = (opF K n ^ j) w := by
  intro s
  induction s with
  | zero =>
    intro j w hw hlt
    have hEw : opE K n w = 0 := opE_eq_zero_of_mem_weightSpace_zero K hw
    have hcomm := opE_opF_pow_succ_of_mem_weightSpace (K := K) j hw
    rw [hEw, map_zero, sub_zero] at hcomm
    set c : K := (((j + 1 : ℤ) * ((n : ℤ) - 2 * ((0 : ℕ) : ℤ) - (j : ℤ)) : ℤ) : K)
    have hc : c ≠ 0 := by
      dsimp only [c]
      rw [Int.cast_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    refine ⟨c⁻¹ • (opF K n ^ (j + 1)) w,
      Submodule.smul_mem _ _ (opF_pow_maps_weightSpace K (j + 1) hw), ?_⟩
    rw [map_smul, hcomm, smul_smul, inv_mul_cancel₀ hc, one_smul]
  | succ s ih =>
    intro j w hw hlt
    have hEw_mem : opE K n w ∈ weightSpace K n s := opE_maps_weightSpace K hw
    obtain ⟨u', hu'mem, hu'eq⟩ := ih (j + 1) (opE K n w) hEw_mem (by omega)
    have hidx : s + (j + 1) + 1 = s + 1 + j + 1 := by omega
    rw [hidx] at hu'mem
    have hcomm := opE_opF_pow_succ_of_mem_weightSpace (K := K) j hw
    set c : K := (((j + 1 : ℤ) * ((n : ℤ) - 2 * ((s + 1 : ℕ) : ℤ) - (j : ℤ)) : ℤ) : K)
    have hc : c ≠ 0 := by
      dsimp only [c]
      rw [Int.cast_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    have hFmem : (opF K n ^ (j + 1)) w ∈ weightSpace K n (s + 1 + j + 1) := by
      simpa [Nat.add_assoc] using opF_pow_maps_weightSpace K (j + 1) hw
    refine ⟨c⁻¹ • ((opF K n ^ (j + 1)) w - u'),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hFmem hu'mem), ?_⟩
    rw [map_smul, map_sub, hu'eq, hcomm, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Surjectivity of `opERestrict : weightSpace K n (r + 1) →ₗ[K] weightSpace K n r` whenever
`2 * r + 1 ≤ n` (equivalently `2 * (r + 1) ≤ n + 1`). -/
theorem opERestrict_surjective {n r : ℕ} (h : 2 * r + 1 ≤ n) :
    Function.Surjective (opERestrict K n r) := by
  intro ⟨w, hw⟩
  obtain ⟨u, humem, hueq⟩ := exists_opE_eq_opF_pow (K := K) n r 0 w hw (by omega)
  refine ⟨⟨u, by simpa using humem⟩, ?_⟩
  apply Subtype.ext
  simpa [opERestrict] using hueq

/-- Surjectivity of `opE` from `weightSpace K n r` onto `weightSpace K n (r - 1)` whenever
`1 ≤ r` and `2 * r ≤ n + 1`. -/
theorem opE_surjective_weightSpace {n r : ℕ} (hr : 1 ≤ r) (h : 2 * r ≤ n + 1) :
    ∀ w ∈ weightSpace K n (r - 1), ∃ u ∈ weightSpace K n r, opE K n u = w := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  intro w hw
  have hsurj := opERestrict_surjective (K := K) (n := n) (r := s) (by omega)
  obtain ⟨⟨u, humem⟩, hueq⟩ := hsurj ⟨w, by simpa using hw⟩
  exact ⟨u, humem, congrArg Subtype.val hueq⟩

/-- Exact ballot dimension of the highest-weight subspace `ker opE ⊓ weightSpace K n r` for
all `2 * r ≤ n` over a characteristic-zero field `K`. -/
theorem finrank_highestWeight {n r : ℕ} (h : 2 * r ≤ n) :
    Module.finrank K (highestWeightSpace K n r) = ballot n r := by
  cases r with
  | zero =>
    rw [highestWeightSpace_zero_eq_weightSpace_zero, finrank_weightSpace_zero, ballot_zero]
  | succ s =>
    have hsurj := opERestrict_surjective (K := K) (n := n) (r := s) (by omega)
    have hrn := LinearMap.finrank_range_add_finrank_ker (opERestrict K n s)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
      (kerOpERestrictEquiv K n s).finrank_eq,
      finrank_weightSpace, finrank_weightSpace] at hrn
    rw [ballot_succ]
    omega

/-- Explicit binomial-difference form of `finrank_highestWeight` for `1 ≤ r` and `2 * r ≤ n`. -/
theorem finrank_highestWeight_eq_choose_sub {n r : ℕ} (hr : 1 ≤ r) (h : 2 * r ≤ n) :
    Module.finrank K (highestWeightSpace K n r) = n.choose r - n.choose (r - 1) := by
  rw [finrank_highestWeight h, ballot_eq_choose_sub hr]

/-- There are no nonzero highest-weight vectors of strictly negative weight (`n < 2 * r`). -/
theorem eq_zero_of_mem_highestWeightSpace_of_lt {n r : ℕ} (h : n < 2 * r)
    {v : TensorPower K n} (hv : v ∈ highestWeightSpace K n r) :
    v = 0 := by
  have hstep : ∀ k : ℕ, (opF K n ^ (k + 1)) v = 0 → (opF K n ^ k) v = 0 := by
    intro k hk
    have hcomm := opE_opF_pow_succ_of_mem_weightSpace (K := K) k hv.right
    rw [hk, hv.left, map_zero, map_zero, sub_self] at hcomm
    set c : K := (((k + 1 : ℤ) * ((n : ℤ) - 2 * (r : ℤ) - (k : ℤ)) : ℤ) : K)
    have hc : c ≠ 0 := by
      dsimp only [c]
      rw [Int.cast_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    exact (smul_eq_zero.mp hcomm.symm).resolve_left hc
  have hvanish : ∀ t : ℕ, (opF K n ^ (n + 1 - t)) v = 0 := by
    intro t
    induction t with
    | zero =>
      have hmem : (opF K n ^ (n + 1)) v ∈ weightSpace K n (r + (n + 1)) :=
        opF_pow_maps_weightSpace K (n + 1) hv.right
      rw [weightSpace_eq_bot_of_gt K (by omega), Submodule.mem_bot] at hmem
      exact hmem
    | succ t ih =>
      by_cases ht : t < n + 1
      · have hidx : n + 1 - t = (n + 1 - (t + 1)) + 1 := by omega
        rw [hidx] at ih
        exact hstep _ ih
      · have hzero : n + 1 - (t + 1) = n + 1 - t := by omega
        rw [hzero]
        exact ih
  simpa using hvanish (n + 1)

theorem highestWeightSpace_eq_bot_of_lt {n r : ℕ} (h : n < 2 * r) :
    highestWeightSpace K n r = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  exact (Submodule.mem_bot K).mpr (eq_zero_of_mem_highestWeightSpace_of_lt h hv)

/-- Every highest-weight vector `v ∈ highestWeightSpace K n r` of weight `m = n - 2r ≥ 0`
satisfies `(opF ^ (m + 1)) v = 0`. -/
theorem opF_pow_succ_eq_zero_of_mem_highestWeightSpace {n r : ℕ} (h : 2 * r ≤ n)
    {v : TensorPower K n} (hv : v ∈ highestWeightSpace K n r) :
    (opF K n ^ (n - 2 * r + 1)) v = 0 := by
  set m : ℕ := n - 2 * r
  have hmemW : (opF K n ^ (m + 1)) v ∈ weightSpace K n (r + (m + 1)) :=
    opF_pow_maps_weightSpace K (m + 1) hv.right
  have hkerE : opE K n ((opF K n ^ (m + 1)) v) = 0 := by
    have hcomm := opE_opF_pow_succ_of_mem_weightSpace (K := K) m hv.right
    rw [hv.left, map_zero, sub_zero] at hcomm
    have hzero : ((n : ℤ) - 2 * (r : ℤ) - (m : ℤ)) = 0 := by omega
    rw [hzero, mul_zero, Int.cast_zero, zero_smul] at hcomm
    exact hcomm
  exact eq_zero_of_mem_highestWeightSpace_of_lt (n := n) (r := r + (m + 1)) (by omega)
    ⟨hkerE, hmemW⟩

end CharZeroField

end HighestWeight

/-! ### Section 6: Irreducible `sl₂`-Modules, Catalan Invariants, Adjoint & Top Symmetric Space -/

section IrrepAndIntertwiners

/-- The standard `(m + 1)`-dimensional irreducible `sl₂`-representation `L(m)` of highest weight
`m`, with basis `v_j = Pi.single j 1` (`j : Fin (m + 1)`) of weight `m - 2j`. -/
abbrev IrrepSL2 (k : Type*) (m : ℕ) := Fin (m + 1) → k

section IrrepDef

variable (k : Type*) [CommRing k]

/-- Raising operator `E` on `IrrepSL2 k m`: `E(v_j) = j(m + 1 - j) v_{j - 1}`. -/
def irrepE (m : ℕ) : Module.End k (IrrepSL2 k m) where
  toFun f i :=
    if h : i.val < m then (((i.val + 1) * (m - i.val) : ℕ) : k) * f ⟨i.val + 1, by omega⟩ else 0
  map_add' f g := funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' c f := funext fun i ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp [mul_left_comm]

/-- Lowering operator `F` on `IrrepSL2 k m`: `F(v_j) = v_{j + 1}` for `j < m`, `F(v_m) = 0`. -/
def irrepF (m : ℕ) : Module.End k (IrrepSL2 k m) where
  toFun f i := if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0
  map_add' f g := funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := funext fun i ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

/-- Cartan operator `H` on `IrrepSL2 k m`: `H(v_j) = (m - 2j) v_j`. -/
def irrepH (m : ℕ) : Module.End k (IrrepSL2 k m) where
  toFun f i := (((m : ℤ) - 2 * (i.val : ℤ) : ℤ) : k) * f i
  map_add' f g := funext fun i ↦ by simp [mul_add]
  map_smul' c f := funext fun i ↦ by simp [mul_left_comm]

/-- The `sl₂`-representation structure on `IrrepSL2 k m = L(m)`. -/
def irrepRep (m : ℕ) : SL2Rep k (IrrepSL2 k m) where
  opE := irrepE k m
  opF := irrepF k m
  opH := irrepH k m
  comm_HE := by
    refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, irrepH, irrepE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · push_cast; ring
    · simp
  comm_HF := by
    refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, irrepH, irrepF, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · have hsub : ((i.val - 1 : ℕ) : ℤ) = (i.val : ℤ) - 1 := by omega
      push_cast [hsub]; ring
    · simp
  comm_EF := by
    refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
    have hiLt : i.val < m + 1 := i.isLt
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply,
      irrepE, irrepF, irrepH, LinearMap.coe_mk, AddHom.coe_mk]
    have hEF : (if h : i.val < m then (((i.val + 1) * (m - i.val) : ℕ) : k) *
        (if h' : 0 < i.val + 1 then f ⟨i.val + 1 - 1, by omega⟩ else 0) else 0) =
        (((i.val + 1 : ℤ) * ((m : ℤ) - (i.val : ℤ)) : ℤ) : k) * f i := by
      split_ifs with hi hpos
      · have hsub : ((m - i.val : ℕ) : ℤ) = (m : ℤ) - (i.val : ℤ) := by omega
        have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp)
        rw [heq]
        congr 1
        push_cast [← hsub]
        rfl
      · omega
      · have hm : i.val = m := by omega
        rw [hm]; simp
    have hFE : (if h : 0 < i.val then
        if h' : i.val - 1 < m then
          (((i.val - 1 + 1) * (m - (i.val - 1)) : ℕ) : k) * f ⟨i.val - 1 + 1, by omega⟩
        else 0 else 0) =
        (((i.val : ℤ) * ((m : ℤ) + 1 - (i.val : ℤ)) : ℤ) : k) * f i := by
      split_ifs with hpos hlt
      · have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
        have h1 : i.val - 1 + 1 = i.val := by omega
        have h2 : ((m - (i.val - 1) : ℕ) : ℤ) = (m : ℤ) + 1 - (i.val : ℤ) := by omega
        rw [heq, h1]
        congr 1
        push_cast [← h2]
        rfl
      · omega
      · have hz : i.val = 0 := by omega
        rw [hz]; simp
    rw [hEF, hFE, ← sub_mul]
    congr 1
    push_cast
    ring

theorem irrepE_single_zero (m : ℕ) : irrepE k m (Pi.single 0 (1 : k)) = 0 := by
  ext i
  simp only [irrepE, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hi
  · have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · rfl

theorem irrepH_single_zero (m : ℕ) :
    irrepH k m (Pi.single 0 (1 : k)) = (m : k) • Pi.single 0 (1 : k) := by
  ext i
  simp only [irrepH, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

theorem irrepF_pow_single_zero (m : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m),
      (irrepF k m ^ j) (Pi.single 0 (1 : k)) = Pi.single ⟨j, Nat.lt_succ_of_le hj⟩ (1 : k) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
    ext i
    simp only [irrepF, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : 0 < i.val
    · simp only [hi, ↓reduceDIte]
      by_cases hij : i = ⟨j + 1, Nat.lt_succ_of_le hj⟩
      · subst hij
        have heq : (⟨j + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ :=
          Fin.ext (by dsimp)
        rw [heq, Pi.single_eq_same, Pi.single_eq_same]
      · have hne : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨j, by omega⟩ := by
          intro h; apply hij; apply Fin.ext
          have hv : i.val - 1 = j := congrArg Fin.val h
          dsimp; omega
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hij]
    · simp only [hi, ↓reduceDIte]
      have hne : i ≠ ⟨j + 1, Nat.lt_succ_of_le hj⟩ := by
        intro h; have hv : i.val = j + 1 := congrArg Fin.val h; omega
      rw [Pi.single_eq_of_ne hne]

end IrrepDef

section Intertwiners

variable {K : Type*} [Field K] [CharZero K]

/-- Universal highest-weight property: for `2 * r ≤ n` and `n - 2 * r = m`, evaluation at the
highest-weight basis vector `v_0` gives a `K`-linear equivalence
`Hom_{sl₂}(L(m), V^{⊗ n}) ≃ₗ[K] highestWeightSpace K n r`. -/
def homIrrepEquivHighestWeight {n r m : ℕ} (h : 2 * r ≤ n) (hm : n - 2 * r = m) :
    sl2Hom (irrepRep K m) (tensorPowerRep K n) ≃ₗ[K] highestWeightSpace K n r where
  toFun φ :=
    ⟨φ.val (Pi.single 0 1), by
      rcases φ.property with ⟨hφE, _, hφH⟩
      refine ⟨?_, ?_⟩
      · have hE := LinearMap.congr_fun hφE (Pi.single 0 (1 : K))
        simp only [LinearMap.comp_apply] at hE
        change φ.val (irrepE K m (Pi.single 0 1)) = opE K n (φ.val (Pi.single 0 1)) at hE
        rw [irrepE_single_zero, map_zero] at hE
        exact hE.symm
      · have hH := LinearMap.congr_fun hφH (Pi.single 0 (1 : K))
        simp only [LinearMap.comp_apply] at hH
        change φ.val (irrepH K m (Pi.single 0 1)) = opH K n (φ.val (Pi.single 0 1)) at hH
        rw [irrepH_single_zero, map_smul] at hH
        apply mem_weightSpace_of_opH_apply
        rw [← hH]
        congr 1
        have hcast : ((m : ℕ) : ℤ) = (n : ℤ) - 2 * (r : ℤ) := by omega
        exact_mod_cast hcast⟩
  invFun v :=
    ⟨{ toFun := fun c ↦ ∑ j : Fin (m + 1), c j • (opF K n ^ j.val) v.val
       map_add' := fun c d ↦ by simp [add_smul, sum_add_distrib]
       map_smul' := fun a c ↦ by simp [smul_sum, mul_smul] },
     by
      have hHv : opH K n v.val = (m : K) • v.val := by
        rw [opH_apply_of_mem_weightSpace K v.property.right]
        congr 1
        have hcast : ((m : ℕ) : ℤ) = (n : ℤ) - 2 * (r : ℤ) := by omega
        exact_mod_cast hcast.symm
      refine ⟨?_, ?_, ?_⟩
      · refine LinearMap.ext fun c ↦ funext fun w ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ j : Fin (m + 1), irrepE K m c j * (opF K n ^ j.val) v.val w) =
          ∑ j : Fin (m + 1), c j * opE K n ((opF K n ^ j.val) v.val) w
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : irrepE K m c (Fin.last m) = 0 := by
          simp [irrepE]
        have hzero : opE K n ((opF K n ^ (0 : Fin (m + 1)).val) v.val) = 0 := by
          simpa using v.property.left
        rw [hlast, zero_mul, add_zero, hzero, Pi.zero_apply, mul_zero, zero_add]
        refine sum_congr rfl fun j _ ↦ ?_
        have hE_lhs : irrepE K m c j.castSucc =
            (((j.val + 1) * (m - j.val) : ℕ) : K) * c j.succ := by
          simp only [irrepE, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, j.isLt, ↓reduceDIte]
          rfl
        have hE_rhs : opE K n ((opF K n ^ j.succ.val) v.val) =
            (((j.val + 1) * (m - j.val) : ℕ) : K) • (opF K n ^ j.val) v.val := by
          have hcomm := (tensorPowerRep K n).opE_opF_pow_succ_apply j.val v.val
          change opE K n ((opF K n ^ (j.val + 1)) v.val) -
              (opF K n ^ (j.val + 1)) (opE K n v.val) =
              ((j.val + 1 : ℕ) : K) •
                (opF K n ^ j.val) (opH K n v.val - (j.val : K) • v.val) at hcomm
          rw [v.property.left, map_zero, sub_zero, hHv, ← sub_smul, map_smul, smul_smul] at hcomm
          rw [Fin.val_succ, hcomm]
          congr 1
          rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt j.isLt)]
        rw [hE_lhs, hE_rhs, Fin.val_castSucc, Pi.smul_apply, smul_eq_mul]
        ring
      · refine LinearMap.ext fun c ↦ funext fun w ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ j : Fin (m + 1), irrepF K m c j * (opF K n ^ j.val) v.val w) =
          ∑ j : Fin (m + 1), c j * opF K n ((opF K n ^ j.val) v.val) w
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hzero : irrepF K m c 0 = 0 := by simp [irrepF]
        have hlast : opF K n ((opF K n ^ (Fin.last m).val) v.val) = 0 := by
          rw [Fin.val_last, ← mul_apply_eq_comp, ← pow_succ', ← hm]
          exact opF_pow_succ_eq_zero_of_mem_highestWeightSpace h v.property
        rw [hzero, zero_mul, zero_add, hlast, Pi.zero_apply, mul_zero, add_zero]
        refine sum_congr rfl fun j _ ↦ ?_
        have hF_lhs : irrepF K m c j.succ = c j.castSucc := by
          simp only [irrepF, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ,
            Nat.succ_pos, ↓reduceDIte]
          rfl
        rw [hF_lhs, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_apply_eq_comp]
      · refine LinearMap.ext fun c ↦ funext fun w ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ j : Fin (m + 1), irrepH K m c j * (opF K n ^ j.val) v.val w) =
          ∑ j : Fin (m + 1), c j * opH K n ((opF K n ^ j.val) v.val) w
        refine sum_congr rfl fun j _ ↦ ?_
        have hHj : opH K n ((opF K n ^ j.val) v.val) =
            (((m : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) • (opF K n ^ j.val) v.val := by
          have hH := (tensorPowerRep K n).opH_opF_pow_apply j.val v.val
          change opH K n ((opF K n ^ j.val) v.val) =
            (opF K n ^ j.val) (opH K n v.val) -
              ((2 * j.val : ℕ) : K) • (opF K n ^ j.val) v.val at hH
          rw [hH, hHv, map_smul, ← sub_smul]
          congr 1; push_cast; ring
        rw [hHj, Pi.smul_apply, smul_eq_mul]
        simp only [irrepH, LinearMap.coe_mk, AddHom.coe_mk]
        ring⟩
  map_add' _ _ := by apply Subtype.ext; ext w; simp
  map_smul' _ _ := by apply Subtype.ext; ext w; simp
  left_inv φ := by
    apply Subtype.ext
    refine LinearMap.ext fun c ↦ funext fun w ↦ ?_
    have hc : c = ∑ j : Fin (m + 1), c j • Pi.single j (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have hpow := sl2Hom_map_opF_pow φ.property j.val (Pi.single 0 (1 : K))
    change φ.val ((irrepF K m ^ j.val) (Pi.single 0 1)) =
      (opF K n ^ j.val) (φ.val (Pi.single 0 1)) at hpow
    rw [irrepF_pow_single_zero K m j.val (by omega)] at hpow
    rw [hpow]
  right_inv v := by
    apply Subtype.ext
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h0; exact absurd (mem_univ _) h0

/-- General Clebsch–Gordan multiplicity theorem: for `2 * r ≤ n`,
`dim Hom_{sl₂}(L(n - 2r), V^{⊗ n}) = ballot n r`. -/
theorem finrank_hom_irrep_eq_ballot {n r : ℕ} (h : 2 * r ≤ n) :
    Module.finrank K (sl2Hom (irrepRep K (n - 2 * r)) (tensorPowerRep K n)) = ballot n r := by
  rw [(homIrrepEquivHighestWeight h rfl).finrank_eq, finrank_highestWeight h]

/-- Vanishing of `Hom_{sl₂}(L(m), V^{⊗ n})` when `m` is not of the form `n - 2r` (`2 * r ≤ n`). -/
theorem sl2Hom_irrep_eq_bot_of_not_weight {n m : ℕ}
    (hm : ∀ r : ℕ, 2 * r ≤ n → n - 2 * r ≠ m) :
    sl2Hom (irrepRep K m) (tensorPowerRep K n) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  have hv0 : φ (Pi.single 0 (1 : K)) = 0 := by
    have hH := LinearMap.congr_fun hφ.right.right (Pi.single 0 (1 : K))
    simp only [LinearMap.comp_apply] at hH
    change φ (irrepH K m (Pi.single 0 1)) = opH K n (φ (Pi.single 0 1)) at hH
    rw [irrepH_single_zero, map_smul] at hH
    apply eq_zero_of_opH_apply_not_weight (m := (m : ℤ))
    · simpa using hH.symm
    · intro r hr
      by_cases hle : 2 * r ≤ n
      · exact hm r hle (by omega)
      · omega
  refine LinearMap.ext fun c ↦ funext fun w ↦ ?_
  have hc : c = ∑ j : Fin (m + 1), c j • Pi.single j (1 : K) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hc, map_sum]
  simp only [LinearMap.zero_apply, Pi.zero_apply, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul]
  refine sum_eq_zero fun j _ ↦ ?_
  have hpow := sl2Hom_map_opF_pow hφ j.val (Pi.single 0 (1 : K))
  change φ ((irrepF K m ^ j.val) (Pi.single 0 1)) = (opF K n ^ j.val) (φ (Pi.single 0 1)) at hpow
  rw [irrepF_pow_single_zero K m j.val (by omega), hv0, map_zero] at hpow
  rw [hpow, Pi.zero_apply, mul_zero]

/-! #### Catalan Invariants (Paper X §4, l. 1793–1794) -/

/-- On `V^{⊗ 2e}`, every weight-0 highest-weight vector is also annihilated by `opF`. -/
theorem invariants_eq_highestWeightSpace (e : ℕ) :
    (LinearMap.ker (opE K (2 * e)) ⊓ LinearMap.ker (opF K (2 * e)) ⊓
      weightSpace K (2 * e) e : Submodule K (TensorPower K (2 * e))) =
      highestWeightSpace K (2 * e) e := by
  ext v
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_highestWeightSpace]
  constructor
  · rintro ⟨⟨hE, _⟩, hW⟩; exact ⟨hE, hW⟩
  · rintro ⟨hE, hW⟩
    refine ⟨⟨hE, ?_⟩, hW⟩
    have hF := opF_pow_succ_eq_zero_of_mem_highestWeightSpace (K := K) (n := 2 * e) (r := e)
      (by omega) ⟨hE, hW⟩
    simpa using hF

/-- On `V^{⊗ 2e}`, the full `sl₂`-invariant subspace `ker opE ⊓ ker opF ⊓ ker opH` equals
`highestWeightSpace K (2 * e) e`. -/
theorem sl2Invariants_eq_highestWeightSpace (e : ℕ) :
    (LinearMap.ker (opE K (2 * e)) ⊓ LinearMap.ker (opF K (2 * e)) ⊓
      LinearMap.ker (opH K (2 * e)) : Submodule K (TensorPower K (2 * e))) =
      highestWeightSpace K (2 * e) e := by
  rw [← invariants_eq_highestWeightSpace (K := K) e]
  ext v
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hE, hF⟩, hH⟩
    refine ⟨⟨hE, hF⟩, ?_⟩
    apply mem_weightSpace_of_opH_apply
    have hzero : (((2 * e : ℕ) : ℤ) - 2 * (e : ℤ)) = 0 := by omega
    rw [hzero, Int.cast_zero, zero_smul, hH]
  · rintro ⟨⟨hE, hF⟩, hW⟩
    refine ⟨⟨hE, hF⟩, ?_⟩
    rw [opH_apply_of_mem_weightSpace K hW]
    have hzero : (((2 * e : ℕ) : ℤ) - 2 * (e : ℤ)) = 0 := by omega
    rw [hzero, Int.cast_zero, zero_smul]

/-- **Paper X §4 (l. 1793–1794):** The space of `sl₂`-invariants in `V^{⊗ 2e}` has dimension
equal to the `e`-th Catalan number `catalan e`. -/
theorem finrank_invariants_eq_catalan (e : ℕ) :
    Module.finrank K (LinearMap.ker (opE K (2 * e)) ⊓ LinearMap.ker (opF K (2 * e)) ⊓
      weightSpace K (2 * e) e : Submodule K (TensorPower K (2 * e))) = catalan e := by
  rw [invariants_eq_highestWeightSpace, finrank_highestWeight (by omega),
    ballot_two_mul_eq_catalan]

/-- Equivalent form for `ker opE ⊓ ker opF ⊓ ker opH` on `V^{⊗ 2e}`. -/
theorem finrank_sl2Invariants_eq_catalan (e : ℕ) :
    Module.finrank K (LinearMap.ker (opE K (2 * e)) ⊓ LinearMap.ker (opF K (2 * e)) ⊓
      LinearMap.ker (opH K (2 * e)) : Submodule K (TensorPower K (2 * e))) = catalan e := by
  rw [sl2Invariants_eq_highestWeightSpace, finrank_highestWeight (by omega),
    ballot_two_mul_eq_catalan]

/-! #### Adjoint Representation and Intertwiners (Paper X §7.2, l. 4442–4470) -/

/-- Coordinate model of the 3-dimensional adjoint representation `Ad = sl₂` in the ordered
`(E, H, F)` basis (`0 ↦ E`, `1 ↦ H`, `2 ↦ F`). -/
abbrev AdjointSL2Rep (k : Type*) := Fin 3 → k

section AdjointDef

variable (k : Type*) [CommRing k]

/-- Adjoint action `ad_E`: `[E, a E + b H + c F] = (-2b) E + c H`. -/
def adE : Module.End k (AdjointSL2Rep k) where
  toFun v := ![-2 * v 1, v 2, 0]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [mul_add]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_left_comm]

/-- Adjoint action `ad_F`: `[F, a E + b H + c F] = (-a) H + (2b) F`. -/
def adF : Module.End k (AdjointSL2Rep k) where
  toFun v := ![0, -v 0, 2 * v 1]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [mul_add, add_comm]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_left_comm]

/-- Adjoint action `ad_H`: `[H, a E + b H + c F] = (2a) E + (-2c) F`. -/
def adH : Module.End k (AdjointSL2Rep k) where
  toFun v := ![2 * v 0, 0, -2 * v 2]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [mul_add]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_left_comm]

/-- The 3-dimensional adjoint `sl₂`-representation on `AdjointSL2Rep k`. -/
def adjointRep : SL2Rep k (AdjointSL2Rep k) where
  opE := adE k
  opF := adF k
  opH := adH k
  comm_HE := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [adH, adE]
  comm_HF := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [adH, adF]
  comm_EF := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [adE, adF, adH]

end AdjointDef

/-- Explicit `sl₂`-equivariant linear equivalence `L(2) ≃ₗ[K] Ad` sending
`(x₀, x₁, x₂) ↦ (x₀, -x₁, -2 x₂)`. -/
def irrepTwoEquivAdjoint : IrrepSL2 K 2 ≃ₗ[K] AdjointSL2Rep K where
  toFun x := ![x 0, -x 1, -2 * x 2]
  invFun y := ![y 0, -y 1, -(2 : K)⁻¹ * y 2]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [mul_add, add_comm]
  map_smul' c v := funext fun i ↦ by
    fin_cases i <;> simp [mul_left_comm]
  left_inv x := funext fun i ↦ by fin_cases i <;> simp
  right_inv y := funext fun i ↦ by fin_cases i <;> simp

theorem irrepTwoEquivAdjoint_comp_E :
    (irrepTwoEquivAdjoint (K := K)).toLinearMap.comp (irrepRep K 2).opE =
      (adjointRep K).opE.comp (irrepTwoEquivAdjoint (K := K)).toLinearMap := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  fin_cases i
  · simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepE, adE]
  · simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepE, adE, one_add_one_eq_two]
  · simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepE, adE]

theorem irrepTwoEquivAdjoint_comp_F :
    (irrepTwoEquivAdjoint (K := K)).toLinearMap.comp (irrepRep K 2).opF =
      (adjointRep K).opF.comp (irrepTwoEquivAdjoint (K := K)).toLinearMap := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  fin_cases i <;> simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepF, adF]

theorem irrepTwoEquivAdjoint_comp_H :
    (irrepTwoEquivAdjoint (K := K)).toLinearMap.comp (irrepRep K 2).opH =
      (adjointRep K).opH.comp (irrepTwoEquivAdjoint (K := K)).toLinearMap := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  fin_cases i
  · simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepH, adH]
  · simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepH, adH]
  · simp [irrepTwoEquivAdjoint, irrepRep, adjointRep, irrepH, adH]; ring

/-- **Paper X §7.2 (l. 4442–4470), `notes-B-sec6-7.md` §C.5:** Explicit `K`-linear equivalence
between `sl₂`-intertwiners `Ad → V^{⊗ 2e}` and weight-2 highest-weight vectors
`ker opE ⊓ weightSpace K (2 * e) (e - 1)` for `e ≥ 1`. -/
def homAdjointEquivHighestWeight {e : ℕ} (he : 1 ≤ e) :
    sl2Hom (adjointRep K) (tensorPowerRep K (2 * e)) ≃ₗ[K]
      highestWeightSpace K (2 * e) (e - 1) :=
  (sl2HomEquivOfEquiv (irrepRep K 2) (adjointRep K) (tensorPowerRep K (2 * e))
      irrepTwoEquivAdjoint
      irrepTwoEquivAdjoint_comp_E
      irrepTwoEquivAdjoint_comp_F
      irrepTwoEquivAdjoint_comp_H).trans
    (homIrrepEquivHighestWeight (K := K) (n := 2 * e) (r := e - 1) (m := 2)
      (by omega) (by omega))

/-- Exact ballot dimension of `Hom_{sl₂}(Ad, V^{⊗ 2e})` for `e ≥ 1`. -/
theorem finrank_hom_adjoint_eq_ballot {e : ℕ} (he : 1 ≤ e) :
    Module.finrank K (sl2Hom (adjointRep K) (tensorPowerRep K (2 * e))) =
      ballot (2 * e) (e - 1) := by
  rw [(homAdjointEquivHighestWeight he).finrank_eq, finrank_highestWeight (by omega)]

/-- Explicit binomial-difference form for `e ≥ 2`:
`dim Hom_{sl₂}(Ad, V^{⊗ 2e}) = (2 * e).choose (e - 1) - (2 * e).choose (e - 2)`. -/
theorem finrank_hom_adjoint_eq_choose_sub {e : ℕ} (he : 2 ≤ e) :
    Module.finrank K (sl2Hom (adjointRep K) (tensorPowerRep K (2 * e))) =
      (2 * e).choose (e - 1) - (2 * e).choose (e - 2) := by
  rw [finrank_hom_adjoint_eq_ballot (by omega), ballot_eq_choose_sub (by omega)]
  rfl

/-- For `e = 1`, `dim Hom_{sl₂}(Ad, V^{⊗ 2}) = 1`. -/
theorem finrank_hom_adjoint_one :
    Module.finrank K (sl2Hom (adjointRep K) (tensorPowerRep K 2)) = 1 := by
  simpa using finrank_hom_adjoint_eq_ballot (K := K) (e := 1) le_rfl

/-- For `e = 0`, `dim Hom_{sl₂}(Ad, V^{⊗ 0}) = 0`. -/
theorem finrank_hom_adjoint_zero :
    Module.finrank K (sl2Hom (adjointRep K) (tensorPowerRep K 0)) = 0 := by
  have heq := sl2HomEquivOfEquiv (irrepRep K 2) (adjointRep K) (tensorPowerRep K 0)
    irrepTwoEquivAdjoint
    irrepTwoEquivAdjoint_comp_E
    irrepTwoEquivAdjoint_comp_F
    irrepTwoEquivAdjoint_comp_H
  rw [heq.finrank_eq,
    sl2Hom_irrep_eq_bot_of_not_weight (K := K) (n := 0) (m := 2) (fun r hr ↦ by omega),
    finrank_bot]

/-! #### Top Symmetric Space (Paper X Lemma 11.4, l. 7057–7058) -/

/-- **Paper X Lemma 11.4 (l. 7057–7058):** The top irreducible summand `L(n) ≅ Sym^n V` occurs
with multiplicity `1` inside `V^{⊗ n}`. -/
theorem finrank_hom_symTop_eq_one (n : ℕ) :
    Module.finrank K (sl2Hom (irrepRep K n) (tensorPowerRep K n)) = 1 := by
  simpa using finrank_hom_irrep_eq_ballot (K := K) (n := n) (r := 0) (by omega)

end Intertwiners

end IrrepAndIntertwiners

/-! ### Section 7: Clebsch–Gordan Character Identity and Dimension Sum -/

section CharacterIdentity

variable {R : Type*} [CommRing R]

/-- The `sl₂`-character `χ_m(u) = ∑ j ∈ range (m + 1), u^{m - 2j}` evaluated at a unit `u : Rˣ`. -/
def sl2Char (u : Rˣ) (m : ℕ) : R :=
  ∑ j ∈ range (m + 1), ((u ^ ((m : ℤ) - 2 * (j : ℤ)) : Rˣ) : R)

@[simp]
theorem sl2Char_one (m : ℕ) : sl2Char (1 : Rˣ) m = ((m + 1 : ℕ) : R) := by
  simp [sl2Char]

/-- **Clebsch–Gordan Character Identity (for any unit `u : Rˣ`):**
`∑ r ∈ range (n / 2 + 1), ballot n r * χ_{n - 2r}(u) = (u + u⁻¹)^n`. -/
theorem clebschGordan_char_unit (u : Rˣ) (n : ℕ) :
    ∑ r ∈ range (n / 2 + 1), (ballot n r : R) * sl2Char u (n - 2 * r) =
      ((u : R) + ((u⁻¹ : Rˣ) : R)) ^ n := by
  have hL :
      (∑ r ∈ range (n / 2 + 1), (ballot n r : R) * sl2Char u (n - 2 * r)) =
        ∑ r ∈ range (n / 2 + 1), ∑ s ∈ range (n + 1),
          if r ≤ s ∧ s ≤ n - r then
            (ballot n r : R) * ((u ^ ((n : ℤ) - 2 * (s : ℤ)) : Rˣ) : R)
          else 0 := by
    refine sum_congr rfl fun r hr ↦ ?_
    have hr2 : 2 * r ≤ n := by have := mem_range.mp hr; omega
    unfold sl2Char
    rw [mul_sum, ← sum_filter]
    refine sum_nbij (fun j ↦ r + j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_range, mem_filter] at hj ⊢
      omega
    · intro a _ b _ hab
      dsimp at hab
      omega
    · intro s hs
      simp only [mem_coe, mem_filter, mem_range] at hs
      exact ⟨s - r, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j hj
      have hj' : j ≤ n - 2 * r := by have := mem_range.mp hj; omega
      have hexp : ((n - 2 * r : ℕ) : ℤ) - 2 * (j : ℤ) = (n : ℤ) - 2 * ((r + j : ℕ) : ℤ) := by
        omega
      rw [hexp]
  rw [hL, sum_comm]
  have hcoeff : ∀ s ∈ range (n + 1),
      (∑ r ∈ range (n / 2 + 1),
        if r ≤ s ∧ s ≤ n - r then
          (ballot n r : R) * ((u ^ ((n : ℤ) - 2 * (s : ℤ)) : Rˣ) : R)
        else 0) =
      (n.choose s : R) * ((u ^ ((n : ℤ) - 2 * (s : ℤ)) : Rˣ) : R) := by
    intro s hs
    have hsle : s ≤ n := by have := mem_range.mp hs; omega
    set t : ℕ := min s (n - s)
    have ht2 : 2 * t ≤ n := by omega
    have hfilt : (range (n / 2 + 1)).filter (fun r ↦ r ≤ s ∧ s ≤ n - r) = range (t + 1) := by
      ext r
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hfilt, ← sum_mul]
    have hsum : (∑ r ∈ range (t + 1), (ballot n r : R)) = (n.choose s : R) := by
      have hnat : ∑ r ∈ range (t + 1), ballot n r = n.choose t := sum_ballot_eq_choose ht2
      have hchoose : n.choose t = n.choose s := by
        dsimp only [t]
        by_cases hle : s ≤ n - s
        · rw [min_eq_left hle]
        · rw [min_eq_right (by omega), Nat.choose_symm hsle]
      rw [← Nat.cast_sum, hnat, hchoose]
    rw [hsum]
  rw [sum_congr rfl hcoeff, add_comm (u : R), add_pow]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsle : s ≤ n := by have := mem_range.mp hs; omega
  have hu : (((u⁻¹ : Rˣ) : R) ^ s * (u : R) ^ (n - s)) =
      ((u ^ ((n : ℤ) - 2 * (s : ℤ)) : Rˣ) : R) := by
    have h1 : (u⁻¹ : Rˣ) ^ s * u ^ (n - s) = u ^ ((n : ℤ) - 2 * (s : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
      congr 1
      omega
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val h1
  rw [hu, mul_comm]

/-- The `sl₂`-character `χ_m ∈ R[T;T⁻¹]` as a Laurent polynomial:
`χ_m = ∑ j ∈ range (m + 1), T (m - 2j)`. -/
noncomputable def sl2CharLaurent (R : Type*) [CommRing R] (m : ℕ) : R[T;T⁻¹] :=
  ∑ j ∈ range (m + 1), T ((m : ℤ) - 2 * (j : ℤ))

/-- **Clebsch–Gordan Character Identity in `R[T;T⁻¹]`:**
`∑ r ∈ range (n / 2 + 1), ballot n r * χ_{n - 2r} = (T 1 + T (-1))^n`. -/
theorem clebschGordan_char_laurent (R : Type*) [CommRing R] (n : ℕ) :
    ∑ r ∈ range (n / 2 + 1), (ballot n r : R[T;T⁻¹]) * sl2CharLaurent R (n - 2 * r) =
      (T (1 : ℤ) + T (-1 : ℤ)) ^ n := by
  let u : (R[T;T⁻¹])ˣ :=
    ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  have huzpow : ∀ z : ℤ, ((u ^ z : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T z := by
    intro z
    induction z using Int.induction_on with
    | zero => simp [T_zero]
    | succ k ih =>
      rw [zpow_add, Units.val_mul, ih, zpow_one]
      change T (k : ℤ) * T 1 = T ((k : ℤ) + 1)
      rw [← T_add]
    | pred k ih =>
      rw [zpow_sub, Units.val_mul, ih, zpow_one]
      change T (-(k : ℤ)) * T (-1) = T (-(k : ℤ) - 1)
      rw [← T_add, sub_eq_add_neg]
  have hchar : ∀ m : ℕ, sl2Char u m = sl2CharLaurent R m := by
    intro m
    unfold sl2Char sl2CharLaurent
    refine sum_congr rfl fun j _ ↦ huzpow _
  have hmain := clebschGordan_char_unit u n
  simp_rw [hchar] at hmain
  exact hmain

/-- **Dimension specialization (`z = 1`) of the Clebsch–Gordan character identity:**
`∑ r ∈ range (n / 2 + 1), ballot n r * (n - 2r + 1) = 2^n`. -/
theorem clebschGordan_dim_sum (n : ℕ) :
    ∑ r ∈ range (n / 2 + 1), ballot n r * (n - 2 * r + 1) = 2 ^ n := by
  have hZ := clebschGordan_char_unit (R := ℤ) (1 : ℤˣ) n
  simp only [sl2Char_one, Units.val_one, inv_one] at hZ
  norm_cast at hZ

end CharacterIdentity

end ExoticS4.ClebschGordanSL2

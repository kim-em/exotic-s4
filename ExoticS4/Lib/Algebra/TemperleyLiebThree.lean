/-
Temperley-Lieb algebra on 3 strands at loop value 2: braid relation, vanishing 3-strand
alternator, rank-2 antisymmetrizer realization `p₁₂ * p₂₃ * p₁₂ = (1/4) • p₁₂`, and uniqueness
of the `1/2` split (Paper F l. 2612–2619; Paper X, Prop. 7.7, l. 4609–4614).
-/
module

public import ExoticS4.Lib.Algebra.BrauerInvolution
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.NoncommRing

/-!
# Three-strand Temperley-Lieb algebra at loop value 2

This file formalizes two closely linked algebraic computations from Papers F and X:

1. **Paper F, l. 2612–2619** (`blueprint/notes-F-companion.md`, §D.3 and §F item 3):
   in any ring `R`, generators `e₁, e₂ : R` satisfying the Temperley-Lieb relations at loop
   value `2` (`e₁² = 2 e₁`, `e₂² = 2 e₂`, `e₁ e₂ e₁ = e₁`, `e₂ e₁ e₂ = e₂`) yield involutions
   `s₁ = 1 - e₁` and `s₂ = 1 - e₂` that satisfy the braid relation `s₁ s₂ s₁ = s₂ s₁ s₂` and
   kill the 3-strand alternator `1 - s₁ - s₂ + s₁ s₂ + s₂ s₁ - s₁ s₂ s₁ = 0`. Consequently,
   `s₁, s₂` define a group homomorphism `Equiv.Perm (Fin 3) →* Rˣ` whose signed sum over `S₃`
   vanishes.

2. **Paper X, Prop. 7.7, l. 4609–4614** (`blueprint/notes-B-sec6-7.md`, §C.5 and §D.3):
   when `2` is invertible in `R`, the normalized antisymmetrizers `p₁ = ⅟2 * e₁` and
   `p₂ = ⅟2 * e₂` are idempotents satisfying `p₁ * p₂ * p₁ = ⅟4 * p₁` and
   `p₂ * p₁ * p₂ = ⅟4 * p₂`. On the tensor cube `V^{⊗ 3}` of a rank-2 free module (modeled as
   `Fin 2 × Fin 2 × Fin 2 → R`), the adjacent antisymmetrizers `e₁₂ = 1 - swap₁₂` and
   `e₂₃ = 1 - swap₂₃` realize `TL3Two` with `s₁ = swap₁₂`, `s₂ = swap₂₃`, and
   `p₁₂ * p₂₃ * p₁₂ = ⅟4 • p₁₂`. Finally, in an integral domain with `2` invertible,
   `a + d' = 1` and `a * d' = ⅟4` force `a = ⅟2` and `d' = ⅟2`.

## Main definitions and results

* `TL3Two`: structure packaging `e₁, e₂ : R` satisfying the `TL₃(2)` relations.
* `TL3Two.braid_rel`, `TL3Two.alternator_eq_zero`: `s₁ * s₂ * s₁ = s₂ * s₁ * s₂` and vanishing
  of the 3-strand alternator.
* `TL3Two.permHom`, `TL3Two.alternator_sum_eq_zero`: induced representation
  `Equiv.Perm (Fin 3) →* Rˣ` and `∑ σ : Equiv.Perm (Fin 3), (sign σ : ℤ) • (permHom σ : R) = 0`.
* `TL3Two.antisymmetrizer_mul_self`, `TL3Two.antisymmetrizer_braid_quarter`: idempotence and
  quarter-braid identity for `p₁ = ⅟2 * e₁`, `p₂ = ⅟2 * e₂`.
* `rankTwoTensorCubeTL3`: explicit `TL3Two` realization on `Fin 2 × Fin 2 × Fin 2 → R` via the
  rank-2 antisymmetrizer, with `p₁₂ * p₂₃ * p₁₂ = ⅟4 • p₁₂`.
* `eq_half_of_add_eq_one_of_mul_eq_quarter`: uniqueness of the `1/2` split (`a + d' = 1`,
  `a * d' = ⅟4` implies `a = ⅟2 ∧ d' = ⅟2`).
-/

@[expose] public section

namespace ExoticS4.TemperleyLiebThree

section AbstractTL3

variable {R : Type*} [Ring R]

/-- Generators of the 3-strand Temperley-Lieb algebra at loop value `2` in a ring `R`:
`e₁² = 2 e₁`, `e₂² = 2 e₂`, `e₁ e₂ e₁ = e₁`, and `e₂ e₁ e₂ = e₂`. -/
structure TL3Two (R : Type*) [Ring R] where
  /-- First Temperley-Lieb cup-cap generator. -/
  e₁ : R
  /-- Second Temperley-Lieb cup-cap generator. -/
  e₂ : R
  /-- Loop-value-2 relation for `e₁`. -/
  e₁_mul_e₁ : e₁ * e₁ = 2 * e₁
  /-- Loop-value-2 relation for `e₂`. -/
  e₂_mul_e₂ : e₂ * e₂ = 2 * e₂
  /-- First three-strand Temperley-Lieb relation. -/
  e₁_mul_e₂_mul_e₁ : e₁ * e₂ * e₁ = e₁
  /-- Second three-strand Temperley-Lieb relation. -/
  e₂_mul_e₁_mul_e₂ : e₂ * e₁ * e₂ = e₂

namespace TL3Two

/-- Swap the two Temperley-Lieb generators `e₁` and `e₂`. -/
def symm (T : TL3Two R) : TL3Two R where
  e₁ := T.e₂
  e₂ := T.e₁
  e₁_mul_e₁ := T.e₂_mul_e₂
  e₂_mul_e₂ := T.e₁_mul_e₁
  e₁_mul_e₂_mul_e₁ := T.e₂_mul_e₁_mul_e₂
  e₂_mul_e₁_mul_e₂ := T.e₁_mul_e₂_mul_e₁

/-- Construct a `TL3Two` from two Brauer merge-split pairs `(S₁, M₁)` and `(S₂, M₂)` at loop
value `2`, via `ExoticS4.BrauerInvolution.mul_mul_eq_two_mul`. -/
def ofMergeSplit (S₁ M₁ S₂ M₂ : R) (h₁ : M₁ * S₁ = 2) (h₂ : M₂ * S₂ = 2)
    (h₁₂₁ : (S₁ * M₁) * (S₂ * M₂) * (S₁ * M₁) = S₁ * M₁)
    (h₂₁₂ : (S₂ * M₂) * (S₁ * M₁) * (S₂ * M₂) = S₂ * M₂) : TL3Two R where
  e₁ := S₁ * M₁
  e₂ := S₂ * M₂
  e₁_mul_e₁ := ExoticS4.BrauerInvolution.mul_mul_eq_two_mul S₁ M₁ h₁
  e₂_mul_e₂ := ExoticS4.BrauerInvolution.mul_mul_eq_two_mul S₂ M₂ h₂
  e₁_mul_e₂_mul_e₁ := h₁₂₁
  e₂_mul_e₁_mul_e₂ := h₂₁₂

/-- First braid involution `s₁ = 1 - e₁`. -/
def s₁ (T : TL3Two R) : R := 1 - T.e₁

/-- Second braid involution `s₂ = 1 - e₂`. -/
def s₂ (T : TL3Two R) : R := 1 - T.e₂

@[simp] theorem s₁_def (T : TL3Two R) : T.s₁ = 1 - T.e₁ := rfl
@[simp] theorem s₂_def (T : TL3Two R) : T.s₂ = 1 - T.e₂ := rfl

/-- `s₁ = 1 - e₁` is an involution (`s₁ * s₁ = 1`). -/
theorem s₁_mul_s₁ (T : TL3Two R) : T.s₁ * T.s₁ = 1 := by
  have h : (1 - T.e₁) * (1 - T.e₁) = 1 - 2 * T.e₁ + T.e₁ * T.e₁ := by noncomm_ring
  rw [s₁_def, h, T.e₁_mul_e₁]
  noncomm_ring

/-- `s₂ = 1 - e₂` is an involution (`s₂ * s₂ = 1`). -/
theorem s₂_mul_s₂ (T : TL3Two R) : T.s₂ * T.s₂ = 1 := T.symm.s₁_mul_s₁

theorem s₁_sq (T : TL3Two R) : T.s₁ ^ 2 = 1 := by rw [pow_two, T.s₁_mul_s₁]

theorem s₂_sq (T : TL3Two R) : T.s₂ ^ 2 = 1 := by rw [pow_two, T.s₂_mul_s₂]

/-- Explicit expansion of `s₁ * s₂ * s₁` in terms of `e₁` and `e₂`. -/
theorem s₁_mul_s₂_mul_s₁_eq (T : TL3Two R) :
    T.s₁ * T.s₂ * T.s₁ = 1 - T.e₁ - T.e₂ + T.e₁ * T.e₂ + T.e₂ * T.e₁ := by
  have h : (1 - T.e₁) * (1 - T.e₂) * (1 - T.e₁) =
      1 - 2 * T.e₁ - T.e₂ + T.e₁ * T.e₂ + T.e₁ * T.e₁ + T.e₂ * T.e₁ - T.e₁ * T.e₂ * T.e₁ := by
    noncomm_ring
  rw [s₁_def, s₂_def, h, T.e₁_mul_e₁, T.e₁_mul_e₂_mul_e₁]
  noncomm_ring

/-- Explicit expansion of `s₂ * s₁ * s₂` in terms of `e₁` and `e₂`. -/
theorem s₂_mul_s₁_mul_s₂_eq (T : TL3Two R) :
    T.s₂ * T.s₁ * T.s₂ = 1 - T.e₁ - T.e₂ + T.e₁ * T.e₂ + T.e₂ * T.e₁ := by
  have h := T.symm.s₁_mul_s₂_mul_s₁_eq
  change T.s₂ * T.s₁ * T.s₂ = 1 - T.e₂ - T.e₁ + T.e₂ * T.e₁ + T.e₁ * T.e₂ at h
  rw [h]
  abel

/-- The braid relation `s₁ * s₂ * s₁ = s₂ * s₁ * s₂` (Paper F l. 2612–2619). -/
theorem braid_rel (T : TL3Two R) : T.s₁ * T.s₂ * T.s₁ = T.s₂ * T.s₁ * T.s₂ := by
  rw [T.s₁_mul_s₂_mul_s₁_eq, T.s₂_mul_s₁_mul_s₂_eq]

/-- Vanishing of the 3-strand alternator in `TL₃(2)` (Paper F l. 2612–2619):
`1 - s₁ - s₂ + s₁ s₂ + s₂ s₁ - s₁ s₂ s₁ = 0`. -/
theorem alternator_eq_zero (T : TL3Two R) :
    1 - T.s₁ - T.s₂ + T.s₁ * T.s₂ + T.s₂ * T.s₁ - T.s₁ * T.s₂ * T.s₁ = 0 := by
  rw [T.s₁_mul_s₂_mul_s₁_eq, s₁_def, s₂_def]
  noncomm_ring

/-- `s₁` as a self-inverse unit of `R`. -/
def s₁Unit (T : TL3Two R) : Rˣ := ⟨T.s₁, T.s₁, T.s₁_mul_s₁, T.s₁_mul_s₁⟩

/-- `s₂` as a self-inverse unit of `R`. -/
def s₂Unit (T : TL3Two R) : Rˣ := ⟨T.s₂, T.s₂, T.s₂_mul_s₂, T.s₂_mul_s₂⟩

@[simp] theorem val_s₁Unit (T : TL3Two R) : (T.s₁Unit : R) = T.s₁ := rfl
@[simp] theorem val_s₂Unit (T : TL3Two R) : (T.s₂Unit : R) = T.s₂ := rfl

theorem s₁Unit_mul_self (T : TL3Two R) : T.s₁Unit * T.s₁Unit = 1 := Units.ext T.s₁_mul_s₁
theorem s₂Unit_mul_self (T : TL3Two R) : T.s₂Unit * T.s₂Unit = 1 := Units.ext T.s₂_mul_s₂

theorem braid_rel_units (T : TL3Two R) :
    T.s₁Unit * T.s₂Unit * T.s₁Unit = T.s₂Unit * T.s₁Unit * T.s₂Unit := Units.ext T.braid_rel

/-! ### Induced homomorphism `Equiv.Perm (Fin 3) →* Rˣ` -/

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = swap01 ∨ σ = swap12 ∨ σ = swap01 * swap12 ∨
      σ = swap12 * swap01 ∨ σ = swap01 * swap12 * swap01 := by
  revert σ; decide

private theorem perm_fin3_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, swap01, swap12, swap01 * swap12, swap12 * swap01, swap01 * swap12 * swap01} := by
  decide

/-- Underlying map `Equiv.Perm (Fin 3) → Rˣ` sending a permutation to its reduced word in
`s₁Unit` and `s₂Unit`, determined by `(σ 0, σ 1)`. -/
def permFun (T : TL3Two R) (σ : Equiv.Perm (Fin 3)) : Rˣ :=
  match σ 0, σ 1 with
  | 0, 1 => 1
  | 1, 0 => T.s₁Unit
  | 0, 2 => T.s₂Unit
  | 1, 2 => T.s₁Unit * T.s₂Unit
  | 2, 0 => T.s₂Unit * T.s₁Unit
  | _, _ => T.s₁Unit * T.s₂Unit * T.s₁Unit

private theorem permFun_swap01_mul (T : TL3Two R) (τ : Equiv.Perm (Fin 3)) :
    T.permFun (swap01 * τ) = T.s₁Unit * T.permFun τ := by
  rcases perm_fin3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
  · change T.s₁Unit = T.s₁Unit * 1; simp
  · have h : swap01 * swap01 = 1 := by decide
    rw [h]; change 1 = T.s₁Unit * T.s₁Unit; exact T.s₁Unit_mul_self.symm
  · rfl
  · have h : swap01 * (swap01 * swap12) = swap12 := by decide
    rw [h]; change T.s₂Unit = T.s₁Unit * (T.s₁Unit * T.s₂Unit)
    rw [← mul_assoc, T.s₁Unit_mul_self, one_mul]
  · have h : swap01 * (swap12 * swap01) = swap01 * swap12 * swap01 := by decide
    rw [h]; change T.s₁Unit * T.s₂Unit * T.s₁Unit = T.s₁Unit * (T.s₂Unit * T.s₁Unit)
    rw [mul_assoc]
  · have h : swap01 * (swap01 * swap12 * swap01) = swap12 * swap01 := by decide
    rw [h]; change T.s₂Unit * T.s₁Unit = T.s₁Unit * (T.s₁Unit * T.s₂Unit * T.s₁Unit)
    rw [← mul_assoc, ← mul_assoc, T.s₁Unit_mul_self, one_mul]

private theorem permFun_swap12_mul (T : TL3Two R) (τ : Equiv.Perm (Fin 3)) :
    T.permFun (swap12 * τ) = T.s₂Unit * T.permFun τ := by
  rcases perm_fin3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
  · change T.s₂Unit = T.s₂Unit * 1; simp
  · rfl
  · have h : swap12 * swap12 = 1 := by decide
    rw [h]; change 1 = T.s₂Unit * T.s₂Unit; exact T.s₂Unit_mul_self.symm
  · have h : swap12 * (swap01 * swap12) = swap01 * swap12 * swap01 := by decide
    rw [h]; change T.s₁Unit * T.s₂Unit * T.s₁Unit = T.s₂Unit * (T.s₁Unit * T.s₂Unit)
    rw [← mul_assoc, T.braid_rel_units]
  · have h : swap12 * (swap12 * swap01) = swap01 := by decide
    rw [h]; change T.s₁Unit = T.s₂Unit * (T.s₂Unit * T.s₁Unit)
    rw [← mul_assoc, T.s₂Unit_mul_self, one_mul]
  · have h : swap12 * (swap01 * swap12 * swap01) = swap01 * swap12 := by decide
    rw [h]; change T.s₁Unit * T.s₂Unit = T.s₂Unit * (T.s₁Unit * T.s₂Unit * T.s₁Unit)
    rw [T.braid_rel_units, ← mul_assoc, ← mul_assoc, T.s₂Unit_mul_self, one_mul]

/-- The induced group homomorphism `Equiv.Perm (Fin 3) →* Rˣ` sending
`Equiv.swap 0 1 ↦ s₁` and `Equiv.swap 1 2 ↦ s₂`. -/
def permHom (T : TL3Two R) : Equiv.Perm (Fin 3) →* Rˣ where
  toFun := T.permFun
  map_one' := rfl
  map_mul' σ τ := by
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · change T.permFun (1 * τ) = 1 * T.permFun τ; simp
    · exact T.permFun_swap01_mul τ
    · exact T.permFun_swap12_mul τ
    · rw [mul_assoc, T.permFun_swap01_mul, T.permFun_swap12_mul]
      change T.s₁Unit * (T.s₂Unit * T.permFun τ) = (T.s₁Unit * T.s₂Unit) * T.permFun τ
      rw [mul_assoc]
    · rw [mul_assoc, T.permFun_swap12_mul, T.permFun_swap01_mul]
      change T.s₂Unit * (T.s₁Unit * T.permFun τ) = (T.s₂Unit * T.s₁Unit) * T.permFun τ
      rw [mul_assoc]
    · rw [mul_assoc, mul_assoc, T.permFun_swap01_mul, T.permFun_swap12_mul, T.permFun_swap01_mul]
      change T.s₁Unit * (T.s₂Unit * (T.s₁Unit * T.permFun τ)) =
        (T.s₁Unit * T.s₂Unit * T.s₁Unit) * T.permFun τ
      rw [mul_assoc, mul_assoc]

@[simp] theorem permHom_swap_01 (T : TL3Two R) :
    T.permHom (Equiv.swap 0 1) = T.s₁Unit := rfl

@[simp] theorem permHom_swap_12 (T : TL3Two R) :
    T.permHom (Equiv.swap 1 2) = T.s₂Unit := rfl

@[simp] theorem permHom_swap_02 (T : TL3Two R) :
    T.permHom (Equiv.swap 0 2) = T.s₁Unit * T.s₂Unit * T.s₁Unit := rfl

theorem permHom_cycle_012 (T : TL3Two R) :
    T.permHom (Equiv.swap 0 1 * Equiv.swap 1 2) = T.s₁Unit * T.s₂Unit := rfl

theorem permHom_cycle_021 (T : TL3Two R) :
    T.permHom (Equiv.swap 1 2 * Equiv.swap 0 1) = T.s₂Unit * T.s₁Unit := rfl

/-- The 3-strand alternator summed over all `σ : Equiv.Perm (Fin 3)` vanishes in `R`:
`∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • (T.permHom σ : R) = 0`. -/
theorem alternator_sum_eq_zero (T : TL3Two R) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • (T.permHom σ : R) = 0 := by
  rw [perm_fin3_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs01 : Equiv.Perm.sign swap01 = -1 := Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign swap12 = -1 := Equiv.Perm.sign_swap (by decide)
  have hs0112 : Equiv.Perm.sign (swap01 * swap12) = 1 := by rw [map_mul, hs01, hs12]; rfl
  have hs1201 : Equiv.Perm.sign (swap12 * swap01) = 1 := by rw [map_mul, hs12, hs01]; rfl
  have hslong : Equiv.Perm.sign (swap01 * swap12 * swap01) = -1 := by
    rw [map_mul, map_mul, hs01, hs12]; rfl
  have h2 : (T.permHom swap01 : R) = T.s₁ := rfl
  have h3 : (T.permHom swap12 : R) = T.s₂ := rfl
  have h4 : (T.permHom (swap01 * swap12) : R) = T.s₁ * T.s₂ := rfl
  have h5 : (T.permHom (swap12 * swap01) : R) = T.s₂ * T.s₁ := rfl
  have h6 : (T.permHom (swap01 * swap12 * swap01) : R) = T.s₁ * T.s₂ * T.s₁ := rfl
  simp only [map_one, hs01, hs12, hs0112, hs1201, hslong, Units.val_one, Units.val_neg,
    one_zsmul, neg_smul, h2, h3, h4, h5, h6]
  trans (1 - T.s₁ - T.s₂ + T.s₁ * T.s₂ + T.s₂ * T.s₁ - T.s₁ * T.s₂ * T.s₁)
  · abel
  · exact T.alternator_eq_zero

end TL3Two

/-! ### Normalized antisymmetrizers `p₁ = ⅟2 * e₁` and `p₂ = ⅟2 * e₂` -/

/-- If `2` is invertible in a ring `R`, then so is `4 = 2 * 2`. -/
@[instance_reducible]
def invertibleFourOfTwo [Invertible (2 : R)] : Invertible (4 : R) :=
  (invertibleMul (2 : R) 2).copy 4 (by norm_num)

/-- `⅟2` is central in any ring where `2` is invertible. -/
theorem invOf_two_mul_comm [Invertible (2 : R)] (x : R) :
    ⅟(2 : R) * x = x * ⅟(2 : R) := by
  have h2x : (2 : R) * x = x * 2 := by noncomm_ring
  calc
    ⅟(2 : R) * x = ⅟(2 : R) * (x * (2 * ⅟(2 : R))) := by rw [mul_invOf_self, mul_one]
    _ = ⅟(2 : R) * ((x * 2) * ⅟(2 : R)) := by rw [← mul_assoc x 2]
    _ = ⅟(2 : R) * ((2 * x) * ⅟(2 : R)) := by rw [h2x]
    _ = (⅟(2 : R) * 2) * (x * ⅟(2 : R)) := by noncomm_ring
    _ = x * ⅟(2 : R) := by rw [invOf_mul_self, one_mul]

/-- `⅟4 = ⅟2 * ⅟2` in any ring where `2` and `4` are invertible. -/
theorem invOf_four_eq_invOf_two_mul [Invertible (2 : R)] [Invertible (4 : R)] :
    ⅟(4 : R) = ⅟(2 : R) * ⅟(2 : R) := by
  have h42 : (4 : R) = 2 * 2 := by norm_num
  have h4 : (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
    rw [h42, mul_assoc, ← mul_assoc (2 : R) (⅟(2 : R)), mul_invOf_self, one_mul, mul_invOf_self]
  calc
    ⅟(4 : R) = ⅟(4 : R) * ((4 : R) * (⅟(2 : R) * ⅟(2 : R))) := by rw [h4, mul_one]
    _ = (⅟(4 : R) * 4) * (⅟(2 : R) * ⅟(2 : R)) := by rw [mul_assoc]
    _ = ⅟(2 : R) * ⅟(2 : R) := by rw [invOf_mul_self, one_mul]

namespace TL3Two

/-- First normalized antisymmetrizer `p₁ = ⅟2 * e₁`. -/
def p₁ [Invertible (2 : R)] (T : TL3Two R) : R := ⅟(2 : R) * T.e₁

/-- Second normalized antisymmetrizer `p₂ = ⅟2 * e₂`. -/
def p₂ [Invertible (2 : R)] (T : TL3Two R) : R := ⅟(2 : R) * T.e₂

theorem s₁_eq_one_sub_two_mul_p₁ [Invertible (2 : R)] (T : TL3Two R) :
    T.s₁ = 1 - 2 * T.p₁ := by
  rw [s₁_def, p₁, ← mul_assoc, mul_invOf_self, one_mul]

theorem s₂_eq_one_sub_two_mul_p₂ [Invertible (2 : R)] (T : TL3Two R) :
    T.s₂ = 1 - 2 * T.p₂ := T.symm.s₁_eq_one_sub_two_mul_p₁

/-- `p₁` is idempotent: `p₁ * p₁ = p₁`. -/
theorem p₁_mul_p₁ [Invertible (2 : R)] (T : TL3Two R) : T.p₁ * T.p₁ = T.p₁ := by
  rw [p₁]
  calc
    (⅟(2 : R) * T.e₁) * (⅟(2 : R) * T.e₁)
      = ⅟(2 : R) * (T.e₁ * ⅟(2 : R)) * T.e₁ := by noncomm_ring
    _ = ⅟(2 : R) * (⅟(2 : R) * T.e₁) * T.e₁ := by rw [← invOf_two_mul_comm]
    _ = ⅟(2 : R) * ⅟(2 : R) * (T.e₁ * T.e₁) := by noncomm_ring
    _ = ⅟(2 : R) * (⅟(2 : R) * 2) * T.e₁ := by rw [T.e₁_mul_e₁]; noncomm_ring
    _ = ⅟(2 : R) * T.e₁ := by rw [invOf_mul_self, mul_one]

/-- `p₂` is idempotent: `p₂ * p₂ = p₂`. -/
theorem p₂_mul_p₂ [Invertible (2 : R)] (T : TL3Two R) : T.p₂ * T.p₂ = T.p₂ := T.symm.p₁_mul_p₁

/-- Both normalized antisymmetrizers `p₁` and `p₂` are idempotent. -/
theorem antisymmetrizer_mul_self [Invertible (2 : R)] (T : TL3Two R) :
    T.p₁ * T.p₁ = T.p₁ ∧ T.p₂ * T.p₂ = T.p₂ :=
  ⟨T.p₁_mul_p₁, T.p₂_mul_p₂⟩

/-- Quarter-braid identity `p₁ * p₂ * p₁ = ⅟4 * p₁` (Paper X, l. 4609). -/
theorem p₁_mul_p₂_mul_p₁ [Invertible (2 : R)] [Invertible (4 : R)] (T : TL3Two R) :
    T.p₁ * T.p₂ * T.p₁ = ⅟(4 : R) * T.p₁ := by
  rw [p₁, p₂, invOf_four_eq_invOf_two_mul]
  calc
    (⅟(2 : R) * T.e₁) * (⅟(2 : R) * T.e₂) * (⅟(2 : R) * T.e₁)
      = ⅟(2 : R) * (T.e₁ * ⅟(2 : R)) * (T.e₂ * ⅟(2 : R)) * T.e₁ := by noncomm_ring
    _ = ⅟(2 : R) * (⅟(2 : R) * T.e₁) * (⅟(2 : R) * T.e₂) * T.e₁ := by
          rw [← invOf_two_mul_comm T.e₁, ← invOf_two_mul_comm T.e₂]
    _ = ⅟(2 : R) * ⅟(2 : R) * (T.e₁ * ⅟(2 : R)) * T.e₂ * T.e₁ := by noncomm_ring
    _ = ⅟(2 : R) * ⅟(2 : R) * (⅟(2 : R) * T.e₁) * T.e₂ * T.e₁ := by
          rw [← invOf_two_mul_comm T.e₁]
    _ = (⅟(2 : R) * ⅟(2 : R)) * (⅟(2 : R) * (T.e₁ * T.e₂ * T.e₁)) := by noncomm_ring
    _ = ⅟(2 : R) * ⅟(2 : R) * (⅟(2 : R) * T.e₁) := by rw [T.e₁_mul_e₂_mul_e₁]

/-- Quarter-braid identity `p₂ * p₁ * p₂ = ⅟4 * p₂` (Paper X, l. 4609). -/
theorem p₂_mul_p₁_mul_p₂ [Invertible (2 : R)] [Invertible (4 : R)] (T : TL3Two R) :
    T.p₂ * T.p₁ * T.p₂ = ⅟(4 : R) * T.p₂ := T.symm.p₁_mul_p₂_mul_p₁

/-- Both quarter-braid identities `p₁ * p₂ * p₁ = ⅟4 * p₁` and `p₂ * p₁ * p₂ = ⅟4 * p₂`. -/
theorem antisymmetrizer_braid_quarter [Invertible (2 : R)] [Invertible (4 : R)] (T : TL3Two R) :
    T.p₁ * T.p₂ * T.p₁ = ⅟(4 : R) * T.p₁ ∧ T.p₂ * T.p₁ * T.p₂ = ⅟(4 : R) * T.p₂ :=
  ⟨T.p₁_mul_p₂_mul_p₁, T.p₂_mul_p₁_mul_p₂⟩

end TL3Two

end AbstractTL3

/-! ### Explicit rank-2 realization on `V^{⊗ 3}` (`Fin 2 × Fin 2 × Fin 2 → R`) -/

section RankTwoTensorCube

variable (R : Type*) [CommRing R]

/-- The 2-index Levi-Civita sign `ε(i, j)`: `1` at `(0, 1)`, `-1` at `(1, 0)`, and `0` on the
diagonal. -/
def altSign (i j : Fin 2) : ℤ :=
  if i = j then 0 else if i = 0 then 1 else -1

/-- Coordinate swap of the first two factors on `V^{⊗ 3}` modeled as
`Fin 2 × Fin 2 × Fin 2 → R`. -/
def swap₁₂ : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) where
  toFun f p := f (p.2.1, p.1, p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate swap of the last two factors on `V^{⊗ 3}` modeled as
`Fin 2 × Fin 2 × Fin 2 → R`. -/
def swap₂₃ : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) where
  toFun f p := f (p.1, p.2.2, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First adjacent rank-2 antisymmetrizer `e₁₂ = 1 - swap₁₂ = A ⊗ id` on
`Fin 2 × Fin 2 × Fin 2 → R`. -/
def e₁₂ : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) where
  toFun f p := f p - f (p.2.1, p.1, p.2.2)
  map_add' f g := by ext p; dsimp; ring
  map_smul' c f := by ext p; dsimp; ring

/-- Second adjacent rank-2 antisymmetrizer `e₂₃ = 1 - swap₂₃ = id ⊗ A` on
`Fin 2 × Fin 2 × Fin 2 → R`. -/
def e₂₃ : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) where
  toFun f p := f p - f (p.1, p.2.2, p.2.1)
  map_add' f g := by ext p; dsimp; ring
  map_smul' c f := by ext p; dsimp; ring

/-- The merge (contraction) map on the first two tensor factors:
`f ↦ (k ↦ f(0,1,k) - f(1,0,k))`. -/
def merge₁₂ : (Fin 2 × Fin 2 × Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun f k := f (0, 1, k) - f (1, 0, k)
  map_add' f g := by ext k; dsimp; ring
  map_smul' c f := by ext k; dsimp; ring

/-- The split (insertion of `e₀ ⊗ e₁ - e₁ ⊗ e₀`) map into the first two tensor factors. -/
def split₁₂ : (Fin 2 → R) →ₗ[R] (Fin 2 × Fin 2 × Fin 2 → R) where
  toFun g p := (altSign p.1 p.2.1 : R) * g p.2.2
  map_add' g h := by ext p; dsimp; ring
  map_smul' c g := by ext p; dsimp; ring

@[simp] theorem swap₁₂_apply (f : Fin 2 × Fin 2 × Fin 2 → R) (i j k : Fin 2) :
    swap₁₂ R f (i, j, k) = f (j, i, k) := rfl

@[simp] theorem swap₂₃_apply (f : Fin 2 × Fin 2 × Fin 2 → R) (i j k : Fin 2) :
    swap₂₃ R f (i, j, k) = f (i, k, j) := rfl

@[simp] theorem e₁₂_apply (f : Fin 2 × Fin 2 × Fin 2 → R) (i j k : Fin 2) :
    e₁₂ R f (i, j, k) = f (i, j, k) - f (j, i, k) := rfl

@[simp] theorem e₂₃_apply (f : Fin 2 × Fin 2 × Fin 2 → R) (i j k : Fin 2) :
    e₂₃ R f (i, j, k) = f (i, j, k) - f (i, k, j) := rfl

/-- `e₁₂` expressed via the Levi-Civita sign `altSign` (`A ⊗ id`). -/
theorem e₁₂_eq_altSign (f : Fin 2 × Fin 2 × Fin 2 → R) (i j k : Fin 2) :
    e₁₂ R f (i, j, k) = (altSign i j : R) * (f (0, 1, k) - f (1, 0, k)) := by
  fin_cases i <;> fin_cases j <;> simp [altSign]

/-- `e₂₃` expressed via the Levi-Civita sign `altSign` (`id ⊗ A`). -/
theorem e₂₃_eq_altSign (f : Fin 2 × Fin 2 × Fin 2 → R) (i j k : Fin 2) :
    e₂₃ R f (i, j, k) = (altSign j k : R) * (f (i, 0, 1) - f (i, 1, 0)) := by
  fin_cases j <;> fin_cases k <;> simp [altSign]

/-- Loop-value-2 factorization: `merge₁₂ ∘ split₁₂ = 2 • id`. -/
theorem merge₁₂_comp_split₁₂ :
    (merge₁₂ R).comp (split₁₂ R) = (2 : R) • LinearMap.id := by
  refine LinearMap.ext fun g => funext fun k => ?_
  simp [merge₁₂, split₁₂, altSign]
  ring

/-- `e₁₂` factors as `split₁₂ ∘ merge₁₂`. -/
theorem split₁₂_comp_merge₁₂ :
    (split₁₂ R).comp (merge₁₂ R) = e₁₂ R := by
  refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => ?_
  simpa [split₁₂, merge₁₂] using (e₁₂_eq_altSign R f i j k).symm

theorem e₁₂_eq_one_sub_swap₁₂ : e₁₂ R = 1 - swap₁₂ R :=
  LinearMap.ext fun _ => funext fun ⟨_, _, _⟩ => rfl

theorem e₂₃_eq_one_sub_swap₂₃ : e₂₃ R = 1 - swap₂₃ R :=
  LinearMap.ext fun _ => funext fun ⟨_, _, _⟩ => rfl

theorem e₁₂_mul_e₁₂ : e₁₂ R * e₁₂ R = 2 * e₁₂ R := by
  rw [two_mul]
  refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => ?_
  change e₁₂ R (e₁₂ R f) (i, j, k) = e₁₂ R f (i, j, k) + e₁₂ R f (i, j, k)
  simp only [e₁₂_apply]
  ring

theorem e₂₃_mul_e₂₃ : e₂₃ R * e₂₃ R = 2 * e₂₃ R := by
  rw [two_mul]
  refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => ?_
  change e₂₃ R (e₂₃ R f) (i, j, k) = e₂₃ R f (i, j, k) + e₂₃ R f (i, j, k)
  simp only [e₂₃_apply]
  ring

theorem e₁₂_mul_e₂₃_mul_e₁₂ : e₁₂ R * e₂₃ R * e₁₂ R = e₁₂ R := by
  refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => ?_
  change e₁₂ R (e₂₃ R (e₁₂ R f)) (i, j, k) = e₁₂ R f (i, j, k)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [e₁₂_apply, e₂₃_apply] <;> ring

theorem e₂₃_mul_e₁₂_mul_e₂₃ : e₂₃ R * e₁₂ R * e₂₃ R = e₂₃ R := by
  refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => ?_
  change e₂₃ R (e₁₂ R (e₂₃ R f)) (i, j, k) = e₂₃ R f (i, j, k)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [e₁₂_apply, e₂₃_apply] <;> ring

/-- The explicit `TL3Two` realization on `V^{⊗ 3}` for rank-2 `V` modeled as
`Fin 2 × Fin 2 × Fin 2 → R`. -/
def rankTwoTensorCubeTL3 : TL3Two (Module.End R (Fin 2 × Fin 2 × Fin 2 → R)) where
  e₁ := e₁₂ R
  e₂ := e₂₃ R
  e₁_mul_e₁ := e₁₂_mul_e₁₂ R
  e₂_mul_e₂ := e₂₃_mul_e₂₃ R
  e₁_mul_e₂_mul_e₁ := e₁₂_mul_e₂₃_mul_e₁₂ R
  e₂_mul_e₁_mul_e₂ := e₂₃_mul_e₁₂_mul_e₂₃ R

/-- Under `rankTwoTensorCubeTL3`, the first braid involution `s₁ = 1 - e₁₂` is `swap₁₂`,
matching the Brauer involution `1 - S * M` of `ExoticS4.BrauerInvolution`. -/
theorem rankTwoTensorCubeTL3_s₁ : (rankTwoTensorCubeTL3 R).s₁ = swap₁₂ R := by
  change 1 - e₁₂ R = swap₁₂ R
  rw [e₁₂_eq_one_sub_swap₁₂]
  abel

/-- Under `rankTwoTensorCubeTL3`, the second braid involution `s₂ = 1 - e₂₃` is `swap₂₃`. -/
theorem rankTwoTensorCubeTL3_s₂ : (rankTwoTensorCubeTL3 R).s₂ = swap₂₃ R := by
  change 1 - e₂₃ R = swap₂₃ R
  rw [e₂₃_eq_one_sub_swap₂₃]
  abel

/-- Action of `σ : Equiv.Perm (Fin 3)` on `Fin 2 × Fin 2 × Fin 2 → R` by permuting the three
tensor factors. -/
def permAction (σ : Equiv.Perm (Fin 3)) : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) where
  toFun f p :=
    let v : Fin 3 → Fin 2 := ![p.1, p.2.1, p.2.2]
    f (v (σ 0), v (σ 1), v (σ 2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The homomorphism `(rankTwoTensorCubeTL3 R).permHom` coincides with the standard coordinate
permutation action of `S₃` on `V^{⊗ 3}`. -/
theorem rankTwoTensorCubeTL3_permHom_eq (σ : Equiv.Perm (Fin 3)) :
    ((rankTwoTensorCubeTL3 R).permHom σ : Module.End R (Fin 2 × Fin 2 × Fin 2 → R)) =
      permAction R σ := by
  have hs₁ : ((rankTwoTensorCubeTL3 R).s₁Unit : Module.End R _) = swap₁₂ R :=
    rankTwoTensorCubeTL3_s₁ R
  have hs₂ : ((rankTwoTensorCubeTL3 R).s₂Unit : Module.End R _) = swap₂₃ R :=
    rankTwoTensorCubeTL3_s₂ R
  have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
    revert σ; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => rfl
  · rw [TL3Two.permHom_swap_01, hs₁]; refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => rfl
  · rw [TL3Two.permHom_swap_12, hs₂]; refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => rfl
  · rw [TL3Two.permHom_cycle_012, Units.val_mul, hs₁, hs₂]
    refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => rfl
  · rw [TL3Two.permHom_cycle_021, Units.val_mul, hs₂, hs₁]
    refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => rfl
  · have hlong : (rankTwoTensorCubeTL3 R).permHom
        (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) =
        (rankTwoTensorCubeTL3 R).s₁Unit * (rankTwoTensorCubeTL3 R).s₂Unit *
          (rankTwoTensorCubeTL3 R).s₁Unit := rfl
    rw [hlong, Units.val_mul, Units.val_mul, hs₁, hs₂]
    refine LinearMap.ext fun f => funext fun ⟨i, j, k⟩ => rfl

/-- Normalized adjacent antisymmetrizer `p₁₂ = ⅟2 • e₁₂ = ⅟2 • (1 - swap₁₂)` on `V^{⊗ 3}`. -/
def p₁₂ [Invertible (2 : R)] : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) :=
  ⅟(2 : R) • e₁₂ R

/-- Normalized adjacent antisymmetrizer `p₂₃ = ⅟2 • e₂₃ = ⅟2 • (1 - swap₂₃)` on `V^{⊗ 3}`. -/
def p₂₃ [Invertible (2 : R)] : Module.End R (Fin 2 × Fin 2 × Fin 2 → R) :=
  ⅟(2 : R) • e₂₃ R

theorem p₁₂_mul_p₁₂ [Invertible (2 : R)] : p₁₂ R * p₁₂ R = p₁₂ R := by
  simp only [p₁₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, e₁₂_mul_e₁₂]
  have h2 : (2 : Module.End R (Fin 2 × Fin 2 × Fin 2 → R)) * e₁₂ R = (2 : R) • e₁₂ R := by
    rw [two_mul, two_smul]
  rw [h2, smul_smul]
  congr 1
  calc
    ⅟(2 : R) * ⅟(2 : R) * 2 = ⅟(2 : R) * (⅟(2 : R) * 2) := by ring
    _ = ⅟(2 : R) := by rw [invOf_mul_self, mul_one]

theorem p₂₃_mul_p₂₃ [Invertible (2 : R)] : p₂₃ R * p₂₃ R = p₂₃ R := by
  simp only [p₂₃, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, e₂₃_mul_e₂₃]
  have h2 : (2 : Module.End R (Fin 2 × Fin 2 × Fin 2 → R)) * e₂₃ R = (2 : R) • e₂₃ R := by
    rw [two_mul, two_smul]
  rw [h2, smul_smul]
  congr 1
  calc
    ⅟(2 : R) * ⅟(2 : R) * 2 = ⅟(2 : R) * (⅟(2 : R) * 2) := by ring
    _ = ⅟(2 : R) := by rw [invOf_mul_self, mul_one]

/-- Explicit quarter-braid identity on `V^{⊗ 3}` (Paper X, Prop. 7.7, l. 4609):
`p₁₂ * p₂₃ * p₁₂ = ⅟4 • p₁₂`. -/
theorem p₁₂_mul_p₂₃_mul_p₁₂ [Invertible (2 : R)] [Invertible (4 : R)] :
    p₁₂ R * p₂₃ R * p₁₂ R = ⅟(4 : R) • p₁₂ R := by
  simp only [p₁₂, p₂₃, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    e₁₂_mul_e₂₃_mul_e₁₂, invOf_four_eq_invOf_two_mul]
  ring_nf

/-- Explicit quarter-braid identity on `V^{⊗ 3}`: `p₂₃ * p₁₂ * p₂₃ = ⅟4 • p₂₃`. -/
theorem p₂₃_mul_p₁₂_mul_p₂₃ [Invertible (2 : R)] [Invertible (4 : R)] :
    p₂₃ R * p₁₂ R * p₂₃ R = ⅟(4 : R) • p₂₃ R := by
  simp only [p₁₂, p₂₃, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    e₂₃_mul_e₁₂_mul_e₂₃, invOf_four_eq_invOf_two_mul]
  ring_nf

end RankTwoTensorCube

/-! ### Uniqueness of the `1/2` split (Paper X, Prop. 7.7, l. 4609–4614) -/

section HalfSplitUniqueness

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain with `2` invertible, `a + d' = 1` and `4 * (a * d') = 1` force
`a = ⅟2` and `d' = ⅟2`. -/
theorem eq_half_of_add_eq_one_of_four_mul_eq_one [Invertible (2 : R)] {a d' : R}
    (hadd : a + d' = 1) (hmul : 4 * (a * d') = 1) :
    a = ⅟(2 : R) ∧ d' = ⅟(2 : R) := by
  have hsq : (a - d') ^ 2 = 0 := by
    calc
      (a - d') ^ 2 = (a + d') ^ 2 - 4 * (a * d') := by ring
      _ = 1 ^ 2 - 1 := by rw [hadd, hmul]
      _ = 0 := by ring
  have heq : a = d' := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h2a : 2 * a = 1 := by
    calc
      2 * a = a + a := by ring
      _ = a + d' := by rw [← heq]
      _ = 1 := hadd
  have ha : a = ⅟(2 : R) := by
    calc
      a = ⅟(2 : R) * (2 * a) := by rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = ⅟(2 : R) := by rw [h2a, mul_one]
  exact ⟨ha, heq ▸ ha⟩

/-- Uniqueness of the `1/2` split (Paper X, Prop. 7.7, l. 4609–4614): over an integral domain
with `2` and `4` invertible, `a + d' = 1` and `a * d' = ⅟4` imply `a = ⅟2` and `d' = ⅟2`. -/
theorem eq_half_of_add_eq_one_of_mul_eq_quarter [Invertible (2 : R)] [Invertible (4 : R)]
    {a d' : R} (hadd : a + d' = 1) (hmul : a * d' = ⅟(4 : R)) :
    a = ⅟(2 : R) ∧ d' = ⅟(2 : R) :=
  eq_half_of_add_eq_one_of_four_mul_eq_one hadd (by rw [hmul, mul_invOf_self])

end HalfSplitUniqueness

end ExoticS4.TemperleyLiebThree

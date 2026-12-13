/-
Generators, center, Euclidean generation of `SL₂(ℤ)`, integer-cone Ping-Pong lemma,
and the free-product isomorphism `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)`.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generators of `SL₂(ℤ)` and the Free Product `PSL₂(ℤ) ≃ ℤ/2 ∗ ℤ/3`

Foundational modular-group library supporting the `SL₂(ℤ)` / 3-strand braid calculations
(Paper X §2.1–2.2, l.492, l.736):

1. Generators `S, T, U, W, A, B`, center `Subgroup.center SL2Z = {1, -1}`, and Euclidean
   generation of `SL₂(ℤ)`.
2. Integer-cone Ping-Pong lemma (`pingPong_nonempty_word_ne_pmOne`) and
   `psl2ZEquivFreeProduct : PSL2Z ≃* Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ModularGroupPresentation

open Matrix Matrix.SpecialLinearGroup Monoid

open scoped MatrixGroups

/-! ### Helper for cyclic homomorphisms `Multiplicative (ZMod n) →* G` -/

/-- Given `x : G` with `x ^ n = 1` (`n ≠ 0`), the canonical homomorphism
`Multiplicative (ZMod n) →* G` sending `Multiplicative.ofAdd (k : ZMod n)` to `x ^ k`. -/
def zmodHom {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (hx : x ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun a := x ^ (ZMod.val (Multiplicative.toAdd a))
  map_one' := by simp
  map_mul' a b := by
    have hval : ZMod.val (Multiplicative.toAdd (a * b)) =
        (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) % n := by
      simp [ZMod.val_add]
    rw [hval, ← pow_add]
    set k := ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)
    have hk := Nat.div_add_mod k n
    conv_rhs => rw [← hk, pow_add, pow_mul, hx, one_pow, one_mul]

lemma zmodHom_ofAdd_natCast {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (hx : x ^ n = 1)
    (k : ℕ) : zmodHom x hx (Multiplicative.ofAdd (k : ZMod n)) = x ^ k := by
  change x ^ (ZMod.val (k : ZMod n)) = x ^ k
  rw [ZMod.val_natCast]
  have hk := Nat.div_add_mod k n
  conv_rhs => rw [← hk, pow_add, pow_mul, hx, one_pow, one_mul]

@[simp]
lemma zmodHom_ofAdd_one {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (hx : x ^ n = 1) :
    zmodHom x hx (Multiplicative.ofAdd (1 : ZMod n)) = x := by
  simpa using zmodHom_ofAdd_natCast x hx 1

lemma zmodHom_ext {G : Type*} [Group G] {n : ℕ} [NeZero n]
    {f g : Multiplicative (ZMod n) →* G}
    (h : f (Multiplicative.ofAdd (1 : ZMod n)) = g (Multiplicative.ofAdd (1 : ZMod n))) :
    f = g := by
  refine MonoidHom.ext fun a => ?_
  have ha : a = Multiplicative.ofAdd (1 : ZMod n) ^ ZMod.val (Multiplicative.toAdd a) := by
    change a = Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd a) • (1 : ZMod n))
    simp
  rw [ha, map_pow, map_pow, h]

/-! ### 1. Generators, relations, center, and Euclidean generation of `SL₂(ℤ)` -/

/-- The modular group `SL₂(ℤ)`. -/
abbrev SL2Z : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Standard order-4 generator `S = [[0, -1], [1, 0]] ∈ SL₂(ℤ)`. -/
def S : SL2Z := ModularGroup.S

/-- Standard parabolic shear generator `T = [[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def T : SL2Z := ModularGroup.T

/-- Standard order-6 generator `U = S * T = [[0, -1], [1, 1]] ∈ SL₂(ℤ)`. -/
def U : SL2Z := S * T

/-- Conjugate order-6 generator `W = T * S = [[1, -1], [1, 0]] ∈ SL₂(ℤ)` used for Ping-Pong. -/
def W : SL2Z := T * S

/-- First braid generator `A = T = [[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def A : SL2Z := T

/-- Second braid generator `B = [[1, 0], [-1, 1]] ∈ SL₂(ℤ)`. -/
def B : SL2Z := ⟨!![1, 0; -1, 1], by simp [det_fin_two_of]⟩

@[simp] lemma coe_S : (S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
@[simp] lemma coe_T : (T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
@[simp] lemma coe_A : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
@[simp] lemma coe_B : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := rfl

lemma coe_U : (U : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma coe_W : (W : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma coe_W_sq : ((W ^ 2 : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma one_ne_neg_one_SL2Z : (1 : SL2Z) ≠ -1 := by
  intro h
  have h00 := congr_arg (fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  norm_num at h00

lemma neg_one_sq_SL2Z : (-1 : SL2Z) ^ 2 = 1 := by
  rw [sq]; simp

lemma S_sq : S ^ 2 = -1 := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma S_pow_four : S ^ 4 = 1 := by
  have h : S ^ 4 = (S ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h, S_sq, neg_one_sq_SL2Z]

lemma S_inv_eq_neg_S : S⁻¹ = -S := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma U_cube : U ^ 3 = -1 := by
  rw [pow_succ, sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma U_pow_six : U ^ 6 = 1 := by
  have h : U ^ 6 = (U ^ 3) ^ 2 := by rw [← pow_mul]
  rw [h, U_cube, neg_one_sq_SL2Z]

lemma S_sq_eq_U_cube : S ^ 2 = U ^ 3 := by
  rw [S_sq, U_cube]

lemma W_cube : W ^ 3 = -1 := by
  rw [pow_succ, sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma W_pow_six : W ^ 6 = 1 := by
  have h : W ^ 6 = (W ^ 3) ^ 2 := by rw [← pow_mul]
  rw [h, W_cube, neg_one_sq_SL2Z]

lemma S_sq_eq_W_cube : S ^ 2 = W ^ 3 := by
  rw [S_sq, W_cube]

lemma T_eq_S_inv_mul_U : T = S⁻¹ * U := by
  simp [U]

lemma T_eq_W_mul_S_inv : T = W * S⁻¹ := by
  simp [W]

lemma U_eq_S_mul_W_mul_S_inv : U = S * W * S⁻¹ := by
  simp [U, W, mul_assoc]

lemma A_eq_W_mul_S_inv : A = W * S⁻¹ := by
  simp [A, W]

lemma B_eq_S_inv_mul_W : B = S⁻¹ * W := by
  apply eq_inv_mul_of_mul_eq
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma A_mul_B_eq_W_inv : A * B = W⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma braid_rel_SL2Z : A * B * A = B * A * B := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma A_mul_B_mul_A_eq_S_inv : A * B * A = S⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma A_mul_B_mul_A_sq : (A * B * A) ^ 2 = -1 := by
  rw [A_mul_B_mul_A_eq_S_inv, inv_pow, S_sq, inv_neg, inv_one]

lemma A_mul_B_mul_A_pow_four : (A * B * A) ^ 4 = 1 := by
  have h : (A * B * A) ^ 4 = ((A * B * A) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h, A_mul_B_mul_A_sq, neg_one_sq_SL2Z]

lemma neg_one_mem_center_SL2Z : (-1 : SL2Z) ∈ Subgroup.center SL2Z := by
  rw [Subgroup.mem_center_iff]
  intro g
  simp

/-- An element of `SL₂(ℤ)` is central if and only if it is `1` or `-1`. -/
theorem mem_center_SL2Z_iff (g : SL2Z) : g ∈ Subgroup.center SL2Z ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have hT := hg T
    have hS := hg S
    have hT00 := congr_arg (fun m : SL2Z => (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hT
    have hT01 := congr_arg (fun m : SL2Z => (m : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hT
    have hS00 := congr_arg (fun m : SL2Z => (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hS
    simp only [coe_mul, coe_T, coe_S, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one] at hT00 hT01 hS00
    have hc : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by linarith
    have had : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      linarith
    have hb : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by linarith
    have hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := g.prop
    rw [Matrix.det_fin_two, hc, had] at hdet
    have ha_sq : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp ha_sq with h1 | hm1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, had, hb, hc]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hm1, had, hb, hc]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact neg_one_mem_center_SL2Z

/-- The center of `SL₂(ℤ)` is the cyclic subgroup of order 2 generated by `-1`. -/
theorem center_SL2Z_eq_zpowers : Subgroup.center SL2Z = Subgroup.zpowers (-1 : SL2Z) := by
  ext g
  rw [mem_center_SL2Z_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers (-1)
  · rintro ⟨k, rfl⟩
    dsimp only
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have h2 : m + m = 2 * m := by ring
      rw [h2, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, zpow_one, one_mul]

/-- The underlying set of `Subgroup.center SL2Z` is `{1, -1}`. -/
theorem center_SL2Z_eq_pmOne : (Subgroup.center SL2Z : Set SL2Z) = {1, -1} := by
  ext g
  simp [mem_center_SL2Z_iff]

lemma coe_T_zpow (n : ℤ) : ((T ^ n : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] :=
  ModularGroup.coe_T_zpow n

/-- Euclidean descent: `SL₂(ℤ)` is generated by `S` and `T`. -/
theorem SL2Z_generated_by_S_T : Subgroup.closure ({S, T} : Set SL2Z) = ⊤ := by
  set H := Subgroup.closure ({S, T} : Set SL2Z)
  have hS : S ∈ H := Subgroup.subset_closure (by simp)
  have hT : T ∈ H := Subgroup.subset_closure (by simp)
  rw [eq_top_iff]
  intro g _
  suffices ∀ n : ℕ, ∀ m : SL2Z, ((m : Matrix (Fin 2) (Fin 2) ℤ) 1 0).natAbs = n → m ∈ H from
    this _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    by_cases hc : (m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    · have hdet : (m : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := m.prop
      rw [Matrix.det_fin_two, hc] at hdet
      have hprod : (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (m : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 :=
        by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hm_eq : m = T ^ ((m : Matrix (Fin 2) (Fin 2) ℤ) 0 1) := by
          ext i j
          rw [coe_T_zpow]
          fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
        rw [hm_eq]
        exact Subgroup.zpow_mem H hT _
      · have hm_eq : m = S ^ 2 * T ^ (-((m : Matrix (Fin 2) (Fin 2) ℤ) 0 1)) := by
          rw [S_sq]
          ext i j
          simp only [coe_mul, coe_neg, coe_one, coe_T_zpow, Matrix.neg_mul, Matrix.one_mul,
            Matrix.neg_apply]
          fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
        rw [hm_eq]
        exact Subgroup.mul_mem H (Subgroup.pow_mem H hS 2) (Subgroup.zpow_mem H hT _)
    · set a := (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0
      set c := (m : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      set q : ℤ := a / c
      set m' : SL2Z := S * (T ^ (-q) * m)
      have hm'10 : (m' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = a % c := by
        simp only [m', coe_mul, coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
          cons_val', cons_val_zero, cons_val_one, zero_mul, one_mul, zero_add, neg_mul, a, c, q]
        have hdiv := Int.ediv_mul_add_emod a c
        linarith
      have hlt : ((m' : Matrix (Fin 2) (Fin 2) ℤ) 1 0).natAbs < n := by
        rw [← hm, hm'10]
        have h0 : 0 ≤ a % c := Int.emod_nonneg a hc
        have hlt_abs : a % c < (c.natAbs : ℤ) := Int.emod_lt a hc
        omega
      have hm'_mem : m' ∈ H := ih _ hlt m' rfl
      have hm_eq : m = T ^ q * (S⁻¹ * m') := by
        simp [m']
      rw [hm_eq]
      exact Subgroup.mul_mem H (Subgroup.zpow_mem H hT q)
        (Subgroup.mul_mem H (Subgroup.inv_mem H hS) hm'_mem)

/-- `SL₂(ℤ)` is generated by `S` and `U = S * T`. -/
theorem SL2Z_generated_by_S_U : Subgroup.closure ({S, U} : Set SL2Z) = ⊤ := by
  rw [eq_top_iff, ← SL2Z_generated_by_S_T, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · rw [T_eq_S_inv_mul_U]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp))

/-- `SL₂(ℤ)` is generated by `S` and `W = T * S`. -/
theorem SL2Z_generated_by_S_W : Subgroup.closure ({S, W} : Set SL2Z) = ⊤ := by
  rw [eq_top_iff, ← SL2Z_generated_by_S_T, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · rw [T_eq_W_mul_S_inv]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))

/-- `SL₂(ℤ)` is generated by the braid generators `A` and `B`. -/
theorem SL2Z_generated_by_A_B : Subgroup.closure ({A, B} : Set SL2Z) = ⊤ := by
  rw [eq_top_iff, ← SL2Z_generated_by_S_T, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · have hS : S = (A * B * A)⁻¹ := by rw [A_mul_B_mul_A_eq_S_inv, inv_inv]
    rw [hS]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp [A])

/-! ### 2. Integer-cone Ping-Pong lemma and `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)` -/

/-- The projective modular group `PSL₂(ℤ) = SL₂(ℤ) / Z(SL₂(ℤ))`. -/
abbrev PSL2Z : Type := SL2Z ⧸ Subgroup.center SL2Z

/-- Canonical projection `SL₂(ℤ) →* PSL₂(ℤ)`. -/
def proj : SL2Z →* PSL2Z := QuotientGroup.mk' (Subgroup.center SL2Z)

lemma proj_surjective : Function.Surjective proj :=
  QuotientGroup.mk'_surjective _

lemma ker_proj : proj.ker = Subgroup.center SL2Z :=
  QuotientGroup.ker_mk' _

lemma proj_eq_one_iff (g : SL2Z) : proj g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [← MonoidHom.mem_ker, ker_proj, mem_center_SL2Z_iff]

lemma proj_neg_one : proj (-1) = 1 :=
  (proj_eq_one_iff (-1)).mpr (Or.inr rfl)

/-- Image of `S` in `PSL₂(ℤ)`. -/
def sBar : PSL2Z := proj S

/-- Image of `W = T * S` in `PSL₂(ℤ)`. -/
def wBar : PSL2Z := proj W

lemma sBar_sq : sBar ^ 2 = 1 := by
  rw [sBar, ← map_pow, S_sq, proj_neg_one]

lemma wBar_cube : wBar ^ 3 = 1 := by
  rw [wBar, ← map_pow, W_cube, proj_neg_one]

/-- Cyclic group of order 2, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- Cyclic group of order 3, written multiplicatively. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- Generator of `C2`. -/
def genC2 : C2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- Generator of `C3`. -/
def genC3 : C3 := Multiplicative.ofAdd (1 : ZMod 3)

lemma genC2_sq : genC2 ^ 2 = 1 := by decide
lemma genC3_cube : genC3 ^ 3 = 1 := by decide

/-- Canonical homomorphism `(ℤ/2) ∗ (ℤ/3) →* PSL₂(ℤ)` sending `genC2 ↦ sBar` and `genC3 ↦ wBar`. -/
def freeProdToPSL2Z : Monoid.Coprod C2 C3 →* PSL2Z :=
  Monoid.Coprod.lift (zmodHom sBar sBar_sq) (zmodHom wBar wBar_cube)

@[simp]
lemma freeProdToPSL2Z_inl_gen : freeProdToPSL2Z (Monoid.Coprod.inl genC2) = sBar := by
  simp [freeProdToPSL2Z, genC2]

@[simp]
lemma freeProdToPSL2Z_inr_gen : freeProdToPSL2Z (Monoid.Coprod.inr genC3) = wBar := by
  simp [freeProdToPSL2Z, genC3]

lemma freeProdToPSL2Z_surjective : Function.Surjective freeProdToPSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro y _
  rcases proj_surjective y with ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure ({S, W} : Set SL2Z) := by
    rw [SL2Z_generated_by_S_W]; trivial
  have hle : Subgroup.closure ({S, W} : Set SL2Z) ≤ freeProdToPSL2Z.range.comap proj := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨Monoid.Coprod.inl genC2, freeProdToPSL2Z_inl_gen⟩
    · exact ⟨Monoid.Coprod.inr genC3, freeProdToPSL2Z_inr_gen⟩
  exact hle hg

/-! #### Alternating words in `C2 ∗ C3` and integer-cone Ping-Pong in `SL₂(ℤ)` -/

/-- Letters of reduced alternating words in `C2 ∗ C3`:
- `s` represents the unique nontrivial element of `C2` (`S`);
- `w1` represents `genC3` (`W`);
- `w2` represents `genC3 ^ 2` (`W²`). -/
inductive AltLetter : Type
  | s
  | w1
  | w2
  deriving DecidableEq

/-- True when two consecutive letters belong to different free factors (`C2` vs `C3`). -/
def AltLetter.diffFactor : AltLetter → AltLetter → Prop
  | .s, .w1 => True
  | .s, .w2 => True
  | .w1, .s => True
  | .w2, .s => True
  | _, _ => False

/-- Predicate that a word of `AltLetter`s alternates between the `C2` and `C3` factors. -/
def IsAlt : List AltLetter → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.diffFactor b ∧ IsAlt (b :: t)

/-- Evaluation of a single letter in `C2 ∗ C3`. -/
def AltLetter.toCoprod : AltLetter → Monoid.Coprod C2 C3
  | .s => Monoid.Coprod.inl genC2
  | .w1 => Monoid.Coprod.inr genC3
  | .w2 => Monoid.Coprod.inr (genC3 ^ 2)

/-- Evaluation of a single letter in `SL₂(ℤ)`. -/
def AltLetter.toSL2Z : AltLetter → SL2Z
  | .s => S
  | .w1 => W
  | .w2 => W ^ 2

/-- Evaluation of a word of `AltLetter`s in `C2 ∗ C3`. -/
def evalCoprod : List AltLetter → Monoid.Coprod C2 C3
  | [] => 1
  | a :: t => a.toCoprod * evalCoprod t

/-- Evaluation of a word of `AltLetter`s in `SL₂(ℤ)`. -/
def evalSL2Z : List AltLetter → SL2Z
  | [] => 1
  | a :: t => a.toSL2Z * evalSL2Z t

lemma evalSL2Z_append (l₁ l₂ : List AltLetter) :
    evalSL2Z (l₁ ++ l₂) = evalSL2Z l₁ * evalSL2Z l₂ := by
  induction l₁ with
  | nil => simp [evalSL2Z]
  | cons a t ih => simp [evalSL2Z, ih, mul_assoc]

lemma freeProdToPSL2Z_evalCoprod (l : List AltLetter) :
    freeProdToPSL2Z (evalCoprod l) = proj (evalSL2Z l) := by
  induction l with
  | nil => simp [evalCoprod, evalSL2Z]
  | cons a t ih =>
    cases a <;> simp [evalCoprod, evalSL2Z, AltLetter.toCoprod, AltLetter.toSL2Z, ih, sBar, wBar]

lemma exists_alt_word (x : Monoid.Coprod C2 C3) :
    ∃ l : List AltLetter, IsAlt l ∧ evalCoprod l = x := by
  induction x using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], trivial, rfl⟩
  | inl_mul a y ih =>
    rcases ih with ⟨l, hl, rfl⟩
    have ha : a = 1 ∨ a = genC2 := by
      revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨l, hl, by simp⟩
    · cases l with
      | nil => exact ⟨[.s], trivial, by simp [evalCoprod, AltLetter.toCoprod]⟩
      | cons b t =>
        cases b with
        | s =>
          have ht : IsAlt t := by
            cases t with
            | nil => trivial
            | cons c r => exact hl.2
          refine ⟨t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have hsq : genC2 * genC2 = 1 := by decide
          simp [hsq]
        | w1 => exact ⟨.s :: .w1 :: t, ⟨trivial, hl⟩, rfl⟩
        | w2 => exact ⟨.s :: .w2 :: t, ⟨trivial, hl⟩, rfl⟩
  | inr_mul b y ih =>
    rcases ih with ⟨l, hl, rfl⟩
    have hb : b = 1 ∨ b = genC3 ∨ b = genC3 ^ 2 := by
      revert b; decide
    rcases hb with rfl | rfl | rfl
    · exact ⟨l, hl, by simp⟩
    · cases l with
      | nil => exact ⟨[.w1], trivial, by simp [evalCoprod, AltLetter.toCoprod]⟩
      | cons c t =>
        cases c with
        | s => exact ⟨.w1 :: .s :: t, ⟨trivial, hl⟩, rfl⟩
        | w1 =>
          have ht : IsAlt (.w2 :: t) := by
            cases t with
            | nil => trivial
            | cons d r =>
              cases d with
              | s => exact ⟨trivial, hl.2⟩
              | w1 => exact False.elim hl.1
              | w2 => exact False.elim hl.1
          refine ⟨.w2 :: t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul, sq]
        | w2 =>
          have ht : IsAlt t := by
            cases t with
            | nil => trivial
            | cons d r => exact hl.2
          refine ⟨t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have h3 : genC3 * genC3 ^ 2 = 1 := by decide
          simp [h3]
    · cases l with
      | nil => exact ⟨[.w2], trivial, by simp [evalCoprod, AltLetter.toCoprod]⟩
      | cons c t =>
        cases c with
        | s => exact ⟨.w2 :: .s :: t, ⟨trivial, hl⟩, rfl⟩
        | w1 =>
          have ht : IsAlt t := by
            cases t with
            | nil => trivial
            | cons d r => exact hl.2
          refine ⟨t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have h3 : genC3 ^ 2 * genC3 = 1 := by decide
          simp [h3]
        | w2 =>
          have ht : IsAlt (.w1 :: t) := by
            cases t with
            | nil => trivial
            | cons d r =>
              cases d with
              | s => exact ⟨trivial, hl.2⟩
              | w1 => exact False.elim hl.1
              | w2 => exact False.elim hl.1
          refine ⟨.w1 :: t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have h4 : genC3 ^ 2 * genC3 ^ 2 = genC3 := by decide
          rw [h4]

/-- Standard linear action of `SL₂(ℤ)` on `ℤ × ℤ`. -/
def actSL2Z (g : SL2Z) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p.1 + (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * p.2,
   (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p.1 + (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * p.2)

lemma actSL2Z_mul (g h : SL2Z) (p : ℤ × ℤ) :
    actSL2Z (g * h) p = actSL2Z g (actSL2Z h p) := by
  ext <;>
  · simp only [actSL2Z, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring

lemma actSL2Z_one (p : ℤ × ℤ) : actSL2Z 1 p = p := by
  ext <;> simp [actSL2Z]

lemma actSL2Z_neg_one (p : ℤ × ℤ) : actSL2Z (-1) p = (-p.1, -p.2) := by
  ext <;> simp [actSL2Z]

lemma actSL2Z_S (p : ℤ × ℤ) : actSL2Z S p = (-p.2, p.1) := by
  ext <;> simp [actSL2Z]

lemma actSL2Z_W (p : ℤ × ℤ) : actSL2Z W p = (p.1 - p.2, p.1) := by
  rw [actSL2Z, coe_W]
  ext <;> simp [sub_eq_add_neg]

lemma actSL2Z_W_sq (p : ℤ × ℤ) : actSL2Z (W ^ 2) p = (-p.2, p.1 - p.2) := by
  rw [actSL2Z, coe_W_sq]
  ext <;> simp [sub_eq_add_neg]

/-- Positive Ping-Pong cone `{(x, y) ∈ ℤ² | x * y > 0}` (strict quadrants I and III). -/
def PosCone (p : ℤ × ℤ) : Prop := 0 < p.1 * p.2

/-- Negative Ping-Pong cone `{(x, y) ∈ ℤ² | x * y < 0}` (strict quadrants II and IV). -/
def NegCone (p : ℤ × ℤ) : Prop := p.1 * p.2 < 0

lemma actSL2Z_S_pos_to_neg {p : ℤ × ℤ} (hp : PosCone p) : NegCone (actSL2Z S p) := by
  simp only [NegCone, actSL2Z_S]
  unfold PosCone at hp
  nlinarith

lemma actSL2Z_W_neg_to_pos {p : ℤ × ℤ} (hp : NegCone p) : PosCone (actSL2Z W p) := by
  simp only [PosCone, actSL2Z_W]
  unfold NegCone at hp
  nlinarith [sq_nonneg p.1]

lemma actSL2Z_W_sq_neg_to_pos {p : ℤ × ℤ} (hp : NegCone p) : PosCone (actSL2Z (W ^ 2) p) := by
  simp only [PosCone, actSL2Z_W_sq]
  unfold NegCone at hp
  nlinarith [sq_nonneg p.2]

lemma actSL2Z_neg_one_pos {p : ℤ × ℤ} (hp : PosCone p) : PosCone (actSL2Z (-1) p) := by
  simp only [PosCone, actSL2Z_neg_one]
  unfold PosCone at hp
  nlinarith

lemma actSL2Z_neg_one_neg {p : ℤ × ℤ} (hp : NegCone p) : NegCone (actSL2Z (-1) p) := by
  simp only [NegCone, actSL2Z_neg_one]
  unfold NegCone at hp
  nlinarith

private lemma isAlt_tail {a : AltLetter} {t : List AltLetter} (h : IsAlt (a :: t)) : IsAlt t := by
  cases t with
  | nil => trivial
  | cons b r => exact h.2

private lemma isAlt_append_of_last_s {t : List AltLetter} {w : AltLetter}
    (ht : IsAlt t) (hne : t ≠ []) (hlast : t.getLast? = some .s)
    (hw : w = .w1 ∨ w = .w2) : IsAlt (t ++ [w]) := by
  induction t with
  | nil => exact absurd rfl hne
  | cons d r ih =>
    cases r with
    | nil =>
      have hd : d = .s := by simpa using hlast
      subst hd
      rcases hw with rfl | rfl <;> exact ⟨trivial, trivial⟩
    | cons e s =>
      exact ⟨ht.1, ih ht.2 (List.cons_ne_nil e s) (by simpa using hlast)⟩

private lemma act_evalSL2Z_s_to_s :
    ∀ (l : List AltLetter), IsAlt l → l.head? = some .s → l.getLast? = some .s →
      ∀ p, PosCone p → NegCone (actSL2Z (evalSL2Z l) p)
  | [], _, hhead, _, _, _ => by simp at hhead
  | [.s], _, _, _, p, hp => by
    simpa [evalSL2Z, AltLetter.toSL2Z] using actSL2Z_S_pos_to_neg hp
  | .s :: .s :: _, h, _, _, _, _ => False.elim h.1
  | .s :: .w1 :: [], _, _, hlast, _, _ => by simp at hlast
  | .s :: .w2 :: [], _, _, hlast, _, _ => by simp at hlast
  | .s :: .w1 :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s =>
      have ih := act_evalSL2Z_s_to_s (.s :: r) (isAlt_tail h.2) rfl (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_S_pos_to_neg (actSL2Z_W_neg_to_pos ih)
    | w1 => exact False.elim h.2.1
    | w2 => exact False.elim h.2.1
  | .s :: .w2 :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s =>
      have ih := act_evalSL2Z_s_to_s (.s :: r) (isAlt_tail h.2) rfl (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_S_pos_to_neg (actSL2Z_W_sq_neg_to_pos ih)
    | w1 => exact False.elim h.2.1
    | w2 => exact False.elim h.2.1
  | .w1 :: _, _, hhead, _, _, _ => by simp at hhead
  | .w2 :: _, _, hhead, _, _, _ => by simp at hhead

private lemma act_evalSL2Z_w_to_w :
    ∀ (l : List AltLetter), IsAlt l →
      (l.head? = some .w1 ∨ l.head? = some .w2) →
      (l.getLast? = some .w1 ∨ l.getLast? = some .w2) →
      ∀ p, NegCone p → PosCone (actSL2Z (evalSL2Z l) p)
  | [], _, hhead, _, _, _ => by simp at hhead
  | [.w1], _, _, _, p, hp => by
    simpa [evalSL2Z, AltLetter.toSL2Z] using actSL2Z_W_neg_to_pos hp
  | [.w2], _, _, _, p, hp => by
    simpa [evalSL2Z, AltLetter.toSL2Z] using actSL2Z_W_sq_neg_to_pos hp
  | .w1 :: .w1 :: _, h, _, _, _, _ => False.elim h.1
  | .w1 :: .w2 :: _, h, _, _, _, _ => False.elim h.1
  | .w2 :: .w1 :: _, h, _, _, _, _ => False.elim h.1
  | .w2 :: .w2 :: _, h, _, _, _, _ => False.elim h.1
  | .w1 :: .s :: [], _, _, hlast, _, _ => by simp at hlast
  | .w2 :: .s :: [], _, _, hlast, _, _ => by simp at hlast
  | .w1 :: .s :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s => exact False.elim h.2.1
    | w1 =>
      have ih := act_evalSL2Z_w_to_w (.w1 :: r) (isAlt_tail h.2) (Or.inl rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_neg_to_pos (actSL2Z_S_pos_to_neg ih)
    | w2 =>
      have ih := act_evalSL2Z_w_to_w (.w2 :: r) (isAlt_tail h.2) (Or.inr rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_neg_to_pos (actSL2Z_S_pos_to_neg ih)
  | .w2 :: .s :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s => exact False.elim h.2.1
    | w1 =>
      have ih := act_evalSL2Z_w_to_w (.w1 :: r) (isAlt_tail h.2) (Or.inl rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_sq_neg_to_pos (actSL2Z_S_pos_to_neg ih)
    | w2 =>
      have ih := act_evalSL2Z_w_to_w (.w2 :: r) (isAlt_tail h.2) (Or.inr rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_sq_neg_to_pos (actSL2Z_S_pos_to_neg ih)
  | .s :: _, _, hhead, _, _, _ => by simp at hhead

private lemma isAlt_dropLast {l : List AltLetter} (h : IsAlt l) : IsAlt l.dropLast := by
  match l with
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | a :: b :: c :: r =>
    exact ⟨h.1, isAlt_dropLast h.2⟩

private lemma getLast_dropLast_of_isAlt_s {l : List AltLetter}
    (hl : IsAlt l) (hlen : 2 ≤ l.length)
    (hlast : l.getLast? = some .w1 ∨ l.getLast? = some .w2) :
    l.dropLast.getLast? = some .s := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [a, b] =>
    have hb : b = .w1 ∨ b = .w2 := by simpa using hlast
    cases a with
    | s => simp
    | w1 => rcases hb with rfl | rfl <;> exact False.elim hl.1
    | w2 => rcases hb with rfl | rfl <;> exact False.elim hl.1
  | a :: b :: c :: r =>
    have hrec := getLast_dropLast_of_isAlt_s hl.2 (by simp) (by simpa using hlast)
    simpa [List.dropLast] using hrec

private lemma pingPong_s_to_w {l : List AltLetter} (hl : IsAlt l)
    (hhead : l.head? = some .s) (hlast : l.getLast? = some .w1 ∨ l.getLast? = some .w2) :
    evalSL2Z l ≠ 1 ∧ evalSL2Z l ≠ -1 := by
  have hne : l ≠ [] := by intro h; simp [h] at hhead
  have hlen : 2 ≤ l.length := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil =>
        have ha : a = .s := by simpa using hhead
        subst ha; simp at hlast
      | cons _ _ => simp
  set t := l.dropLast
  set b := l.getLast hne
  have hl_eq : l = t ++ [b] := (List.dropLast_append_getLast hne).symm
  have ht_alt : IsAlt t := isAlt_dropLast hl
  have ht_ne : t ≠ [] := by
    intro ht0
    have := congr_arg List.length hl_eq
    simp [ht0] at this
    omega
  have ht_head : t.head? = some .s := by
    rw [hl_eq, List.head?_append_of_ne_nil _ ht_ne] at hhead
    exact hhead
  have ht_last : t.getLast? = some .s := getLast_dropLast_of_isAlt_s hl hlen hlast
  have hb : b = .w1 ∨ b = .w2 := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simpa using hlast
  have heval : evalSL2Z l = evalSL2Z t * b.toSL2Z := by
    rw [hl_eq, evalSL2Z_append]; simp [evalSL2Z]
  set p : ℤ × ℤ := actSL2Z b.toSL2Z (-1, 1)
  have hneg0 : NegCone (-1, 1) := by unfold NegCone; norm_num
  have hp_pos : PosCone p := by
    rcases hb with hb1 | hb2
    · simpa [p, hb1, AltLetter.toSL2Z] using actSL2Z_W_neg_to_pos hneg0
    · simpa [p, hb2, AltLetter.toSL2Z] using actSL2Z_W_sq_neg_to_pos hneg0
  have hbp_pos : PosCone (actSL2Z b.toSL2Z p) := by
    dsimp only [p]
    rcases hb with hb1 | hb2
    · rw [hb1, AltLetter.toSL2Z, ← actSL2Z_mul, ← sq]
      exact actSL2Z_W_sq_neg_to_pos hneg0
    · rw [hb2, AltLetter.toSL2Z, ← actSL2Z_mul]
      have hW4 : W ^ 2 * W ^ 2 = (-1 : SL2Z) * W := by
        have h : W ^ 2 * W ^ 2 = W ^ 3 * W := by rw [← pow_add, ← pow_succ]
        rw [h, W_cube]
      rw [hW4, actSL2Z_mul]
      exact actSL2Z_neg_one_pos (actSL2Z_W_neg_to_pos hneg0)
  have hact_neg : NegCone (actSL2Z (evalSL2Z l) p) := by
    rw [heval, actSL2Z_mul]
    exact act_evalSL2Z_s_to_s t ht_alt ht_head ht_last _ hbp_pos
  constructor
  · intro h1
    rw [h1, actSL2Z_one] at hact_neg
    unfold PosCone at hp_pos
    unfold NegCone at hact_neg
    linarith
  · intro hm1
    rw [hm1] at hact_neg
    have hpos := actSL2Z_neg_one_pos hp_pos
    unfold PosCone at hpos
    unfold NegCone at hact_neg
    linarith

/-- Integer-cone Ping-Pong lemma: no nonempty alternating word in `S` and `{W, W²}` evaluates
to `1` or `-1` in `SL₂(ℤ)`. -/
theorem pingPong_nonempty_word_ne_pmOne {l : List AltLetter} (hl : IsAlt l) (hne : l ≠ []) :
    evalSL2Z l ≠ 1 ∧ evalSL2Z l ≠ -1 := by
  have hhead_ex : ∃ a, l.head? = some a := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, rfl⟩
  have hlast_ex : ∃ b, l.getLast? = some b := ⟨l.getLast hne, List.getLast?_eq_some_getLast hne⟩
  rcases hhead_ex with ⟨a, hhead⟩
  rcases hlast_ex with ⟨b, hlast⟩
  cases a with
  | s =>
    cases b with
    | s =>
      have hpos : PosCone (1, 1) := by unfold PosCone; norm_num
      have hneg := act_evalSL2Z_s_to_s l hl hhead hlast (1, 1) hpos
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hneg
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hneg
        have hpos' := actSL2Z_neg_one_pos hpos
        unfold PosCone at hpos'; unfold NegCone at hneg; linarith
    | w1 => exact pingPong_s_to_w hl hhead (Or.inl hlast)
    | w2 => exact pingPong_s_to_w hl hhead (Or.inr hlast)
  | w1 =>
    cases b with
    | s =>
      cases l with
      | nil => exact absurd rfl hne
      | cons c t =>
        have hc : c = .w1 := by simpa using hhead
        subst hc
        have ht_ne : t ≠ [] := by intro ht; subst ht; simp at hlast
        have ht_head : t.head? = some .s := by
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons d r =>
            cases d with
            | s => rfl
            | w1 => exact False.elim hl.1
            | w2 => exact False.elim hl.1
        have ht_last : t.getLast? = some .s := by
          rw [List.getLast?_cons_of_ne_nil ht_ne] at hlast; exact hlast
        have hrot_alt : IsAlt (t ++ [.w1]) :=
          isAlt_append_of_last_s (isAlt_tail hl) ht_ne ht_last (Or.inl rfl)
        have hrot := pingPong_s_to_w hrot_alt
          (by rw [List.head?_append_of_ne_nil _ ht_ne]; exact ht_head) (by simp)
        have hconj : evalSL2Z (t ++ [.w1]) = W⁻¹ * evalSL2Z (.w1 :: t) * W := by
          rw [evalSL2Z_append]
          simp [evalSL2Z, AltLetter.toSL2Z]
        constructor
        · intro h1
          apply hrot.1
          rw [hconj, h1, mul_one, inv_mul_cancel]
        · intro hm1
          apply hrot.2
          rw [hconj, hm1, mul_neg, mul_one, neg_mul, inv_mul_cancel]
    | w1 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inl hhead) (Or.inl hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith
    | w2 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inl hhead) (Or.inr hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith
  | w2 =>
    cases b with
    | s =>
      cases l with
      | nil => exact absurd rfl hne
      | cons c t =>
        have hc : c = .w2 := by simpa using hhead
        subst hc
        have ht_ne : t ≠ [] := by intro ht; subst ht; simp at hlast
        have ht_head : t.head? = some .s := by
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons d r =>
            cases d with
            | s => rfl
            | w1 => exact False.elim hl.1
            | w2 => exact False.elim hl.1
        have ht_last : t.getLast? = some .s := by
          rw [List.getLast?_cons_of_ne_nil ht_ne] at hlast; exact hlast
        have hrot_alt : IsAlt (t ++ [.w2]) :=
          isAlt_append_of_last_s (isAlt_tail hl) ht_ne ht_last (Or.inr rfl)
        have hrot := pingPong_s_to_w hrot_alt
          (by rw [List.head?_append_of_ne_nil _ ht_ne]; exact ht_head) (by simp)
        have hconj : evalSL2Z (t ++ [.w2]) = (W ^ 2)⁻¹ * evalSL2Z (.w2 :: t) * W ^ 2 := by
          rw [evalSL2Z_append]
          simp [evalSL2Z, AltLetter.toSL2Z]
        constructor
        · intro h1
          apply hrot.1
          rw [hconj, h1, mul_one, inv_mul_cancel]
        · intro hm1
          apply hrot.2
          rw [hconj, hm1, mul_neg, mul_one, neg_mul, inv_mul_cancel]
    | w1 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inr hhead) (Or.inl hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith
    | w2 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inr hhead) (Or.inr hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith

lemma freeProdToPSL2Z_injective : Function.Injective freeProdToPSL2Z := by
  rw [injective_iff_map_eq_one]
  intro x hx
  rcases exists_alt_word x with ⟨l, hl, rfl⟩
  cases l with
  | nil => rfl
  | cons a t =>
    rw [freeProdToPSL2Z_evalCoprod, proj_eq_one_iff] at hx
    have hne := pingPong_nonempty_word_ne_pmOne hl (List.cons_ne_nil a t)
    rcases hx with h1 | hm1
    · exact absurd h1 hne.1
    · exact absurd hm1 hne.2

/-- The classical free-product decomposition `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)`. -/
def psl2ZEquivFreeProduct : PSL2Z ≃* Monoid.Coprod C2 C3 :=
  (MulEquiv.ofBijective freeProdToPSL2Z
    ⟨freeProdToPSL2Z_injective, freeProdToPSL2Z_surjective⟩).symm

@[simp]
lemma psl2ZEquivFreeProduct_symm_inl :
    psl2ZEquivFreeProduct.symm (Monoid.Coprod.inl genC2) = sBar :=
  freeProdToPSL2Z_inl_gen

@[simp]
lemma psl2ZEquivFreeProduct_symm_inr :
    psl2ZEquivFreeProduct.symm (Monoid.Coprod.inr genC3) = wBar :=
  freeProdToPSL2Z_inr_gen

@[simp]
lemma psl2ZEquivFreeProduct_sBar :
    psl2ZEquivFreeProduct sBar = Monoid.Coprod.inl genC2 := by
  apply psl2ZEquivFreeProduct.symm.injective
  rw [MulEquiv.symm_apply_apply, psl2ZEquivFreeProduct_symm_inl]

@[simp]
lemma psl2ZEquivFreeProduct_wBar :
    psl2ZEquivFreeProduct wBar = Monoid.Coprod.inr genC3 := by
  apply psl2ZEquivFreeProduct.symm.injective
  rw [MulEquiv.symm_apply_apply, psl2ZEquivFreeProduct_symm_inr]


end ExoticS4.ModularGroupPresentation

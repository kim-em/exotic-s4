/-
General `n`-strand Temperley-Lieb action `TL_n(2)` on `V^{⊗ n}` (with `dim V = 2`),
Schur-Weyl `SL₂` / `sl₂` commutation, Jones-Wenzl projectors `p_n`, Wenzl recurrence,
uniqueness, symmetric-tensor image, partial trace, and quantum trace `tr(p_n) = n + 1`.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# General `n`-strand Temperley-Lieb action `TL_n(2)` and Jones-Wenzl projectors

This pure-Mathlib module constructs the explicit `n`-strand Temperley-Lieb algebra action
`TL_n(2)` on the tensor power `V^{⊗ n} ≅ (Fin n → Bool) → k` of the 2-dimensional fundamental
representation `V = k²`, together with the Jones-Wenzl projectors `p_n` and their full suite of
algebraic, representation-theoretic, and trace properties (Paper X §4 l.1786–1806, §7.2
l.4442–4470, Prop. 7.7 l.4609–4614, Lem. 11.4 l.7031–7062).

## Main definitions and results

1. **Temperley-Lieb generators and relations (`cupCapOp`)**:
   * `permOp k n : Equiv.Perm (Fin n) →* Module.End k ((Fin n → Bool) → k)`: permutation action
     on tensor factors `(permOp σ f) b = f (b ∘ σ)`.
   * `swapOp k n i` and `cupCapOp k n i = 1 - swapOp k n i`: adjacent swap `s_i` and skew
     cup-cap generator `e_i = (v_+ ⊗ v_- - v_- ⊗ v_+)(v_+^* ⊗ v_-^* - v_-^* ⊗ v_+^*)` at loop
     value `2`.
   * `cupCapOp_sq`, `cupCapOp_braid_adj`, `cupCapOp_braid_adj'`, `cupCapOp_comm_far`: full
     `TL_n(2)` defining relations `e_i² = 2 e_i`, `e_i e_{i+1} e_i = e_i`,
     `e_{i+1} e_i e_{i+1} = e_{i+1}`, and `e_i e_j = e_j e_i` for `|i - j| ≥ 2`.
   * `tlSubalgebra k n := Algebra.adjoin k (Set.range (cupCapOp k n))` contains every
     `permOp k n σ`.

2. **Schur-Weyl `SL₂` and `sl₂` commutation**:
   * `tensorMatHom k n` and `sl2Action k n : SL₂(k) →* End_k(V^{⊗ n})`: diagonal tensor-power
     representation.
   * `lieMatOp k n`, `sl2EOp`, `sl2FOp`, `sl2HOp`: infinitesimal `sl₂` derivation action
     satisfying `[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H`.
   * `cupCapOp_comm_sl2Action`, `cupCapOp_comm_sl2E`, `cupCapOp_comm_sl2F`,
     `cupCapOp_comm_sl2H`, and `tlSubalgebra_comm_sl2Action`: every element of `TL_n(2)`
     commutes with `SL₂(k)` and `sl₂(k)`.

3. **Strand embeddings, Jones-Wenzl projectors, Wenzl recurrence, and uniqueness**:
   * `embedOp k h : End_k(V^{⊗ m}) →ₐ[k] End_k(V^{⊗ n})` (`m ≤ n`): left-strand embedding
     `T ↦ T ⊗ id`.
   * `jonesWenzl k n`: symmetrizer `(n!)⁻¹ ∑_{σ ∈ S_n} permOp k n σ` over any commutative
     `ℚ`-algebra `k`.
   * `jonesWenzl_zero`, `jonesWenzl_one`, `jonesWenzl_idempotent`,
     `cupCapOp_comp_jonesWenzl`, `jonesWenzl_comp_cupCapOp`, `jonesWenzl_absorbs_left`,
     `jonesWenzl_absorbs_right`, `jonesWenzl_comm_sl2Action`.
   * `jonesWenzl_wenzl_recurrence`: `p_{n+1} = p̃_n - (n / (n + 1)) • (p̃_n * e_{n-1} * p̃_n)`.
   * `jonesWenzl_unique_of_aug_one` and `jonesWenzl_unique`: uniqueness of `p_n` in
     `tlSubalgebra k n`.

4. **Symmetric tensors, dimension, partial trace, and quantum trace**:
   * `range_jonesWenzl_eq_sym` and `range_jonesWenzl_eq_iInter_ker`:
     `im(p_n) = Sym^n V = ⋂_i ker(e_i)`.
   * `finrank_range_jonesWenzl`: `dim_k im(p_n) = n + 1`.
   * `partialTraceLast_jonesWenzl`: `tr_{n+1}(p_{n+1}) = ((n + 2) / (n + 1)) • p_n`.
   * `trace_jonesWenzl`: `LinearMap.trace k _ (jonesWenzl k n) = n + 1`.
-/

@[expose] public section

open Finset

namespace ExoticS4.TemperleyLiebAction

/-- Extensionality for `Module.End k ((Fin n → Bool) → k)` avoiding `LinearMap.pi_ext'`. -/
theorem end_ext {k : Type*} [CommRing k] {n : ℕ}
    {S T : Module.End k ((Fin n → Bool) → k)}
    (h : ∀ (f : (Fin n → Bool) → k) (b : Fin n → Bool), S f b = T f b) : S = T :=
  LinearMap.ext fun f => funext fun b => h f b

/-! ### Section 1: Permutations, adjacent swaps, and `TL_n(2)` cup-cap generators -/

section TLAction

variable {k : Type*} [CommRing k]

/-- Left index `i` of the `i`-th adjacent pair `(i, i + 1)` in `Fin n`. -/
def adjIdx₀ {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- Right index `i + 1` of the `i`-th adjacent pair `(i, i + 1)` in `Fin n`. -/
def adjIdx₁ {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

@[simp]
theorem adjIdx₀_val {n : ℕ} (i : Fin (n - 1)) : (adjIdx₀ i).val = i.val := rfl

@[simp]
theorem adjIdx₁_val {n : ℕ} (i : Fin (n - 1)) : (adjIdx₁ i).val = i.val + 1 := rfl

theorem adjIdx₀_ne_adjIdx₁ {n : ℕ} (i : Fin (n - 1)) : adjIdx₀ i ≠ adjIdx₁ i := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

/-- The adjacent transposition `(i, i + 1)` in `Equiv.Perm (Fin n)`. -/
def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (adjIdx₀ i) (adjIdx₁ i)

@[simp]
theorem adjSwap_mul_self (n : ℕ) (i : Fin (n - 1)) : adjSwap n i * adjSwap n i = 1 :=
  Equiv.swap_mul_self _ _

@[simp]
theorem adjSwap_inv (n : ℕ) (i : Fin (n - 1)) : (adjSwap n i)⁻¹ = adjSwap n i :=
  Equiv.symm_swap _ _

theorem adjSwap_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    adjSwap n i * adjSwap n j = adjSwap n j * adjSwap n i := by
  apply Equiv.Perm.Disjoint.commute
  rw [adjSwap, adjSwap, Equiv.Perm.disjoint_iff_eq_or_eq]
  intro x
  by_cases h1 : x = adjIdx₀ i ∨ x = adjIdx₁ i
  · right
    have hx0 : x ≠ adjIdx₀ j := by
      intro hx
      rcases h1 with rfl | rfl <;> have hv := congrArg Fin.val hx <;> simp at hv <;> omega
    have hx1 : x ≠ adjIdx₁ j := by
      intro hx
      rcases h1 with rfl | rfl <;> have hv := congrArg Fin.val hx <;> simp at hv <;> omega
    exact Equiv.swap_apply_of_ne_of_ne hx0 hx1
  · left
    push Not at h1
    exact Equiv.swap_apply_of_ne_of_ne h1.left h1.right

private theorem swap_triple_eq {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    · by_cases hxc : x = c
      · subst hxc
        rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc,
            Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]

private theorem swap_triple_eq' {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap b c * Equiv.swap a b * Equiv.swap b c = Equiv.swap a c := by
  rw [Equiv.swap_comm b c, Equiv.swap_comm a b, Equiv.swap_comm a c]
  exact swap_triple_eq hbc.symm hab.symm hac.symm

private theorem adjSwap_conj_far {n i : ℕ} (hi : i + 2 < n) :
    adjSwap n ⟨i, by omega⟩ * adjSwap n ⟨i + 1, by omega⟩ * adjSwap n ⟨i, by omega⟩ =
      Equiv.swap ⟨i, by omega⟩ ⟨i + 2, by omega⟩ := by
  have h01 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h12 : (⟨i + 1, by omega⟩ : Fin n) ≠ ⟨i + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h02 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  exact swap_triple_eq h01 h12 h02

theorem adjSwap_braid {n i : ℕ} (hi : i + 2 < n) :
    adjSwap n ⟨i, by omega⟩ * adjSwap n ⟨i + 1, by omega⟩ * adjSwap n ⟨i, by omega⟩ =
      adjSwap n ⟨i + 1, by omega⟩ * adjSwap n ⟨i, by omega⟩ * adjSwap n ⟨i + 1, by omega⟩ := by
  have h01 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h12 : (⟨i + 1, by omega⟩ : Fin n) ≠ ⟨i + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h02 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  exact (swap_triple_eq h01 h12 h02).trans (swap_triple_eq' h01 h12 h02).symm

/-- Left action of `Equiv.Perm (Fin n)` on `V^{⊗ n} = (Fin n → Bool) → k` by permuting
tensor-factor indices: `(permOp k n σ f) b = f (b ∘ σ)`. -/
def permOp (k : Type*) [CommRing k] (n : ℕ) :
    Equiv.Perm (Fin n) →* Module.End k ((Fin n → Bool) → k) where
  toFun σ :=
    { toFun := fun f b => f (b ∘ σ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := end_ext fun _ _ => rfl
  map_mul' _ _ := end_ext fun _ _ => rfl

@[simp]
theorem permOp_apply (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → k) (b : Fin n → Bool) :
    permOp k n σ f b = f (b ∘ σ) := rfl

theorem permOp_single (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (b : Fin n → Bool) (r : k) :
    permOp k n σ (Pi.single b r) = Pi.single (fun j => b (σ⁻¹ j)) r := by
  ext c
  simp only [permOp_apply, Pi.single_apply]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · ext j
    have hj := congrFun h (σ⁻¹ j)
    simpa [Function.comp_apply] using hj
  · ext j
    have hj := congrFun h (σ j)
    simpa [Function.comp_apply] using hj

/-- Adjacent transposition operator `s_i` on `V^{⊗ n}` swapping strands `i` and `i + 1`. -/
def swapOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    Module.End k ((Fin n → Bool) → k) :=
  permOp k n (adjSwap n i)

@[simp]
theorem swapOp_apply (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f : (Fin n → Bool) → k) (b : Fin n → Bool) :
    swapOp k n i f b = f (b ∘ adjSwap n i) := rfl

@[simp]
theorem swapOp_mul_self (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    swapOp k n i * swapOp k n i = 1 := by
  rw [swapOp, ← map_mul, adjSwap_mul_self, map_one]

theorem swapOp_comm_far (k : Type*) [CommRing k] {n : ℕ} {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    swapOp k n i * swapOp k n j = swapOp k n j * swapOp k n i := by
  rw [swapOp, swapOp, ← map_mul, ← map_mul, adjSwap_comm_far h]

theorem swapOp_braid_adj (k : Type*) [CommRing k] {n i : ℕ} (hi : i + 2 < n) :
    swapOp k n ⟨i, by omega⟩ * swapOp k n ⟨i + 1, by omega⟩ * swapOp k n ⟨i, by omega⟩ =
      swapOp k n ⟨i + 1, by omega⟩ * swapOp k n ⟨i, by omega⟩ * swapOp k n ⟨i + 1, by omega⟩ := by
  simp only [swapOp, ← map_mul]
  rw [adjSwap_braid hi]

/-- The `i`-th Temperley-Lieb cup-cap generator `e_i` on `V^{⊗ n}` at loop value `2`, acting on
adjacent strands `(i, i + 1)` via `(v_+ ⊗ v_- - v_- ⊗ v_+)(v_+^* ⊗ v_-^* - v_-^* ⊗ v_+^*)`. -/
def cupCapOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    Module.End k ((Fin n → Bool) → k) where
  toFun f b := f b - f (b ∘ adjSwap n i)
  map_add' f g := by
    ext b
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem cupCapOp_apply (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f : (Fin n → Bool) → k) (b : Fin n → Bool) :
    cupCapOp k n i f b = f b - f (b ∘ adjSwap n i) := rfl

theorem cupCapOp_eq_one_sub_swapOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i = 1 - swapOp k n i :=
  end_ext fun _ _ => rfl

theorem swapOp_eq_one_sub_cupCapOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    swapOp k n i = 1 - cupCapOp k n i := by
  rw [cupCapOp_eq_one_sub_swapOp]
  abel

private theorem comp_adjSwap_eq_self {n : ℕ} {i : Fin (n - 1)} {b : Fin n → Bool}
    (h : b (adjIdx₀ i) = b (adjIdx₁ i)) : b ∘ adjSwap n i = b := by
  ext j
  simp only [Function.comp_apply, adjSwap]
  by_cases h0 : j = adjIdx₀ i
  · subst h0
    rw [Equiv.swap_apply_left, h]
  · by_cases h1 : j = adjIdx₁ i
    · subst h1
      rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem cupCapOp_apply_of_eq (k : Type*) [CommRing k] {n : ℕ} {i : Fin (n - 1)}
    (f : (Fin n → Bool) → k) {b : Fin n → Bool} (h : b (adjIdx₀ i) = b (adjIdx₁ i)) :
    cupCapOp k n i f b = 0 := by
  rw [cupCapOp_apply, comp_adjSwap_eq_self h, sub_self]

theorem cupCapOp_single (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (b : Fin n → Bool) :
    cupCapOp k n i (Pi.single b 1) = Pi.single b 1 - Pi.single (b ∘ adjSwap n i) 1 := by
  rw [cupCapOp_eq_one_sub_swapOp, LinearMap.sub_apply, one_apply_eq_self, swapOp,
      permOp_single, adjSwap_inv]
  rfl

theorem cupCapOp_single_of_eq (k : Type*) [CommRing k] {n : ℕ} {i : Fin (n - 1)}
    {b : Fin n → Bool} (h : b (adjIdx₀ i) = b (adjIdx₁ i)) :
    cupCapOp k n i (Pi.single b 1) = 0 := by
  rw [cupCapOp_single, comp_adjSwap_eq_self h, sub_self]

/-- First `TL_n(2)` relation: `e_i * e_i = 2 • e_i`. -/
theorem cupCapOp_mul_self (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i * cupCapOp k n i = 2 • cupCapOp k n i := by
  rw [cupCapOp_eq_one_sub_swapOp]
  have hsq : swapOp k n i * swapOp k n i = 1 := swapOp_mul_self k n i
  calc
    (1 - swapOp k n i) * (1 - swapOp k n i)
        = 1 - 2 • swapOp k n i + swapOp k n i * swapOp k n i := by
          rw [two_nsmul]; noncomm_ring
    _ = 1 - 2 • swapOp k n i + 1 := by rw [hsq]
    _ = 2 • (1 - swapOp k n i) := by rw [two_nsmul, two_nsmul]; noncomm_ring

/-- First `TL_n(2)` relation in power form: `e_i ^ 2 = 2 • e_i`. -/
theorem cupCapOp_sq (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i ^ 2 = 2 • cupCapOp k n i := by
  rw [pow_two, cupCapOp_mul_self]

/-- Far commutativity in `TL_n(2)`: `e_i * e_j = e_j * e_i` whenever `|i - j| ≥ 2`. -/
theorem cupCapOp_comm_far (k : Type*) [CommRing k] {n : ℕ} {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    cupCapOp k n i * cupCapOp k n j = cupCapOp k n j * cupCapOp k n i := by
  rw [cupCapOp_eq_one_sub_swapOp, cupCapOp_eq_one_sub_swapOp]
  have hc := swapOp_comm_far k h
  calc
    (1 - swapOp k n i) * (1 - swapOp k n j)
        = 1 - swapOp k n i - swapOp k n j + swapOp k n i * swapOp k n j := by noncomm_ring
    _ = 1 - swapOp k n i - swapOp k n j + swapOp k n j * swapOp k n i := by rw [hc]
    _ = (1 - swapOp k n j) * (1 - swapOp k n i) := by noncomm_ring

/-- The 3-strand alternator on `(i, i + 1, i + 2)` vanishes on `V^{⊗ n}` because `dim V = 2`
(pigeonhole principle on `Bool`). -/
theorem alternator_three_eq_zero (k : Type*) [CommRing k] {n i : ℕ} (hi : i + 2 < n) :
    let s₀ := swapOp k n ⟨i, by omega⟩
    let s₁ := swapOp k n ⟨i + 1, by omega⟩
    1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ = 0 := by
  intro s₀ s₁
  have hs0 : s₀ * s₀ = 1 := swapOp_mul_self k n ⟨i, by omega⟩
  have hs1 : s₁ * s₁ = 1 := swapOp_mul_self k n ⟨i + 1, by omega⟩
  have hbr : s₀ * s₁ * s₀ = s₁ * s₀ * s₁ := swapOp_braid_adj k hi
  have hfac0 : 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ =
      (1 - s₀) * (1 - s₁ + s₁ * s₀) := by noncomm_ring
  have hfac1 : 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ =
      (1 - s₁) * (1 - s₀ + s₀ * s₁) := by
    calc
      1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀
          = 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₁ * s₀ * s₁ := by rw [hbr]
      _ = (1 - s₁) * (1 - s₀ + s₀ * s₁) := by noncomm_ring
  have hfac2 : 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ =
      (1 - s₀ * s₁ * s₀) * (1 - s₀ + s₁ * s₀) := by
    have h1 : (s₀ * s₁ * s₀) * s₀ = s₀ * s₁ := by
      rw [mul_assoc (s₀ * s₁), hs0, mul_one]
    have h2 : (s₀ * s₁ * s₀) * (s₁ * s₀) = s₁ := by
      rw [hbr, mul_assoc (s₁ * s₀), ← mul_assoc s₁ s₁, hs1, one_mul, mul_assoc, hs0, mul_one]
    symm
    calc
      (1 - s₀ * s₁ * s₀) * (1 - s₀ + s₁ * s₀)
          = 1 - s₀ + s₁ * s₀ - s₀ * s₁ * s₀ + (s₀ * s₁ * s₀) * s₀ -
              (s₀ * s₁ * s₀) * (s₁ * s₀) := by noncomm_ring
      _ = 1 - s₀ + s₁ * s₀ - s₀ * s₁ * s₀ + s₀ * s₁ - s₁ := by rw [h1, h2]
      _ = 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ := by noncomm_ring
  apply end_ext
  intro f b
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  have hpig : b ⟨i, by omega⟩ = b ⟨i + 1, by omega⟩ ∨
      b ⟨i + 1, by omega⟩ = b ⟨i + 2, by omega⟩ ∨
      b ⟨i, by omega⟩ = b ⟨i + 2, by omega⟩ := by
    cases b ⟨i, by omega⟩ <;> cases b ⟨i + 1, by omega⟩ <;> cases b ⟨i + 2, by omega⟩ <;> simp
  rcases hpig with h01 | h12 | h02
  · rw [hfac0, mul_apply_eq_comp, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self,
        swapOp_apply]
    have hb : b ∘ adjSwap n ⟨i, by omega⟩ = b := comp_adjSwap_eq_self h01
    rw [hb, sub_self]
  · rw [hfac1, mul_apply_eq_comp, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self,
        swapOp_apply]
    have hb : b ∘ adjSwap n ⟨i + 1, by omega⟩ = b := comp_adjSwap_eq_self h12
    rw [hb, sub_self]
  · rw [hfac2, mul_apply_eq_comp, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self]
    have hprod : s₀ * s₁ * s₀ = permOp k n (Equiv.swap ⟨i, by omega⟩ ⟨i + 2, by omega⟩) := by
      simp only [s₀, s₁, swapOp, ← map_mul]
      rw [adjSwap_conj_far hi]
    rw [hprod, permOp_apply]
    have hb : b ∘ Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 2, by omega⟩ = b := by
      ext j
      simp only [Function.comp_apply]
      by_cases hj0 : j = ⟨i, by omega⟩
      · subst hj0; rw [Equiv.swap_apply_left, h02]
      · by_cases hj2 : j = ⟨i + 2, by omega⟩
        · subst hj2; rw [Equiv.swap_apply_right, h02]
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj2]
    rw [hb, sub_self]

/-- Second `TL_n(2)` relation: `e_i * e_{i+1} * e_i = e_i`. -/
theorem cupCapOp_braid_adj (k : Type*) [CommRing k] {n i : ℕ} (hi : i + 2 < n) :
    cupCapOp k n ⟨i, by omega⟩ * cupCapOp k n ⟨i + 1, by omega⟩ * cupCapOp k n ⟨i, by omega⟩ =
      cupCapOp k n ⟨i, by omega⟩ := by
  let s₀ := swapOp k n ⟨i, by omega⟩
  let s₁ := swapOp k n ⟨i + 1, by omega⟩
  have hs0 : s₀ * s₀ = 1 := swapOp_mul_self k n ⟨i, by omega⟩
  have halt : 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ = 0 := alternator_three_eq_zero k hi
  rw [cupCapOp_eq_one_sub_swapOp, cupCapOp_eq_one_sub_swapOp]
  change (1 - s₀) * (1 - s₁) * (1 - s₀) = 1 - s₀
  calc
    (1 - s₀) * (1 - s₁) * (1 - s₀)
        = (1 - s₀) + (1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀) + (s₀ * s₀ - 1) := by
          noncomm_ring
    _ = (1 - s₀) + 0 + (1 - 1) := by rw [halt, hs0]
    _ = 1 - s₀ := by noncomm_ring

/-- Dual second `TL_n(2)` relation: `e_{i+1} * e_i * e_{i+1} = e_{i+1}`. -/
theorem cupCapOp_braid_adj' (k : Type*) [CommRing k] {n i : ℕ} (hi : i + 2 < n) :
    cupCapOp k n ⟨i + 1, by omega⟩ * cupCapOp k n ⟨i, by omega⟩ * cupCapOp k n ⟨i + 1, by omega⟩ =
      cupCapOp k n ⟨i + 1, by omega⟩ := by
  let s₀ := swapOp k n ⟨i, by omega⟩
  let s₁ := swapOp k n ⟨i + 1, by omega⟩
  have hs1 : s₁ * s₁ = 1 := swapOp_mul_self k n ⟨i + 1, by omega⟩
  have hbr : s₀ * s₁ * s₀ = s₁ * s₀ * s₁ := swapOp_braid_adj k hi
  have halt : 1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀ = 0 := alternator_three_eq_zero k hi
  rw [cupCapOp_eq_one_sub_swapOp, cupCapOp_eq_one_sub_swapOp]
  change (1 - s₁) * (1 - s₀) * (1 - s₁) = 1 - s₁
  calc
    (1 - s₁) * (1 - s₀) * (1 - s₁)
        = (1 - s₁) + (1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₁ * s₀ * s₁) + (s₁ * s₁ - 1) := by
          noncomm_ring
    _ = (1 - s₁) + (1 - s₀ - s₁ + s₀ * s₁ + s₁ * s₀ - s₀ * s₁ * s₀) + (1 - 1) := by
          rw [← hbr, hs1]
    _ = (1 - s₁) + 0 + (1 - 1) := by rw [halt]
    _ = 1 - s₁ := by noncomm_ring

/-- The `k`-subalgebra of `End_k(V^{⊗ n})` generated by the Temperley-Lieb generators
`{cupCapOp k n i}`. -/
def tlSubalgebra (k : Type*) [CommRing k] (n : ℕ) :
    Subalgebra k (Module.End k ((Fin n → Bool) → k)) :=
  Algebra.adjoin k (Set.range (cupCapOp k n))

theorem cupCapOp_mem_tlSubalgebra (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i ∈ tlSubalgebra k n :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem swapOp_mem_tlSubalgebra (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    swapOp k n i ∈ tlSubalgebra k n := by
  rw [swapOp_eq_one_sub_cupCapOp]
  exact sub_mem (one_mem _) (cupCapOp_mem_tlSubalgebra k n i)

private theorem swap_mem_closure_adjSwap_of_lt {n : ℕ} :
    ∀ d : ℕ, ∀ (a b : Fin n), a.val + d = b.val →
      Equiv.swap a b ∈ Subgroup.closure (Set.range (adjSwap n))
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    rw [hab, Equiv.swap_self]
    exact one_mem _
  | 1, a, b, h => by
    have hi : a.val < n - 1 := by omega
    have hmem : adjSwap n ⟨a.val, hi⟩ ∈ Subgroup.closure (Set.range (adjSwap n)) :=
      Subgroup.subset_closure ⟨⟨a.val, hi⟩, rfl⟩
    have heq : adjSwap n ⟨a.val, hi⟩ = Equiv.swap a b := by
      have h0 : adjIdx₀ (n := n) ⟨a.val, hi⟩ = a := Fin.ext rfl
      have h1 : adjIdx₁ (n := n) ⟨a.val, hi⟩ = b := Fin.ext (by simp; omega)
      rw [adjSwap, h0, h1]
    rwa [heq] at hmem
  | d + 2, a, b, h => by
    let c : Fin n := ⟨b.val - 1, by omega⟩
    have hc1 : Equiv.swap a c ∈ Subgroup.closure (Set.range (adjSwap n)) :=
      swap_mem_closure_adjSwap_of_lt (d + 1) a c (by simp [c]; omega)
    have hc2 : Equiv.swap c b ∈ Subgroup.closure (Set.range (adjSwap n)) :=
      swap_mem_closure_adjSwap_of_lt 1 c b (by simp [c]; omega)
    have hac : a ≠ c := by intro h'; have := congrArg Fin.val h'; simp [c] at this; omega
    have hcb : c ≠ b := by intro h'; have := congrArg Fin.val h'; simp [c] at this; omega
    have hab : a ≠ b := by intro h'; have := congrArg Fin.val h'; omega
    rw [← swap_triple_eq' hac hcb hab]
    exact mul_mem (mul_mem hc2 hc1) hc2

/-- The adjacent transpositions generate `Equiv.Perm (Fin n)`. -/
theorem closure_adjSwap_eq_top (n : ℕ) :
    Subgroup.closure (Set.range (adjSwap n)) = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  refine Equiv.Perm.swap_induction_on σ (one_mem _) (fun f x y _ hf => ?_)
  refine mul_mem ?_ hf
  rcases le_total x.val y.val with hxy | hyx
  · exact swap_mem_closure_adjSwap_of_lt (y.val - x.val) x y (by omega)
  · rw [Equiv.swap_comm]
    exact swap_mem_closure_adjSwap_of_lt (x.val - y.val) y x (by omega)

/-- Every permutation operator `permOp k n σ` lies in the Temperley-Lieb subalgebra
`tlSubalgebra k n`. -/
theorem permOp_mem_tlSubalgebra (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOp k n σ ∈ tlSubalgebra k n := by
  have hmem : σ ∈ Subgroup.closure (Set.range (adjSwap n)) := by
    rw [closure_adjSwap_eq_top]
    trivial
  refine Subgroup.closure_induction
    (p := fun τ _ => permOp k n τ ∈ tlSubalgebra k n) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i, rfl⟩
    exact swapOp_mem_tlSubalgebra k n i
  · rw [map_one]
    exact one_mem _
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy
  · intro x _ hmemx
    have hinv : x⁻¹ = x ^ (Fintype.card (Equiv.Perm (Fin n)) - 1) := by
      have hord := pow_card_eq_one (x := x)
      have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
      calc
        x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
        _ = x⁻¹ * x ^ Fintype.card (Equiv.Perm (Fin n)) := by rw [hord]
        _ = x⁻¹ * (x * x ^ (Fintype.card (Equiv.Perm (Fin n)) - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        _ = x ^ (Fintype.card (Equiv.Perm (Fin n)) - 1) := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hinv, map_pow]
    exact pow_mem hmemx _

end TLAction

/-! ### Section 2: Schur-Weyl `SL₂` and `sl₂` commutation -/

section SchurWeyl

variable {k : Type*} [CommRing k]

/-- Canonical identification `Bool ≃ Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val ≠ 0
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

@[simp]
theorem boolToFin2_false : boolToFin2 false = 0 := rfl

@[simp]
theorem boolToFin2_true : boolToFin2 true = 1 := rfl

/-- Diagonal tensor-power action `A^{⊗ n}` of a `2 × 2` matrix `A` on `V^{⊗ n}`. -/
def tensorMatOp (k : Type*) [CommRing k] (n : ℕ) (A : Matrix (Fin 2) (Fin 2) k) :
    Module.End k ((Fin n → Bool) → k) where
  toFun f a :=
    ∑ b : Fin n → Bool, (∏ j : Fin n, A (boolToFin2 (a j)) (boolToFin2 (b j))) * f b
  map_add' f g := by
    ext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

@[simp]
theorem tensorMatOp_apply (k : Type*) [CommRing k] (n : ℕ) (A : Matrix (Fin 2) (Fin 2) k)
    (f : (Fin n → Bool) → k) (a : Fin n → Bool) :
    tensorMatOp k n A f a =
      ∑ b : Fin n → Bool, (∏ j : Fin n, A (boolToFin2 (a j)) (boolToFin2 (b j))) * f b := rfl

theorem tensorMatOp_one (k : Type*) [CommRing k] (n : ℕ) :
    tensorMatOp k n (1 : Matrix (Fin 2) (Fin 2) k) = 1 := by
  apply end_ext
  intro f a
  simp only [tensorMatOp_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hex : ∃ j : Fin n, a j ≠ b j := by
      by_contra h
      push Not at h
      exact hba (funext fun j => (h j).symm)
    rcases hex with ⟨j, hj⟩
    have hzero : ∏ i : Fin n, (1 : Matrix (Fin 2) (Fin 2) k) (boolToFin2 (a i)) (boolToFin2 (b i)) =
        0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [Matrix.one_apply_ne]
      intro heq
      exact hj (boolToFin2.injective heq)
    rw [hzero, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem tensorMatOp_mul (k : Type*) [CommRing k] (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) k) :
    tensorMatOp k n (A * B) = tensorMatOp k n A * tensorMatOp k n B := by
  apply end_ext
  intro f a
  simp only [tensorMatOp_apply, mul_apply_eq_comp]
  calc
    ∑ c : Fin n → Bool,
        (∏ j : Fin n, (A * B) (boolToFin2 (a j)) (boolToFin2 (c j))) * f c
        = ∑ c : Fin n → Bool,
            (∏ j : Fin n, ∑ x : Bool,
              A (boolToFin2 (a j)) (boolToFin2 x) * B (boolToFin2 x) (boolToFin2 (c j))) * f c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply]
          exact (Equiv.sum_comp boolToFin2 (fun y => A (boolToFin2 (a j)) y *
            B y (boolToFin2 (c j)))).symm
    _ = ∑ c : Fin n → Bool,
          (∑ b : Fin n → Bool,
            ∏ j : Fin n,
              A (boolToFin2 (a j)) (boolToFin2 (b j)) *
                B (boolToFin2 (b j)) (boolToFin2 (c j))) * f c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.prod_sum]
    _ = ∑ c : Fin n → Bool, ∑ b : Fin n → Bool,
          (∏ j : Fin n, A (boolToFin2 (a j)) (boolToFin2 (b j))) *
            ((∏ j : Fin n, B (boolToFin2 (b j)) (boolToFin2 (c j))) * f c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
    _ = ∑ b : Fin n → Bool, (∏ j : Fin n, A (boolToFin2 (a j)) (boolToFin2 (b j))) *
          ∑ c : Fin n → Bool, (∏ j : Fin n, B (boolToFin2 (b j)) (boolToFin2 (c j))) * f c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]

/-- Monoid homomorphism `M₂(k) →* End_k(V^{⊗ n})` sending `A` to `A^{⊗ n}`. -/
def tensorMatHom (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin 2) (Fin 2) k →* Module.End k ((Fin n → Bool) → k) where
  toFun := tensorMatOp k n
  map_one' := tensorMatOp_one k n
  map_mul' := tensorMatOp_mul k n

/-- Diagonal `SL₂(k)`-representation on `V^{⊗ n}`. -/
def sl2Action (k : Type*) [CommRing k] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k ((Fin n → Bool) → k) where
  toFun g := tensorMatOp k n g.val
  map_one' := tensorMatOp_one k n
  map_mul' g h := tensorMatOp_mul k n g.val h.val

/-- Every permutation operator `permOp k n σ` commutes with `A^{⊗ n}` for any `2 × 2` matrix `A`. -/
theorem permOp_comm_tensorMatOp (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin 2) (Fin 2) k) :
    permOp k n σ * tensorMatOp k n A = tensorMatOp k n A * permOp k n σ := by
  apply end_ext
  intro f a
  simp only [mul_apply_eq_comp, permOp_apply, tensorMatOp_apply]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : e.symm b = b ∘ σ := by
    ext j
    simp [e]
  rw [he]
  congr 1
  exact Equiv.prod_comp σ (fun j => A (boolToFin2 (a j)) (boolToFin2 (b j)))

/-- Every Temperley-Lieb generator `cupCapOp k n i` commutes with `A^{⊗ n}`. -/
theorem cupCapOp_comm_tensorMatOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (A : Matrix (Fin 2) (Fin 2) k) :
    cupCapOp k n i * tensorMatOp k n A = tensorMatOp k n A * cupCapOp k n i := by
  rw [cupCapOp_eq_one_sub_swapOp, sub_mul, mul_sub, one_mul, mul_one, swapOp,
      permOp_comm_tensorMatOp]

/-- Schur-Weyl `SL₂` commutation for Temperley-Lieb generators. -/
theorem cupCapOp_comm_sl2Action (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    cupCapOp k n i * sl2Action k n g = sl2Action k n g * cupCapOp k n i :=
  cupCapOp_comm_tensorMatOp k n i g.val

/-- Every element of `tlSubalgebra k n` commutes with the diagonal `SL₂(k)`-action. -/
theorem tlSubalgebra_comm_sl2Action (k : Type*) [CommRing k] (n : ℕ)
    {T : Module.End k ((Fin n → Bool) → k)} (hT : T ∈ tlSubalgebra k n)
    (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    T * sl2Action k n g = sl2Action k n g * T := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact cupCapOp_comm_sl2Action k n i g
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy =>
    rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- Action of a `2 × 2` matrix `X` on the `j`-th tensor factor of `V^{⊗ n}`:
`1 ⊗ ⋯ ⊗ X ⊗ ⋯ ⊗ 1`. -/
def factorMatOp (k : Type*) [CommRing k] (n : ℕ) (j : Fin n) (X : Matrix (Fin 2) (Fin 2) k) :
    Module.End k ((Fin n → Bool) → k) where
  toFun f a := ∑ c : Bool, X (boolToFin2 (a j)) (boolToFin2 c) * f (Function.update a j c)
  map_add' f g := by
    ext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

@[simp]
theorem factorMatOp_apply (k : Type*) [CommRing k] (n : ℕ) (j : Fin n)
    (X : Matrix (Fin 2) (Fin 2) k) (f : (Fin n → Bool) → k) (a : Fin n → Bool) :
    factorMatOp k n j X f a =
      ∑ c : Bool, X (boolToFin2 (a j)) (boolToFin2 c) * f (Function.update a j c) := rfl

theorem factorMatOp_mul_self_idx (k : Type*) [CommRing k] (n : ℕ) (j : Fin n)
    (X Y : Matrix (Fin 2) (Fin 2) k) :
    factorMatOp k n j X * factorMatOp k n j Y = factorMatOp k n j (X * Y) := by
  apply end_ext
  intro f a
  simp only [mul_apply_eq_comp, factorMatOp_apply]
  calc
    ∑ c : Bool, X (boolToFin2 (a j)) (boolToFin2 c) *
        ∑ d : Bool, Y (boolToFin2 (Function.update a j c j)) (boolToFin2 d) *
          f (Function.update (Function.update a j c) j d)
        = ∑ c : Bool, ∑ d : Bool,
            X (boolToFin2 (a j)) (boolToFin2 c) * Y (boolToFin2 c) (boolToFin2 d) *
              f (Function.update a j d) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Function.update_self, Function.update_idem, mul_assoc]
    _ = ∑ d : Bool, (∑ c : Bool, X (boolToFin2 (a j)) (boolToFin2 c) *
            Y (boolToFin2 c) (boolToFin2 d)) * f (Function.update a j d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ d : Bool, (X * Y) (boolToFin2 (a j)) (boolToFin2 d) * f (Function.update a j d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1
          rw [Matrix.mul_apply]
          exact Equiv.sum_comp boolToFin2
            (fun y => X (boolToFin2 (a j)) y * Y y (boolToFin2 d))

theorem factorMatOp_comm_ne (k : Type*) [CommRing k] {n : ℕ} {j l : Fin n} (hjl : j ≠ l)
    (X Y : Matrix (Fin 2) (Fin 2) k) :
    factorMatOp k n j X * factorMatOp k n l Y = factorMatOp k n l Y * factorMatOp k n j X := by
  apply end_ext
  intro f a
  simp only [mul_apply_eq_comp, factorMatOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Function.update_of_ne hjl.symm, Function.update_of_ne hjl, Function.update_comm hjl]
  ring

theorem factorMatOp_sub (k : Type*) [CommRing k] (n : ℕ) (j : Fin n)
    (X Y : Matrix (Fin 2) (Fin 2) k) :
    factorMatOp k n j (X - Y) = factorMatOp k n j X - factorMatOp k n j Y := by
  apply end_ext
  intro f a
  simp only [factorMatOp_apply, Matrix.sub_apply, LinearMap.sub_apply, Pi.sub_apply,
    sub_mul, Finset.sum_sub_distrib]

/-- Infinitesimal Lie algebra action of a `2 × 2` matrix `X` on `V^{⊗ n}` via the Leibniz rule
`Δ(X) = ∑_j (1 ⊗ ⋯ ⊗ X_j ⊗ ⋯ ⊗ 1)`. -/
def lieMatOp (k : Type*) [CommRing k] (n : ℕ) (X : Matrix (Fin 2) (Fin 2) k) :
    Module.End k ((Fin n → Bool) → k) :=
  ∑ j : Fin n, factorMatOp k n j X

/-- Raising operator `E` of `sl₂(k)` acting on `V^{⊗ n}`. -/
def sl2EOp (k : Type*) [CommRing k] (n : ℕ) : Module.End k ((Fin n → Bool) → k) :=
  lieMatOp k n !![0, 1; 0, 0]

/-- Lowering operator `F` of `sl₂(k)` acting on `V^{⊗ n}`. -/
def sl2FOp (k : Type*) [CommRing k] (n : ℕ) : Module.End k ((Fin n → Bool) → k) :=
  lieMatOp k n !![0, 0; 1, 0]

/-- Cartan weight operator `H` of `sl₂(k)` acting on `V^{⊗ n}`. -/
def sl2HOp (k : Type*) [CommRing k] (n : ℕ) : Module.End k ((Fin n → Bool) → k) :=
  lieMatOp k n !![1, 0; 0, -1]

theorem lieMatOp_smul (k : Type*) [CommRing k] (n : ℕ) (r : k) (X : Matrix (Fin 2) (Fin 2) k) :
    lieMatOp k n (r • X) = r • lieMatOp k n X := by
  apply end_ext
  intro f a
  simp only [lieMatOp, LinearMap.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    Finset.sum_apply, factorMatOp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem lieMatOp_neg (k : Type*) [CommRing k] (n : ℕ) (X : Matrix (Fin 2) (Fin 2) k) :
    lieMatOp k n (-X) = -lieMatOp k n X := by
  have := lieMatOp_smul k n (-1 : k) X
  simpa using this

/-- `lieMatOp k n` preserves the matrix commutator `[X, Y] = X Y - Y X`. -/
theorem lieMatOp_commutator (k : Type*) [CommRing k] (n : ℕ) (X Y : Matrix (Fin 2) (Fin 2) k) :
    lieMatOp k n X * lieMatOp k n Y - lieMatOp k n Y * lieMatOp k n X =
      lieMatOp k n (X * Y - Y * X) := by
  simp only [lieMatOp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun l j => factorMatOp k n j X * factorMatOp k n l Y)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [factorMatOp_mul_self_idx, factorMatOp_mul_self_idx, factorMatOp_sub]
  · intro l _ hlj
    rw [factorMatOp_comm_ne k hlj.symm, sub_self]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `sl₂` commutator `[H, E] = 2 • E` on `V^{⊗ n}`. -/
theorem sl2H_sl2E_commutator (k : Type*) [CommRing k] (n : ℕ) :
    sl2HOp k n * sl2EOp k n - sl2EOp k n * sl2HOp k n = 2 • sl2EOp k n := by
  rw [sl2HOp, sl2EOp, lieMatOp_commutator]
  have hmat : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 0, 0] -
      !![0, 1; 0, 0] * !![1, 0; 0, -1] = (2 : k) • !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  rw [hmat, lieMatOp_smul, two_nsmul, two_smul]

/-- `sl₂` commutator `[H, F] = -2 • F` on `V^{⊗ n}`. -/
theorem sl2H_sl2F_commutator (k : Type*) [CommRing k] (n : ℕ) :
    sl2HOp k n * sl2FOp k n - sl2FOp k n * sl2HOp k n = -(2 • sl2FOp k n) := by
  rw [sl2HOp, sl2FOp, lieMatOp_commutator]
  have hmat : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k) * !![0, 0; 1, 0] -
      !![0, 0; 1, 0] * !![1, 0; 0, -1] = -((2 : k) • !![0, 0; 1, 0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  rw [hmat, lieMatOp_neg, lieMatOp_smul, two_nsmul, two_smul]

/-- `sl₂` commutator `[E, F] = H` on `V^{⊗ n}`. -/
theorem sl2E_sl2F_commutator (k : Type*) [CommRing k] (n : ℕ) :
    sl2EOp k n * sl2FOp k n - sl2FOp k n * sl2EOp k n = sl2HOp k n := by
  rw [sl2EOp, sl2FOp, sl2HOp, lieMatOp_commutator]
  have hmat : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 0; 1, 0] -
      !![0, 0; 1, 0] * !![0, 1; 0, 0] = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat]

private theorem permOp_mul_factorMatOp (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (X : Matrix (Fin 2) (Fin 2) k) :
    permOp k n σ * factorMatOp k n j X = factorMatOp k n (σ j) X * permOp k n σ := by
  apply end_ext
  intro f a
  simp only [mul_apply_eq_comp, permOp_apply, factorMatOp_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  ext i
  simp only [Function.comp_apply, Function.update]
  by_cases hi : i = j
  · subst hi; simp
  · have hsi : σ i ≠ σ j := fun h => hi (σ.injective h)
    simp [hi, hsi]

/-- Every permutation operator commutes with the infinitesimal Lie action `lieMatOp k n X`. -/
theorem permOp_comm_lieMatOp (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin 2) (Fin 2) k) :
    permOp k n σ * lieMatOp k n X = lieMatOp k n X * permOp k n σ := by
  simp only [lieMatOp, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ j : Fin n, permOp k n σ * factorMatOp k n j X
        = ∑ j : Fin n, factorMatOp k n (σ j) X * permOp k n σ :=
          Finset.sum_congr rfl fun j _ => permOp_mul_factorMatOp k n σ j X
    _ = ∑ j : Fin n, factorMatOp k n j X * permOp k n σ :=
          Equiv.sum_comp σ (fun j => factorMatOp k n j X * permOp k n σ)

/-- Every Temperley-Lieb generator `cupCapOp k n i` commutes with `lieMatOp k n X`. -/
theorem cupCapOp_comm_lieMatOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (X : Matrix (Fin 2) (Fin 2) k) :
    cupCapOp k n i * lieMatOp k n X = lieMatOp k n X * cupCapOp k n i := by
  rw [cupCapOp_eq_one_sub_swapOp, sub_mul, mul_sub, one_mul, mul_one, swapOp,
      permOp_comm_lieMatOp]

theorem cupCapOp_comm_sl2E (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i * sl2EOp k n = sl2EOp k n * cupCapOp k n i :=
  cupCapOp_comm_lieMatOp k n i _

theorem cupCapOp_comm_sl2F (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i * sl2FOp k n = sl2FOp k n * cupCapOp k n i :=
  cupCapOp_comm_lieMatOp k n i _

theorem cupCapOp_comm_sl2H (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i * sl2HOp k n = sl2HOp k n * cupCapOp k n i :=
  cupCapOp_comm_lieMatOp k n i _

/-- Every element of `tlSubalgebra k n` commutes with `lieMatOp k n X`. -/
theorem tlSubalgebra_comm_lieMatOp (k : Type*) [CommRing k] (n : ℕ)
    {T : Module.End k ((Fin n → Bool) → k)} (hT : T ∈ tlSubalgebra k n)
    (X : Matrix (Fin 2) (Fin 2) k) :
    T * lieMatOp k n X = lieMatOp k n X * T := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact cupCapOp_comm_lieMatOp k n i X
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy =>
    rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

end SchurWeyl

/-! ### Section 3: Embedding `m`-strand operators into `n` strands (`m ≤ n`) -/

section StrandEmbed

variable {k : Type*} [CommRing k]

/-- Embed a permutation of `Fin m` into `Equiv.Perm (Fin n)` for `m ≤ n`, fixing coordinates
`j ≥ m`. -/
def embedPerm {m n : ℕ} (h : m ≤ n) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin n) where
  toFun σ :=
    { toFun := fun j => if hj : j.val < m then Fin.castLE h (σ ⟨j.val, hj⟩) else j
      invFun := fun j => if hj : j.val < m then Fin.castLE h (σ⁻¹ ⟨j.val, hj⟩) else j
      left_inv := fun j => by
        by_cases hj : j.val < m
        · simp [hj]
        · simp [hj]
      right_inv := fun j => by
        by_cases hj : j.val < m
        · simp [hj]
        · simp [hj] }
  map_one' := by
    ext j
    by_cases hj : j.val < m <;> simp
  map_mul' σ τ := by
    ext j
    by_cases hj : j.val < m
    · simp [hj]
    · simp [hj]

@[simp]
theorem embedPerm_castLE {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    embedPerm h σ (Fin.castLE h j) = Fin.castLE h (σ j) := by
  simp [embedPerm, j.isLt]

theorem embedPerm_of_ge {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin m)) {j : Fin n}
    (hj : m ≤ j.val) : embedPerm h σ j = j := by
  have hnot : ¬ j.val < m := by omega
  simp [embedPerm, hnot]

/-- Splice a prefix `a : Fin m → Bool` onto the tail (`j ≥ m`) of `b : Fin n → Bool`. -/
def spliceWord {m n : ℕ} (_h : m ≤ n) (a : Fin m → Bool) (b : Fin n → Bool) : Fin n → Bool :=
  fun j => if hj : j.val < m then a ⟨j.val, hj⟩ else b j

@[simp]
theorem spliceWord_castLE {m n : ℕ} (h : m ≤ n) (a : Fin m → Bool) (b : Fin n → Bool)
    (j : Fin m) : spliceWord h a b (Fin.castLE h j) = a j := by
  simp [spliceWord, j.isLt]

theorem spliceWord_of_ge {m n : ℕ} (h : m ≤ n) (a : Fin m → Bool) (b : Fin n → Bool)
    {j : Fin n} (hj : m ≤ j.val) : spliceWord h a b j = b j := by
  have hnot : ¬ j.val < m := by omega
  simp [spliceWord, hnot]

@[simp]
theorem spliceWord_self {m n : ℕ} (h : m ≤ n) (b : Fin n → Bool) :
    spliceWord h (fun j : Fin m => b (Fin.castLE h j)) b = b := by
  ext j
  by_cases hj : j.val < m <;> simp [spliceWord, hj]

@[simp]
theorem spliceWord_spliceWord {m n : ℕ} (h : m ≤ n) (a₁ a₂ : Fin m → Bool) (b : Fin n → Bool) :
    spliceWord h a₁ (spliceWord h a₂ b) = spliceWord h a₁ b := by
  ext j
  by_cases hj : j.val < m <;> simp [spliceWord, hj]

/-- Embed an `m`-strand operator `T` into `n` strands (`m ≤ n`) as `T ⊗ id_{V^{⊗ (n - m)}}`. -/
def embedOp (k : Type*) [CommRing k] {m n : ℕ} (h : m ≤ n) :
    Module.End k ((Fin m → Bool) → k) →ₐ[k] Module.End k ((Fin n → Bool) → k) where
  toFun T :=
    { toFun := fun f b => T (fun a => f (spliceWord h a b)) (fun j => b (Fin.castLE h j))
      map_add' := fun f g => funext fun b => by
        change T ((fun a => f (spliceWord h a b)) + (fun a => g (spliceWord h a b))) _ = _
        rw [map_add, Pi.add_apply]
        rfl
      map_smul' := fun r f => funext fun b => by
        change T (r • (fun a => f (spliceWord h a b))) _ = _
        rw [map_smul, Pi.smul_apply, RingHom.id_apply]
        rfl }
  map_one' := end_ext fun f b => by
    change f (spliceWord h (fun j => b (Fin.castLE h j)) b) = f b
    rw [spliceWord_self]
  map_mul' S T := end_ext fun f b => by
    change (S * T) (fun a => f (spliceWord h a b)) (fun j => b (Fin.castLE h j)) =
      S (fun a => T (fun a' => f (spliceWord h a' (spliceWord h a b)))
        (fun j => spliceWord h a b (Fin.castLE h j))) (fun j => b (Fin.castLE h j))
    rw [mul_apply_eq_comp]
    refine congrFun (congrArg S ?_) _
    ext a
    simp only [spliceWord_spliceWord, spliceWord_castLE]
  map_zero' := end_ext fun _ _ => rfl
  map_add' _ _ := end_ext fun _ _ => rfl
  commutes' r := end_ext fun f b => by
    change (algebraMap k (Module.End k ((Fin m → Bool) → k)) r)
        (fun a => f (spliceWord h a b)) (fun j => b (Fin.castLE h j)) =
      (algebraMap k (Module.End k ((Fin n → Bool) → k)) r) f b
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem embedOp_apply (k : Type*) [CommRing k] {m n : ℕ} (h : m ≤ n)
    (T : Module.End k ((Fin m → Bool) → k)) (f : (Fin n → Bool) → k) (b : Fin n → Bool) :
    embedOp k h T f b = T (fun a => f (spliceWord h a b)) (fun j => b (Fin.castLE h j)) := rfl

/-- Embedding `permOp k m σ` to `n` strands yields `permOp k n (embedPerm h σ)`. -/
theorem embedOp_permOp (k : Type*) [CommRing k] {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin m)) :
    embedOp k h (permOp k m σ) = permOp k n (embedPerm h σ) := by
  apply end_ext
  intro f b
  simp only [embedOp_apply, permOp_apply]
  congr 1
  ext j
  by_cases hj : j.val < m <;> simp [spliceWord, embedPerm, hj]

/-- Embedding `cupCapOp k m i` to `n` strands yields `cupCapOp k n ⟨i, _⟩`. -/
theorem embedOp_cupCapOp (k : Type*) [CommRing k] {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    embedOp k h (cupCapOp k m i) = cupCapOp k n ⟨i.val, by omega⟩ := by
  rw [cupCapOp_eq_one_sub_swapOp, cupCapOp_eq_one_sub_swapOp, map_sub, map_one, swapOp,
      embedOp_permOp, swapOp]
  congr 2
  ext j
  by_cases hj : j.val < m
  · have hj_eq : j = Fin.castLE h ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hj_eq, embedPerm_castLE]
    simp only [adjSwap]
    have h0_cast : Fin.castLE h (adjIdx₀ i) = adjIdx₀ ⟨i.val, by omega⟩ := Fin.ext rfl
    have h1_cast : Fin.castLE h (adjIdx₁ i) = adjIdx₁ ⟨i.val, by omega⟩ := Fin.ext rfl
    by_cases h0 : (⟨j.val, hj⟩ : Fin m) = adjIdx₀ i
    · rw [h0, h0_cast, Equiv.swap_apply_left, Equiv.swap_apply_left, h1_cast]
    · by_cases h1 : (⟨j.val, hj⟩ : Fin m) = adjIdx₁ i
      · rw [h1, h1_cast, Equiv.swap_apply_right, Equiv.swap_apply_right, h0_cast]
      · have h0' : Fin.castLE h ⟨j.val, hj⟩ ≠ adjIdx₀ ⟨i.val, by omega⟩ := by
          intro he
          exact h0 (Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val he))
        have h1' : Fin.castLE h ⟨j.val, hj⟩ ≠ adjIdx₁ ⟨i.val, by omega⟩ := by
          intro he
          exact h1 (Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val he))
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h0' h1']
  · rw [embedPerm_of_ge h _ (by omega)]
    have h0 : j ≠ adjIdx₀ ⟨i.val, by omega⟩ := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    have h1 : j ≠ adjIdx₁ ⟨i.val, by omega⟩ := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    rw [adjSwap, Equiv.swap_apply_of_ne_of_ne h0 h1]

end StrandEmbed

/-! ### Section 4: Jones-Wenzl projectors, Wenzl recurrence, absorption, and uniqueness -/

section JonesWenzl

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The `n`-strand Jones-Wenzl projector `p_n` on `V^{⊗ n}`, defined as the `S_n`-symmetrizer
`(n!)⁻¹ ∑_{σ ∈ S_n} permOp k n σ`. -/
def jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    Module.End k ((Fin n → Bool) → k) :=
  (algebraMap ℚ k ((n.factorial : ℚ)⁻¹)) • ∑ σ : Equiv.Perm (Fin n), permOp k n σ

private theorem ratInv_mul_nat (k : Type*) [CommRing k] [Algebra ℚ k] {m : ℕ} (hm : m ≠ 0) :
    algebraMap ℚ k ((m : ℚ)⁻¹) * (m : k) = 1 := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← map_natCast (algebraMap ℚ k), ← map_mul, inv_mul_cancel₀ hm', map_one]

/-- `p_0 = 1`. -/
@[simp]
theorem jonesWenzl_zero (k : Type*) [CommRing k] [Algebra ℚ k] :
    jonesWenzl k 0 = 1 := by
  rw [jonesWenzl, Fintype.sum_unique]
  have h1 : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  rw [h1, map_one]
  simp

/-- `p_1 = 1`. -/
@[simp]
theorem jonesWenzl_one (k : Type*) [CommRing k] [Algebra ℚ k] :
    jonesWenzl k 1 = 1 := by
  rw [jonesWenzl, Fintype.sum_unique]
  have h1 : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  rw [h1, map_one]
  simp

/-- Left absorption of permutations by `jonesWenzl k n`: `permOp σ * p_n = p_n`. -/
theorem permOp_comp_jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    permOp k n τ * jonesWenzl k n = jonesWenzl k n := by
  simp only [jonesWenzl, mul_smul_comm, Finset.mul_sum]
  congr 1
  calc
    ∑ σ : Equiv.Perm (Fin n), permOp k n τ * permOp k n σ
        = ∑ σ : Equiv.Perm (Fin n), permOp k n (τ * σ) := by
          refine Finset.sum_congr rfl fun σ _ => (map_mul _ _ _).symm
    _ = ∑ σ : Equiv.Perm (Fin n), permOp k n σ :=
          Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => permOp k n σ)

/-- Right absorption of permutations by `jonesWenzl k n`: `p_n * permOp σ = p_n`. -/
theorem jonesWenzl_comp_permOp (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    jonesWenzl k n * permOp k n τ = jonesWenzl k n := by
  simp only [jonesWenzl, smul_mul_assoc, Finset.sum_mul]
  congr 1
  calc
    ∑ σ : Equiv.Perm (Fin n), permOp k n σ * permOp k n τ
        = ∑ σ : Equiv.Perm (Fin n), permOp k n (σ * τ) := by
          refine Finset.sum_congr rfl fun σ _ => (map_mul _ _ _).symm
    _ = ∑ σ : Equiv.Perm (Fin n), permOp k n σ :=
          Equiv.sum_comp (Equiv.mulRight τ) (fun σ => permOp k n σ)

/-- Idempotence of the Jones-Wenzl projector: `p_n * p_n = p_n`. -/
theorem jonesWenzl_idempotent (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    jonesWenzl k n * jonesWenzl k n = jonesWenzl k n := by
  nth_rw 1 [jonesWenzl]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hsum : ∑ σ : Equiv.Perm (Fin n), permOp k n σ * jonesWenzl k n =
      (n.factorial : k) • jonesWenzl k n := by
    calc
      ∑ σ : Equiv.Perm (Fin n), permOp k n σ * jonesWenzl k n
          = ∑ _σ : Equiv.Perm (Fin n), jonesWenzl k n :=
            Finset.sum_congr rfl fun σ _ => permOp_comp_jonesWenzl k n σ
      _ = (Fintype.card (Equiv.Perm (Fin n))) • jonesWenzl k n := by
            rw [Finset.sum_const, Finset.card_univ]
      _ = (n.factorial : k) • jonesWenzl k n := by
            rw [Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, ratInv_mul_nat k (Nat.factorial_ne_zero n), one_smul]

/-- Left annihilation of `p_n` by every Temperley-Lieb generator: `e_i * p_n = 0`. -/
theorem cupCapOp_comp_jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (i : Fin (n - 1)) :
    cupCapOp k n i * jonesWenzl k n = 0 := by
  rw [cupCapOp_eq_one_sub_swapOp, sub_mul, one_mul, swapOp, permOp_comp_jonesWenzl, sub_self]

/-- Right annihilation of `p_n` by every Temperley-Lieb generator: `p_n * e_i = 0`. -/
theorem jonesWenzl_comp_cupCapOp (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (i : Fin (n - 1)) :
    jonesWenzl k n * cupCapOp k n i = 0 := by
  rw [cupCapOp_eq_one_sub_swapOp, mul_sub, mul_one, swapOp, jonesWenzl_comp_permOp, sub_self]

/-- `jonesWenzl k n` belongs to the Temperley-Lieb subalgebra `tlSubalgebra k n`. -/
theorem jonesWenzl_mem_tlSubalgebra (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    jonesWenzl k n ∈ tlSubalgebra k n := by
  rw [jonesWenzl]
  exact Subalgebra.smul_mem _ (sum_mem fun σ _ => permOp_mem_tlSubalgebra k n σ) _

/-- `jonesWenzl k n` commutes with the diagonal `SL₂(k)`-action. -/
theorem jonesWenzl_comm_sl2Action (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    jonesWenzl k n * sl2Action k n g = sl2Action k n g * jonesWenzl k n :=
  tlSubalgebra_comm_sl2Action k n (jonesWenzl_mem_tlSubalgebra k n) g

/-- `jonesWenzl k n` commutes with the infinitesimal `sl₂` action `lieMatOp k n X`. -/
theorem jonesWenzl_comm_lieMatOp (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (X : Matrix (Fin 2) (Fin 2) k) :
    jonesWenzl k n * lieMatOp k n X = lieMatOp k n X * jonesWenzl k n :=
  tlSubalgebra_comm_lieMatOp k n (jonesWenzl_mem_tlSubalgebra k n) X

theorem jonesWenzl_comm_sl2E (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    jonesWenzl k n * sl2EOp k n = sl2EOp k n * jonesWenzl k n :=
  jonesWenzl_comm_lieMatOp k n _

theorem jonesWenzl_comm_sl2F (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    jonesWenzl k n * sl2FOp k n = sl2FOp k n * jonesWenzl k n :=
  jonesWenzl_comm_lieMatOp k n _

theorem jonesWenzl_comm_sl2H (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    jonesWenzl k n * sl2HOp k n = sl2HOp k n * jonesWenzl k n :=
  jonesWenzl_comm_lieMatOp k n _

/-- Left absorption of smaller Jones-Wenzl projectors: `p̃_m * p_n = p_n` for `m ≤ n`. -/
theorem jonesWenzl_absorbs_left (k : Type*) [CommRing k] [Algebra ℚ k] {m n : ℕ} (h : m ≤ n) :
    embedOp k h (jonesWenzl k m) * jonesWenzl k n = jonesWenzl k n := by
  nth_rw 1 [jonesWenzl]
  rw [map_smul, map_sum, smul_mul_assoc, Finset.sum_mul]
  have hsum : ∑ σ : Equiv.Perm (Fin m), embedOp k h (permOp k m σ) * jonesWenzl k n =
      (m.factorial : k) • jonesWenzl k n := by
    calc
      ∑ σ : Equiv.Perm (Fin m), embedOp k h (permOp k m σ) * jonesWenzl k n
          = ∑ _σ : Equiv.Perm (Fin m), jonesWenzl k n := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [embedOp_permOp, permOp_comp_jonesWenzl]
      _ = (Fintype.card (Equiv.Perm (Fin m))) • jonesWenzl k n := by
            rw [Finset.sum_const, Finset.card_univ]
      _ = (m.factorial : k) • jonesWenzl k n := by
            rw [Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, ratInv_mul_nat k (Nat.factorial_ne_zero m), one_smul]

/-- Right absorption of smaller Jones-Wenzl projectors: `p_n * p̃_m = p_n` for `m ≤ n`. -/
theorem jonesWenzl_absorbs_right (k : Type*) [CommRing k] [Algebra ℚ k] {m n : ℕ} (h : m ≤ n) :
    jonesWenzl k n * embedOp k h (jonesWenzl k m) = jonesWenzl k n := by
  nth_rw 2 [jonesWenzl]
  rw [map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  have hsum : ∑ σ : Equiv.Perm (Fin m), jonesWenzl k n * embedOp k h (permOp k m σ) =
      (m.factorial : k) • jonesWenzl k n := by
    calc
      ∑ σ : Equiv.Perm (Fin m), jonesWenzl k n * embedOp k h (permOp k m σ)
          = ∑ _σ : Equiv.Perm (Fin m), jonesWenzl k n := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [embedOp_permOp, jonesWenzl_comp_permOp]
      _ = (Fintype.card (Equiv.Perm (Fin m))) • jonesWenzl k n := by
            rw [Finset.sum_const, Finset.card_univ]
      _ = (m.factorial : k) • jonesWenzl k n := by
            rw [Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, ratInv_mul_nat k (Nat.factorial_ne_zero m), one_smul]

private def restrictLastFix {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun j := ⟨(π j.castSucc).val, by
    have hne : π j.castSucc ≠ Fin.last n :=
      fun h => Fin.castSucc_ne_last j (π.injective (h.trans hπ.symm))
    have hlt := (π j.castSucc).isLt
    have hv : (π j.castSucc).val ≠ n := fun h => hne (Fin.ext h)
    omega⟩
  invFun j := ⟨((π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc).val, by
    have hπ' : (π⁻¹ : Equiv.Perm (Fin (n + 1))) (Fin.last n) = Fin.last n := by
      simpa using (congrArg (fun x => (π⁻¹ : Equiv.Perm (Fin (n + 1))) x) hπ).symm
    have hne : (π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc ≠ Fin.last n :=
      fun h => Fin.castSucc_ne_last j
        ((π⁻¹ : Equiv.Perm (Fin (n + 1))).injective (h.trans hπ'.symm))
    have hlt := ((π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc).isLt
    have hv : ((π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc).val ≠ n := fun h => hne (Fin.ext h)
    omega⟩
  left_inv j := Fin.ext (by
    have hc : (⟨(π j.castSucc).val, by
      have hne : π j.castSucc ≠ Fin.last n :=
        fun h => Fin.castSucc_ne_last j (π.injective (h.trans hπ.symm))
      have hlt := (π j.castSucc).isLt
      have hv : (π j.castSucc).val ≠ n := fun h => hne (Fin.ext h)
      omega⟩ : Fin n).castSucc = π j.castSucc := Fin.ext rfl
    change ((π⁻¹ : Equiv.Perm (Fin (n + 1))) _).val = j.val
    rw [hc]
    simp)
  right_inv j := Fin.ext (by
    have hπ' : (π⁻¹ : Equiv.Perm (Fin (n + 1))) (Fin.last n) = Fin.last n := by
      simpa using (congrArg (fun x => (π⁻¹ : Equiv.Perm (Fin (n + 1))) x) hπ).symm
    have hc : (⟨((π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc).val, by
      have hne : (π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc ≠ Fin.last n :=
        fun h => Fin.castSucc_ne_last j
          ((π⁻¹ : Equiv.Perm (Fin (n + 1))).injective (h.trans hπ'.symm))
      have hlt := ((π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc).isLt
      have hv : ((π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc).val ≠ n := fun h => hne (Fin.ext h)
      omega⟩ : Fin n).castSucc = (π⁻¹ : Equiv.Perm (Fin (n + 1))) j.castSucc := Fin.ext rfl
    change (π _).val = j.val
    rw [hc]
    simp)

private theorem embedPerm_restrictLastFix {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π (Fin.last n) = Fin.last n) :
    embedPerm (Nat.le_succ n) (restrictLastFix π hπ) = π := by
  ext x
  by_cases hx : x.val < n
  · have hx' : x = Fin.castLE (Nat.le_succ n) ⟨x.val, hx⟩ := Fin.ext rfl
    rw [hx', embedPerm_castLE]
    rfl
  · have hlt := x.isLt
    have hxl : x = Fin.last n := Fin.ext (by simp; omega)
    subst hxl
    rw [embedPerm_of_ge (Nat.le_succ n) _ (by simp), hπ]

/-- Coset decomposition `Fin (n + 1) × S_n ≃ S_{n + 1}` via `(j, σ) ↦ swap(j, last) * embed σ`. -/
private def lastCosetEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := Equiv.swap p.fst (Fin.last n) * embedPerm (Nat.le_succ n) p.snd
  invFun π :=
    (π (Fin.last n),
      restrictLastFix (Equiv.swap (π (Fin.last n)) (Fin.last n) * π) (by simp))
  left_inv := fun ⟨j, σ⟩ => by
    have hval : (Equiv.swap j (Fin.last n) * embedPerm (Nat.le_succ n) σ) (Fin.last n) = j := by
      rw [Equiv.Perm.mul_apply, embedPerm_of_ge (Nat.le_succ n) σ (by simp), Equiv.swap_apply_right]
    apply Prod.ext
    · exact hval
    · ext i
      change ((Equiv.swap ((Equiv.swap j (Fin.last n) * embedPerm (Nat.le_succ n) σ) (Fin.last n))
          (Fin.last n) * (Equiv.swap j (Fin.last n) * embedPerm (Nat.le_succ n) σ))
        i.castSucc).val = (σ i).val
      rw [hval, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hcast : embedPerm (Nat.le_succ n) σ i.castSucc = (σ i).castSucc := by
        change embedPerm (Nat.le_succ n) σ (Fin.castLE (Nat.le_succ n) i) =
          Fin.castLE (Nat.le_succ n) (σ i)
        exact embedPerm_castLE (Nat.le_succ n) σ i
      simp [hcast]
  right_inv := fun π => by
    dsimp only
    rw [embedPerm_restrictLastFix, ← mul_assoc, Equiv.swap_mul_self, one_mul]

private theorem perm_conj_swap {α : Type*} [DecidableEq α] (c : Equiv.Perm α) (a b : α) :
    c * Equiv.swap a b * c⁻¹ = Equiv.swap (c a) (c b) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = c a
  · subst hxa; simp
  · by_cases hxb : x = c b
    · subst hxb; simp
    · have h1 : c⁻¹ x ≠ a := fun h => hxa (by rw [← h]; simp)
      have h2 : c⁻¹ x ≠ b := fun h => hxb (by rw [← h]; simp)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      simp

private theorem swap_castSucc_last_eq_conj {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    let lastPrev : Fin n := ⟨n - 1, by omega⟩
    let c : Equiv.Perm (Fin (n + 1)) := embedPerm (Nat.le_succ n) (Equiv.swap i lastPrev)
    Equiv.swap i.castSucc (Fin.last n) = c * adjSwap (n + 1) ⟨n - 1, by omega⟩ * c := by
  intro lastPrev c
  have hcast_lp : Fin.castLE (Nat.le_succ n) lastPrev = adjIdx₀ ⟨n - 1, by omega⟩ :=
    Fin.ext rfl
  have hlast : Fin.last n = adjIdx₁ ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
  have hc_inv : c⁻¹ = c := by
    dsimp only [c]
    rw [← map_inv]
    congr 1
  have hconj := perm_conj_swap c (adjIdx₀ ⟨n - 1, by omega⟩) (adjIdx₁ ⟨n - 1, by omega⟩)
  rw [hc_inv] at hconj
  rw [adjSwap, hconj]
  have h1 : c (adjIdx₀ ⟨n - 1, by omega⟩) = i.castSucc := by
    rw [← hcast_lp]
    dsimp only [c]
    rw [embedPerm_castLE, Equiv.swap_apply_right]
    exact Fin.ext rfl
  have h2 : c (adjIdx₁ ⟨n - 1, by omega⟩) = Fin.last n := by
    rw [← hlast]
    exact embedPerm_of_ge (Nat.le_succ n) _ (by simp)
  rw [h1, h2]

/-- **Wenzl recurrence** for the Jones-Wenzl projectors (`n ≥ 1`):
`p_{n + 1} = p̃_n - (n / (n + 1)) • (p̃_n * e_{n - 1} * p̃_n)`. -/
theorem jonesWenzl_wenzl_recurrence (k : Type*) [CommRing k] [Algebra ℚ k]
    (n : ℕ) (hn : 1 ≤ n) :
    let p_tilde := embedOp k (Nat.le_succ n) (jonesWenzl k n)
    jonesWenzl k (n + 1) =
      p_tilde -
        (algebraMap ℚ k ((n : ℚ) / (n + 1 : ℚ))) •
          (p_tilde * cupCapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
  intro p_tilde
  have hcoset : ∑ π : Equiv.Perm (Fin (n + 1)), permOp k (n + 1) π =
      ∑ j : Fin (n + 1), permOp k (n + 1) (Equiv.swap j (Fin.last n)) *
        ∑ σ : Equiv.Perm (Fin n), embedOp k (Nat.le_succ n) (permOp k n σ) := by
    rw [← Equiv.sum_comp (lastCosetEquiv n), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lastCosetEquiv, Equiv.coe_fn_mk, map_mul, embedOp_permOp]
  have hp_tilde_sum :
      ∑ σ : Equiv.Perm (Fin n), embedOp k (Nat.le_succ n) (permOp k n σ) =
        (n.factorial : k) • p_tilde := by
    dsimp only [p_tilde]
    rw [jonesWenzl, map_smul, map_sum, smul_smul,
        mul_comm (n.factorial : k), ratInv_mul_nat k (Nat.factorial_ne_zero n), one_smul]
  have hstep1 : ((n + 1 : ℕ) : k) • jonesWenzl k (n + 1) =
      ∑ j : Fin (n + 1), permOp k (n + 1) (Equiv.swap j (Fin.last n)) * p_tilde := by
    rw [jonesWenzl, hcoset, smul_smul]
    have hcoeff : ((n + 1 : ℕ) : k) * algebraMap ℚ k (((n + 1).factorial : ℚ)⁻¹) =
        algebraMap ℚ k ((n.factorial : ℚ)⁻¹) := by
      rw [← map_natCast (algebraMap ℚ k), ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]
    rw [hcoeff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp_tilde_sum, mul_smul_comm, smul_smul, ratInv_mul_nat k (Nat.factorial_ne_zero n),
        one_smul]
  have hstep2 : ((n + 1 : ℕ) : k) • jonesWenzl k (n + 1) =
      p_tilde + (n : k) • (p_tilde * swapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
    have hmul := congrArg (fun X => p_tilde * X) hstep1
    rw [mul_smul_comm, jonesWenzl_absorbs_left k (Nat.le_succ n)] at hmul
    rw [hmul, Finset.mul_sum, Fin.sum_univ_castSucc]
    have hlast : p_tilde * (permOp k (n + 1) (Equiv.swap (Fin.last n) (Fin.last n)) * p_tilde) =
        p_tilde := by
      rw [Equiv.swap_self]
      change p_tilde * (permOp k (n + 1) 1 * p_tilde) = p_tilde
      rw [map_one, one_mul]
      dsimp only [p_tilde]
      rw [← map_mul, jonesWenzl_idempotent]
    have hrest :
        ∑ i : Fin n, p_tilde * (permOp k (n + 1) (Equiv.swap i.castSucc (Fin.last n)) * p_tilde) =
          (n : k) • (p_tilde * swapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
      calc
        ∑ i : Fin n, p_tilde * (permOp k (n + 1) (Equiv.swap i.castSucc (Fin.last n)) * p_tilde)
            = ∑ _i : Fin n, (p_tilde * swapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [swap_castSucc_last_eq_conj hn i, map_mul, map_mul]
              let σ : Equiv.Perm (Fin n) := Equiv.swap i ⟨n - 1, by omega⟩
              have hL : p_tilde * permOp k (n + 1) (embedPerm (Nat.le_succ n) σ) = p_tilde := by
                dsimp only [p_tilde]
                rw [← embedOp_permOp, ← map_mul, jonesWenzl_comp_permOp]
              have hR : permOp k (n + 1) (embedPerm (Nat.le_succ n) σ) * p_tilde = p_tilde := by
                dsimp only [p_tilde]
                rw [← embedOp_permOp, ← map_mul, permOp_comp_jonesWenzl]
              calc
                p_tilde * (permOp k (n + 1) (embedPerm (Nat.le_succ n) σ) *
                    permOp k (n + 1) (adjSwap (n + 1) ⟨n - 1, by omega⟩) *
                    permOp k (n + 1) (embedPerm (Nat.le_succ n) σ) * p_tilde)
                    = (p_tilde * permOp k (n + 1) (embedPerm (Nat.le_succ n) σ)) *
                        permOp k (n + 1) (adjSwap (n + 1) ⟨n - 1, by omega⟩) *
                        (permOp k (n + 1) (embedPerm (Nat.le_succ n) σ) * p_tilde) := by
                      noncomm_ring
                _ = p_tilde * swapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde := by
                      rw [hL, hR, swapOp]
        _ = (Fintype.card (Fin n)) • (p_tilde * swapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
              rw [Finset.sum_const, Finset.card_univ]
        _ = (n : k) • (p_tilde * swapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
              rw [Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hlast, hrest]
    exact add_comm _ _
  have hp_sq : p_tilde * p_tilde = p_tilde := by
    dsimp only [p_tilde]
    rw [← map_mul, jonesWenzl_idempotent]
  have hstep3 : ((n + 1 : ℕ) : k) • jonesWenzl k (n + 1) =
      ((n + 1 : ℕ) : k) • p_tilde -
        (n : k) • (p_tilde * cupCapOp k (n + 1) ⟨n - 1, by omega⟩ * p_tilde) := by
    rw [hstep2, swapOp_eq_one_sub_cupCapOp, mul_sub, mul_one, sub_mul, hp_sq, smul_sub]
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  have hinv := congrArg (fun X => (algebraMap ℚ k (((n + 1 : ℕ) : ℚ)⁻¹)) • X) hstep3
  rw [smul_smul, ratInv_mul_nat k (Nat.succ_ne_zero n), one_smul, smul_sub,
      smul_smul, ratInv_mul_nat k (Nat.succ_ne_zero n), one_smul, smul_smul] at hinv
  rw [hinv]
  congr 2
  rw [← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 1
  push_cast
  ring

/-! #### Augmentation and uniqueness of `jonesWenzl k n` -/

/-- Constant-`1` tensor in `V^{⊗ n}` (symmetric and annihilated by every `cupCapOp`). -/
def constOne (k : Type*) [CommRing k] (n : ℕ) : (Fin n → Bool) → k :=
  fun _ => 1

@[simp]
theorem permOp_constOne (k : Type*) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOp k n σ (constOne k n) = constOne k n := rfl

@[simp]
theorem cupCapOp_constOne (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cupCapOp k n i (constOne k n) = 0 := by
  ext b
  simp [cupCapOp, constOne]

@[simp]
theorem jonesWenzl_constOne (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    jonesWenzl k n (constOne k n) = constOne k n := by
  rw [jonesWenzl, LinearMap.smul_apply, LinearMap.sum_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin n), permOp k n σ (constOne k n) =
      (n.factorial : k) • constOne k n := by
    calc
      ∑ σ : Equiv.Perm (Fin n), permOp k n σ (constOne k n)
          = ∑ _σ : Equiv.Perm (Fin n), constOne k n :=
            Finset.sum_congr rfl fun σ _ => permOp_constOne k n σ
      _ = (Fintype.card (Equiv.Perm (Fin n))) • constOne k n := by
            rw [Finset.sum_const, Finset.card_univ]
      _ = (n.factorial : k) • constOne k n := by
            rw [Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, ratInv_mul_nat k (Nat.factorial_ne_zero n), one_smul]

private theorem mem_tlSubalgebra_constOne {k : Type*} [CommRing k] {n : ℕ}
    {T : Module.End k ((Fin n → Bool) → k)} (hT : T ∈ tlSubalgebra k n) :
    T (constOne k n) = (T (constOne k n) (fun _ => false)) • constOne k n := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    simp
  | algebraMap r =>
    ext b
    simp [Algebra.algebraMap_eq_smul_one, constOne]
  | add x y _ _ hx hy =>
    ext b
    simp only [LinearMap.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one]
    have hxb := congrFun hx b
    have hyb := congrFun hy b
    simp only [Pi.smul_apply, smul_eq_mul, constOne, mul_one] at hxb hyb
    rw [hxb, hyb]
  | mul x y _ _ hx hy =>
    rw [mul_apply_eq_comp, hy, map_smul, hx, smul_smul]
    congr 1
    simp [constOne, mul_comm]

/-- Augmentation `k`-algebra homomorphism `tlSubalgebra k n →ₐ[k] k` sending `1 ↦ 1` and
`e_i ↦ 0`, extracted via the eigenvalue on `constOne k n`. -/
def tlAug (k : Type*) [CommRing k] (n : ℕ) : tlSubalgebra k n →ₐ[k] k where
  toFun T := T.val (constOne k n) (fun _ => false)
  map_one' := rfl
  map_mul' S T := by
    change (S.val * T.val) (constOne k n) (fun _ => false) =
      S.val (constOne k n) (fun _ => false) * T.val (constOne k n) (fun _ => false)
    rw [mul_apply_eq_comp]
    nth_rw 1 [mem_tlSubalgebra_constOne T.prop]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    change (algebraMap k (Module.End k ((Fin n → Bool) → k)) r) (constOne k n) (fun _ => false) = r
    simp [Algebra.algebraMap_eq_smul_one, constOne]

theorem tlAug_apply (k : Type*) [CommRing k] (n : ℕ) (T : tlSubalgebra k n) :
    tlAug k n T = T.val (constOne k n) (fun _ => false) := rfl

@[simp]
theorem tlAug_cupCapOp (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    tlAug k n ⟨cupCapOp k n i, cupCapOp_mem_tlSubalgebra k n i⟩ = 0 := by
  simp [tlAug_apply]

@[simp]
theorem tlAug_jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    tlAug k n ⟨jonesWenzl k n, jonesWenzl_mem_tlSubalgebra k n⟩ = 1 := by
  simp [tlAug_apply, constOne]

/-- Every element `T ∈ tlSubalgebra k n` acts on `jonesWenzl k n` by its augmentation scalar. -/
theorem jonesWenzl_mul_of_mem_tlSubalgebra (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    {T : Module.End k ((Fin n → Bool) → k)} (hT : T ∈ tlSubalgebra k n) :
    jonesWenzl k n * T = tlAug k n ⟨T, hT⟩ • jonesWenzl k n := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    rw [tlAug_cupCapOp, zero_smul, jonesWenzl_comp_cupCapOp]
  | algebraMap r =>
    have haug : tlAug k n ⟨algebraMap k _ r, algebraMap_mem (tlSubalgebra k n) r⟩ = r := by
      simp [tlAug_apply, Algebra.algebraMap_eq_smul_one, constOne]
    rw [haug, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  | add x y hx hy ihx ihy =>
    have haug : tlAug k n ⟨x + y, add_mem hx hy⟩ = tlAug k n ⟨x, hx⟩ + tlAug k n ⟨y, hy⟩ := rfl
    rw [mul_add, ihx, ihy, haug, add_smul]
  | mul x y hx hy ihx ihy =>
    have haug : tlAug k n ⟨x * y, mul_mem hx hy⟩ = tlAug k n ⟨x, hx⟩ * tlAug k n ⟨y, hy⟩ :=
      map_mul (tlAug k n) ⟨x, hx⟩ ⟨y, hy⟩
    rw [← mul_assoc, ihx, smul_mul_assoc, ihy, smul_smul, haug]

/-- If `p` is killed on the left by every `e_i`, then every `T ∈ tlSubalgebra k n` multiplies `p`
on the left by its augmentation scalar `tlAug k n T`. -/
theorem mul_eq_tlAug_smul_of_cupCapOp_mul_eq_zero (k : Type*) [CommRing k] (n : ℕ)
    {p : Module.End k ((Fin n → Bool) → k)} (hp : ∀ i : Fin (n - 1), cupCapOp k n i * p = 0)
    {T : Module.End k ((Fin n → Bool) → k)} (hT : T ∈ tlSubalgebra k n) :
    T * p = tlAug k n ⟨T, hT⟩ • p := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    rw [tlAug_cupCapOp, zero_smul, hp i]
  | algebraMap r =>
    have haug : tlAug k n ⟨algebraMap k _ r, algebraMap_mem (tlSubalgebra k n) r⟩ = r := by
      simp [tlAug_apply, Algebra.algebraMap_eq_smul_one, constOne]
    rw [haug, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  | add x y hx hy ihx ihy =>
    have haug : tlAug k n ⟨x + y, add_mem hx hy⟩ = tlAug k n ⟨x, hx⟩ + tlAug k n ⟨y, hy⟩ := rfl
    rw [add_mul, ihx, ihy, haug, add_smul]
  | mul x y hx hy ihx ihy =>
    have haug : tlAug k n ⟨x * y, mul_mem hx hy⟩ = tlAug k n ⟨x, hx⟩ * tlAug k n ⟨y, hy⟩ :=
      map_mul (tlAug k n) ⟨x, hx⟩ ⟨y, hy⟩
    rw [mul_assoc, ihy, mul_smul_comm, ihx, smul_smul, haug, mul_comm]

/-- Any `p ∈ tlSubalgebra k n` annihilated on the left by all `e_i` is a scalar multiple of
`jonesWenzl k n`. -/
theorem eq_smul_jonesWenzl_of_mem_tlSubalgebra (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    {p : Module.End k ((Fin n → Bool) → k)} (hp_mem : p ∈ tlSubalgebra k n)
    (hp_ker : ∀ i : Fin (n - 1), cupCapOp k n i * p = 0) :
    p = tlAug k n ⟨p, hp_mem⟩ • jonesWenzl k n := by
  have h1 := mul_eq_tlAug_smul_of_cupCapOp_mul_eq_zero k n hp_ker (jonesWenzl_mem_tlSubalgebra k n)
  rw [tlAug_jonesWenzl, one_smul] at h1
  have h2 := jonesWenzl_mul_of_mem_tlSubalgebra k n hp_mem
  exact h1.symm.trans h2

/-- **Uniqueness of `jonesWenzl k n`** (augmentation-1 characterization, valid over any commutative
`ℚ`-algebra `k`): if `p ∈ tlSubalgebra k n` has augmentation `1` (equivalently `p = 1 + q` with
`q ∈ ker(tlAug)`) and satisfies `e_i * p = 0` for all `i`, then `p = jonesWenzl k n`. -/
theorem jonesWenzl_unique_of_aug_one (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    {p : Module.End k ((Fin n → Bool) → k)} (hp_mem : p ∈ tlSubalgebra k n)
    (hp_aug : tlAug k n ⟨p, hp_mem⟩ = 1)
    (hp_ker : ∀ i : Fin (n - 1), cupCapOp k n i * p = 0) :
    p = jonesWenzl k n := by
  rw [eq_smul_jonesWenzl_of_mem_tlSubalgebra k n hp_mem hp_ker, hp_aug, one_smul]

/-- **Uniqueness of `jonesWenzl k n`** (nonzero-idempotent characterization over an integral
domain `ℚ`-algebra `k`): any nonzero idempotent `p ∈ tlSubalgebra k n` annihilated on the left
by every `e_i` equals `jonesWenzl k n`. -/
theorem jonesWenzl_unique (k : Type*) [CommRing k] [IsDomain k] [Algebra ℚ k] (n : ℕ)
    {p : Module.End k ((Fin n → Bool) → k)} (hp_mem : p ∈ tlSubalgebra k n)
    (hp_idem : p * p = p) (hp_ne : p ≠ 0)
    (hp_ker : ∀ i : Fin (n - 1), cupCapOp k n i * p = 0) :
    p = jonesWenzl k n := by
  set c : k := tlAug k n ⟨p, hp_mem⟩
  have hpc : p = c • jonesWenzl k n := eq_smul_jonesWenzl_of_mem_tlSubalgebra k n hp_mem hp_ker
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hp_ne
    rw [hpc, hc0, zero_smul]
  have hc_idem : c * c = c := by
    have hmul : c * c = tlAug k n ⟨p * p, mul_mem hp_mem hp_mem⟩ :=
      (map_mul (tlAug k n) ⟨p, hp_mem⟩ ⟨p, hp_mem⟩).symm
    have hpp : (⟨p * p, mul_mem hp_mem hp_mem⟩ : tlSubalgebra k n) = ⟨p, hp_mem⟩ :=
      Subtype.ext hp_idem
    rw [hmul, hpp]
  have hc_one : c = 1 := mul_right_cancel₀ hc_ne (by rw [hc_idem, one_mul])
  rw [hpc, hc_one, one_smul]

end JonesWenzl

/-! ### Section 5: Symmetric tensors, dimension, partial trace, and quantum trace -/

section SymmetricAndTrace

variable {k : Type*} [CommRing k]

/-- The submodule of symmetric tensors `Sym^n V ⊆ V^{⊗ n}` fixed by all permutations `σ ∈ S_n`. -/
def symSubmodule (k : Type*) [CommRing k] (n : ℕ) : Submodule k ((Fin n → Bool) → k) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n), permOp k n σ f = f}
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  zero_mem' σ := by rw [map_zero]
  smul_mem' r f hf σ := by rw [map_smul, hf σ]

@[simp]
theorem mem_symSubmodule (k : Type*) [CommRing k] (n : ℕ) (f : (Fin n → Bool) → k) :
    f ∈ symSubmodule k n ↔ ∀ σ : Equiv.Perm (Fin n), permOp k n σ f = f := Iff.rfl

/-- Symmetric tensors coincide with the simultaneous kernel `⋂_i ker(e_i)` of all Temperley-Lieb
generators. -/
theorem symSubmodule_eq_iInter_ker (k : Type*) [CommRing k] (n : ℕ) :
    symSubmodule k n = ⨅ i : Fin (n - 1), LinearMap.ker (cupCapOp k n i) := by
  ext f
  simp only [mem_symSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hf i
    rw [cupCapOp_eq_one_sub_swapOp, LinearMap.sub_apply, one_apply_eq_self, swapOp, hf, sub_self]
  · intro hf σ
    have hmem : σ ∈ Subgroup.closure (Set.range (adjSwap n)) := by
      rw [closure_adjSwap_eq_top]
      trivial
    refine Subgroup.closure_induction
      (p := fun τ _ => permOp k n τ f = f) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      have h0 := hf i
      rw [cupCapOp_eq_one_sub_swapOp, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h0
      exact h0.symm
    · rw [map_one, one_apply_eq_self]
    · intro x y _ _ hx hy
      rw [map_mul, mul_apply_eq_comp, hy, hx]
    · intro x _ hx
      have hinv := congrArg (permOp k n x⁻¹) hx
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at hinv
      exact hinv.symm

/-- The image of `jonesWenzl k n` is precisely `symSubmodule k n`. -/
theorem range_jonesWenzl_eq_sym (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    LinearMap.range (jonesWenzl k n) = symSubmodule k n := by
  ext f
  simp only [LinearMap.mem_range, mem_symSubmodule]
  constructor
  · rintro ⟨g, rfl⟩ σ
    rw [← mul_apply_eq_comp, permOp_comp_jonesWenzl]
  · intro hf
    refine ⟨f, ?_⟩
    rw [jonesWenzl, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : ∑ σ : Equiv.Perm (Fin n), permOp k n σ f = (n.factorial : k) • f := by
      calc
        ∑ σ : Equiv.Perm (Fin n), permOp k n σ f
            = ∑ _σ : Equiv.Perm (Fin n), f := Finset.sum_congr rfl fun σ _ => hf σ
        _ = (Fintype.card (Equiv.Perm (Fin n))) • f := by
              rw [Finset.sum_const, Finset.card_univ]
        _ = (n.factorial : k) • f := by
              rw [Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, ratInv_mul_nat k (Nat.factorial_ne_zero n), one_smul]

/-- The image of `jonesWenzl k n` equals the intersection of the kernels of all `cupCapOp k n i`. -/
theorem range_jonesWenzl_eq_iInter_ker (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    LinearMap.range (jonesWenzl k n) = ⨅ i : Fin (n - 1), LinearMap.ker (cupCapOp k n i) := by
  rw [range_jonesWenzl_eq_sym, symSubmodule_eq_iInter_ker]

/-- Hamming weight of a binary word `b : Fin n → Bool` (number of `true` entries). -/
def wordWeight {n : ℕ} (b : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun j : Fin n => b j = true).card,
    Nat.lt_succ_of_le (by
      calc (Finset.univ.filter fun j : Fin n => b j = true).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n)⟩

/-- Canonical word of length `n` and weight `r`: `true` on the first `r` positions, `false`
thereafter. -/
def canonicalWord (n : ℕ) (r : Fin (n + 1)) : Fin n → Bool :=
  fun j => decide (j.val < r.val)

@[simp]
theorem wordWeight_comp_perm {n : ℕ} (b : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    wordWeight (b ∘ σ) = wordWeight b := by
  apply Fin.ext
  simp only [wordWeight]
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ⁻¹ j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

@[simp]
theorem wordWeight_canonicalWord (n : ℕ) (r : Fin (n + 1)) :
    wordWeight (canonicalWord n r) = r := by
  apply Fin.ext
  simp only [wordWeight, canonicalWord, decide_eq_true_eq]
  have hbij : (Finset.univ.filter fun j : Fin n => j.val < r.val).card =
      (Finset.range r.val).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
  rw [hbij, Finset.card_range]

private theorem card_filter_true_add_false {n : ℕ} (b : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n => b j = true).card +
      (Finset.univ.filter fun j : Fin n => b j = false).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => b j = true)
      (Finset.univ.filter fun j : Fin n => b j = false) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rw [hj1] at hj2
    exact Bool.noConfusion hj2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun j : Fin n => b j = true) ∪
      (Finset.univ.filter fun j : Fin n => b j = false) = Finset.univ := by
    ext j
    cases b j <;> simp
  rw [hunion, Finset.card_fin]

private theorem exists_perm_of_wordWeight_eq {n : ℕ} {b₁ b₂ : Fin n → Bool}
    (h : wordWeight b₁ = wordWeight b₂) :
    ∃ σ : Equiv.Perm (Fin n), b₁ ∘ σ = b₂ := by
  have htrue : (Finset.univ.filter fun j : Fin n => b₁ j = true).card =
      (Finset.univ.filter fun j : Fin n => b₂ j = true).card := congrArg Fin.val h
  have hfalse : (Finset.univ.filter fun j : Fin n => b₁ j = false).card =
      (Finset.univ.filter fun j : Fin n => b₂ j = false).card := by
    have h1 := card_filter_true_add_false b₁
    have h2 := card_filter_true_add_false b₂
    omega
  have hcT : Fintype.card {j : Fin n // b₂ j = true} =
      Fintype.card {j : Fin n // b₁ j = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, htrue]
  have hcF : Fintype.card {j : Fin n // b₂ j = false} =
      Fintype.card {j : Fin n // b₁ j = false} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hfalse]
  let eT : {j : Fin n // b₂ j = true} ≃ {j : Fin n // b₁ j = true} :=
    Fintype.equivOfCardEq hcT
  let eF : {j : Fin n // b₂ j = false} ≃ {j : Fin n // b₁ j = false} :=
    Fintype.equivOfCardEq hcF
  let split₂ : Fin n ≃ {j : Fin n // b₂ j = true} ⊕ {j : Fin n // b₂ j = false} :=
    { toFun := fun j => if hj : b₂ j = true then Sum.inl ⟨j, hj⟩
        else Sum.inr ⟨j, Bool.eq_false_iff.mpr hj⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun j => by by_cases hj : b₂ j = true <;> simp [hj]
      right_inv := fun s => by
        rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
        · simp [hj]
        · have hj' : ¬ b₂ j = true := by simp [hj]
          simp [hj'] }
  let split₁ : Fin n ≃ {j : Fin n // b₁ j = true} ⊕ {j : Fin n // b₁ j = false} :=
    { toFun := fun j => if hj : b₁ j = true then Sum.inl ⟨j, hj⟩
        else Sum.inr ⟨j, Bool.eq_false_iff.mpr hj⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun j => by by_cases hj : b₁ j = true <;> simp [hj]
      right_inv := fun s => by
        rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
        · simp [hj]
        · have hj' : ¬ b₁ j = true := by simp [hj]
          simp [hj'] }
  refine ⟨split₂.trans ((Equiv.sumCongr eT eF).trans split₁.symm), ?_⟩
  ext j
  simp only [Function.comp_apply, Equiv.trans_apply]
  by_cases hj : b₂ j = true
  · simp [split₂, split₁, hj, (eT ⟨j, hj⟩).prop]
  · have hjf : b₂ j = false := Bool.eq_false_iff.mpr hj
    simp [split₂, split₁, hj, (eF ⟨j, hjf⟩).prop]

/-- Explicit `k`-linear isomorphism `symSubmodule k n ≃ₗ[k] (Fin (n + 1) → k)` indexing symmetric
tensors by Hamming weight `0, 1, …, n`. -/
noncomputable def symSubmoduleEquiv (k : Type*) [CommRing k] (n : ℕ) :
    symSubmodule k n ≃ₗ[k] (Fin (n + 1) → k) where
  toFun f r := f.val (canonicalWord n r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun b => g (wordWeight b), fun σ => by
      ext b
      simp⟩
  left_inv f := by
    apply Subtype.ext
    ext b
    dsimp only
    obtain ⟨σ, hσ⟩ := exists_perm_of_wordWeight_eq
      (b₁ := canonicalWord n (wordWeight b)) (b₂ := b) (wordWeight_canonicalWord n _)
    have hinv2 := congrFun (f.prop σ⁻¹) b
    simp only [permOp_apply] at hinv2
    have hσ' : (fun j => b (σ⁻¹ j)) = canonicalWord n (wordWeight b) := by
      ext j
      have hj := congrFun hσ (σ⁻¹ j)
      simpa [Function.comp_apply] using hj.symm
    change f.val (canonicalWord n (wordWeight b)) = f.val b
    rw [← hσ']
    exact hinv2
  right_inv g := by
    ext r
    simp

/-- Explicit `k`-linear isomorphism `LinearMap.range (jonesWenzl k n) ≃ₗ[k] (Fin (n + 1) → k)`. -/
noncomputable def rangeJonesWenzlEquiv (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    LinearMap.range (jonesWenzl k n) ≃ₗ[k] (Fin (n + 1) → k) :=
  (LinearEquiv.ofEq _ _ (range_jonesWenzl_eq_sym k n)).trans (symSubmoduleEquiv k n)

/-- Dimension of `Sym^n V`: `Module.finrank k (symSubmodule k n) = n + 1`. -/
theorem finrank_symSubmodule (k : Type*) [CommRing k] [StrongRankCondition k] (n : ℕ) :
    Module.finrank k (symSubmodule k n) = n + 1 := by
  rw [(symSubmoduleEquiv k n).finrank_eq, Module.finrank_fin_fun]

/-- Dimension of the image of the `n`-strand Jones-Wenzl projector:
`Module.finrank k (LinearMap.range (jonesWenzl k n)) = n + 1`. -/
theorem finrank_range_jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] [StrongRankCondition k]
    (n : ℕ) :
    Module.finrank k (LinearMap.range (jonesWenzl k n)) = n + 1 := by
  rw [(rangeJonesWenzlEquiv k n).finrank_eq, Module.finrank_fin_fun]

/-! #### Partial trace on the last strand and full trace `tr(p_n) = n + 1` -/

/-- Tensor product `f ⊗ δ_c` of `f : (Fin n → Bool) → k` with the basis vector `δ_c` on the last
strand of `V^{⊗ (n + 1)}`. -/
def tensorLastSingle (k : Type*) [CommRing k] {n : ℕ} (f : (Fin n → Bool) → k) (c : Bool) :
    (Fin (n + 1) → Bool) → k :=
  fun a => if a (Fin.last n) = c then f (a ∘ Fin.castSucc) else 0

/-- Partial trace of an `(n + 1)`-strand operator on the last strand, yielding an `n`-strand
operator. -/
def partialTraceLast (k : Type*) [CommRing k] (n : ℕ) :
    Module.End k ((Fin (n + 1) → Bool) → k) →ₗ[k] Module.End k ((Fin n → Bool) → k) where
  toFun T :=
    { toFun := fun f b => ∑ c : Bool, T (tensorLastSingle k f c) (Fin.snoc b c)
      map_add' := fun f g => funext fun b => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hadd : tensorLastSingle k (f + g) c =
            tensorLastSingle k f c + tensorLastSingle k g c := by
          ext a
          by_cases h : a (Fin.last n) = c <;> simp [tensorLastSingle, h]
        rw [hadd, map_add, Pi.add_apply]
      map_smul' := fun r f => funext fun b => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsmul : tensorLastSingle k (r • f) c = r • tensorLastSingle k f c := by
          ext a
          by_cases h : a (Fin.last n) = c <;> simp [tensorLastSingle, h]
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul] }
  map_add' _ _ := end_ext fun _ _ => by
    simp [Finset.sum_add_distrib]
  map_smul' _ _ := end_ext fun _ _ => by
    simp
    ring

@[simp]
theorem partialTraceLast_apply (k : Type*) [CommRing k] (n : ℕ)
    (T : Module.End k ((Fin (n + 1) → Bool) → k)) (f : (Fin n → Bool) → k) (b : Fin n → Bool) :
    partialTraceLast k n T f b = ∑ c : Bool, T (tensorLastSingle k f c) (Fin.snoc b c) := rfl

private theorem spliceWord_snoc {n : ℕ} (a b : Fin n → Bool) (c : Bool) :
    spliceWord (Nat.le_succ n) a (Fin.snoc b c) = Fin.snoc a c := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [spliceWord]
  · intro i
    simp [spliceWord, i.isLt]

private theorem embedOp_tensorLastSingle (k : Type*) [CommRing k] {n : ℕ}
    (R : Module.End k ((Fin n → Bool) → k)) (f : (Fin n → Bool) → k) (c : Bool) :
    embedOp k (Nat.le_succ n) R (tensorLastSingle k f c) = tensorLastSingle k (R f) c := by
  ext a
  simp only [embedOp_apply, tensorLastSingle]
  have hcast : (fun j : Fin n => a (Fin.castLE (Nat.le_succ n) j)) = a ∘ Fin.castSucc := rfl
  rw [hcast]
  by_cases ha : a (Fin.last n) = c
  · simp only [ha, ite_true]
    have hfun : (fun x : Fin n → Bool =>
        if spliceWord (Nat.le_succ n) x a (Fin.last n) = c then
          f (spliceWord (Nat.le_succ n) x a ∘ Fin.castSucc)
        else 0) = f := by
      ext x
      have hlast : spliceWord (Nat.le_succ n) x a (Fin.last n) = a (Fin.last n) :=
        spliceWord_of_ge (Nat.le_succ n) x a (le_refl n)
      have hpre : spliceWord (Nat.le_succ n) x a ∘ Fin.castSucc = x := by
        ext j
        change spliceWord (Nat.le_succ n) x a (Fin.castLE (Nat.le_succ n) j) = x j
        exact spliceWord_castLE (Nat.le_succ n) x a j
      simp [hlast, ha, hpre]
    rw [hfun]
  · simp only [ha, ite_false]
    have hfun : (fun x : Fin n → Bool =>
        if spliceWord (Nat.le_succ n) x a (Fin.last n) = c then
          f (spliceWord (Nat.le_succ n) x a ∘ Fin.castSucc)
        else 0) = 0 := by
      ext x
      have hlast : spliceWord (Nat.le_succ n) x a (Fin.last n) = a (Fin.last n) :=
        spliceWord_of_ge (Nat.le_succ n) x a (le_refl n)
      rw [hlast]
      simp [ha]
    rw [hfun, map_zero, Pi.zero_apply]

/-- Right bimodule property of partial trace: `tr_{n+1}(T * R̃) = tr_{n+1}(T) * R`. -/
theorem partialTraceLast_mul_embedOp (k : Type*) [CommRing k] (n : ℕ)
    (T : Module.End k ((Fin (n + 1) → Bool) → k))
    (R : Module.End k ((Fin n → Bool) → k)) :
    partialTraceLast k n (T * embedOp k (Nat.le_succ n) R) = partialTraceLast k n T * R := by
  apply end_ext
  intro f b
  simp only [partialTraceLast_apply, mul_apply_eq_comp, embedOp_tensorLastSingle]

/-- Left bimodule property of partial trace: `tr_{n+1}(S̃ * T) = S * tr_{n+1}(T)`. -/
theorem partialTraceLast_embedOp_mul (k : Type*) [CommRing k] (n : ℕ)
    (S : Module.End k ((Fin n → Bool) → k))
    (T : Module.End k ((Fin (n + 1) → Bool) → k)) :
    partialTraceLast k n (embedOp k (Nat.le_succ n) S * T) = S * partialTraceLast k n T := by
  apply end_ext
  intro f b
  simp only [partialTraceLast_apply, mul_apply_eq_comp, embedOp_apply]
  have hsum : ∑ c : Bool,
      S (fun a => T (tensorLastSingle k f c) (spliceWord (Nat.le_succ n) a (Fin.snoc b c)))
        (fun j : Fin n => (Fin.snoc b c : Fin (n + 1) → Bool) (Fin.castLE (Nat.le_succ n) j)) =
      ∑ c : Bool, S (fun a => T (tensorLastSingle k f c) (Fin.snoc a c)) b := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [spliceWord_snoc]
    refine congrArg (S (fun a => T (tensorLastSingle k f c) (Fin.snoc a c))) ?_
    ext j
    change (Fin.snoc b c : Fin (n + 1) → Bool) j.castSucc = b j
    rw [Fin.snoc_castSucc]
  rw [hsum, ← Finset.sum_apply, ← map_sum]
  refine congrFun (congrArg S ?_) b
  ext a
  simp

/-- Two-sided bimodule property of partial trace: `tr_{n+1}(S̃ * T * R̃) = S * tr_{n+1}(T) * R`. -/
theorem partialTraceLast_embedOp_mul_embedOp (k : Type*) [CommRing k] (n : ℕ)
    (S R : Module.End k ((Fin n → Bool) → k))
    (T : Module.End k ((Fin (n + 1) → Bool) → k)) :
    partialTraceLast k n (embedOp k (Nat.le_succ n) S * T * embedOp k (Nat.le_succ n) R) =
      S * partialTraceLast k n T * R := by
  rw [mul_assoc, partialTraceLast_embedOp_mul, partialTraceLast_mul_embedOp, mul_assoc]

/-- Partial trace of the identity on `n + 1` strands equals `2 • 1` (loop value `2`). -/
@[simp]
theorem partialTraceLast_one (k : Type*) [CommRing k] (n : ℕ) :
    partialTraceLast k n 1 = 2 • 1 := by
  apply end_ext
  intro f b
  simp only [partialTraceLast_apply, one_apply_eq_self, LinearMap.smul_apply, Pi.smul_apply,
    tensorLastSingle, Fin.snoc_last, ite_true]
  have hpre : ∀ c : Bool, Fin.snoc b c ∘ Fin.castSucc = b := fun c => by ext j; simp
  simp only [hpre, Fintype.sum_bool, two_nsmul]

/-- Partial trace of an embedded operator `S̃ = S ⊗ id_V` equals `2 • S`. -/
theorem partialTraceLast_embedOp (k : Type*) [CommRing k] (n : ℕ)
    (S : Module.End k ((Fin n → Bool) → k)) :
    partialTraceLast k n (embedOp k (Nat.le_succ n) S) = 2 • S := by
  rw [← mul_one (embedOp k (Nat.le_succ n) S), partialTraceLast_embedOp_mul,
      partialTraceLast_one, mul_smul_comm, mul_one]

/-- Partial trace of the last adjacent swap `s_{n-1}` equals `1`. -/
theorem partialTraceLast_swapOp_last (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    partialTraceLast k n (swapOp k (n + 1) ⟨n - 1, by omega⟩) = 1 := by
  apply end_ext
  intro f b
  simp only [partialTraceLast_apply, swapOp_apply, tensorLastSingle, one_apply_eq_self]
  have h0 : adjIdx₀ (n := n + 1) ⟨n - 1, by omega⟩ = (⟨n - 1, by omega⟩ : Fin n).castSucc :=
    Fin.ext rfl
  have h1 : adjIdx₁ (n := n + 1) ⟨n - 1, by omega⟩ = Fin.last n :=
    Fin.ext (by simp; omega)
  have hlast : ∀ c : Bool,
      (Fin.snoc b c ∘ adjSwap (n + 1) ⟨n - 1, by omega⟩) (Fin.last n) = b ⟨n - 1, by omega⟩ := by
    intro c
    simp only [Function.comp_apply, adjSwap, h0, h1, Equiv.swap_apply_right, Fin.snoc_castSucc]
  have hpre : (Fin.snoc b (b ⟨n - 1, by omega⟩) ∘ adjSwap (n + 1) ⟨n - 1, by omega⟩) ∘
      Fin.castSucc = b := by
    ext j
    simp only [Function.comp_apply, adjSwap, h0, h1]
    by_cases hj : j = ⟨n - 1, by omega⟩
    · subst hj
      rw [Equiv.swap_apply_left, Fin.snoc_last]
    · have hj0 : j.castSucc ≠ (⟨n - 1, by omega⟩ : Fin n).castSucc :=
        fun h => hj (Fin.castSucc_injective n h)
      have hj1 : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1, Fin.snoc_castSucc]
  simp only [hlast]
  rw [Finset.sum_eq_single (b ⟨n - 1, by omega⟩)]
  · simp [hpre]
  · intro c _ hc
    simp [Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Partial trace of the last cup-cap generator `e_{n-1}` equals `1` (zig-zag straightening). -/
theorem partialTraceLast_cupCapOp_last (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    partialTraceLast k n (cupCapOp k (n + 1) ⟨n - 1, by omega⟩) = 1 := by
  rw [cupCapOp_eq_one_sub_swapOp, map_sub, partialTraceLast_one, partialTraceLast_swapOp_last k hn,
      two_nsmul, add_sub_cancel_right]

/-- **Partial trace identity** for Jones-Wenzl projectors:
`tr_{n+1}(p_{n+1}) = ((n + 2) / (n + 1)) • p_n`. -/
theorem partialTraceLast_jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    partialTraceLast k n (jonesWenzl k (n + 1)) =
      (algebraMap ℚ k (((n + 2 : ℚ) / (n + 1 : ℚ)))) • jonesWenzl k n := by
  cases n with
  | zero =>
    rw [jonesWenzl_one, jonesWenzl_zero, partialTraceLast_one]
    have hq : ((0 : ℕ) + 2 : ℚ) / ((0 : ℕ) + 1 : ℚ) = 2 := by norm_num
    rw [hq, map_ofNat, two_nsmul, two_smul]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [jonesWenzl_wenzl_recurrence k (m + 1) hn, map_sub, map_smul,
        partialTraceLast_embedOp, partialTraceLast_embedOp_mul_embedOp,
        partialTraceLast_cupCapOp_last k hn, mul_one, jonesWenzl_idempotent]
    have htwo : (2 : ℕ) • jonesWenzl k (m + 1) = (algebraMap ℚ k 2) • jonesWenzl k (m + 1) := by
      rw [map_ofNat, two_nsmul, two_smul]
    rw [htwo, ← sub_smul, ← map_sub]
    congr 2
    have hne : ((m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

/-- The linear trace of `T : End_k((Fin n → Bool) → k)` equals the sum of its diagonal matrix
entries `∑ b, T (Pi.single b 1) b`. -/
theorem trace_eq_sum_diag (k : Type*) [CommRing k] (n : ℕ)
    (T : Module.End k ((Fin n → Bool) → k)) :
    LinearMap.trace k ((Fin n → Bool) → k) T = ∑ b : Fin n → Bool, T (Pi.single b 1) b := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n → Bool)) T, Matrix.trace]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

/-- Full trace factors through the partial trace on the last strand:
`tr(tr_{n+1}(T)) = tr(T)`. -/
theorem trace_partialTraceLast (k : Type*) [CommRing k] (n : ℕ)
    (T : Module.End k ((Fin (n + 1) → Bool) → k)) :
    LinearMap.trace k ((Fin n → Bool) → k) (partialTraceLast k n T) =
      LinearMap.trace k ((Fin (n + 1) → Bool) → k) T := by
  rw [trace_eq_sum_diag, trace_eq_sum_diag]
  simp only [partialTraceLast_apply]
  have hsingle : ∀ (b : Fin n → Bool) (c : Bool),
      tensorLastSingle k (Pi.single b (1 : k)) c = Pi.single (Fin.snoc b c) (1 : k) := by
    intro b c
    ext a
    simp only [tensorLastSingle, Pi.single_apply]
    by_cases ha : a (Fin.last n) = c
    · simp only [ha, ite_true]
      congr 1
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · ext j
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.snoc_last, ha]
        · intro i
          rw [Fin.snoc_castSucc]
          exact congrFun h i
      · ext i
        rw [h]
        simp
    · have hne : a ≠ Fin.snoc b c := by
        intro heq
        apply ha
        rw [heq, Fin.snoc_last]
      simp [ha, hne]
  simp only [hsingle]
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.fst p.snd
      invFun := fun a => (a ∘ Fin.castSucc, a (Fin.last n))
      left_inv := fun ⟨b, c⟩ => by
        apply Prod.ext
        · ext i; simp
        · simp
      right_inv := fun a => by
        ext j
        refine Fin.lastCases ?_ ?_ j <;> simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e (fun a => T (Pi.single a 1) a)]
  rfl

/-- **Quantum trace at `q = 1`**: `LinearMap.trace k _ (jonesWenzl k n) = n + 1`. -/
theorem trace_jonesWenzl (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    LinearMap.trace k ((Fin n → Bool) → k) (jonesWenzl k n) = (n + 1 : k) := by
  induction n with
  | zero =>
    rw [jonesWenzl_zero, trace_eq_sum_diag]
    simp [Pi.single_eq_same]
  | succ m ih =>
    rw [← trace_partialTraceLast, partialTraceLast_jonesWenzl, map_smul, ih, smul_eq_mul]
    rw [← map_natCast (algebraMap ℚ k), ← map_one (algebraMap ℚ k), ← map_add, ← map_mul]
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hq : ((m + 2 : ℚ) / (m + 1 : ℚ)) * ((m : ℚ) + 1) = (m : ℚ) + 2 := by
      field_simp [hne]
    rw [hq, map_add, map_natCast, map_ofNat]
    push_cast
    ring

end SymmetricAndTrace

end ExoticS4.TemperleyLiebAction

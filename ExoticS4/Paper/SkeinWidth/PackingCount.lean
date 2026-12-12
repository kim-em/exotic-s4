/-
Paper F, Corollary 7.2: counting consequences of the packing bound.
-/
module

public import ExoticS4.Paper.SkeinWidth.PackingAsymptotics
public import ExoticS4.Paper.SkeinWidth.PackingTensors

/-!
# Counting consequences of the packing bound (F l.≈4374-4396, 4421-4430)

Corollary F:7.2 (F l.≈4374) proves the packing bound
`D_W(⌊C' A⌋) ≥ #{I ⊆ {1, …, r} : ∑_{i ∈ I} Aᵢ ≤ A}` for `r` disjoint copies of a piece `B` in
`W`, `Aᵢ` the area of the surface in copy `i` (formalized as `card_filter_sum_le_finrank`), and
draws two consequences from it. This file derives both from the packing bound, taken as a
hypothesis on a function `D : ℕ → ℝ`.

**Bounded number of copies** (F l.≈4386-4387). "The number of copies with individual area at
most `A` is bounded in terms of `A` and `W`." The empty set and the singletons `{i}` with
`Aᵢ ≤ A` are counted by the packing bound, so `#{i : Aᵢ ≤ A} + 1 ≤ D_W(n)`, `n = ⌊C' A⌋`.
Theorem F:7.1 (F l.≈4283-4285) gives `log (1 + D_W(n)) ≤ C n² log (2 + n)` for `n > 0` and
`D_W(0) ≤ 1` (the width-zero subspace is spanned by the vacuum). In both cases
`#{i : Aᵢ ≤ A} + 1 ≤ exp (C n² log (2 + n))`.

* `card_filter_add_one_le_card_filter_sum`: for `A ≥ 0`,
  `#{i : Aᵢ ≤ A} + 1 ≤ #{I : ∑_{i ∈ I} Aᵢ ≤ A}`.
* `card_filter_add_one_le_finrank`: the same with the subset tensor count of
  `card_filter_sum_le_finrank` on the right.
* `card_filter_add_one_le_exp`: the bound `#{i : Aᵢ ≤ A} + 1 ≤ exp (C n² log (2 + n))`.

**Iteration** (F l.≈4421-4430). If `W = B` contains `b > 1` disjoint copies of itself whose
embeddings have two-dimensional Jacobians at most `L > 1`, iterating `k` times gives `b ^ k`
copies of area at most `A₀ L ^ k` each, hence of total area at most `A₀ (b L) ^ k`. At this area
all `2 ^ (b ^ k)` subsets are counted, and the limsup bound of `le_limsup_log_log_div_log`
follows.

* `card_filter_sum_le_card_mul`: if `Aᵢ ≤ c` for all `i` and `c ≥ 0`, every subset is counted at
  area `r c`, so the count is `2 ^ r`.
* `le_limsup_log_log_div_log_of_packing`: from the packing bound for the iterated copies,
  `limsup_{n → ∞} log log (2 + D(n)) / log n ≥ log b / log (b L)`.

**Remarks on the statement.** The paper bounds the total area of the iterated copies; we assume
the bound `A₀ L ^ k` on each copy, which is what the Jacobian bound gives and implies the total
bound. No lower bound on the individual areas is needed, only `A₀ ≥ 0`. The constant `C'` is
assumed nonnegative, so that `⌊C' A₀ (b L) ^ k⌋ ≤ C' A₀ (b L) ^ k`.

**Scope.** The width dimensions `D_W`, Theorem F:7.1, the excision argument behind the packing
bound, and the Jacobian bound for iterated embeddings are not formalized; they enter as the
hypotheses on `D` and on the areas.
-/

@[expose] public section

namespace ExoticS4.SkeinWidth

open Finset Real
open scoped TensorProduct

section Copies

variable {ι : Type*} [Fintype ι]

/-- For `a ≥ 0`, the empty set and the singletons `{i}` with `Aᵢ ≤ a` are among the subsets of
total area at most `a`, so `#{i : Aᵢ ≤ a} + 1 ≤ #{I : ∑_{i ∈ I} Aᵢ ≤ a}` (F l.≈4386-4387). -/
theorem card_filter_add_one_le_card_filter_sum (A : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    #{i | A i ≤ a} + 1 ≤ #{I : Finset ι | ∑ i ∈ I, A i ≤ a} := by
  classical
  have hnot : (∅ : Finset ι) ∉ ({i | A i ≤ a} : Finset ι).map ⟨singleton, singleton_injective⟩ :=
    by simp [eq_comm]
  rw [← card_map ⟨singleton, singleton_injective⟩, ← card_insert_of_notMem hnot]
  refine card_le_card fun I hI ↦ ?_
  simp only [mem_insert, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hI ⊢
  rcases hI with rfl | ⟨i, hi, rfl⟩
  · simpa using ha
  · simpa using hi

/-- **Bounded number of copies, dimension form** (F l.≈4386-4387, 4411-4420). Under the
hypotheses of the packing bound `card_filter_sum_le_finrank`, for `a ≥ 0` the copies of area at
most `a` satisfy `#{i : Aᵢ ≤ a} + 1 ≤ dim S`. -/
theorem card_filter_add_one_le_finrank [DecidableEq ι] {k U : Type*} {V : ι → Type*} [Field k]
    [AddCommGroup U] [Module k U] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {W : Type*}
    [AddCommGroup W] [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i]) (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W)
    (hf : Function.Injective f) (S : Submodule k W) [FiniteDimensional k S] (A : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hS : ∀ I : Finset ι, ∑ i ∈ I, A i ≤ a → f (subsetTensor k u v w I) ∈ S) :
    #{i | A i ≤ a} + 1 ≤ Module.finrank k S :=
  (card_filter_add_one_le_card_filter_sum A ha).trans
    (card_filter_sum_le_finrank hu hvw f hf S A a hS)

/-- **Bounded number of copies** (Corollary F:7.2, F l.≈4378-4387). Let `n = ⌊C' a⌋` with
`a ≥ 0`. Suppose the packing bound `#{I : ∑_{i ∈ I} Aᵢ ≤ a} ≤ D(n)` holds, and the dimension
bounds of Theorem F:7.1 (F l.≈4283-4285): `D(0) ≤ 1` (the width-zero subspace is spanned by the
vacuum) and `log (1 + D(m)) ≤ C m² log (2 + m)` for `m > 0`. Then the number of copies of area
at most `a` satisfies `#{i : Aᵢ ≤ a} + 1 ≤ exp (C n² log (2 + n))`. For `n > 0` the proof even
gives `#{i : Aᵢ ≤ a} + 2 ≤ exp (C n² log (2 + n))`; for `n = 0` there are no such copies. -/
theorem card_filter_add_one_le_exp {D : ℕ → ℝ} {C C' : ℝ} (A : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hpack : (#{I : Finset ι | ∑ i ∈ I, A i ≤ a} : ℝ) ≤ D ⌊C' * a⌋₊) (hD0 : D 0 ≤ 1)
    (hlog : ∀ m : ℕ, 0 < m → log (1 + D m) ≤ C * m ^ 2 * log (2 + m)) :
    (#{i | A i ≤ a} : ℝ) + 1 ≤ exp (C * ⌊C' * a⌋₊ ^ 2 * log (2 + ⌊C' * a⌋₊)) := by
  set n := ⌊C' * a⌋₊
  have hcount : (#{i | A i ≤ a} : ℝ) + 1 ≤ D n :=
    le_trans (by exact_mod_cast card_filter_add_one_le_card_filter_sum A ha) hpack
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn] at hcount ⊢
    simpa using hcount.trans hD0
  · have hpos : 0 < 1 + D n := by linarith [(#{i | A i ≤ a}).cast_nonneg (α := ℝ)]
    calc (#{i | A i ≤ a} : ℝ) + 1 ≤ 1 + D n := by linarith
      _ = exp (log (1 + D n)) := (exp_log hpos).symm
      _ ≤ exp (C * n ^ 2 * log (2 + n)) := exp_le_exp.2 (hlog n hn)

end Copies

section Iteration

/-- If every `Aᵢ ≤ c` with `c ≥ 0`, every subset of the `r` copies has total area at most `r c`,
so all `2 ^ r` subsets are counted at area `r c` (F l.≈4421-4423). -/
theorem card_filter_sum_le_card_mul {ι : Type*} [Fintype ι] {A : ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i, A i ≤ c) :
    #{I : Finset ι | ∑ i ∈ I, A i ≤ Fintype.card ι * c} = 2 ^ Fintype.card ι := by
  rw [filter_true_of_mem, card_univ, Fintype.card_finset]
  intro I _
  calc ∑ i ∈ I, A i ≤ #I • c := sum_le_card_nsmul _ _ _ fun i _ ↦ hA i
    _ = #I * c := nsmul_eq_mul _ _
    _ ≤ Fintype.card ι * c := by gcongr; exact_mod_cast card_le_univ I

/-- **The growth exponent from iterated packing** (Corollary F:7.2, F l.≈4388-4396,
4421-4430). Let `b > 1` be an integer and `L > 1`. Suppose for every `k` there are `b ^ k` copies
with areas `A k i ≤ A₀ L ^ k` (iterating `k` times embeddings with two-dimensional Jacobians at
most `L`), `A₀ ≥ 0`, satisfying the packing bound
`#{I : ∑_{i ∈ I} A k i ≤ A₀ (b L) ^ k} ≤ D(⌊C' A₀ (b L) ^ k⌋)` with `C' ≥ 0`. Then all
`2 ^ (b ^ k)` subsets are counted, and
`limsup_{n → ∞} log log (2 + D(n)) / log n ≥ log b / log (b L)`, the limsup taken in `EReal`. -/
theorem le_limsup_log_log_div_log_of_packing {D : ℕ → ℝ} {b : ℕ} {L A₀ C' : ℝ} (hb : 1 < b)
    (hL : 1 < L) (hA₀ : 0 ≤ A₀) (hC' : 0 ≤ C') (A : ∀ k : ℕ, Fin (b ^ k) → ℝ)
    (hA : ∀ k i, A k i ≤ A₀ * L ^ k)
    (hpack : ∀ k : ℕ, (#{I : Finset (Fin (b ^ k)) | ∑ i ∈ I, A k i ≤ A₀ * (b * L) ^ k} : ℝ) ≤
      D ⌊C' * (A₀ * (b * L) ^ k)⌋₊) :
    ((log b / log (b * L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ ↦ ((log (log (2 + D m)) / log m : ℝ) : EReal)) Filter.atTop := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  refine le_limsup_log_log_div_log (n := fun k ↦ ⌊C' * (A₀ * (b * L) ^ k)⌋₊) (C := C' * A₀) hb'
    hL (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [← mul_assoc]
    exact Nat.floor_le (by positivity)
  · have hc : 0 ≤ A₀ * L ^ k := by positivity
    have key := card_filter_sum_le_card_mul hc (hA k)
    rw [Fintype.card_fin, Nat.cast_pow, ← mul_assoc, mul_comm ((b : ℝ) ^ k) A₀, mul_assoc,
      ← mul_pow] at key
    have := hpack k
    rw [key] at this
    calc (2 : ℝ) ^ ((b : ℝ) ^ k) = (2 : ℝ) ^ (b ^ k) := by
          rw [← Nat.cast_pow, rpow_natCast]
      _ = ((2 ^ (b ^ k) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ _ := this

end Iteration

end ExoticS4.SkeinWidth

/-
Paper F, Corollary 7.2: the growth exponent from packing, and distinct connected-sum powers.
-/
module

public import Mathlib

/-!
# Packing asymptotics and connected-sum powers (F l.≈4374-4438)

Corollary F:7.2 (F l.≈4374) bounds the width dimensions `D_W(n)` of Theorem F:7.1 from below by
packing disjoint copies of a piece `B` into `W`. Two steps of its proof are purely mathematical,
and this file formalizes them.

**Growth exponent** (F l.≈4390-4399, 4421-4429). If `W = B` contains `b > 1` disjoint copies of
itself whose embeddings have two-dimensional Jacobians at most `L > 1`, iterating the embeddings
`k` times gives `b ^ k` copies of total surface area at most `A₀ (b L) ^ k`, and the area bound of
Theorem F:7.1 gives `D_W(n_k) ≥ 2 ^ (b ^ k)` at `n_k = ⌊C' A₀ (b L) ^ k⌋`. The paper concludes
`limsup_{n → ∞} log log (2 + D_W(n)) / log n ≥ log b / log (b L)`.

* `tendsto_atTop_of_rpow_le`: the widths `n_k` tend to infinity. This uses only that `D` is
  finite on bounded sets, so no monotonicity of `D` is needed.
* `frequently_mul_log_le_log_log`: for every `θ < log b / log (b L)`, frequently
  `θ log n ≤ log log (2 + D n)`.
* `le_limsup_log_log_div_log`: the limsup bound, with the limsup taken in `EReal`.

**Periodicity of powers** (F l.≈4401-4404, 4431-4438). If `#^p X ≅ #^(p+d) X` with
`p, d > 0`, adding summands makes the powers periodic with period `d` from `p` on, so the powers
`m` and `2m` agree for `m ≥ p` divisible by `d`. The puncture of `#^(2m) X` is then a boundary
connected sum of two copies of the puncture of `#^m X` embedded in itself, which forces a
positive limsup; and the zeroth power `S⁴` is distinguished from all positive powers. We state
this in an arbitrary additive monoid (connected sum written additively).

* `nsmul_eq_add_nsmul_of_le`, `nsmul_eq_add_mul_nsmul`: periodicity from `p` on.
* `nsmul_eq_two_mul_nsmul`: `m • x = (2 * m) • x` for `p ≤ m` with `d ∣ m`.
* `nsmul_injective_of_add_self_ne`: if a property `P` (the vanishing of the limsup) holds for all
  positive powers, no element with `P` satisfies `y + y = y` (two disjoint self-embeddings give a
  positive limsup), and no positive power is the unit, then the powers are pairwise distinct.

**Scope.** Not formalized here: the width dimensions `D_W` and Theorem F:7.1, the packing bound
`D_W(⌊C' A⌋) ≥ #{I : ∑_{i ∈ I} A_i ≤ A}` with its excision argument (F l.≈4379-4385,
4405-4420), the Jacobian bound and area estimate for iterated embeddings, the connected-sum
monoid of oriented smooth four-manifolds, and the argument that a self-embedding of a puncture
as a boundary connected sum of two copies of itself gives a positive limsup (it is the growth
exponent step above with `b = 2`).
-/

@[expose] public section

namespace ExoticS4.SkeinWidth

open Filter Real

section Growth

variable {D : ℕ → ℝ} {n : ℕ → ℕ} {b L C : ℝ}

/-- If `D (n k) ≥ 2 ^ (b ^ k)` with `b > 1`, then `n k → ∞`: the values of `D` below any bound
`N` are bounded, while `2 ^ (b ^ k)` is not (F l.≈4427-4429). -/
theorem tendsto_atTop_of_rpow_le (hb : 1 < b) (hD : ∀ k, (2 : ℝ) ^ (b ^ k) ≤ D (n k)) :
    Tendsto n atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  have hgrow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (b ^ k)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  obtain ⟨K, hK⟩ :=
    eventually_atTop.1 (hgrow.eventually_gt_atTop (∑ m ∈ Finset.range N, |D m|))
  refine ⟨K, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have : D (n k) ≤ ∑ m ∈ Finset.range N, |D m| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (D i)) (Finset.mem_range.2 hlt))
  linarith [hK k hk, hD k]

/-- The growth exponent step of Corollary F:7.2 (F l.≈4421-4429): if `D (n k) ≥ 2 ^ (b ^ k)` and
`n k ≤ C (b L) ^ k` with `b, L > 1`, then for every `θ < log b / log (b L)` we frequently have
`θ log n ≤ log log (2 + D n)`. -/
theorem frequently_mul_log_le_log_log (hb : 1 < b) (hL : 1 < L)
    (hn : ∀ k, (n k : ℝ) ≤ C * (b * L) ^ k) (hD : ∀ k, (2 : ℝ) ^ (b ^ k) ≤ D (n k))
    {θ : ℝ} (hθ : θ < log b / log (b * L)) :
    ∃ᶠ m : ℕ in atTop, θ * log m ≤ log (log (2 + D m)) := by
  have ha : 0 < log b := log_pos hb
  have hc : 0 < log (b * L) := log_pos (by nlinarith)
  -- Reduce to `0 ≤ θ`, using `0 ≤ log m`.
  set θ' := max θ 0 with hθ'
  have hθ'0 : 0 ≤ θ' := le_max_right _ _
  have hθ'lt : θ' < log b / log (b * L) := max_lt hθ (div_pos ha hc)
  suffices h : ∃ᶠ m : ℕ in atTop, θ' * log m ≤ log (log (2 + D m)) by
    refine h.mono fun m hm ↦ ?_
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (log_natCast_nonneg m)).trans hm
  have hδ : θ' * log (b * L) < log b := (lt_div_iff₀ hc).1 hθ'lt
  have htend := tendsto_atTop_of_rpow_le hb hD
  -- `C > 0`, since `1 ≤ n k ≤ C (b L) ^ k` for some `k`.
  obtain ⟨k₀, hk₀⟩ := (htend.eventually_ge_atTop 1).exists
  have hbL : 0 < b * L := by nlinarith
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    have h1 : (1 : ℝ) ≤ n k₀ := by exact_mod_cast hk₀
    have := mul_nonpos_of_nonpos_of_nonneg hC (pow_pos hbL k₀).le
    linarith [hn k₀]
  obtain ⟨K, hK⟩ := exists_nat_ge ((θ' * log C - log (log 2)) / (log b - θ' * log (b * L)))
  refine htend.frequently (Eventually.frequently ?_)
  filter_upwards [htend.eventually_ge_atTop 1, eventually_ge_atTop K] with k hk1 hkK
  have hnk : (0 : ℝ) < n k := by exact_mod_cast hk1
  -- Upper bound on `log (n k)`.
  have hlogn : log (n k) ≤ log C + k * log (b * L) := by
    rw [← log_pow, ← log_mul hC.ne' (pow_pos hbL k).ne']
    exact log_le_log hnk (hn k)
  -- Lower bound on `log log (2 + D (n k))`.
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hbk : 0 < b ^ k := pow_pos (by linarith) k
  have hloglog : k * log b + log (log 2) ≤ log (log (2 + D (n k))) := by
    have h1 : b ^ k * log 2 ≤ log (2 + D (n k)) := by
      rw [← log_rpow two_pos]
      exact log_le_log (rpow_pos_of_pos two_pos _) (by linarith [hD k])
    calc k * log b + log (log 2) = log (b ^ k * log 2) := by
          rw [log_mul hbk.ne' hlog2.ne', log_pow]
      _ ≤ log (log (2 + D (n k))) := log_le_log (mul_pos hbk hlog2) h1
  -- The arithmetic.
  have hkδ : θ' * log C - log (log 2) ≤ k * (log b - θ' * log (b * L)) :=
    ((div_le_iff₀ (by linarith)).1 hK).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) (by linarith))
  calc θ' * log (n k) ≤ θ' * (log C + k * log (b * L)) := mul_le_mul_of_nonneg_left hlogn hθ'0
    _ ≤ k * log b + log (log 2) := by nlinarith
    _ ≤ log (log (2 + D (n k))) := hloglog

/-- The limsup bound of Corollary F:7.2 (F l.≈4390-4399): if `D (n k) ≥ 2 ^ (b ^ k)` and
`n k ≤ C (b L) ^ k` with `b, L > 1`, then
`limsup_{m → ∞} log log (2 + D m) / log m ≥ log b / log (b L)`. The limsup is taken in `EReal`,
so that it is meaningful without an a priori upper bound. -/
theorem le_limsup_log_log_div_log (hb : 1 < b) (hL : 1 < L)
    (hn : ∀ k, (n k : ℝ) ≤ C * (b * L) ^ k) (hD : ∀ k, (2 : ℝ) ^ (b ^ k) ≤ D (n k)) :
    ((log b / log (b * L) : ℝ) : EReal) ≤
      limsup (fun m : ℕ ↦ ((log (log (2 + D m)) / log m : ℝ) : EReal)) atTop := by
  by_contra h
  push Not at h
  obtain ⟨θ, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hθ : θ < log b / log (b * L) := EReal.coe_lt_coe_iff.1 h2
  refine (le_limsup_of_frequently_le ?_).not_gt h1
  refine ((frequently_mul_log_le_log_log hb hL hn hD hθ).and_eventually
    (eventually_ge_atTop 2)).mono fun m ⟨hm, hm2⟩ ↦ ?_
  have hlog : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm2)
  exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ hlog).2 hm)

end Growth

section Periodicity

variable {M : Type*} [AddMonoid M] {x : M} {p d m : ℕ}

/-- If `p • x = (p + d) • x`, then adding summands gives `m • x = (m + d) • x` for every
`m ≥ p` (F l.≈4431-4433). -/
theorem nsmul_eq_add_nsmul_of_le (h : p • x = (p + d) • x) (hm : p ≤ m) :
    m • x = (m + d) • x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_nsmul, h, ← add_nsmul, add_right_comm]

/-- If `p • x = (p + d) • x`, the powers are periodic with period `d` from `p` on. -/
theorem nsmul_eq_add_mul_nsmul (h : p • x = (p + d) • x) (hm : p ≤ m) (j : ℕ) :
    m • x = (m + j * d) • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, nsmul_eq_add_nsmul_of_le h (hm.trans (Nat.le_add_right _ _)), add_one_mul,
      add_assoc]

/-- If `p • x = (p + d) • x`, then `m • x = (2 * m) • x` for every `m ≥ p` divisible by `d`
(F l.≈4433-4434). -/
theorem nsmul_eq_two_mul_nsmul (h : p • x = (p + d) • x) (hm : p ≤ m) (hd : d ∣ m) :
    m • x = (2 * m) • x := by
  obtain ⟨j, hj⟩ := hd
  have := nsmul_eq_add_mul_nsmul h hm j
  rwa [mul_comm j d, ← hj, ← two_mul] at this

/-- The last statement of Corollary F:7.2 (F l.≈4401-4404, 4431-4438), in an additive monoid.
Suppose a property `P` holds for every positive power of `x` (the vanishing of the limsup for the
puncture), no element `y` with `P y` satisfies `y + y = y` (a decomposition of a puncture as the
boundary connected sum of two copies of itself gives a positive limsup), and no positive power
is the unit (the zeroth power `S⁴` is distinguished by its evaluation). Then the powers `m • x`
are pairwise distinct. -/
theorem nsmul_injective_of_add_self_ne (P : M → Prop) (hP : ∀ m, 0 < m → P (m • x))
    (hself : ∀ y, P y → y + y ≠ y) (hzero : ∀ m, 0 < m → m • x ≠ 0) :
    Function.Injective fun m : ℕ ↦ m • x := by
  suffices key : ∀ i j : ℕ, i < j → i • x ≠ j • x by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (key i j hlt)
    · exact heq
    · exact absurd hij.symm (key j i hgt)
  intro i j hij heq
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact hzero j (by omega) (by rw [← heq, zero_nsmul])
  have h : i • x = (i + (j - i)) • x := by rwa [Nat.add_sub_cancel' hij.le]
  have hm : i ≤ i * (j - i) := Nat.le_mul_of_pos_right i (by omega)
  have h2 := nsmul_eq_two_mul_nsmul h hm (Dvd.intro_left i rfl)
  rw [two_mul, add_nsmul] at h2
  exact hself _ (hP _ (Nat.mul_pos hi (by omega))) h2.symm

end Periodicity

end ExoticS4.SkeinWidth

/-
Paper F, Theorem 7.1: the number of rematching arrows of a given quantum degree.
-/
module

public import ExoticS4.Paper.SkeinWidth.DimensionCount
public import ExoticS4.Paper.SkeinWidth.MatchingCount
public import ExoticS4.Paper.SkeinWidth.Rematching

/-!
# The number of rematching arrows of degree `s` (F l.≈4335-4343)

In the proof of Theorem F:7.1 the paper bounds the number of basis arrows of a gluing bar that
start at a fixed matching: "for a fixed source matching and quantum degree `s > 0`, there are at
most `(2 + n)^{C₁ s}` choices of target matching and basis arrow" (F l.≈4335-4343). By Lemma F:2.2
(F l.1201-1247) the arrows from `z_a` to `z_b` in quantum degree `s` form a space of dimension
`arcRank m (c(a, b)) s`, the rank of `q^{m - c} (k[X]/X²)^{⊗ c}` in degree `s`, `c = c(a, b)`.
The paper's argument: at most `2 s` source edges are rematched (the rematching bound
`Matching.card_ne_le`), choosing them and re-pairing their endpoints takes `(2 + n)^{O(s)}`
choices, and placing the at most `s/2` dots on the circles another `(2 + n)^{O(s)}`. This file
proves this count with explicit constants, for matchings of `2m` points.

* `Matching.eq_of_rematchData_eq`: `b` is determined by the finite set `rematchData a b` of
  pairs `(i, b.σ i)` at the endpoints `i` where `a` and `b` differ; this set has at most
  `4 (m - c(a, b))` elements.
* `Matching.ncard_le_pow`: at most `(2m + 1)^{8s}` matchings `b` satisfy `m - c(a, b) ≤ s`.
* `arcRank_eq_zero_of_lt`, `arcRank_le_pow`: the arc rank in degree `q` vanishes for
  `q < m - c`, and in degree `s` it is at most `(m + 1)^s` when `c ≤ m` (the dots).
* `Matching.sum_arcRank_le`: summed over target matchings, the arc ranks in degree `s` are at
  most `(2m + 2)^{9s}`.
* `Gl2DiskTheory.sum_finrank_hom_le`: the same bound for the dimensions of the Hom spaces
  `Hom(z_a, z_b)` in bidegree `(0, s)`, via Lemma F:2.2.
* `SkeinWidth.log_one_add_le_of_rematching`: the counting step of Theorem F:7.1
  (`log_one_add_le_of_le_sum_prod`) with this per-arrow bound, for interfaces of at most
  `2M ≤ 2en` points: `log (1 + D) ≤ (1 + K + 2a + B + 9 (e + 1) a) n² log (2 + n)`.

The paper writes the exponent as `O(s)`; here it is `9s` with base `2m + 2`, and `9 (e + 1) s`
with base `2 + n`. The bound holds for all `s ≥ 0`, including `s = 0` (where only `b = a`
contributes, with a single arrow).

**Scope.** The remaining inputs of Theorem F:7.1 (the four-ball entries, the bound `O(n²)` on the
total arrow degree, the length filtration and its colimit, F l.≈4283-4352) enter only as the
hypotheses of `SkeinWidth.log_one_add_le_of_rematching`.
-/

@[expose] public section

namespace ExoticS4

/-- Every finite set with at most `k` elements is the set of values of a function
`Fin k → Option β`. -/
theorem exists_biUnion_toFinset_eq {β : Type*} [DecidableEq β] {k : ℕ} (S : Finset β)
    (hS : S.card ≤ k) :
    ∃ f : Fin k → Option β, Finset.univ.biUnion (fun i => (f i).toFinset) = S := by
  refine ⟨fun i => S.toList[(i : ℕ)]?, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def]
  constructor
  · rintro ⟨i, hi⟩
    exact Finset.mem_toList.1 (List.mem_iff_getElem?.2 ⟨i, hi⟩)
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 hx)
    have hlt : i < S.toList.length := (List.getElem?_eq_some_iff.1 hi).1
    rw [Finset.length_toList] at hlt
    exact ⟨⟨i, by omega⟩, hi⟩

/-- The arc rank in quantum degree `q` vanishes below the minimal degree `m - c`. -/
theorem arcRank_eq_zero_of_lt {m c : ℕ} {q : ℤ} (h : q < (m : ℤ) - c) : arcRank m c q = 0 :=
  Finset.sum_eq_zero fun j hj => by
    have := (Finset.mem_filter.1 hj).2
    omega

/-- **The dots** (F l.≈4341-4343). For `c ≤ m`, the rank of `q^{m - c} (k[X]/X²)^{⊗ c}` in
quantum degree `s` is at most `(m + 1)^s`: it is `binom(c, j)` for the number `j ≤ s / 2` of dots,
and `binom(c, j) ≤ c^j`. -/
theorem arcRank_le_pow {m c : ℕ} (s : ℕ) (hc : c ≤ m) : arcRank m c s ≤ (m + 1) ^ s := by
  unfold arcRank
  set J := (Finset.range (c + 1)).filter fun j : ℕ => (s : ℤ) = (m : ℤ) - c + 2 * j
  have hJ : ∀ j ∈ J, (s : ℤ) = (m : ℤ) - c + 2 * j := fun j hj => (Finset.mem_filter.1 hj).2
  calc ∑ j ∈ J, c.choose j ≤ J.card • (m + 1) ^ s := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
        have := hJ j hj
        exact (Nat.choose_le_pow c j).trans ((Nat.pow_le_pow_left (by omega) j).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
    _ ≤ 1 • (m + 1) ^ s := by
        gcongr
        refine Finset.card_le_one.2 fun j hj j' hj' => ?_
        have := hJ j hj
        have := hJ j' hj'
        omega
    _ = (m + 1) ^ s := one_nsmul _

namespace Matching

variable {m : ℕ}

/-- The pairs `(i, b.σ i)` at the endpoints `i` where the matchings `a` and `b` differ. -/
def rematchData (a b : Matching m) : Finset (Fin (2 * m) × Fin (2 * m)) :=
  (Finset.univ.filter fun i => a.σ i ≠ b.σ i).image fun i => (i, b.σ i)

theorem mem_rematchData {a b : Matching m} {i x : Fin (2 * m)} :
    (i, x) ∈ a.rematchData b ↔ a.σ i ≠ b.σ i ∧ b.σ i = x := by
  simp [rematchData]

/-- There are at most `4 (m - c(a, b))` rematched endpoints (`card_ne_le`). -/
theorem card_rematchData_le (a b : Matching m) :
    (a.rematchData b).card ≤ 4 * (m - a.circleCount b) :=
  Finset.card_image_le.trans (card_ne_le a b)

/-- A matching `b` is determined by its partners at the endpoints where it differs from a fixed
matching `a`. -/
theorem eq_of_rematchData_eq (a : Matching m) {b b' : Matching m}
    (h : a.rematchData b = a.rematchData b') : b = b' := by
  have hσ : b.σ = b'.σ := by
    refine Equiv.ext fun i => ?_
    by_cases hb : a.σ i = b.σ i <;> by_cases hb' : a.σ i = b'.σ i
    · exact hb.symm.trans hb'
    · have hi := mem_rematchData.2 ⟨hb', rfl⟩
      rw [← h] at hi
      exact absurd hb (mem_rematchData.1 hi).1
    · have hi := mem_rematchData.2 ⟨hb, rfl⟩
      rw [h] at hi
      exact absurd hb' (mem_rematchData.1 hi).1
    · have hi := mem_rematchData.2 ⟨hb, rfl⟩
      rw [h] at hi
      exact (mem_rematchData.1 hi).2.symm
  cases b
  cases b'
  cases hσ
  rfl

/-- **Choosing the rematched edges** (F l.≈4338-4341). For a fixed matching `a` of `2m` points,
at most `(2m + 1)^{8s}` matchings `b` have `m - c(a, b) ≤ s`: such a `b` is determined by its
partners at the at most `4s` endpoints where it differs from `a`. -/
theorem ncard_le_pow (a : Matching m) (s : ℕ) :
    {b : Matching m | m - a.circleCount b ≤ s}.ncard ≤ (2 * m + 1) ^ (8 * s) := by
  classical
  have hex : ∀ b ∈ {b : Matching m | m - a.circleCount b ≤ s},
      ∃ f : Fin (4 * s) → Option (Fin (2 * m) × Fin (2 * m)),
        Finset.univ.biUnion (fun i => (f i).toFinset) = a.rematchData b := fun b hb =>
    exists_biUnion_toFinset_eq _ ((card_rematchData_le a b).trans
      (Nat.mul_le_mul_left 4 hb))
  choose! enc henc using hex
  calc {b : Matching m | m - a.circleCount b ≤ s}.ncard
      ≤ (Set.univ : Set (Fin (4 * s) → Option (Fin (2 * m) × Fin (2 * m)))).ncard :=
        Set.ncard_le_ncard_of_injOn enc (fun _ _ => trivial) fun b hb b' hb' he =>
          a.eq_of_rematchData_eq (by rw [← henc b hb, ← henc b' hb', he])
    _ = ((2 * m) ^ 2 + 1) ^ (4 * s) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp [sq]
    _ ≤ (2 * m + 1) ^ (8 * s) := by
        rw [show 8 * s = 2 * (4 * s) by ring, pow_mul (2 * m + 1) 2 (4 * s)]
        refine Nat.pow_le_pow_left ?_ _
        rw [show (2 * m + 1) ^ 2 = (2 * m) ^ 2 + (4 * m + 1) by ring]
        exact Nat.add_le_add_left (by omega) _

/-- The bound of `ncard_le_pow` for the matchings in a finite set. -/
theorem card_filter_le_pow (a : Matching m) (s : ℕ) (S : Finset (Matching m)) :
    (S.filter fun b => m - a.circleCount b ≤ s).card ≤ (2 * m + 1) ^ (8 * s) := by
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (fun b hb => ?_)).trans (a.ncard_le_pow s)
  exact (Finset.mem_filter.1 hb).2

/-- **The number of rematching arrows of degree `s`** (F l.≈4335-4343). For a fixed matching `a`
of `2m` points, the arc ranks `arcRank m (c(a, b)) s` of Lemma F:2.2, summed over any set of
target matchings `b`, are at most `(2m + 2)^{9s}`. Only `b` with `m - c(a, b) ≤ s` contribute
(`arcRank_eq_zero_of_lt`), there are at most `(2m + 1)^{8s}` of them (`ncard_le_pow`), and each
contributes at most `(m + 1)^s` (`arcRank_le_pow`). The paper's exponent `O(s)` is `9s` here. -/
theorem sum_arcRank_le (a : Matching m) (s : ℕ) (S : Finset (Matching m)) :
    ∑ b ∈ S, arcRank m (a.circleCount b) s ≤ (2 * m + 2) ^ (9 * s) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S fun b => m - a.circleCount b ≤ s]
  have h0 : ∑ b ∈ S.filter (fun b => ¬m - a.circleCount b ≤ s),
      arcRank m (a.circleCount b) s = 0 := by
    refine Finset.sum_eq_zero fun b hb => arcRank_eq_zero_of_lt ?_
    have := (Finset.mem_filter.1 hb).2
    have := a.circleCount_le b
    omega
  rw [h0, add_zero]
  calc ∑ b ∈ S.filter (fun b => m - a.circleCount b ≤ s), arcRank m (a.circleCount b) s
      ≤ (S.filter fun b => m - a.circleCount b ≤ s).card • (m + 1) ^ s :=
        Finset.sum_le_card_nsmul _ _ _ fun b _ => arcRank_le_pow s (a.circleCount_le b)
    _ ≤ (2 * m + 1) ^ (8 * s) * (m + 1) ^ s := by
        rw [smul_eq_mul]
        gcongr
        exact a.card_filter_le_pow s S
    _ ≤ (2 * m + 2) ^ (8 * s) * (2 * m + 2) ^ s := by
        gcongr <;> omega
    _ = (2 * m + 2) ^ (9 * s) := by
        rw [← pow_add]
        ring_nf

end Matching

/-- **The number of rematching arrows of degree `s`** (F l.≈4335-4343), for the Hom spaces of the
disk category: for a matching `a` of `2m` points and any set of target matchings `b`, the
dimensions of `Hom(z_a, z_b)` in bidegree `(0, s)` add up to at most `(2m + 2)^{9s}`. By Lemma F:2.2
(`Gl2DiskTheory.hom_rank`, F l.1201-1247) these dimensions are the arc ranks of
`Matching.sum_arcRank_le`. -/
theorem Gl2DiskTheory.sum_finrank_hom_le {k : Type} [Field k] (T : Gl2DiskTheory k) {m : ℕ}
    (a : Matching m) (s : ℕ) (S : Finset (Matching m)) :
    ∑ b ∈ S, Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 s) ≤
      (2 * m + 2) ^ (9 * s) := by
  simp only [T.hom_rank]
  exact a.sum_arcRank_le s S

namespace SkeinWidth

/-- If `m ≤ e n`, then `2m + 2 ≤ (2 + n)^{e + 1}`. -/
theorem two_mul_add_two_le_pow {m e n : ℕ} (h : m ≤ e * n) : 2 * m + 2 ≤ (2 + n) ^ (e + 1) := by
  suffices H : ∀ e : ℕ, 2 * (e * n) + 2 ≤ (2 + n) ^ (e + 1) from
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 2).trans (H e)
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul_right (2 + n) ih
    nlinarith [Nat.zero_le (e * n * n)]

/-- **The dimension estimate** of Theorem F:7.1 with the rematching count (F l.≈4335-4354). If all
interfaces have at most `2M` points with `M ≤ e n`, an arrow of degree `d` has at most
`(2M + 2)^{9d}` choices of target matching and basis arrow (`Gl2DiskTheory.sum_finrank_hom_le`),
and the remaining inputs of `log_one_add_le_of_le_sum_prod` hold (total arrow degree
`N ≤ a n²`, the remaining factors `F ≤ exp (K n²)`, and `D` bounded by `F` times the sum over the
lists of arrow degrees in `B` bars of the products of the per-arrow counts), then
`log (1 + D) ≤ (1 + K + 2a + B + 9 (e + 1) a) n² log (2 + n)` for `n ≥ 1`. -/
theorem log_one_add_le_of_rematching {n e a B N M : ℕ} {K F D : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hM : M ≤ e * n) (hN : N ≤ a * n ^ 2) (hF : F ≤ Real.exp (K * n ^ 2)) (hD0 : 0 ≤ D)
    (hD : D ≤ F * ∑ c ∈ barCompositions B N,
      ∏ i, ((c i).2.blocks.map fun d => ((2 * M + 2 : ℕ) : ℝ) ^ (9 * d)).prod) :
    Real.log (1 + D) ≤ (1 + K + 2 * a + B + 9 * (e + 1) * a) * n ^ 2 * Real.log (2 + n) := by
  have hA : ∀ d, ((2 * M + 2 : ℕ) : ℝ) ^ (9 * d) ≤ (2 + n : ℝ) ^ (9 * (e + 1) * d) := by
    intro d
    have h := Nat.pow_le_pow_left (two_mul_add_two_le_pow hM) (9 * d)
    rw [← pow_mul, show (e + 1) * (9 * d) = 9 * (e + 1) * d by ring] at h
    exact_mod_cast h
  have := log_one_add_le_of_le_sum_prod (C₁ := 9 * (e + 1)) hn hK hN (fun d => by positivity)
    hA hF hD0 hD
  push_cast at this
  exact this

end SkeinWidth

end ExoticS4

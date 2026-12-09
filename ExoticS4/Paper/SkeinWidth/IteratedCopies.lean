/-
Paper F, Corollary 7.2: iterated disjoint copies and their areas.
-/
module

public import ExoticS4.Paper.SkeinWidth.PackingCount

/-!
# Iterated disjoint copies and their areas (F l.≈4420-4421)

In the proof of Corollary F:7.2 (F l.≈4374) the piece `W = B` contains `b > 1` disjoint copies
of itself, given by embeddings `e₁, …, e_b : B → B` whose two-dimensional Jacobians are bounded
by `L > 1`. The proof continues (F l.≈4420-4421): "Iterating the embeddings `k` times yields
`b ^ k` copies with total surface area at most `A₀ (b L) ^ k`, where `A₀` is the original area."
This file formalizes the iteration.

* `iterEmb e w`: for a word `w : Fin k → Fin b`, the composite `e (w 0) ∘ ⋯ ∘ e (w (k - 1))`.
* `injective_iterEmb`, `disjoint_range_iterEmb`: each composite is injective, and distinct words
  give disjoint ranges; `pairwise_disjoint_range_iterEmb` indexes the `b ^ k` copies by
  `Fin (b ^ k)`.
* `lipschitzWith_iterEmb`, `hausdorffMeasure_image_iterEmb_le`,
  `toReal_hausdorffMeasure_image_iterEmb_le`: if each `e i` is `K`-Lipschitz, the copy of `S`
  under `iterEmb e w` has two-dimensional Hausdorff measure at most `(K ^ 2) ^ k μH[2] S`.
* `le_limsup_log_log_div_log_of_lipschitzWith`: fed into
  `le_limsup_log_log_div_log_of_packing` with `L = K ^ 2`, the packing bound for these copies
  gives `limsup log log (2 + D(n)) / log n ≥ log b / log (b K ^ 2)`.

**Remarks on the statement.** The paper bounds the two-dimensional Jacobians of the embeddings
by `L`. We work with a Lipschitz constant `K` instead and measure area by the two-dimensional
Hausdorff measure; a `K`-Lipschitz map scales it by at most `K ^ 2`, so `L = K ^ 2`. This gives
a weaker exponent `log b / log (b K ^ 2)` than the Jacobian bound, which suffices for the
positivity of the limsup used in the corollary. We bound each copy separately, which implies
the paper's bound `b ^ k A₀ L ^ k` on the total area.

**Scope.** The smooth embeddings of `B` into itself, the surfaces they carry, and the packing
bound (excision and Theorem F:7.1) are not formalized here; the packing bound enters
`le_limsup_log_log_div_log_of_lipschitzWith` as a hypothesis.
-/

@[expose] public section

namespace ExoticS4.SkeinWidth

open Finset Real Set
open scoped ENNReal NNReal MeasureTheory

variable {X : Type*} {b : ℕ}

/-- The iterated embedding along a word `w : Fin k → Fin b`: the composite
`e (w 0) ∘ e (w 1) ∘ ⋯ ∘ e (w (k - 1))` (F l.≈4420). -/
def iterEmb (e : Fin b → X → X) : {k : ℕ} → (Fin k → Fin b) → X → X
  | 0, _ => id
  | _ + 1, w => e (w 0) ∘ iterEmb e (Fin.tail w)

@[simp]
theorem iterEmb_zero (e : Fin b → X → X) (w : Fin 0 → Fin b) : iterEmb e w = id := rfl

theorem iterEmb_succ (e : Fin b → X → X) {k : ℕ} (w : Fin (k + 1) → Fin b) :
    iterEmb e w = e (w 0) ∘ iterEmb e (Fin.tail w) := rfl

/-- An iterate of injective embeddings is injective. -/
theorem injective_iterEmb {e : Fin b → X → X} (he : ∀ i, Function.Injective (e i)) :
    ∀ {k : ℕ} (w : Fin k → Fin b), Function.Injective (iterEmb e w)
  | 0, _ => Function.injective_id
  | _ + 1, w => (he (w 0)).comp (injective_iterEmb he (Fin.tail w))

/-- Distinct words give disjoint copies: if the embeddings `e i` are injective with pairwise
disjoint ranges, the iterated embeddings along distinct words have disjoint ranges
(F l.≈4420). -/
theorem disjoint_range_iterEmb {e : Fin b → X → X} (he : ∀ i, Function.Injective (e i))
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j))) :
    ∀ {k : ℕ} {w w' : Fin k → Fin b}, w ≠ w' →
      Disjoint (range (iterEmb e w)) (range (iterEmb e w'))
  | 0, w, w', hw => absurd (Subsingleton.elim w w') hw
  | k + 1, w, w', hw => by
    rw [iterEmb_succ, iterEmb_succ]
    by_cases h0 : w 0 = w' 0
    · have ht : Fin.tail w ≠ Fin.tail w' := fun ht ↦
        hw (by rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h0, ht])
      rw [range_comp, range_comp, h0, disjoint_image_iff (he _)]
      exact disjoint_range_iterEmb he hdisj ht
    · exact (hdisj h0).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

/-- The `b ^ k` iterated copies, indexed by `Fin (b ^ k)`, are pairwise disjoint. -/
theorem pairwise_disjoint_range_iterEmb {e : Fin b → X → X} (he : ∀ i, Function.Injective (e i))
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j))) (k : ℕ) :
    Pairwise fun i j : Fin (b ^ k) ↦
      Disjoint (range (iterEmb e (finFunctionFinEquiv.symm i)))
        (range (iterEmb e (finFunctionFinEquiv.symm j))) :=
  fun _ _ hij ↦ disjoint_range_iterEmb he hdisj (finFunctionFinEquiv.symm.injective.ne hij)

section Metric

variable [EMetricSpace X]

/-- An iterate of `k` embeddings that are `K`-Lipschitz is `K ^ k`-Lipschitz. -/
theorem lipschitzWith_iterEmb {e : Fin b → X → X} {K : ℝ≥0} (he : ∀ i, LipschitzWith K (e i)) :
    ∀ {k : ℕ} (w : Fin k → Fin b), LipschitzWith (K ^ k) (iterEmb e w)
  | 0, _ => by simpa using LipschitzWith.id
  | k + 1, w => by
    rw [pow_succ']
    exact (he (w 0)).comp (lipschitzWith_iterEmb he (Fin.tail w))

variable [MeasurableSpace X] [BorelSpace X]

/-- Area of an iterated copy: if each embedding is `K`-Lipschitz, the copy of `S` along a word
of length `k` has two-dimensional Hausdorff measure at most `(K ^ 2) ^ k μH[2] S`. This is the
bound `A₀ L ^ k` of F l.≈4420-4421 with `L = K ^ 2`. -/
theorem hausdorffMeasure_image_iterEmb_le {e : Fin b → X → X} {K : ℝ≥0}
    (he : ∀ i, LipschitzWith K (e i)) {k : ℕ} (w : Fin k → Fin b) (S : Set X) :
    μH[2] (iterEmb e w '' S) ≤ ((K : ℝ≥0∞) ^ 2) ^ k * μH[2] S := by
  have h := (lipschitzWith_iterEmb he w).hausdorffMeasure_image_le zero_le_two S
  rwa [ENNReal.rpow_two, ENNReal.coe_pow, ← pow_mul, mul_comm k 2, pow_mul] at h

/-- Real form of `hausdorffMeasure_image_iterEmb_le` for a set of finite area. -/
theorem toReal_hausdorffMeasure_image_iterEmb_le {e : Fin b → X → X} {K : ℝ≥0}
    (he : ∀ i, LipschitzWith K (e i)) {k : ℕ} (w : Fin k → Fin b) {S : Set X}
    (hS : μH[2] S ≠ ∞) :
    (μH[2] (iterEmb e w '' S)).toReal ≤ (μH[2] S).toReal * ((K : ℝ) ^ 2) ^ k := by
  have h := ENNReal.toReal_mono (by finiteness) (hausdorffMeasure_image_iterEmb_le he w S)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h
  exact h.trans_eq (mul_comm _ _)

/-- The growth exponent from iterated Lipschitz copies (F l.≈4420-4429). Let `S` have finite
two-dimensional Hausdorff measure `A₀` and let the `b > 1` embeddings `e i` be `K`-Lipschitz,
`K > 1`. If, for every `k`, the packing bound counts the subsets of the `b ^ k` iterated copies
of `S` of total area at most `A₀ (b K ^ 2) ^ k` below `D ⌊C' A₀ (b K ^ 2) ^ k⌋`, then
`limsup log log (2 + D(n)) / log n ≥ log b / log (b K ^ 2)`. This is
`le_limsup_log_log_div_log_of_packing` with `L = K ^ 2`. -/
theorem le_limsup_log_log_div_log_of_lipschitzWith {e : Fin b → X → X} {K : ℝ≥0} {D : ℕ → ℝ}
    {C' : ℝ} {S : Set X} (hb : 1 < b) (hK : 1 < K) (hC' : 0 ≤ C')
    (he : ∀ i, LipschitzWith K (e i)) (hS : μH[2] S ≠ ∞)
    (hpack : ∀ k : ℕ, (#{I : Finset (Fin (b ^ k)) |
        ∑ i ∈ I, (μH[2] (iterEmb e (finFunctionFinEquiv.symm i) '' S)).toReal ≤
          (μH[2] S).toReal * (b * (K : ℝ) ^ 2) ^ k} : ℝ) ≤
      D ⌊C' * ((μH[2] S).toReal * (b * (K : ℝ) ^ 2) ^ k)⌋₊) :
    ((log b / log (b * (K : ℝ) ^ 2) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ ↦ ((log (log (2 + D m)) / log m : ℝ) : EReal)) Filter.atTop :=
  le_limsup_log_log_div_log_of_packing hb (one_lt_pow₀ (by exact_mod_cast hK) two_ne_zero)
    ENNReal.toReal_nonneg hC' _
    (fun _ i ↦ toReal_hausdorffMeasure_image_iterEmb_le he (finFunctionFinEquiv.symm i) hS) hpack

end Metric

end ExoticS4.SkeinWidth

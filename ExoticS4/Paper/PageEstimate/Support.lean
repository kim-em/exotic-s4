/-
The grading arguments of X Sections 11.5–11.6, independent of the geometric movies.
-/
module

public import Mathlib.Tactic

/-! # Lift-uniform support arguments for the page estimate -/

@[expose] public section

namespace ExoticS4.PageCalculation

/-- The kernel argument, X l.7256–7274. `support` may mean that there exists a
lift carrying a nonzero class. The upper bound MUST be uniform over those lifts.
The shifted-cone estimate gives `raise` in negative δ via the long exact sequence. -/
theorem nonnegative_of_raise (support : ℤ → ℤ → Prop) (upper : ℤ)
    (bounded : ∀ h q, support h q → h ≤ upper)
    (raise : ∀ h q, support h q → h + q < 0 → support (h + 2) (q - 2))
    (h q : ℤ) (hs : support h q) : 0 ≤ h + q := by
  by_contra hn
  have iterate : ∀ n : ℕ, support (h + 2 * n) (q - 2 * n) := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      simpa [Nat.cast_add, mul_add, add_assoc, sub_add_eq_sub_sub] using
        raise _ _ ih (by omega)
  have hb := bounded _ _ (iterate ((upper - h).toNat + 1))
  omega

/-- Higher-intersection argument, X l.7574–7586. A negative class injects into
a FIXED through state at arbitrarily high h. The grading and lift of the comparison
can vary, but the upper bound on that target must not vary. -/
theorem nonnegative_of_comparisons (source target : ℤ → ℤ → Prop) (upper : ℤ)
    (bounded : ∀ h q, target h q → h ≤ upper)
    (compare : ∀ h q, source h q → h + q < 0 →
      ∀ n : ℤ, ∃ h' q', n < h' ∧ target h' q')
    (h q : ℤ) (hs : source h q) : 0 ≤ h + q := by
  by_contra hn
  obtain ⟨h', q', hhigh, hs'⟩ := compare h q hs (by omega) upper
  exact (not_lt_of_ge (bounded h' q' hs')) hhigh

/-- The numerical growth in Section 11.6, X l.7513, 7538: after choosing a
positive parameter, the two crossing half-counts have fixed affine difference.
This elementary bound makes both counts exceed any chosen threshold. -/
theorem crossing_counts_grow (offset threshold : ℤ) :
    ∃ t : ℤ, threshold < |t| ∧ threshold < |t + offset| := by
  refine ⟨|threshold| + |offset| + 1, ?_, ?_⟩
  all_goals linarith [le_abs_self threshold, neg_abs_le offset, abs_nonneg offset,
    le_abs_self (|threshold| + |offset| + 1),
    le_abs_self (|threshold| + |offset| + 1 + offset)]

/-- Geometric/cohomological inputs to the intersection induction, X l.7470–7596.
For a bounded-above right test, `support l h q` means nonzero tested cohomology
for SOME lift. The target in `large` is chosen before degrees, lifts and crossing
counts; allowing it to vary with the count would invalidate the argument. -/
structure IntersectionSupport {Label : Type} (nodeInt : Label → ℕ × ℕ)
    (support : Label → ℤ → ℤ → Prop) where
  upper : Label → ℤ
  bounded : ∀ l h q, support l h q → h ≤ upper l
  small : ∀ l, (nodeInt l).1 ≤ 2 → (nodeInt l).2 ≤ 2 →
    ∀ h q, support l h q → h + q < 0 → support l (h + 2) (q - 2)
  large : ∀ l, (2 < (nodeInt l).1 ∨ 2 < (nodeInt l).2) →
    (∀ l', (nodeInt l').1 + (nodeInt l').2 < (nodeInt l).1 + (nodeInt l).2 →
      ∀ h q, support l' h q → 0 ≤ h + q) →
    ∃ target, ∀ h q, support l h q → h + q < 0 →
      ∀ n : ℤ, ∃ h' q', n < h' ∧ support target h' q'

/-- Full strong induction, using the fixed-target grading contradiction rather
than assuming the higher-intersection estimate as a field. -/
theorem IntersectionSupport.nonnegative {Label : Type}
    {nodeInt : Label → ℕ × ℕ} {support : Label → ℤ → ℤ → Prop}
    (S : IntersectionSupport nodeInt support) (l : Label) :
    ∀ h q, support l h q → 0 ≤ h + q := by
  induction hn : (nodeInt l).1 + (nodeInt l).2 using Nat.strong_induction_on
    generalizing l with
  | ind n ih =>
    by_cases hs : (nodeInt l).1 ≤ 2 ∧ (nodeInt l).2 ≤ 2
    · exact nonnegative_of_raise (support l) (S.upper l) (S.bounded l)
        (S.small l hs.1 hs.2)
    · obtain ⟨target, compare⟩ := S.large l (by omega)
        (fun l' hlt => ih _ (by omega) l' rfl)
      exact nonnegative_of_comparisons (support l) (support target) (S.upper target)
        (S.bounded target) compare

end ExoticS4.PageCalculation

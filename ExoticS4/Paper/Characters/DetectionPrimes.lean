module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.ModEq

/-!
# The ordered prime parameters for X's torus-detection example

X l.442–446 distinguishes one characteristic-zero example from the sequence in
Proposition 3.3. The two periods here are those of the residue branches at 41
in `ExoticS4.Spikes.U04Periodic` (X l.1359–1376).
-/

@[expose] public section

namespace ExoticS4.Characters.DetectionPrimes

/-- Satellite parameter on bar 03 (X l.926–963). -/
abbrev bar03 : ℕ := 279047

/-- Satellite parameter on bar 12 (X l.926–963). -/
abbrev bar12 : ℕ := 20173

/-- The selected parameters meet the prime and size hypotheses of X Lemma 3.1. -/
theorem admissible : Nat.Prime bar03 ∧ Nat.Prime bar12 ∧ 5 ≤ bar03 ∧ 5 ≤ bar12 ∧
    bar03 ≠ bar12 := by
  norm_num [bar03, bar12]

/-- These two primes reproduce the signed residue filling powers in X l.1364–1376. -/
theorem periodic : bar03 ≡ 7 [MOD 40] ∧ bar12 ≡ 13 [MOD 42] := by decide

/-- The active real cyclotomic degrees over the rationals (X l.1407–1414) have
41-adic valuation exactly two on both bars. -/
theorem orbit_factors : (bar03 - 1) / 2 = 41 ^ 2 * 83 ∧ (bar12 - 1) / 2 = 41 ^ 2 * 6 ∧
    ¬ 41 ∣ 83 ∧ ¬ 41 ∣ 6 := by decide

end ExoticS4.Characters.DetectionPrimes

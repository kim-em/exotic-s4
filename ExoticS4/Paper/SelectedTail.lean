module

public import ExoticS4.Lib.Gluing.SignedDiskReduction
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.List.Prime
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Coefficient exclusions and twist bounds for the selected family

The disk denominator is computed from a finite list of local rational coefficients.
The additional seed exclusion is computed from the numerator of an annihilator
of the actual puncture class. The local coefficients and annihilator are inputs.
The cutoff calculation uses a bound for the nilpotence tests on the specific
bar chains used in the transfer.
-/

@[expose] public section

namespace ExoticS4.SelectedTail

/-- One even common denominator for the local Reidemeister, Morse, framing, coherence
and bend coefficients over the rationals (F l.1547–1559). -/
def diskDenominator (localCoefficients : List ℚ) : ℕ :=
  2 * (localCoefficients.map Rat.den).prod

/-- Additional exclusions from a numerator of an annihilator of the seed class
(F l.4259–4267, M l.1054–1057). -/
def seedExcludedPrimes (seedNumerator : ℤ) : Finset ℕ :=
  seedNumerator.natAbs.primeFactors

/-- At 41 the disk denominator is allowed exactly when every listed denominator is
prime to 41 (F l.1547–1559). -/
theorem diskDenominator_good41_iff (localCoefficients : List ℚ) :
    ¬ (41 : ℤ) ∣ (diskDenominator localCoefficients : ℤ) ↔
      ∀ c ∈ localCoefficients, ¬ 41 ∣ c.den := by
  change ¬ ((41 : ℕ) : ℤ) ∣ (diskDenominator localCoefficients : ℤ) ↔
    ∀ c ∈ localCoefficients, ¬ 41 ∣ c.den
  rw [Int.natCast_dvd_natCast]
  simp [diskDenominator, (show Nat.Prime 41 by decide).dvd_mul, (show ¬ 41 ∣ 2 by decide),
    (Nat.prime_iff.mp (show Nat.Prime 41 by decide)).dvd_prod_iff]

/-- The exact seed exclusion test on a supplied nonzero numerator
(F l.4262–4266, M l.1054–1057). -/
theorem seed_allowed_iff {ℓ : ℕ} (hℓ : ℓ.Prime) {seedNumerator : ℤ} (hn : seedNumerator ≠ 0) :
    ℓ ∉ seedExcludedPrimes seedNumerator ↔ ¬ (ℓ : ℤ) ∣ seedNumerator := by
  simp [seedExcludedPrimes, Nat.mem_primeFactors, hℓ, hn, ← Int.natCast_dvd_natCast]

/-- The common disk coefficient map to the prime field when the listed coefficients
pass the finite test (F l.1573–1575). Use `signedDiskReductionMap_comp` for recipient fields. -/
noncomputable def diskReduction41 (localCoefficients : List ℚ)
    (h : ∀ c ∈ localCoefficients, ¬ 41 ∣ c.den) :
    Localization.Away (diskDenominator localCoefficients : ℤ) →+* ZMod 41 :=
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  signedDiskReductionMap _ 41 (ZMod 41) ((diskDenominator_good41_iff _).mpr h)

/-- An additive specialization carrying the marked seed class annihilated by the
given numerator sends the class to zero outside its prime divisors
(F l.4259–4267, M l.1054–1057). -/
theorem seed_specializes_zero {ℓ : ℕ} {k C V : Type*} [Field k] [CharP k ℓ]
    [AddCommGroup C] [AddCommGroup V] [Module k V]
    (specialize : C →+ V) {seed : C} {numerator : ℤ}
    (annihilates : numerator • seed = 0) (good : ¬ (ℓ : ℤ) ∣ numerator) :
    specialize seed = 0 := by
  have hn : (numerator : k) ≠ 0 := fun h ↦ good ((CharP.intCast_eq_zero_iff k ℓ numerator).mp h)
  exact (smul_eq_zero.mp (by
    simpa only [map_zsmul, map_zero, ← Int.cast_smul_eq_zsmul k] using
      congrArg specialize annihilates)).resolve_left hn

/-- Number of initial indices to discard at 41 for a supplied nilpotence bound `d`
on the words used in M l.1664–1678 and X l.1415–1417. -/
def cutoff41 (d : ℕ) : ℕ := Nat.clog 41 d - 1

/-- At the chosen residue prime, each signed multiple of the indicated
Frobenius power fixes the word (M l.1671–1678). -/
theorem twist_fixes_word_of_prime (ℓ : ℕ) [Fact ℓ.Prime] {R V : Type*}
    [Ring R] [CharP R ℓ] [AddCommGroup V] [Module R V]
    (T : Rˣ) (word : V) {d : ℕ} (h : ((T : R) - 1) ^ d • word = 0)
    {z : ℤ} (hz : ((ℓ ^ Nat.clog ℓ d : ℕ) : ℤ) ∣ z) :
    (T ^ z) • word = word := by
  have hle : d ≤ ℓ ^ Nat.clog ℓ d := Nat.le_pow_clog (Fact.out : ℓ.Prime).one_lt d
  have hpow : ((T : R) - 1) ^ (ℓ ^ Nat.clog ℓ d) • word = 0 := calc
    _ = ((T : R) - 1) ^ (ℓ ^ Nat.clog ℓ d - d) • (((T : R) - 1) ^ d • word) := by
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hle]
    _ = 0 := by rw [h, smul_zero]
  rw [sub_pow_char_pow_of_commute ℓ _ (Commute.one_right (T : R)), one_pow, sub_smul,
    one_smul, sub_eq_zero] at hpow
  have hfix : T ^ (ℓ ^ Nat.clog ℓ d) ∈ MulAction.stabilizer Rˣ word :=
    MulAction.mem_stabilizer_iff.mpr hpow
  obtain ⟨q, rfl⟩ := hz
  simpa only [zpow_mul, zpow_natCast, MulAction.mem_stabilizer_iff] using zpow_mem hfix q

/-- In characteristic 41 a local nilpotence bound on a particular word suffices
to fix it under every signed multiple of the associated power (M l.1671–1678). -/
theorem twist_fixes_word {R V : Type*} [Ring R] [CharP R 41] [AddCommGroup V] [Module R V]
    (T : Rˣ) (word : V) {d : ℕ} (h : ((T : R) - 1) ^ d • word = 0)
    {z : ℤ} (hz : ((41 ^ Nat.clog 41 d : ℕ) : ℤ) ∣ z) :
    (T ^ z) • word = word := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact twist_fixes_word_of_prime 41 T word h hz

/-- The first three nontrivial nilpotence thresholds at 41
(M l.1671–1678, X l.1415–1417). -/
theorem cutoff41_examples :
    cutoff41 41 = 0 ∧ cutoff41 1681 = 1 ∧ cutoff41 68921 = 2 := by decide

end ExoticS4.SelectedTail

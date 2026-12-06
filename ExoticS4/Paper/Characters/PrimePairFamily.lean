import ExoticS4.Paper.Characters.GoodPrime
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# The prime sequence for X Proposition 3.3 and M Proposition 7.5

The residue prime is fixed after the geometric exclusions. Dirichlet then gives one
sequence in which every entry exceeds all entries in preceding pairs. The two positions
retain their bar labels regardless of the numerical order within a pair.
Index zero corresponds to index one in X l.1330–1331.
-/

namespace ExoticS4.Characters

/-- Arithmetic witnesses for X l.1330–1331, 1355–1363. The periods and reference
residues are supplied by the auxiliary points. -/
structure PrimePairFamily (ℓ a b r s : ℕ) where
  /-- Knot parameter on bar 03. -/
  left : ℕ → ℕ
  /-- Knot parameter on bar 12. -/
  right : ℕ → ℕ
  /-- Both entries exceed the residue characteristic and 4. -/
  lower (i) : max ℓ 4 < min (left i) (right i)
  /-- The entries on the two labeled bars are distinct. -/
  within_pair (i) : left i ≠ right i
  /-- Every entry of the next pair exceeds both entries of this pair. -/
  between_pairs (i) : max (left i) (right i) < min (left (i + 1)) (right (i + 1))
  /-- Bar 03 has prime parameter. -/
  prime_left (i) : (left i).Prime
  /-- Bar 12 has prime parameter. -/
  prime_right (i) : (right i).Prime
  /-- Preserve the first auxiliary point's period. -/
  period_left (i) : left i ≡ r [MOD a]
  /-- Preserve the second auxiliary point's period. -/
  period_right (i) : right i ≡ s [MOD b]
  /-- Required prime power at the first parameter. -/
  power_left (i) : ℓ ^ (i + 1) ∣ left i - 1
  /-- Required prime power at the second parameter. -/
  power_right (i) : ℓ ^ (i + 1) ∣ right i - 1

namespace PrimePairFamily

/-- Extend a prescribed first pair by choosing each later pair above all the earlier entries
(X l.1330–1331, 1359–1363). The supply may choose increasing pairs even if the first is reversed. -/
noncomputable def ofFirstPair {ℓ a b r s p q : ℕ}
    (lower : max ℓ 4 < min p q) (distinct : p ≠ q)
    (primeLeft : p.Prime) (primeRight : q.Prime)
    (periodLeft : p ≡ r [MOD a]) (periodRight : q ≡ s [MOD b])
    (powerLeft : ℓ ∣ p - 1) (powerRight : ℓ ∣ q - 1)
    (supply : ∀ i N : ℕ, ∃ p q : ℕ, N < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      p ≡ r [MOD a] ∧ q ≡ s [MOD b] ∧ ℓ ^ i ∣ p - 1 ∧ ℓ ^ i ∣ q - 1) :
    PrimePairFamily ℓ a b r s :=
  let choosePair (i bound : ℕ) := supply (i + 2) (max bound (max ℓ 4))
  let entry (i bound : ℕ) := ((choosePair i bound).choose, (choosePair i bound).choose_spec.choose)
  let pair : ℕ → ℕ × ℕ := Nat.rec (p, q) fun i prev ↦ entry i (max prev.1 prev.2)
  let spec (i : ℕ) := (choosePair i (max (pair i).1 (pair i).2)).choose_spec.choose_spec
  { left i := (pair i).1
    right i := (pair i).2
    lower
      | 0 => lower
      | i + 1 => (le_max_right _ _).trans_lt <|
          lt_min_iff.mpr ⟨(spec i).1, (spec i).1.trans (spec i).2.1⟩
    within_pair
      | 0 => distinct
      | i + 1 => (spec i).2.1.ne
    between_pairs i := lt_min_iff.mpr
      ⟨(le_max_left _ _).trans_lt (spec i).1,
        (le_max_left _ _).trans_lt ((spec i).1.trans (spec i).2.1)⟩
    prime_left
      | 0 => primeLeft
      | i + 1 => (spec i).2.2.1
    prime_right
      | 0 => primeRight
      | i + 1 => (spec i).2.2.2.1
    period_left
      | 0 => periodLeft
      | i + 1 => (spec i).2.2.2.2.1
    period_right
      | 0 => periodRight
      | i + 1 => (spec i).2.2.2.2.2.1
    power_left
      | 0 => (pow_one ℓ).symm ▸ powerLeft
      | i + 1 => (spec i).2.2.2.2.2.2.1
    power_right
      | 0 => (pow_one ℓ).symm ▸ powerRight
      | i + 1 => (spec i).2.2.2.2.2.2.2 }

/-- Assemble levelwise certificates into one sequence (X l.1359–1363). -/
noncomputable def ofUnboundedPairs {ℓ a b r s : ℕ}
    (supply : ∀ i N : ℕ, ∃ p q : ℕ, N < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      p ≡ r [MOD a] ∧ q ≡ s [MOD b] ∧ ℓ ^ i ∣ p - 1 ∧ ℓ ^ i ∣ q - 1) :
    PrimePairFamily ℓ a b r s :=
  let first := supply 1 (max ℓ 4)
  let h := first.choose_spec.choose_spec
  ofFirstPair (lt_min_iff.mpr ⟨h.1, h.1.trans h.2.1⟩) h.2.1.ne h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 (by simpa only [pow_one] using h.2.2.2.2.2.2.1)
    (by simpa only [pow_one] using h.2.2.2.2.2.2.2) supply

/-- Every prime at an earlier index is smaller than both later primes
(X l.1330–1331, 1361–1363). -/
theorem max_lt_later_min {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    {i j : ℕ} (h : i < j) : max (P.left i) (P.right i) < min (P.left j) (P.right j) :=
  have hm : StrictMono (fun n ↦ min (P.left n) (P.right n)) :=
    strictMono_nat_of_lt_succ fun n ↦
      ((min_le_left ..).trans (le_max_left ..)).trans_lt (P.between_pairs n)
  (P.between_pairs i).trans_le (hm.monotone h)

/-- The parameters of the indicated bars at different indices are strictly ordered
(X l.1330–1331). -/
theorem right_lt_later_left {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    {i j : ℕ} (h : i < j) : P.right i < P.left j :=
  ((le_max_right ..).trans_lt (P.max_lt_later_min h)).trans_le (min_le_left ..)

/-- Discard any finite initial segment and preserve the indexed lower bounds of X l.1415–1417. -/
def tail {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s) (N : ℕ) : PrimePairFamily ℓ a b r s where
  left i := P.left (N + i)
  right i := P.right (N + i)
  lower i := P.lower (N + i)
  within_pair i := P.within_pair (N + i)
  between_pairs i := P.between_pairs (N + i)
  prime_left i := P.prime_left (N + i)
  prime_right i := P.prime_right (N + i)
  period_left i := P.period_left (N + i)
  period_right i := P.period_right (N + i)
  power_left i := (pow_dvd_pow ℓ (by omega : i + 1 ≤ N + i + 1)).trans (P.power_left (N + i))
  power_right i := (pow_dvd_pow ℓ (by omega : i + 1 ≤ N + i + 1)).trans (P.power_right (N + i))

private theorem prime_pow_dvd_twist {ℓ p n : ℕ} (hodd : Odd ℓ)
    (hp : p.Prime) (hp4 : 4 < p) (h : ℓ ^ n ∣ p - 1) :
    ℓ ^ n ∣ (p - 1) / 2 :=
  have h2 : 2 ∣ p - 1 := (hp.even_sub_one (by omega)).two_dvd
  (Nat.dvd_div_iff_mul_dvd h2).mpr <|
    ((Nat.coprime_two_left.mpr hodd).pow_right n).mul_dvd_of_dvd_of_dvd h2 h

/-- Every index at or above `e - 1` has the required divisibility on both actual
twist exponents (X l.1415–1417, M l.1675–1678). -/
theorem pow_dvd_twists {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    (hodd : Odd ℓ) {e i : ℕ} (hi : e - 1 ≤ i) :
    ℓ ^ e ∣ (P.left i - 1) / 2 ∧ ℓ ^ e ∣ (P.right i - 1) / 2 :=
  have h4 := (le_max_right ℓ 4).trans_lt (P.lower i)
  have he : ℓ ^ e ∣ ℓ ^ (i + 1) := pow_dvd_pow ℓ (by omega)
  ⟨prime_pow_dvd_twist hodd (P.prime_left i) (h4.trans_le (min_le_left ..))
      (he.trans (P.power_left i)),
    prime_pow_dvd_twist hodd (P.prime_right i) (h4.trans_le (min_le_right ..))
      (he.trans (P.power_right i))⟩

/-- The minimum of the two valuations of the actual twist exponents tends to infinity,
as required in M l.559–583, 1637–1651. -/
theorem tendsto_min_twist_valuation {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    (hℓ : ℓ.Prime) (hodd : Odd ℓ) :
    Filter.Tendsto (fun i ↦ min (multiplicity ℓ ((P.left i - 1) / 2))
      (multiplicity ℓ ((P.right i - 1) / 2))) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (f := id) (fun i ↦
    have h4 := (le_max_right ℓ 4).trans_lt (P.lower i)
    have hl : 4 < P.left i := h4.trans_le (min_le_left ..)
    have hr : 4 < P.right i := h4.trans_le (min_le_right ..)
    have h := P.pow_dvd_twists hodd (e := i) (i := i) (Nat.sub_le ..)
    le_min ((Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one (by omega)).mp h.1)
      ((Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one (by omega)).mp h.2)) Filter.tendsto_id

end PrimePairFamily

end ExoticS4.Characters

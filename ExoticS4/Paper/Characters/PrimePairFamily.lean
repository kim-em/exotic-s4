import ExoticS4.Paper.Characters.GoodPrime
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# The prime sequence for X Proposition 3.3 and M Proposition 7.5

The residue prime is fixed after the geometric exclusions. Dirichlet then gives one
interleaved sequence, in which every entry exceeds all entries in preceding pairs.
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
  /-- Each new pair starts beyond both the residue characteristic and 4. -/
  lower (i) : max ℓ 4 < left i
  /-- Both entries are distinct. -/
  within_pair (i) : left i < right i
  /-- The next pair starts beyond this pair. -/
  between_pairs (i) : right i < left (i + 1)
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

/-- Assemble levelwise certificates into one sequence. Each chosen pair is the lower
bound for the following choice (X l.1359–1363). -/
noncomputable def of_unbounded_pairs {ℓ a b r s : ℕ}
    (supply : ∀ i N : ℕ, ∃ p q : ℕ, N < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      p ≡ r [MOD a] ∧ q ≡ s [MOD b] ∧ ℓ ^ i ∣ p - 1 ∧ ℓ ^ i ∣ q - 1) :
    PrimePairFamily ℓ a b r s :=
  let choosePair (i N : ℕ) := supply (i + 1) (max N (max ℓ 4))
  let next (i N : ℕ) := (choosePair i N).choose_spec.choose
  let bound : ℕ → ℕ := Nat.rec 0 next
  let spec (i : ℕ) := (choosePair i (bound i)).choose_spec.choose_spec
  { left i := (choosePair i (bound i)).choose
    right i := next i (bound i)
    lower i := (le_max_right ..).trans_lt (spec i).1
    within_pair i := (spec i).2.1
    between_pairs i := (le_max_left (bound (i + 1)) _).trans_lt (spec (i + 1)).1
    prime_left i := (spec i).2.2.1
    prime_right i := (spec i).2.2.2.1
    period_left i := (spec i).2.2.2.2.1
    period_right i := (spec i).2.2.2.2.2.1
    power_left i := (spec i).2.2.2.2.2.2.1
    power_right i := (spec i).2.2.2.2.2.2.2 }

/-- Every prime at an earlier index is smaller than both later primes
(X l.1330–1331, 1361–1363). -/
theorem right_lt_later_left {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    {i j : ℕ} (h : i < j) : P.right i < P.left j :=
  have hm : StrictMono P.left :=
    strictMono_nat_of_lt_succ fun n ↦ (P.within_pair n).trans (P.between_pairs n)
  (P.between_pairs i).trans_le (hm.monotone h)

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

private theorem le_twist_valuation {ℓ p n : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hp : p.Prime) (hp4 : 4 < p) (h : ℓ ^ n ∣ p - 1) :
    n ≤ multiplicity ℓ ((p - 1) / 2) :=
  have h2 : 2 ∣ p - 1 := (hp.even_sub_one (by omega)).two_dvd
  (Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one (by omega)).mp <|
    (Nat.dvd_div_iff_mul_dvd h2).mpr <|
      ((Nat.coprime_two_left.mpr hodd).pow_right n).mul_dvd_of_dvd_of_dvd h2 h

/-- The minimum of the two valuations of the actual twist exponents tends to infinity,
as required in M l.559–583, 1637–1651. -/
theorem tendsto_min_twist_valuation {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    (hℓ : ℓ.Prime) (hodd : Odd ℓ) :
    Filter.Tendsto (fun i ↦ min (multiplicity ℓ ((P.left i - 1) / 2))
      (multiplicity ℓ ((P.right i - 1) / 2))) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (f := id) (fun i ↦
    have h4 := (le_max_right ℓ 4).trans_lt (P.lower i)
    le_min (Nat.le_succ i |>.trans <|
      le_twist_valuation hℓ hodd (P.prime_left i) h4 (P.power_left i))
      (Nat.le_succ i |>.trans <| le_twist_valuation hℓ hodd (P.prime_right i)
        (h4.trans (P.within_pair i)) (P.power_right i))) Filter.tendsto_id

end PrimePairFamily

end ExoticS4.Characters

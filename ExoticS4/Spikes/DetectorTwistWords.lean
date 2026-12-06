import ExoticS4.Spikes.U04Periodic

/-!
# An exact fixed-word test on the numerical detector family

The four initial exponents have 41-adic valuation two. On a locally unipotent
word, fixing any one initial twist is equivalent to fixing the 1681st power.
This tests all four twists at every index of the selected family (X l.1415–1417,
M l.1664–1678).
-/

namespace ExoticS4.Spikes.RetainedDetector

open Characters

private def signedTwists (p q : ℕ) : List ℤ :=
  let m := (((p - 1) / 2 : ℕ) : ℤ)
  let n := (((q - 1) / 2 : ℕ) : ℤ)
  [m, -4 * m, n, -4 * n]

/-- The four signed twists in M l.1675–1678 at the proposed first pair. -/
def detectorTwists : List ℤ := signedTwists DetectionPrimes.bar03 DetectionPrimes.bar12

/-- M l.1671–1678. The actual first pair has two factors of 41 on both bars.
For an individual word this allows the stronger bound 1681. -/
theorem detector_twist_fixes_word {R V : Type*} [Ring R] [CharP R 41] [AddCommGroup V]
    [Module R V] (T : Rˣ) (word : V) {d : ℕ} (hd : d ≤ 41 ^ 2)
    (hn : ((T : R) - 1) ^ d • word = 0) {z : ℤ} (hz : z ∈ detectorTwists) :
    (T ^ z) • word = word :=
  SelectedTail.twist_fixes_word T word hn <|
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 41 (Nat.clog_le_of_le_pow hd))).trans
      (U04Periodic.detection_twist_divisibility z hz).1

/-- The extra factor at index zero and the indexed bounds at every later pair give a
uniform square divisor on the whole ordered family (X l.1330–1331, M l.1675–1678). -/
theorem detectionFamily_square_dvd (i : ℕ) :
    41 ^ 2 ∣ (U04Periodic.detectionFamily.left i - 1) / 2 ∧
    41 ^ 2 ∣ (U04Periodic.detectionFamily.right i - 1) / 2 :=
  match i with
  | 0 => by decide +kernel
  | j + 1 => U04Periodic.detectionFamily.pow_dvd_twists (by decide)
      (Nat.succ_le_succ (Nat.zero_le j))

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem mem_of_coprime_zpowers {G : Type*} [Group G] {S : Subgroup G} {g : G}
    {a b : ℤ} (hc : IsCoprime a b) (ha : g ^ a ∈ S) (hb : g ^ b ∈ S) : g ∈ S := by
  obtain ⟨m, n, h⟩ := hc
  have hh := S.mul_mem (S.zpow_mem ha m) (S.zpow_mem hb n)
  rwa [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm a m, mul_comm b n, h, zpow_one] at hh

variable {R V : Type*} [Ring R] [CharP R 41] [AddCommGroup V] [Module R V]
  (T : Rˣ) (word : V)

private theorem square_power_fixes_iff :
    (T ^ (1681 : ℤ)) • word = word ↔ ((T : R) - 1) ^ 1681 • word = 0 := by
  change _ ↔ ((T : R) - 1) ^ (41 ^ 2) • word = 0
  rw [sub_pow_char_pow_of_commute 41 _ (Commute.one_right (T : R)), one_pow, sub_smul,
    one_smul, sub_eq_zero]
  rfl

/-- At each of the four initial signed exponents, the nilpotence test of order
1681 is necessary and sufficient for fixation of a locally unipotent word. -/
theorem detector_twist_fixes_word_iff (hn : ∃ d : ℕ, ((T : R) - 1) ^ d • word = 0)
    {z : ℤ} (hz : z ∈ detectorTwists) :
    (T ^ z) • word = word ↔ ((T : R) - 1) ^ 1681 • word = 0 := by
  constructor
  · intro h
    obtain ⟨hdvd, hnext⟩ := U04Periodic.detection_twist_divisibility z hz
    obtain ⟨k, rfl⟩ := hdvd
    have hc : IsCoprime k (41 : ℤ) := by
      apply IsCoprime.symm
      apply (show Prime (41 : ℤ) by norm_num).coprime_iff_not_dvd.mpr
      rintro ⟨t, rfl⟩
      exact hnext ⟨t, by ring⟩
    obtain ⟨d, hd⟩ := hn
    let e := Nat.clog 41 d
    let S := MulAction.stabilizer Rˣ word
    have hpow : T ^ ((41 : ℤ) ^ e) ∈ S := by
      apply MulAction.mem_stabilizer_iff.mpr
      exact SelectedTail.twist_fixes_word T word hd (by simp [e])
    apply (square_power_fixes_iff T word).mp
    apply MulAction.mem_stabilizer_iff.mp
    apply mem_of_coprime_zpowers (show IsCoprime k ((41 : ℤ) ^ e) from hc.pow_right)
    · rw [← zpow_mul]
      exact h
    · rw [← zpow_mul, mul_comm, zpow_mul]
      exact S.zpow_mem hpow _
  · intro h
    exact detector_twist_fixes_word T word (le_refl 1681) h hz

/-- On the same word the two positive exponents suffice without a prior
nilpotence witness. After division by 1681 their factors are 83 and 6. -/
theorem both_positive_twists_fix_iff :
    ((T ^ (((DetectionPrimes.bar03 - 1) / 2 : ℕ) : ℤ)) • word = word ∧
      (T ^ (((DetectionPrimes.bar12 - 1) / 2 : ℕ) : ℤ)) • word = word) ↔
        ((T : R) - 1) ^ 1681 • word = 0 := by
  constructor
  · rintro ⟨hl, hr⟩
    apply (square_power_fixes_iff T word).mp
    apply MulAction.mem_stabilizer_iff.mp
    apply mem_of_coprime_zpowers (show IsCoprime (83 : ℤ) 6 by norm_num)
    · rw [← zpow_mul]
      exact hl
    · rw [← zpow_mul]
      exact hr
  · intro hn
    exact ⟨detector_twist_fixes_word T word (le_refl 1681) hn (by decide),
      detector_twist_fixes_word T word (le_refl 1681) hn (by decide)⟩

/-- The four signed exponents at the indicated member of the numerical family. -/
noncomputable def familyTwists (i : ℕ) : List ℤ :=
  signedTwists (U04Periodic.detectionFamily.left i) (U04Periodic.detectionFamily.right i)

/-- Testing one initial twist on a locally unipotent word decides its fixation
under every signed twist at every index of this particular family, including zero. -/
theorem detector_twist_fixes_iff_all_family_twists
    (hn : ∃ d : ℕ, ((T : R) - 1) ^ d • word = 0) {z : ℤ} (hz : z ∈ detectorTwists) :
    (T ^ z) • word = word ↔ ∀ i, ∀ t ∈ familyTwists i, (T ^ t) • word = word := by
  refine ⟨fun h i t ht => ?_, fun h => h 0 z hz⟩
  have hfix := (square_power_fixes_iff T word).mpr
    ((detector_twist_fixes_word_iff T word hn hz).mp h)
  obtain ⟨hm, hn'⟩ := detectionFamily_square_dvd i
  have hm' := Int.natCast_dvd_natCast.mpr hm
  have hn'' := Int.natCast_dvd_natCast.mpr hn'
  have ht' : (1681 : ℤ) ∣ t := by
    simp only [familyTwists, signedTwists, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hm'
    · exact dvd_mul_of_dvd_right hm' _
    · exact hn''
    · exact dvd_mul_of_dvd_right hn'' _
  obtain ⟨u, rfl⟩ := ht'
  rw [zpow_mul]
  exact MulAction.mem_stabilizer_iff.mp <|
    (MulAction.stabilizer Rˣ word).zpow_mem (MulAction.mem_stabilizer_iff.mpr hfix) u

end ExoticS4.Spikes.RetainedDetector

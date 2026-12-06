import ExoticS4.Paper.Characters.PrimePairFamily
import ExoticS4.Paper.SelectedTail

/-!
# A common twist cutoff for a finite collection of transfer words

The two half-twists at each selected prime pair have growing divisibility at
the chosen residue characteristic (X l.1415–1417). On the finite collection
of test words of M l.1664–1678, the nilpotence exponent can depend on the
word, its coefficient ring, and its acting unit.
-/

namespace ExoticS4.Characters.PrimePairFamily

/-- For a finite collection of transfer words, one cutoff fixes all of them
under every signed multiple of either bar's half-twist. Each word only
requires its own local nilpotence witness (X l.1415–1417, M l.1664–1678). -/
theorem eventually_fixes_finite_twist_words {ℓ a b r s : ℕ} [Fact ℓ.Prime]
    (P : PrimePairFamily ℓ a b r s) (hodd : Odd ℓ) {ι : Type*} [Finite ι]
    {R V : ι → Type*} [∀ j, Ring (R j)] [∀ j, CharP (R j) ℓ]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (R j) (V j)]
    (T : ∀ j, (R j)ˣ) (word : ∀ j, V j)
    (h : ∀ j, ∃ d : ℕ, ((T j : R j) - 1) ^ d • word j = 0) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j (z : ℤ),
      (((P.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨ (((P.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
        (T j ^ z) • word j = word j := by
  classical
  let := Fintype.ofFinite ι
  choose d hd using h
  let cutoff j := Nat.clog ℓ (d j) - 1
  refine ⟨Finset.univ.sup cutoff, ?_⟩
  intro i hi j z hz
  have hj : cutoff j ≤ i := (Finset.le_sup (f := cutoff) (Finset.mem_univ j)).trans hi
  obtain ⟨hleft, hright⟩ := P.pow_dvd_twists hodd hj
  apply SelectedTail.twist_fixes_word_of_prime ℓ (T j) (word j) (hd j)
  exact hz.elim (Int.natCast_dvd_natCast.mpr hleft).trans
    (Int.natCast_dvd_natCast.mpr hright).trans

end ExoticS4.Characters.PrimePairFamily

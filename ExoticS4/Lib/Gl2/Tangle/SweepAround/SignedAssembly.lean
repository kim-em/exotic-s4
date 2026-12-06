/- The signed matrix calculation of MWW Theorem 3.3 (lines 709–752). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Signs
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Support
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ZeroSupport

/-!
# Signed front and back transfers

Use the grade-zero support of the end clips to restrict the middle to its
grade-preserving part. The first half of each palindromic exterior state
determines the sign at each end. A nonzero middle component preserves this
half-state, so the two signs cancel in the actual foam-valued matrix product.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

variable {A : Type*} [Category A] [Preadditive A]
  {V M N W : Mat_ A}

/-- The RII count of turnbacks in one half of a palindromic resolution
(MWW Lemma 3.11, lines 586–601). -/
def halfTurnbackCount {n : ℕ} (state : Fin n → Bool) : ℕ :=
  ∑ i, (state i).toNat

/-- A palindromic state contains twice the number of turnbacks in its first
half (MWW Lemma 3.11, lines 586–601). -/
theorem turnbackCount_of_palindrome {n : ℕ} (state : Fin (n + n) → Bool)
    (h : ∀ i : Fin n, state (Fin.natAdd n i) = state (Fin.castAdd n i.rev)) :
    halfTurnbackCount state = 2 * halfTurnbackCount (state ∘ Fin.castAdd n) :=
  calc
    _ = (∑ i : Fin n, (state (Fin.castAdd n i)).toNat) +
        ∑ i : Fin n, (state (Fin.natAdd n i)).toNat :=
      Fin.sum_univ_add (fun i => (state i).toNat)
    _ = (∑ i : Fin n, (state (Fin.castAdd n i)).toNat) +
        ∑ i : Fin n, (state (Fin.castAdd n i.rev)).toNat :=
      congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => congrArg Bool.toNat (h i))
    _ = 2 * halfTurnbackCount (state ∘ Fin.castAdd n) :=
      (congrArg (_ + ·)
        (Equiv.sum_comp Fin.revPerm fun i => (state (Fin.castAdd n i)).toNat)).trans
          (Nat.two_mul _).symm

/-- On the palindromic support of the two RII clips, the preserved spectator
half determines the entire external state (MWW lines 723–736). -/
theorem palindrome_eq_of_half {n : ℕ} {s t : Fin (n + n) → Bool}
    (hs : ∀ i : Fin n, s (Fin.natAdd n i) = s (Fin.castAdd n i.rev))
    (ht : ∀ i : Fin n, t (Fin.natAdd n i) = t (Fin.castAdd n i.rev))
    (h : ∀ i : Fin n, s (Fin.castAdd n i) = t (Fin.castAdd n i)) : s = t :=
  funext (Fin.addCases h fun i => (hs i).trans ((h i.rev).trans (ht i).symm))

/-- On an equal-grade RIII component, a phase on either of the two external
crossings gives the same coefficient after applying it at both endpoints
(MWW Proposition 3.13, lines 686–694). -/
theorem riiSign_active_pair {a b c d : Bool}
    (h : a.toNat + b.toNat = c.toNat + d.toNat) :
    (riiSign (R := ℤ) (a.toNat + c.toNat)) = riiSign (b.toNat + d.toNat) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [riiSign]

/-- Apply the sign of the arriving half-state to an entrance matrix. -/
def signedEntrance {n : ℕ} (a : V ⟶ M) (state : M.ι → Fin n → Bool) : V ⟶ M :=
  fun i j => (riiSign (R := ℤ) (halfTurnbackCount (state j))) • a i j

/-- Apply the sign of the leaving half-state to an exit matrix. -/
def signedExit {n : ℕ} (b : N ⟶ W) (state : N.ι → Fin n → Bool) : N ⟶ W :=
  fun i j => (riiSign (R := ℤ) (halfTurnbackCount (state i))) • b i j

private theorem paired_signs_comp {X Y Z T : A} (a : X ⟶ Y) (m : Y ⟶ Z) (b : Z ⟶ T)
    (c d : ℕ) (h : m ≠ 0 → c = d) :
    (((riiSign (R := ℤ) c) • a) ≫ m) ≫ ((riiSign (R := ℤ) d) • b) =
      (a ≫ m) ≫ b := by
  by_cases hm : m = 0
  · simp only [hm, Limits.comp_zero, Limits.zero_comp]
  · simp only [h hm, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, riiSign_sq,
      one_smul]

private theorem signed_sandwich {n : ℕ} (a : V ⟶ M) (m : M ⟶ N) (b : N ⟶ W)
    (s : M.ι → Fin n → Bool) (t : N.ι → Fin n → Bool) (h : Preserves s t m) :
    (signedEntrance a s ≫ m) ≫ signedExit b t = (a ≫ m) ≫ b := by
  funext i l
  simp only [Mat_.comp_apply, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    paired_signs_comp (a i j) (m j k) (b k l) _ _ (fun hn =>
      congrArg halfTurnbackCount (h j k hn))

/-- The half-state support in MWW lines 723–736 passes to the grade-preserving part. -/
theorem Preserves.gradePart {S : Type*} {s : M.ι → S} {t : N.ι → S} {f : M ⟶ N}
    (h : Preserves s t f) (p : M.ι → ℤ) (q : N.ι → ℤ) :
    Preserves s t (gradePart p q f) :=
  fun i j hn => h i j (fun hf => hn (by simp only [SweepAround.gradePart, hf, ite_self]))

/-- The full foam-valued front/back matrix equality from MWW lines 713–739.
The entrance and exit include the corresponding R1 maps after transporting
their decorations. The common middle matrix may be a composite of filtered
comparisons. The signs use the actual half-states at its ends. -/
theorem signed_sweep_sandwich_eq {n : ℕ}
    {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ}
    (comparison : FilteredComparison pM mM pN mN)
    (a : V ⟶ M) (b : N ⟶ W) (s : M.ι → Fin n → Bool) (t : N.ι → Fin n → Bool)
    (ha : ∀ i j, a i j ≠ 0 → pM j = 0 ∧ mM j = 0)
    (hb : ∀ k l, b k l ≠ 0 → pN k = 0 ∧ mN k = 0)
    (hstate : Preserves s t comparison.front) :
    (a ≫ comparison.front) ≫ b =
      (signedEntrance a s ≫ comparison.back) ≫ signedExit b t :=
  calc
    _ = (a ≫ gradePart pM pN comparison.front) ≫ b :=
      zeroSupported_sandwich comparison.front (fun i j h => (ha i j h).1)
        (fun k l h => (hb k l h).1)
    _ = (signedEntrance a s ≫ gradePart pM pN comparison.front) ≫ signedExit b t :=
      (signed_sandwich a _ b s t (hstate.gradePart pM pN)).symm
    _ = (signedEntrance a s ≫ gradePart mM mN comparison.back) ≫ signedExit b t :=
      congrArg (fun m => (signedEntrance a s ≫ m) ≫ signedExit b t) comparison.agree
    _ = _ :=
      (zeroSupported_sandwich comparison.back
        (fun i j h => (ha i j (fun hz => h (by simp only [signedEntrance, hz, smul_zero]))).2)
        (fun k l h => (hb k l (fun hz => h (by simp only [signedExit, hz, smul_zero]))).2)).symm

end ExoticS4.Gl2.Tangle.SweepAround

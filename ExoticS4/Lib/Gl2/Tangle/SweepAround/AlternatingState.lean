/- The phases of consecutive RIII moves in the sweep (MWW lines 586–601, 686–752). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3EqualGrade
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SignedAssembly

/-!
# The RIII phases along the sweep

The moving strand has `2 n + 1` external crossings, ordered from right to left. An RIII move acts
on two neighbouring crossings. The raw entries of the front and back maps differ by the phase of
the first of them at both ends. Count the turnbacks at every second crossing. This count changes
by the phase of each RIII move. At a palindromic state it is the count in the first half, so the
phases of all RIII moves together are the two RII signs at the ends.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

/-- The turnback at a position of the moving strand. -/
def turnbackAt {m : ℕ} (s : Fin m → Bool) (j : ℕ) : ℕ := if h : j < m then (s ⟨j, h⟩).toNat else 0

/-- The turnbacks at every second external crossing. -/
def alternatingCount {n : ℕ} (s : Fin (2 * n + 1) → Bool) : ℕ :=
  ∑ i ∈ Finset.range n, turnbackAt s (2 * i + 1)

/-- The first half of an external state. These are the `n` rightmost crossings. -/
def firstHalf {n : ℕ} (s : Fin (2 * n + 1) → Bool) (i : Fin n) : Bool := s ⟨i, by omega⟩

/-- The `2 n` rightmost crossings have a palindromic state. The leftmost crossing is free. -/
def Palindromic {n : ℕ} (s : Fin (2 * n + 1) → Bool) : Prop :=
  ∀ i : Fin (2 * n), s i.castSucc = s i.rev.castSucc

private theorem sum_pairs (f : ℕ → ℕ) (n : ℕ) : ∑ j ∈ Finset.range (2 * n), f j =
    ∑ i ∈ Finset.range n, f (2 * i) + ∑ i ∈ Finset.range n, f (2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private theorem sum_alternate {f : ℕ → ℕ} {n : ℕ} (h : ∀ j < 2 * n, f j = f (2 * n - 1 - j)) :
    ∑ i ∈ Finset.range n, f (2 * i + 1) = ∑ i ∈ Finset.range n, f i := by
  have h₁ : ∑ i ∈ Finset.range n, f (2 * i) = ∑ i ∈ Finset.range n, f (2 * i + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [h _ (by omega)]
    exact congrArg f (by omega)
  have h₂ : ∑ i ∈ Finset.range n, f (n + i) = ∑ i ∈ Finset.range n, f i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [h _ (by omega)]
    exact congrArg f (by omega)
  have h₃ := sum_pairs f n
  rw [two_mul, Finset.sum_range_add] at h₃
  omega

/-- A palindromic state has as many turnbacks at every second crossing as in its first half
(MWW Lemma 3.11, lines 586–601). -/
theorem alternatingCount_of_palindromic {n : ℕ} {s : Fin (2 * n + 1) → Bool} (h : Palindromic s) :
    alternatingCount s = halfTurnbackCount (firstHalf s) := by
  refine (sum_alternate fun j hj => ?_).trans ?_
  · have := h ⟨j, hj⟩
    rw [turnbackAt, turnbackAt, dite_eq_left (by omega), dite_eq_left (by omega)]
    refine congrArg Bool.toNat (this.trans (congrArg s (Fin.ext ?_)))
    simp only [Fin.val_castSucc, Fin.val_rev]
    omega
  · rw [halfTurnbackCount, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => dite_eq_left (by omega)

/-- The states before and after an RIII move at the crossings `j` and `j + 1`, in equal external
degree (MWW lines 604–611, 686–694). -/
structure IsR3Move {n : ℕ} (j : ℕ) (s t : Fin (2 * n + 1) → Bool) : Prop where
  lt : j < 2 * n
  spectator : ∀ i : Fin (2 * n + 1), i.val ≠ j → i.val ≠ j + 1 → s i = t i
  degree : turnbackAt s j + turnbackAt s (j + 1) = turnbackAt t j + turnbackAt t (j + 1)

/-- The sign of the turnbacks at every second crossing changes by the phase of the RIII move. -/
theorem IsR3Move.sign_eq {R : Type*} [CommRing R] {n j : ℕ} {s t : Fin (2 * n + 1) → Bool}
    (h : IsR3Move j s t) : (riiSign (alternatingCount s) : R) * riiSign (alternatingCount t) =
      riiSign (turnbackAt s j + turnbackAt t j) := by
  have hlt := h.lt
  have hs (i : ℕ) (hi : i ≠ j) (hi' : i ≠ j + 1) : turnbackAt s i = turnbackAt t i := by
    unfold turnbackAt
    split_ifs with g
    · exact congrArg Bool.toNat (h.spectator ⟨i, g⟩ hi hi')
    · rfl
  have hm : j / 2 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hr : ∑ i ∈ (Finset.range n).erase (j / 2), turnbackAt s (2 * i + 1) =
      ∑ i ∈ (Finset.range n).erase (j / 2), turnbackAt t (2 * i + 1) :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.ne_of_mem_erase hi
      exact hs _ (by omega) (by omega)
  have hd := h.degree
  have hcs : alternatingCount s = turnbackAt s (2 * (j / 2) + 1) +
      ∑ i ∈ (Finset.range n).erase (j / 2), turnbackAt s (2 * i + 1) :=
    (Finset.add_sum_erase _ (fun i => turnbackAt s (2 * i + 1)) hm).symm
  have hct : alternatingCount t = turnbackAt t (2 * (j / 2) + 1) +
      ∑ i ∈ (Finset.range n).erase (j / 2), turnbackAt t (2 * i + 1) :=
    (Finset.add_sum_erase _ (fun i => turnbackAt t (2 * i + 1)) hm).symm
  have key : (alternatingCount s + alternatingCount t) % 2 =
      (turnbackAt s j + turnbackAt t j) % 2 := by
    rcases Nat.even_or_odd' j with ⟨c, hc | hc⟩
    · rw [show 2 * (j / 2) + 1 = j + 1 by omega] at hcs hct
      omega
    · rw [show 2 * (j / 2) + 1 = j by omega] at hcs hct
      omega
  simp only [riiSign]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two]

section Local
open ReidemeisterThree
variable {n j : ℕ} {s t : Fin (2 * n + 1) → Bool} {x y : SweepResolution}

/-- The resolutions `x` and `y` of the two sides of an RIII move in equal external degree give
such a pair of states. The internal crossing is last in `x` and first in `y` (MWW lines 604–611). -/
theorem IsR3Move.of_resolution (hj : j < 2 * n) (hxy : sweepEqualGradePair x y)
    (hs : turnbackAt s j = x.1.1.toNat) (hs' : turnbackAt s (j + 1) = x.1.2.toNat)
    (ht : turnbackAt t j = y.1.2.toNat) (ht' : turnbackAt t (j + 1) = y.2.toNat)
    (h : ∀ i : Fin (2 * n + 1), i.val ≠ j → i.val ≠ j + 1 → s i = t i) : IsR3Move j s t :=
  ⟨hj, h, by rw [hs, hs', ht, ht']; exact hxy.2⟩

/-- The phase in the local comparison of the RIII entries is the change of sign of the turnbacks at
every second crossing (MWW lines 586–601, 686–694). -/
theorem IsR3Move.sweepExternalPhase_eq {R : Type*} [CommRing R] (h : IsR3Move j s t)
    (hs : turnbackAt s j = x.1.1.toNat) (ht : turnbackAt t j = y.1.2.toNat) :
    sweepExternalPhase (R := R) x y =
      riiSign (alternatingCount s) * riiSign (alternatingCount t) := by
  rw [h.sign_eq, hs, ht, sweepExternalPhase]

end Local

variable {A : Type*} [Category A] [Preadditive A] {V M N K W : Mat_ A} {n : ℕ}

/-- Multiply a matrix by the signs of the turnbacks at every second crossing at both ends. -/
def alternatingSign (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (f : M ⟶ N) : M ⟶ N := fun i j =>
  ((riiSign (alternatingCount (s i)) : ℤ) * riiSign (alternatingCount (t j))) • f i j

/-- The signs at the middle of a composite cancel. -/
theorem alternatingSign_comp (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (u : K.ι → Fin (2 * n + 1) → Bool) (f : M ⟶ N) (g : N ⟶ K) :
    alternatingSign s t f ≫ alternatingSign t u g = alternatingSign s u (f ≫ g) := by
  funext i k
  simp only [alternatingSign, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  refine congrArg (· • (f i j ≫ g j k)) ?_
  linear_combination (riiSign (alternatingCount (s i)) * riiSign (alternatingCount (u k)) : ℤ) *
    riiSign_sq (R := ℤ) (alternatingCount (t j))

/-- The comparison of one RIII move at the crossings `j` and `j + 1` (MWW Proposition 3.13,
lines 686–694). The entries in equal external degree agree up to the phase of the first active
crossing. With the signs at both ends included in the back map, they agree. -/
def FilteredComparison.ofPhase {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} (j : ℕ)
    (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool) (f g : M ⟶ N)
    (hf : Filtered pM pN f) (hg : Filtered mM mN g)
    (hmove : ∀ i l, gradePart mM mN g i l ≠ 0 → IsR3Move j (s i) (t l))
    (hphase : ∀ i l, gradePart pM pN f i l =
      (riiSign (turnbackAt (s i) j + turnbackAt (t l) j) : ℤ) • gradePart mM mN g i l) :
    FilteredComparison pM mM pN mN where
  front := f
  back := alternatingSign s t g
  front_filtered := hf
  back_filtered := fun i l h => hg i l fun hz => h (by simp only [alternatingSign, hz, smul_zero])
  agree := by
    funext i l
    have h : gradePart mM mN (alternatingSign s t g) i l =
        ((riiSign (alternatingCount (s i)) : ℤ) * riiSign (alternatingCount (t l))) •
          gradePart mM mN g i l := by
      simp only [gradePart, alternatingSign, smul_ite, smul_zero]
    rw [hphase, h]
    by_cases hz : gradePart mM mN g i l = 0
    · rw [hz, smul_zero, smul_zero]
    · rw [(hmove i l hz).sign_eq]

/-- Between palindromic ends, the signs of the RIII moves are the two RII signs of MWW Lemma 3.11
(lines 586–601). -/
theorem signed_alternatingSign (a : V ⟶ M) (g : M ⟶ N) (b : N ⟶ W)
    (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (ha : ∀ i j, a i j ≠ 0 → Palindromic (s j)) (hb : ∀ j l, b j l ≠ 0 → Palindromic (t j)) :
    (signedEntrance a (fun i => firstHalf (s i)) ≫ alternatingSign s t g) ≫
      signedExit b (fun i => firstHalf (t i)) = (a ≫ g) ≫ b := by
  funext i l
  simp only [Mat_.comp_apply, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [signedEntrance, signedExit, alternatingSign]
  by_cases h₁ : a i j = 0
  · simp only [h₁, smul_zero, Limits.zero_comp]
  by_cases h₂ : b k l = 0
  · simp only [h₂, smul_zero, Limits.comp_zero]
  rw [← alternatingCount_of_palindromic (ha i j h₁), ← alternatingCount_of_palindromic (hb k l h₂)]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  refine (congrArg (· • ((a i j ≫ g j k) ≫ b k l)) ?_).trans (one_smul ℤ _)
  linear_combination (riiSign (alternatingCount (t k)) * riiSign (alternatingCount (t k)) : ℤ) *
    riiSign_sq (R := ℤ) (alternatingCount (s j)) + riiSign_sq (R := ℤ) (alternatingCount (t k))

/-- The front and back composites agree for the unnormalized RIII matrices (MWW lines 713–739).
The signs of the RIII moves cancel because the first half of the state is preserved. -/
theorem sweep_sandwich_eq {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ}
    (comparison : FilteredComparison pM mM pN mN) (g : M ⟶ N) (a : V ⟶ M) (b : N ⟶ W)
    (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (hback : comparison.back = alternatingSign s t g)
    (ha : ∀ i j, a i j ≠ 0 → pM j = 0 ∧ mM j = 0) (hb : ∀ k l, b k l ≠ 0 → pN k = 0 ∧ mN k = 0)
    (ha' : ∀ i j, a i j ≠ 0 → Palindromic (s j)) (hb' : ∀ j l, b j l ≠ 0 → Palindromic (t j))
    (hstate : Preserves (fun i => firstHalf (s i)) (fun i => firstHalf (t i)) comparison.front) :
    (a ≫ comparison.front) ≫ b = (a ≫ g) ≫ b := by
  rw [signed_sweep_sandwich_eq comparison a b _ _ ha hb hstate, hback]
  exact signed_alternatingSign a g b s t ha' hb'

end ExoticS4.Gl2.Tangle.SweepAround

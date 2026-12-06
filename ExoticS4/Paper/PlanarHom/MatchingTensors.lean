import ExoticS4.Paper.PlanarHom.AnnularIdentityRank
import TauCeti.Combinatorics.PlanarMatching.DyckWord
import Mathlib.Order.PiLex

/-!
# The bent matching tensors on the ordinary cut

In the ordered binary tensor basis, orient each arc from its left endpoint
to its right endpoint. The tensor puts (up,down) minus (down,up) on that arc.
Its leading word recovers the bare matching (X 1796–1801).
-/

noncomputable section

namespace ExoticS4.Matching

variable {m : ℕ}

/-- Read a crossingless disk matching in the circular boundary order. -/
private def planar (a : Matching m) : TauCeti.PlanarMatching (2 * m) :=
  ⟨⟨a.σ, a.invol, a.noFix⟩, fun _ _ hij hj => (a.noncrossing _ _ hij hj).2.not_gt⟩

/-- The up/down word with up at the first end of every arc (X 1798–1801). -/
def openingWord (a : Matching m) (i : Fin (2 * m)) : Bool := decide (i < a.σ i)

private theorem word_partner (a : Matching m) (i : Fin (2 * m)) :
    a.openingWord (a.σ i) = !a.openingWord i := by
  rcases lt_or_gt_of_ne (a.noFix i) with h | h <;> simp [openingWord, a.invol, h, h.not_gt]

private theorem word_injective : Function.Injective (openingWord (m := m)) := by
  intro a b h
  have steps : a.planar.dyckStep = b.planar.dyckStep := funext fun i =>
    if_congr (by simpa [openingWord, planar] using congrArg (· = true) (congrFun h i))
      rfl rfl
  have eqn := TauCeti.PlanarMatching.dyckStep_injective steps
  cases a; cases b
  congr 1
  exact congrArg (fun p : TauCeti.PlanarMatching (2 * m) => p.val.val) eqn

/-- Coordinates of the tensor product of the alternating forms along the arcs.
A reversed arc contributes one minus sign. -/
def tensorEntry (k : Type) [CommRing k] (a : Matching m) (w : Fin (2 * m) → Bool) : k :=
  if ∀ i, w (a.σ i) = !w i then
    (-1) ^ (Finset.univ.filter (fun i => a.openingWord i && !w i)).card
  else 0

theorem tensorEntry_opening (k : Type) [CommRing k] (a : Matching m) :
    a.tensorEntry k a.openingWord = 1 := by
  simp [tensorEntry, word_partner]

/-- Flipping any arc moves its word down in lexicographic order. At the
first disagreement a closing foot cannot flip, since its partner occurs earlier. -/
theorem word_le_opening {a : Matching m} {w : Fin (2 * m) → Bool}
    (hw : ∀ i, w (a.σ i) = !w i) : toLex w ≤ toLex a.openingWord := by
  by_contra! h
  obtain ⟨i, early, hi⟩ := h
  have pair : a.σ i < i := by
    by_contra! hle
    have : a.openingWord i = true := decide_eq_true (lt_of_le_of_ne hle (a.noFix i).symm)
    exact (not_lt_of_ge (show w i ≤ true from le_top)) (this ▸ hi : true < w i)
  have hp : a.openingWord (a.σ i) = w (a.σ i) := early (a.σ i) pair
  rw [word_partner, hw] at hp
  exact hi.ne (by simpa using congrArg Bool.not hp)

/-- Distinct matching tensors are independent over every field, including
at primes where the closed trace pairing can degenerate (X 1796–1801). -/
theorem tensorEntry_independent (k : Type) [Field k] :
    LinearIndependent k (fun a : Matching m => a.tensorEntry k) := by
  classical
  refine linearIndependent_iff.mpr fun l hl => ?_
  by_contra hn
  obtain ⟨a, ha, largest⟩ := l.support.exists_max_image (fun b => toLex b.openingWord)
    (Finsupp.support_nonempty_iff.mpr hn)
  have only (b) (hb : b ∈ l.support) (hne : b ≠ a) : b.tensorEntry k a.openingWord = 0 := by
    refine ite_eq_right (fun valid => hne (word_injective ?_))
    exact congrArg ofLex (le_antisymm (largest b hb) (word_le_opening valid))
  have at_a := congrFun hl a.openingWord
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at at_a
  rw [Finset.sum_eq_single_of_mem a ha (fun b hb hba => by rw [only b hb hba, mul_zero]),
    tensorEntry_opening, mul_one] at at_a
  exact (Finsupp.mem_support_iff.mp ha) at_a

end ExoticS4.Matching

namespace ExoticS4.Gl2.Annular

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}
  (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

/-- Named identity classes give coordinates on the ordinary normalized cut
in bidegree (0,0). The second map is the canonical cycle class. -/
def matchingClasses : (Matching m →₀ k) ≃ₗ[k] (normalizedComplex hT r).Hdeg 0 0 :=
  (normalizedIdentitySectorEquiv hT r).trans ((normalizedComplex hT r).zeroDegreeClassEquiv
    (normalizedComplex_degree_h hT r (by omega))
    (normalizedComplex_degree_delta hT r (by omega)))

/-- Evaluating the named classes of bent undotted matchings identifies the
whole degree-zero cut with the span of the alternating matching tensors.
The formula fixes the basis and its signs (X 1761–1767, 1796–1801). -/
def cutTensorEquiv : (normalizedComplex hT r).Hdeg 0 0 ≃ₗ[k]
    Submodule.span k (Set.range (fun a : Matching m => a.tensorEntry k)) :=
  (matchingClasses hT r).symm.trans
    ((LinearEquiv.ofInjective (Finsupp.linearCombination k (fun a : Matching m => a.tensorEntry k))
      (Matching.tensorEntry_independent k)).trans
        (LinearEquiv.ofEq _ _ (Finsupp.range_linearCombination ..)))

theorem cutTensorEquiv_single (a : Matching m) :
    (cutTensorEquiv hT r (matchingClasses hT r (Finsupp.single a 1))).val = a.tensorEntry k := by
  simp only [cutTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change Finsupp.linearCombination k _ (Finsupp.single a 1) = _
  simp

end ExoticS4.Gl2.Annular

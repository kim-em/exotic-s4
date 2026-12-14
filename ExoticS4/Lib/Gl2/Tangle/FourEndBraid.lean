module

public import ExoticS4.Lib.Gl2.Tangle.BlueEndpointBraid
public import TauCeti.KnotTheory.Foam.WebExpr.Basic

/-!
# A nonalternating boundary with four blue ends

Read the bottom of the rectangle from left to right and the top from
right to left. Two upward blue strands give the cyclic word `++--`, where
`+` means inward. The two bare noncrossing matchings admit different
completions. The matching with like-signed pairs has a red edge from a
merge to a split, as in the shading construction of BHPW Proposition 3.4
(l.873–886). F l.1213–1219 uses such completions for the cup bases.
-/

@[expose] public section

namespace ExoticS4.Gl2.Tangle.FourEndBraid

open Equiv

/-- The cyclic word has two consecutive incoming ends and two consecutive
outgoing ends (BHPW l.868–875; F l.1201–1204). -/
def incoming (i : Fin 4) : Bool := decide (i.val < 2)

/-- The word is balanced (BHPW l.868–875; F l.1201–1204). -/
theorem incoming_card : (Finset.univ.filter fun i => incoming i = true).card = 2 := by
  decide

/-- The bare matching pairing the two bottom ends and the two top ends
(BHPW l.873–875; F l.1203–1204). -/
def adjacent : Matching 2 where
  σ := swap 0 1 * swap 2 3
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The bare matching of the two straight strands, with the top ends
indexed in reverse cyclic order (BHPW l.873–875; F l.1203–1204). -/
def nested : Matching 2 where
  σ := swap 0 3 * swap 1 2
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The red edge of label two completes the two like-signed pairs.
The bottom merge and top split are the two turning points of the bare
matching (BHPW l.873–886; F l.1213–1214). -/
def redEdgeWeb :
    TauCeti.WebExpr ℕ [(1, true), (1, true)] [(1, true), (1, true)] :=
  .comp (.merge (show 1 + 1 = 2 from rfl)) (.split (show 1 + 1 = 2 from rfl))

/-- Both arcs of the nested matching retain their blue orientation in the
straight web (BHPW l.873–886; F l.1213–1214). -/
def straightWeb :
    TauCeti.WebExpr ℕ [(1, true), (1, true)] [(1, true), (1, true)] :=
  .id _

/-- A positive crossing of slots one and two makes the word alternating
(F l.1257–1262). -/
def middleCrossing : List (BraidLetter (Fin 3)) := [(1, true)]

/-- The chosen crossing transports the inward arrows to even slots
(F l.1257–1262). -/
theorem middleCrossing_alternates (j : Fin 4) :
    BraidLetter.orientationAfter incoming middleCrossing j = decide (j.val % 2 = 0) := by
  decide +revert

/-- The crossing exchanges the ends of the inner pair of the nested
matching, preserving its pairing (F l.1257–1262). -/
theorem middleCrossing_nested (i : Fin 4) :
    nested.σ (BraidLetter.endpointPermutation middleCrossing i) =
      BraidLetter.endpointPermutation middleCrossing (nested.σ i) := by
  decide +revert

/-- The two pairs of the red-edge web interleave after this crossing
(F l.1213–1214, 1257–1262). -/
theorem middleCrossing_adjacent (i : Fin 4) :
    BraidLetter.endpointPermutation middleCrossing (adjacent.σ i) =
      (swap 0 2 * swap 1 3 : Perm (Fin 4)) (BraidLetter.endpointPermutation middleCrossing i) := by
  decide +revert

private theorem incoming_adjacent (i : Fin 4) : incoming (adjacent.σ i) = incoming i := by
  decide +revert

/-- The endpoint pairs of the red-edge web still have like signs after
any braid. A blue oriented interval would have opposite signs
(F l.1191–1196, 1213–1214, 1257–1262). -/
theorem orientationAfter_adjacent (w : List (BraidLetter (Fin 3))) (i : Fin 4) :
    BraidLetter.orientationAfter incoming w
        (BraidLetter.endpointPermutation w (adjacent.σ i)) =
      BraidLetter.orientationAfter incoming w (BraidLetter.endpointPermutation w i) := by
  simpa only [BraidLetter.orientationAfter, Equiv.symm_apply_apply] using incoming_adjacent i

/-- An endpoint braid alternating the word cannot send the red-edge
matching to a planar cup matching by transporting its endpoint pairs.
This is an obstruction to identifying the cup generators by relabelling
in the rounded Hom comparison (F l.1213–1219, 1257–1262). -/
theorem no_planar_transport_adjacent (w : List (BraidLetter (Fin 3)))
    (alternates : ∀ j, BraidLetter.orientationAfter incoming w j = decide (j.val % 2 = 0))
    (b : Matching 2) :
    ¬ ∀ i, b.σ (BraidLetter.endpointPermutation w i) =
      BraidLetter.endpointPermutation w (adjacent.σ i) := by
  intro transport
  have same := orientationAfter_adjacent w 0
  rw [← transport 0, alternates, alternates] at same
  have parity := Iff.of_eq (congrArg (· = true) same)
  simp only [decide_eq_true_eq, ← Nat.even_iff, b.even_apply_iff] at parity
  exact iff_not_self parity.symm

end ExoticS4.Gl2.Tangle.FourEndBraid

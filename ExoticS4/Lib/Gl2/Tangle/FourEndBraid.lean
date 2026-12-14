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

end ExoticS4.Gl2.Tangle.FourEndBraid

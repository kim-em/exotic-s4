module

public import ExoticS4.Lib.Gl2.Tangle.FourEndBraid
public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse

/-!
# The middle crossing on the red-edge generator

For the word `++--`, insert the middle crossing at slots 1 and 2.
On the red-edge generator the smoothing that continues through the braid
without exchanging slots pairs `(01)(23)`. The oriented smoothing joins
the two old middle slots and the two new middle slots. This pairs
`(03)(12)`, with no internal circle. We use the actual crossing cone, with
its saddle and framing shifts (F l.1213–1219, 1257–1262, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FourEndBraid

open CategoryTheory Equiv FoamCat

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The braid on the red-edge generator, in the alternating boundary
coordinates `false ↦ (0,1)` and `true ↦ (2,3)` for the incoming and
outgoing cuts (F l.1257–1262, 1281–1283). -/
def braidedRedEdge : Diagram P k Bool :=
  .positive twoArcs false true Bool.false_ne_true

/-- The positive cone contains the adjacent matching in homological degree
`-1`, with quantum shift `q` (F l.1281–1282). -/
theorem braidedRedEdge_first :
    (braidedRedEdge (P := P) (k := k)).complex.X.X false = twoArcs.shiftBy (-1) := rfl

/-- Joining the two old middle ends connects 0 to 3, leaving the new
middle ends paired. This is the nested matching in degree zero
(F l.1257–1262, 1281–1282). -/
theorem braidedRedEdge_last :
    (braidedRedEdge (P := P) (k := k)).complex.X.X true = swapArcs := by
  change (⟨Bool, ⟨swap false true * 1, Function.Embedding.refl Bool⟩, (-1 : ℤ) + 1⟩ :
    FoamCat P k Bool) = _
  rw [mul_one]
  rfl

end ExoticS4.Gl2.Tangle.FourEndBraid

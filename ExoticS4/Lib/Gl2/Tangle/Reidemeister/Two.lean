/-
Reidemeister II for the gl₂ tangle complexes (paper F, l.1272-1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Resolution
public import ExoticS4.Lib.Gl2.Tangle.Local

/-!
# Reidemeister II

Two crossings of opposite signs bounding a bigon are homotopy equivalent to `swapArcs`, with no
shift. There are two cases, according to the orientation of the two strands: the resolution
`(twoArcs, swapArcs)`, which is the diagram after the move, is the oriented resolution when the
strands are parallel, and the resolution with the circle is the oriented one when they are
antiparallel.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Reidemeister II for antiparallel strands: the oriented resolution is `(swapArcs, twoArcs)`,
with the circle. -/
theorem reidemeisterTwo_antiparallel :
    Nonempty (Cx.HEquiv (bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀)
      (Cx.single swapArcs 0)) := by
  sorry

/-- Reidemeister II for parallel strands: the oriented resolution is `(twoArcs, swapArcs)`, the
diagram after the move. -/
theorem reidemeisterTwo_parallel :
    Nonempty (Cx.HEquiv
      (bigon ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
        (swapArcs.negCrossing Bool.false_ne_true))
      (Cx.single swapArcs 0)) := by
  sorry

end ExoticS4.Gl2.Tangle.FoamCat

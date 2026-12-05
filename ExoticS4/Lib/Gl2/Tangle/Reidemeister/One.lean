/-
Reidemeister I for the gl₂ tangle complexes, in the framed normalization of paper F, l.1282.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Reidemeister I

"A positive framing curl shifts by `q⁻¹` in the uncentered convention, with no shift in `h`"
(F l.1282). Shift `n` in `FoamCat` is `q⁻ⁿ` in the convention of F, so the positive curl is the
strand with shift `1` and the negative curl is the strand with shift `-1`, both in `h = 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Reidemeister I, positive curl (F l.1282). -/
theorem reidemeisterOne_pos :
    Nonempty (Cx.HEquiv (posCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy 1) 0)) := by
  sorry

/-- Reidemeister I, negative curl (F l.1282). -/
theorem reidemeisterOne_neg :
    Nonempty (Cx.HEquiv (negCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy (-1)) 0)) := by
  sorry

end ExoticS4.Gl2.Tangle.FoamCat

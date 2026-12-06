module

public import ExoticS4.Spikes.AlternatingR3Bigon
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedNormalization

/-!
# The printed mixed primitive in ETW (3-6)

ETW lines 1571–1584 and 1622–1626. The crossing labels 6, 0, 4 of the
printed central triangle have signs (+,+,−) in grouped 121 order. Substitute
the actual mixed Gaussian equivalence and its independently proved two
normalizations into the five primitive entries in the same completion.
-/

@[expose] public noncomputable section
namespace ExoticS4.Spikes.AlternatingR3

open Gl2 Gl2.Tangle ReidemeisterThree

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

private theorem printed_of_normalization (r : Bool) (colors : Fin 3 → Bool)
    (e : Cx.HEquiv (MovieTool.R3Input.leftSigned (P := P) (k := k) true true false).complex
      (MovieTool.R3Input.rightSigned true true false).complex)
    (norm : MovieTool.R3Input.OrientedNormalization e) : printedEntry r e colors = 1 := by
  cases r
  · exact norm.1 colors
  · exact norm.2 colors

/-- Both directions of the five printed primitive entries agree with the
independently read native cubic disk, cap and cup, with no scalar hypothesis. -/
theorem printed_primitive_eq (r s : Bool) (p q : Bool → Bool) (colors : Fin 3 → Bool) :
    entriesThrough (P := P) (k := k) r s p q
        (printedEntry r (mixedPrimitive (P := P) (k := k) true true) colors) =
      monkey P r (fun _ => s, !s) (fun _ => s, !s) := by
  apply (printed_eq_iff (P := P) (k := k) r s p q _ colors).mpr
  exact printed_of_normalization r colors _ (mixedPrimitive_normalization true true)

/-- The favorite coefficient itself is −1 in each time direction; dividing
by the native favorite coefficient gives relative sign +1. -/
theorem printed_primitive_value (r s : Bool) (p q : Bool → Bool) (colors : Fin 3 → Bool) :
    entriesThrough (P := P) (k := k) r s p q
        (printedEntry r (mixedPrimitive (P := P) (k := k) true true) colors) = -1 := by
  rw [printed_primitive_eq, ← five_eq_monkey P r 1 1 1 1, favorite_entry]

end ExoticS4.Spikes.AlternatingR3

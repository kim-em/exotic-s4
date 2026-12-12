/- Normalized shared events for all six braid R3 signs (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reversal
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedNormalization

/-!
# All compatible signed braid R3 events

The six height orders select actual events in the common movie language. Their
maps are the existing Gaussian maps, with the tested oriented coefficient +1 in
both directions. The braid MM5 retracings and their presented exteriors use the
same events. Bent/rotated placements and the other Carter–Saito comparisons are
separate obligations; this module does not assert geometric completeness.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.ReidemeisterEvent
open CategoryTheory ReidemeisterThree MovieTool.R3Input
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Select the computed forward braid event at the exact signed endpoints
(F l.1272–1283). No equivalence is chosen from an existence theorem. -/
def r3SignedForward (p q r : Bool) (h : Compatible p q r) :
    ReidemeisterEvent (leftSigned (P := P) (k := k) p q r) (rightSigned p q r) := by
  cases p <;> cases q <;> cases r
  · exact .r3NegativeForward
  · exact .r3MixedForward false false
  · exact ((by decide : ¬ Compatible false true false) h).elim
  · exact .r3MixedForward false true
  · exact .r3MixedForward true false
  · exact ((by decide : ¬ Compatible true false true) h).elim
  · exact .r3MixedForward true true
  · exact .r3PositiveForward

/-- Reverse the selected actual event, retaining its exact endpoints
(F l.1272–1283). -/
def r3SignedBackward (p q r : Bool) (h : Compatible p q r) :
    ReidemeisterEvent (rightSigned (P := P) (k := k) p q r) (leftSigned p q r) :=
  (r3SignedForward p q r h).reverse

/-- The common movie evaluator uses the already normalized primitive maps
(F l.1280–1283), with the oriented entry +1 in both directions. -/
theorem r3SignedForward_normalization (p q r : Bool) (h : Compatible p q r) :
    OrientedNormalization (r3SignedForward (P := P) (k := k) p q r h).timeEquiv := by
  cases p <;> cases q <;> cases r
  · exact negative_orientedNormalization
  · exact mixedPrimitive_normalization false false
  · exact ((by decide : ¬ Compatible false true false) h).elim
  · exact mixedPrimitive_normalization false true
  · exact mixedPrimitive_normalization true false
  · exact ((by decide : ¬ Compatible true false true) h).elim
  · exact mixedPrimitive_normalization true true
  · exact positive_orientedNormalization

/-- Forward braid events have the requested coefficient +1 (F l.1280–1283). -/
theorem r3SignedForward_coefficient (p q r : Bool) (h : Compatible p q r)
    (σ : Fin 3 → Bool) :
    forwardCoefficient (r3SignedForward (P := P) (k := k) p q r h).map σ = 1 :=
  (r3SignedForward_normalization p q r h).1 σ

/-- Reverse braid events have the same positive normalization (F l.1280–1283). -/
theorem r3SignedBackward_coefficient (p q r : Bool) (h : Compatible p q r)
    (σ : Fin 3 → Bool) :
    backwardCoefficient (r3SignedBackward (P := P) (k := k) p q r h).map σ = 1 :=
  (r3SignedForward_normalization p q r h).2 σ

/-- The MM5 left braid retracing in the shared movie language (F l.1272–1283). -/
def signedR3LeftRoundTrip (p q r : Bool) (h : Compatible p q r) :
    Movie (ReidemeisterEvent (P := P) (k := k)) (leftSigned p q r) (leftSigned p q r) :=
  .then (.event (r3SignedForward p q r h)) (.event (r3SignedBackward p q r h))

/-- The other MM5 braid retracing uses the actual reverse event (F l.1272–1283). -/
def signedR3RightRoundTrip (p q r : Bool) (h : Compatible p q r) :
    Movie (ReidemeisterEvent (P := P) (k := k)) (rightSigned p q r) (rightSigned p q r) :=
  .then (.event (r3SignedBackward p q r h)) (.event (r3SignedForward p q r h))

/-- All six left braid retracings are positive identity up to homotopy
(F l.1272–1283). -/
theorem map_signedR3LeftRoundTrip (p q r : Bool) (h : Compatible p q r) :
    Cx.Homotopic ((signedR3LeftRoundTrip (P := P) (k := k) p q r h).map map)
      (𝟙 (leftSigned p q r).complex) := map_reverse_comp (r3SignedForward p q r h)

/-- All six right braid retracings use the other inverse homotopy
(F l.1272–1283). -/
theorem map_signedR3RightRoundTrip (p q r : Bool) (h : Compatible p q r) :
    Cx.Homotopic ((signedR3RightRoundTrip (P := P) (k := k) p q r h).map map)
      (𝟙 (rightSigned p q r).complex) :=
  (r3SignedForward p q r h).timeEquiv.inv_hom

/-- A presented exterior preserves every left braid MM5 comparison
(F l.1272–1283). -/
theorem signedR3LeftRoundTrip_inContext (p q r : Bool) (h : Compatible p q r)
    {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((signedR3LeftRoundTrip p q r h).map map))
      (𝟙 (H.plug (leftSigned p q r)).complex) := by
  simpa only [DiagramContext.map_id] using
    H.map_homotopic (map_signedR3LeftRoundTrip p q r h)

/-- A presented exterior preserves every right braid MM5 comparison
(F l.1272–1283). -/
theorem signedR3RightRoundTrip_inContext (p q r : Bool) (h : Compatible p q r)
    {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((signedR3RightRoundTrip p q r h).map map))
      (𝟙 (H.plug (rightSigned p q r)).complex) := by
  simpa only [DiagramContext.map_id] using
    H.map_homotopic (map_signedR3RightRoundTrip p q r h)

end ExoticS4.Gl2.Tangle.ReidemeisterEvent

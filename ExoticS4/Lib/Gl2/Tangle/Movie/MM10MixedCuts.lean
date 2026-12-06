/- The mixed signed MM10 cut maps (F l.1272–1283; ETW l.2137–2142). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10
public import ExoticS4.Lib.Movie.R3MixedGroupedEvaluation

/-!
# Mixed R3 maps at the MM10 reference cuts

The six mixed disks have sign triples `++-` or `+--` in 121 order.
Their actual exterior contains the omitted strand and the three measured
spectator crossings. The through blocks retain the matching product cylinder.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open CategoryTheory ReidemeisterThree MovieTool.R3Input MovieTool.R3Placement

/-- The middle sign of a measured mixed triple in 121 order. -/
def mixedMiddleSign (side : Bool) (step : Fin 4) : Bool :=
  omitted side step == 0

/-- On all six nonuniform reference disks the first sign is positive and the last is negative. -/
theorem mixed_reference_signs (side : Bool) (step : Fin 4) (h : step ≠ uniformStep side) :
    signs (omitted side step) = (true, mixedMiddleSign side step, false) := by
  decide +revert

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The actual four-strand mixed disk diagram with its three spectator crossings. -/
def mixedCutDiagram (side : Bool) (step : Fin 4) (left : Bool) : Diagram P k (Fin 4) :=
  (exterior side step).plug
    (if left then leftSigned true (mixedMiddleSign side step) false
     else rightSigned true (mixedMiddleSign side step) false)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The mixed primitive in this cut has exactly the measured signs. -/
theorem mixedCutDiagram_eq_reference (side : Bool) (step : Fin 4)
    (h : step ≠ uniformStep side) (left : Bool) :
    mixedCutDiagram (P := P) (k := k) side step left =
      (exterior side step).plug
        (let (p, q, r) := signs (omitted side step)
         if left then leftSigned p q r else rightSigned p q r) := by
  simp only [mixedCutDiagram, mixed_reference_signs side step h]

/-- The signed mixed R3 equivalence in primitive 121-to-212 order. -/
def mixedCutEquiv (side : Bool) (step : Fin 4) (_h : step ≠ uniformStep side) :
    Cx.HEquiv (mixedCutDiagram (P := P) (k := k) side step true).complex
      (mixedCutDiagram side step false).complex :=
  (exterior side step).mapHEquiv (mixedPrimitive true (mixedMiddleSign side step))

/-- Physical forward time chooses the primitive map or inverse from the measured layer order. -/
def mixedCutEvent (side : Bool) (step : Fin 4) (h : step ≠ uniformStep side) :
    Cx.HEquiv (mixedCutDiagram (P := P) (k := k) side step (startsLeft step)).complex
      (mixedCutDiagram side step (!(startsLeft step))).complex := by
  cases hd : startsLeft step
  · exact (mixedCutEquiv side step h).symm
  · exact mixedCutEquiv side step h

/-- Both directions have the product block at each matching exterior resolution. -/
theorem mixed_blocks_at_cut (side : Bool) (step : Fin 4) (h : step ≠ uniformStep side)
    (s : Spectators (exterior (P := P) (k := k) side step)) :
    let H := exterior (P := P) (k := k) side step
    let b := mixedMiddleSign side step
    let l := vertex (X := leftSigned true b false) H (leftOriented true b false) s
    let r := vertex (X := rightSigned true b false) H (rightOriented true b false) s
    ProductBlock ((mixedCutEquiv side step h).hom.f l r) ∧
      ProductBlock ((mixedCutEquiv side step h).inv.f r l) :=
  ExoticS4.Movie.R3Placement.mixed_contextual_blocks true _ _ s

end ExoticS4.Gl2.Tangle.Movie.MM10

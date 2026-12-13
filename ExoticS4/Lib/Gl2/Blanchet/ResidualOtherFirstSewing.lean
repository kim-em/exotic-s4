module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualRightOpenSewing
public import ExoticS4.Lib.Gl2.Blanchet.MarkedReplacementSelections

/-!
# The other first regular sewing from original selections

Construct the sewing of the middle and third inputs before the first
family is sewn. Whole circles belonging only to the first family are
restored with zero marks; every surviving selected interval retains its
original endpoints and separation (BHPW l.430–432, 616–627;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenSewing

open WebPrefoam.MarkedBoundary

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} {red : Bool} (E : ResidualRightOpenSewing D H red)

/-- The second family's whole circles on the original middle input
(BHPW l.430–432, 616–627). -/
def originalCircleLeft : E.Circle ↪ V.CircleOf red :=
  E.circleLeft.trans ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))

/-- The two whole-circle families on the middle input are disjoint
(BHPW l.430–432, 616–627). -/
theorem originalCircles_disjoint :
    Disjoint (Set.range E.originalCircleLeft) (Set.range (D.sewing red).circleRight) := by
  apply Set.disjoint_left.mpr
  rintro c ⟨a, rfl⟩ hc
  exact (E.circleLeft a).val.property hc

/-- Every second-family interval avoids its own whole-circle family
on the original middle boundary (BHPW l.616–627). -/
theorem originalIntervals_avoid (i : E.Interval) :
    AvoidsCircles G red (D.sewing red).circleRight E.originalCircleLeft
      (D.sewing red).marksRight (E.intervalLeft i) := by
  rintro c hc ⟨a, ha⟩
  exact E.circleDisjointLeft i a (hc.trans (congrArg Sum.inr (Subtype.ext ha.symm)))

/-- The original marking with first-family whole circles restored
and second-family whole circles removed (BHPW l.430–432, 616–627). -/
def otherFirstMarks : Regular red E.originalCircleLeft → ℕ :=
  replacementMarks red (D.sewing red).circleRight E.originalCircleLeft
    (D.sewing red).marksRight

/-- The original second-family intervals in the restored marking
(BHPW Figure 1, l.478–487, 616–627). -/
def otherFirstIntervals : E.Interval ↪ RegularPiece G red E.originalCircleLeft E.otherFirstMarks :=
  replacementSelection G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight E.intervalLeft E.originalIntervals_avoid

/-- The constructed middle-input selections retain every original
trivalent endpoint and regular boundary point (BHPW l.478–487, 616–627). -/
theorem otherFirstIntervals_endpoint (i : E.Interval) (b : Bool) :
    endpoint G red E.originalCircleLeft E.otherFirstMarks (E.otherFirstIntervals i) b =
      endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
        (E.intervalLeft i) b :=
  replacementSelection_endpoint G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight E.intervalLeft
    E.originalIntervals_avoid i b

/-- The constructed original selections remain separated, without an
intermediate separation hypothesis (BHPW l.616–627). -/
theorem otherFirstIntervals_separated (a b : E.Interval) :
    next G red E.originalCircleLeft E.otherFirstMarks (E.otherFirstIntervals a).val ≠
      (E.otherFirstIntervals b).val :=
  replacementSelection_separated G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight E.intervalLeft E.originalIntervals_avoid
    E.separatedLeft a b

/-- The actual other first sewing, of the middle and third original
prefoams. No closed common web or independent choice of circle cuts is
assumed (BHPW (2.19), l.616–627). -/
def otherFirst : MarkedSewing G H red where
  Circle := E.Circle
  Interval := E.Interval
  circleLeft := E.originalCircleLeft
  circleRight := E.circleRight
  marksLeft := E.otherFirstMarks
  marksRight := E.marksRight
  intervalLeft := E.otherFirstIntervals
  intervalRight := E.intervalRight
  separatedLeft := E.otherFirstIntervals_separated
  separatedRight := E.separatedRight

end ExoticS4.Gl2.Blanchet.ResidualRightOpenSewing

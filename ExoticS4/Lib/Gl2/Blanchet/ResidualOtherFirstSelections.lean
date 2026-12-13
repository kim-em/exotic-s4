module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualOtherFirstSewing

/-!
# Remaining first-family selections after the other first sewing

Both interval families are transported in one common restored marking.
The first family's whole circles are untouched, and its intervals remain
disjoint from the second family with their original separation and
endpoints (BHPW Figure 1, l.478–487, 616–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenSewing

open WebPrefoam.MarkedBoundary

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} {red : Bool} (E : ResidualRightOpenSewing D H red)

/-- First-family intervals avoid the second family's untouched whole
circles on the original middle boundary (BHPW l.616–627). -/
theorem firstIntervals_avoid (i : (D.sewing red).Interval) :
    AvoidsCircles G red (D.sewing red).circleRight E.originalCircleLeft
      (D.sewing red).marksRight ((D.sewing red).intervalRight i) := by
  rintro c hc ⟨a, ha⟩
  exact (E.circleLeft a).property i (hc.trans (congrArg Sum.inr (Subtype.ext ha.symm)))

/-- The first family's original middle-input intervals in the restored
marking of the other first sewing (BHPW l.616–627). -/
def otherResidualIntervals : (D.sewing red).Interval ↪
    RegularPiece G red E.otherFirst.circleLeft E.otherFirst.marksLeft :=
  replacementSelection G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight (D.sewing red).intervalRight
    E.firstIntervals_avoid

/-- The transported first-family intervals retain their original
middle-input endpoints (BHPW Figure 1, l.478–487, 616–627). -/
theorem otherResidualIntervals_endpoint (i : (D.sewing red).Interval) (b : Bool) :
    endpoint G red E.otherFirst.circleLeft E.otherFirst.marksLeft
        (E.otherResidualIntervals i) b =
      endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((D.sewing red).intervalRight i) b :=
  replacementSelection_endpoint G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight (D.sewing red).intervalRight
    E.firstIntervals_avoid i b

/-- The transported first-family intervals retain their original
separation on the middle input (BHPW l.616–627). -/
theorem otherResidualIntervals_separated (a b : (D.sewing red).Interval) :
    next G red E.otherFirst.circleLeft E.otherFirst.marksLeft
        (E.otherResidualIntervals a).val ≠ (E.otherResidualIntervals b).val :=
  replacementSelection_separated G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight (D.sewing red).intervalRight
    E.firstIntervals_avoid (D.sewing red).separatedRight a b

/-- The two interval families remain disjoint in the same restored
marking (BHPW l.616–627). -/
theorem otherResidualIntervals_disjoint :
    Disjoint (Set.range E.otherFirst.intervalLeft) (Set.range E.otherResidualIntervals) :=
  replacementSelection_disjoint G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight E.intervalLeft (D.sewing red).intervalRight
    E.originalIntervals_avoid E.firstIntervals_avoid E.disjointLeft.symm

/-- Every first-family whole circle is an actual untouched original
circle of the other first sewing (BHPW l.430–432, 616–627). -/
def otherResidualCircle : (D.sewing red).Circle ↪ E.otherFirst.UntouchedLeftCircle where
  toFun c := ⟨replacedCircle red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint c, fun i =>
      replacementSelection_avoids_restored G red (D.sewing red).circleRight E.originalCircleLeft
        E.originalCircles_disjoint (D.sewing red).marksRight E.intervalLeft
        E.originalIntervals_avoid i c⟩
  inj' _ _ he := (replacedCircle red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint).injective (congrArg Subtype.val he)

/-- The first family's restored whole circles retain their original
middle-input occurrences (BHPW l.430–432, 616–627). -/
@[simp] theorem otherResidualCircle_val (c : (D.sewing red).Circle) :
    (E.otherResidualCircle c).val.val = (D.sewing red).circleRight c := rfl

/-- First-family intervals avoid their restored whole circles in the
other first sewing (BHPW l.430–432, 616–627). -/
theorem otherResidualIntervals_avoidCircles (i : (D.sewing red).Interval)
    (c : (D.sewing red).Circle) :
    (regularPieceEquiv G red E.otherFirst.circleLeft E.otherFirst.marksLeft
      (E.otherResidualIntervals i)).1 ≠ .inr (E.otherResidualCircle c).val :=
  replacementSelection_avoids_restored G red (D.sewing red).circleRight E.originalCircleLeft
    E.originalCircles_disjoint (D.sewing red).marksRight (D.sewing red).intervalRight
    E.firstIntervals_avoid i c

/-- The whole-circle selection for sewing the first family after the
other first composite (BHPW l.430–432, 616–627). -/
def otherResidualCircleIndices : (D.sewing red).Circle ↪
    E.otherFirst.UntouchedLeftCircle ⊕ E.otherFirst.UntouchedRightCircle :=
  E.otherResidualCircle.trans Function.Embedding.inl

/-- Original disjointness suffices for the actual output selection
of first-family intervals (BHPW l.616–627). -/
theorem otherResidualIntervals_avoids (i : (D.sewing red).Interval)
    (c : (D.sewing red).Circle) (t : E.otherFirst.UntouchedLeftCircle)
    (ht : E.otherResidualCircleIndices c = .inl t) :
    (regularPieceEquiv G red E.otherFirst.circleLeft E.otherFirst.marksLeft
      (E.otherResidualIntervals i)).1 ≠ .inr t.val :=
  (Sum.inl.inj ht) ▸ E.otherResidualIntervals_avoidCircles i c

end ExoticS4.Gl2.Blanchet.ResidualRightOpenSewing

module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualOtherFirstSewing
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryExpansionOutput
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingRelabeling
public import ExoticS4.Lib.Gl2.Blanchet.BoundarySuppressionTransport

/-!
# Second sewing on the full original boundary expansion

Remove the second family's original whole circles from the first
remaining boundary, retain every original binding occurrence, and sew
the second interval family. The full expansion transports both the
sewn successor and its remaining boundary circles
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219).

This compares the expanded original second sewing. Identifying this
presentation with the actual second composite, whose binding intervals
have been contracted, is a separate comparison.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenSewing

open WebPrefoam.MarkedBoundary

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} {red : Bool} (E : ResidualRightOpenSewing D H red)

/-- Finite expanded output components (BHPW l.478–487, 616–627). -/
local instance residualExpansionBaseFintype : Fintype (D.ExpansionBase red) := Fintype.ofFinite _

/-- Retain precisely the original occurrences outside the second
whole-circle selection; all original binding sides remain
(BHPW l.430–432, 478–487, 616–627). -/
def SourceRemaining (x : (D.sewing red).RemainingSegment) : Prop :=
  match x.val with
  | .inl _ => True
  | .inr ⟨.inr c, _⟩ => c.val ∉ Set.range E.originalCircleLeft
  | .inr ⟨.inl _, _⟩ => True

/-- Every retained original binding occurrence survives removal of the
second family's regular whole circles (BHPW l.478–487, 728–740). -/
theorem sourceRemaining_binding (x : (D.sewing red).BindingPiece) :
    E.SourceRemaining x.val := by
  rcases x with ⟨⟨a | ⟨(a | c), i⟩, hx⟩, hb⟩
  · trivial
  · trivial
  · exact (hb trivial).elim

/-- An original middle-input interval avoiding the second whole-circle
family remains in the source of the second sewing (BHPW l.616–627). -/
theorem sourceRemaining_residual
    (x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hx : x ∉ Set.range (D.sewing red).intervalRight)
    (hc : AvoidsCircles G red (D.sewing red).circleRight E.originalCircleLeft
      (D.sewing red).marksRight x) :
    E.SourceRemaining ((D.sewing red).residualRight ⟨x, hx⟩).val := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hr⟩
  · exact False.elim hr
  · trivial
  · exact hc c rfl

/-- The original source after removing the second whole circles,
with the actual first-return boundary successor (BHPW l.616–627). -/
abbrev sourceNext := BoundarySuppression.next (D.sewing red).remainingNext E.SourceRemaining

/-- The actual second-family interval occurrences in the retained
original source, including their original labels (BHPW l.616–627). -/
def sourceSelection : E.Interval ↪ {x // E.SourceRemaining x} where
  toFun i := ⟨((D.sewing red).residualRightSelection E.intervalLeft E.disjointLeft i).val,
    E.sourceRemaining_residual (E.intervalLeft i)
      (fun hi => Set.disjoint_left.mp E.disjointLeft hi ⟨i, rfl⟩) (E.originalIntervals_avoid i)⟩
  inj' _ _ he := ((D.sewing red).residualRightSelection E.intervalLeft E.disjointLeft).injective
    (Subtype.ext (congrArg (fun z : {x // E.SourceRemaining x} => z.val) he))

/-- The third-input selected interval occurrences (BHPW l.616–627). -/
def targetSelection : E.Interval ↪ Segment H red E.circleRight E.marksRight :=
  E.intervalRight.trans (Function.Embedding.subtype _)

/-- The full original expansion, restricted only by the second
whole-circle selection (BHPW l.478–487, 616–627, 728–740). -/
def sourceExpansion (h : D.Compatible) :
    {x : RegularSubdivision.Segment (D.expansionCount red h) //
      E.SourceRemaining (D.boundaryExpansion red h x)} ≃ {x // E.SourceRemaining x} :=
  (D.boundaryExpansion red h).subtypeEquiv (fun _ => Iff.rfl)

/-- The explicit full expansion successor after removing the second
whole-circle family (BHPW l.478–487, 616–627, 728–740). -/
abbrev expandedSourceNext (h : D.Compatible) :=
  BoundarySuppression.next
    (RegularSubdivision.next (D.expansionBaseNext red) (D.expansionCount red h))
    (fun x => E.SourceRemaining (D.boundaryExpansion red h x))

set_option maxHeartbeats 800000 in
-- The dependent first-return transport elaborates the full binding expansion.
/-- Removing the second whole circles commutes with the full original
boundary expansion, including every binding occurrence
(BHPW l.478–487, 616–627, 728–740). -/
theorem sourceExpansion_next (h : D.Compatible)
    (x : {x : RegularSubdivision.Segment (D.expansionCount red h) //
      E.SourceRemaining (D.boundaryExpansion red h x)}) :
    E.sourceExpansion h (E.expandedSourceNext h x) =
      E.sourceNext (E.sourceExpansion h x) :=
  BoundarySuppression.next_transport _ _ _ _ (D.boundaryExpansion red h)
    (D.boundaryExpansion_next red h) (fun _ => Iff.rfl) x

/-- The second selected original intervals in the full expansion
(BHPW l.616–627). -/
def expandedSourceSelection (h : D.Compatible) : E.Interval ↪
    {x : RegularSubdivision.Segment (D.expansionCount red h) //
      E.SourceRemaining (D.boundaryExpansion red h x)} :=
  E.sourceSelection.trans (E.sourceExpansion h).symm.toEmbedding

/-- The actual interval sewing on the remaining original source and
third-input boundary (BHPW l.616–627). -/
abbrev originalSecondNext := PartialSewing.next E.sourceNext
  (next H red E.circleRight E.marksRight) E.sourceSelection E.targetSelection

/-- Sew the second interval family after fully expanding the first
composite into original pieces (BHPW l.478–487, 616–627, 728–740). -/
abbrev expandedSecondNext (h : D.Compatible) := PartialSewing.next (E.expandedSourceNext h)
  (next H red E.circleRight E.marksRight) (E.expandedSourceSelection h) E.targetSelection

/-- The full segment comparison for the second sewing
(BHPW l.478–487, 616–627, 728–740). -/
def secondExpansion (h : D.Compatible) := Equiv.sumCongr (E.sourceExpansion h) (Equiv.refl
  (Segment H red E.circleRight E.marksRight))

/-- Every actual second sewing step is transported through the full
original expansion. The source whole circles have already been removed;
no binding occurrence is discarded (BHPW l.478–487, 616–627, 728–740). -/
theorem secondExpansion_next (h : D.Compatible)
    (x : {x : RegularSubdivision.Segment (D.expansionCount red h) //
      E.SourceRemaining (D.boundaryExpansion red h x)} ⊕
      Segment H red E.circleRight E.marksRight) :
    E.secondExpansion h (E.expandedSecondNext h x) =
      E.originalSecondNext (E.secondExpansion h x) := by
  have ht := PartialSewing.next_relabel (E.expandedSourceSelection h) E.targetSelection
    (E.sourceExpansion h) (Equiv.refl _) (E.expandedSourceNext h)
    (next H red E.circleRight E.marksRight) E.sourceNext
    (next H red E.circleRight E.marksRight) (E.sourceExpansion_next h) (fun _ => rfl) x
  have hs : (E.expandedSourceSelection h).trans (E.sourceExpansion h).toEmbedding =
      E.sourceSelection := by
    ext1 i
    exact (E.sourceExpansion h).apply_symm_apply (E.sourceSelection i)
  simp only [hs, Equiv.refl_toEmbedding, Function.Embedding.trans_refl] at ht
  exact ht

/-- Each selected occurrence is its original interval occurrence after
transport through the complete expansion (BHPW l.616–627). -/
@[simp] theorem secondExpansion_selection (h : D.Compatible) (i : E.Interval ⊕ E.Interval) :
    E.secondExpansion h (((E.expandedSourceSelection h).sumMap E.targetSelection) i) =
      (E.sourceSelection.sumMap E.targetSelection) i := by
  cases i <;> simp [secondExpansion, expandedSourceSelection]

/-- The second exchange removes exactly the corresponding original
interval symbols in both presentations (BHPW l.616–627). -/
theorem secondExpansion_remaining (h : D.Compatible)
    (x : {x : RegularSubdivision.Segment (D.expansionCount red h) //
      E.SourceRemaining (D.boundaryExpansion red h x)} ⊕
      Segment H red E.circleRight E.marksRight) :
    x ∉ Set.range ((E.expandedSourceSelection h).sumMap E.targetSelection) ↔
      E.secondExpansion h x ∉ Set.range (E.sourceSelection.sumMap E.targetSelection) := by
  constructor
  · intro hx hi
    obtain ⟨i, hi⟩ := hi
    exact hx ⟨i, (E.secondExpansion h).injective ((E.secondExpansion_selection h i).trans hi)⟩
  · intro hx hi
    obtain ⟨i, rfl⟩ := hi
    exact hx ⟨i, (E.secondExpansion_selection h i).symm⟩

/-- The computed second remaining boundary circles are bijective under
the full expansion, after the second interval symbols are suppressed.
This includes all closed binding chains represented in the original
remaining permutation (BHPW l.478–487, 616–627, 728–740). -/
def secondRemainingCircleEquiv (h : D.Compatible) :
    BoundaryCycles (BoundarySuppression.next (E.expandedSecondNext h)
      (fun x => x ∉ Set.range ((E.expandedSourceSelection h).sumMap E.targetSelection))) ≃
    BoundaryCycles (BoundarySuppression.next E.originalSecondNext
      (fun x => x ∉ Set.range (E.sourceSelection.sumMap E.targetSelection))) :=
  BoundarySuppression.circleEquiv _ _ _ _ (E.secondExpansion h)
    (E.secondExpansion_next h) (E.secondExpansion_remaining h)

/-- Each original surviving occurrence represents its actual
transported second remaining cycle (BHPW l.616–627, 728–740). -/
@[simp] theorem secondRemainingCircleEquiv_mk (h : D.Compatible)
    (x : {x : {x : RegularSubdivision.Segment (D.expansionCount red h) //
        E.SourceRemaining (D.boundaryExpansion red h x)} ⊕
        Segment H red E.circleRight E.marksRight //
      x ∉ Set.range ((E.expandedSourceSelection h).sumMap E.targetSelection)}) :
    E.secondRemainingCircleEquiv h ⟦x⟧ =
      ⟦⟨E.secondExpansion h x.val, (E.secondExpansion_remaining h x.val).mp x.property⟩⟧ := rfl

end ExoticS4.Gl2.Blanchet.ResidualRightOpenSewing

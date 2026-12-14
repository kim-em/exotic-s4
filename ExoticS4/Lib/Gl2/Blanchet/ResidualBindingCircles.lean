module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualOtherSecondWebSewing
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryExpansionOutput

/-!
# Newly closed bindings through the actual second sewing

A binding circle closed by either actual first sewing remains a separate
binding circle after its actual second sewing. Every ordered side and
all its original occurrences retain their actual sewn facet attachments
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} (E : ResidualRightOpenWebSewing D H)

/-- A newly closed first-family binding is an actual separate circular
binding of the first bracketing (BHPW l.478–487, 728–740). -/
def firstClosedBinding (h : D.Compatible) (hE : E.Compatible) :
    D.ClosedContinuedBinding ↪ (E.iteratedPrefoam h hE).BindingCircle where
  toFun c := .inl (.inr (.inr c))
  inj' _ _ he := Sum.inr.inj (Sum.inr.inj (Sum.inl.inj he))

/-- A newly closed other-first binding is an actual separate circular
binding of the other bracketing (BHPW l.478–487, 728–740). -/
def otherFirstClosedBinding (h : D.Compatible) (hE : E.Compatible) :
    E.otherFirst.ClosedContinuedBinding ↪ (E.otherIteratedPrefoam h hE).BindingCircle where
  toFun c := .inr (.inl (.inr (.inr c)))
  inj' _ _ he := Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj he)))

/-- Use the actual finite boundary indexing of the first bracketing
(BHPW l.478–487, 728–740). -/
local instance firstIteratedBoundaryFintype (h : D.Compatible) (hE : E.Compatible) (red : Bool) :
    Fintype (((E.iteratedPrefoam h hE).corners red).Boundary
      (E.iteratedPrefoam h hE).BindingCircle) :=
  ((E.iteratedPrefoam h hE).corners red).instFintypeBoundaryOfFinite _

/-- Use the actual finite boundary indexing of the other bracketing
(BHPW l.478–487, 728–740). -/
local instance otherIteratedBoundaryFintype (h : D.Compatible) (hE : E.Compatible) (red : Bool) :
    Fintype (((E.otherIteratedPrefoam h hE).corners red).Boundary
      (E.otherIteratedPrefoam h hE).BindingCircle) :=
  ((E.otherIteratedPrefoam h hE).corners red).instFintypeBoundaryOfFinite _

/-- Every ordered side of a first newly closed binding has its actual
facet attachment after the second sewing (BHPW l.478–487, 728–740). -/
theorem firstClosedBinding_attachment (h : D.Compatible) (hE : E.Compatible) (red : Bool)
    (c : D.ClosedContinuedBinding) (s : FacetSide red) :
    ((E.iteratedPrefoam h hE).surface red).boundary (.inl (E.firstClosedBinding h hE c, s)) =
      ((E.induced h).sewing red).facetClass (.inl (D.continuedAttachment h red s c.val)) := by
  exact ((E.induced h).outputSurface_bindingLeft (E.induced_compatible h hE) red
    (.inr (.inr c)) s).trans
      (congrArg (fun K => ((E.induced h).sewing red).facetClass (.inl K))
        (D.outputSurface_bindingClosed h red c s))

/-- Every ordered side of an other-first newly closed binding has its
actual facet attachment after the other second sewing
(BHPW l.478–487, 728–740). -/
theorem otherFirstClosedBinding_attachment (h : D.Compatible) (hE : E.Compatible) (red : Bool)
    (c : E.otherFirst.ClosedContinuedBinding) (s : FacetSide red) :
    ((E.otherIteratedPrefoam h hE).surface red).boundary
        (.inl (E.otherFirstClosedBinding h hE c, s)) =
      ((E.otherSecond hE).sewing red).facetClass
        (.inr (E.otherFirst.continuedAttachment (E.otherFirst_compatible hE) red s c.val)) := by
  exact ((E.otherSecond hE).outputSurface_bindingRight (E.otherSecond_compatible h hE) red
    (.inr (.inr c)) s).trans
      (congrArg (fun K => ((E.otherSecond hE).sewing red).facetClass (.inr K))
        (E.otherFirst.outputSurface_bindingClosed (E.otherFirst_compatible hE) red c s))

/-- Every original occurrence on a newly closed first binding side
has its actual final cut-facet attachment after the second sewing
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem firstClosedBinding_originalFacet (h : D.Compatible) (hE : E.Compatible) (red : Bool)
    (c : D.ClosedContinuedBinding) (s : FacetSide red)
    (i : Fin (D.bindingCircleLength red h (c, s))) :
    ((E.induced h).sewing red).facetClass
        (.inl ((D.sewing red).remainingFacet (D.bindingSubdivision red h (.inr ⟨(c, s), i⟩)).val)) =
      ((E.iteratedPrefoam h hE).surface red).boundary (.inl (E.firstClosedBinding h hE c, s)) :=
  (congrArg (fun K => ((E.induced h).sewing red).facetClass (.inl K))
    (D.bindingSubdivision_circle_facet red h (c, s) i)).trans
      (E.firstClosedBinding_attachment h hE red c s).symm

/-- Every original occurrence on a newly closed other-first binding
side has its actual final cut-facet attachment after the other second
sewing (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem otherFirstClosedBinding_originalFacet (h : D.Compatible) (hE : E.Compatible) (red : Bool)
    (c : E.otherFirst.ClosedContinuedBinding) (s : FacetSide red)
    (i : Fin (E.otherFirst.bindingCircleLength red (E.otherFirst_compatible hE) (c, s))) :
    ((E.otherSecond hE).sewing red).facetClass
        (.inr ((E.otherFirst.sewing red).remainingFacet
          (E.otherFirst.bindingSubdivision red (E.otherFirst_compatible hE)
            (.inr ⟨(c, s), i⟩)).val)) =
      ((E.otherIteratedPrefoam h hE).surface red).boundary
        (.inl (E.otherFirstClosedBinding h hE c, s)) :=
  (congrArg (fun K => ((E.otherSecond hE).sewing red).facetClass (.inr K))
    (E.otherFirst.bindingSubdivision_circle_facet red (E.otherFirst_compatible hE) (c, s) i)).trans
      (E.otherFirstClosedBinding_attachment h hE red c s).symm

end ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing

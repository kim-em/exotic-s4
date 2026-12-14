module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingQuotient
public import ExoticS4.Lib.Gl2.Blanchet.BindingAttachmentAssociativity

/-!
# Ordered sides of original bindings under marked sewing

Each circular or interval binding has a specified image in the sewn
prefoam. Its three ordered sides attach to the images of the original
facets, including when two intervals join to form a circle
(BHPW Figure 1, l.478–487, 597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)

/-- The actual image of an original binding under marked sewing
(BHPW l.478–487, 597–627). -/
def allBindingClass (x : F.AllBinding ⊕ G.AllBinding) : (D.webPrefoam h).AllBinding :=
  (D.allBindingQuotient h).symm
    (FacetGraph.component D.selectedBindingLeft D.selectedBindingRight x)

/-- The image binding retains its original representative
(BHPW l.478–487, 597–627). -/
@[simp] theorem allBindingQuotient_class (x : F.AllBinding ⊕ G.AllBinding) :
    D.allBindingQuotient h (D.allBindingClass h x) =
      FacetGraph.component D.selectedBindingLeft D.selectedBindingRight x :=
  (D.allBindingQuotient h).apply_symm_apply _

private theorem allBindingFacet_partition (red : Bool) (s : FacetSide red)
    (x : (D.webPrefoam h).AllBinding) :
    (D.webPrefoam h).allBindingFacet red s x =
      D.bindingAttachment h red (D.bindingPartition x, s) := by
  rcases x with (a | b | c) | i
  · exact D.outputSurface_bindingLeft h red a s
  · exact D.outputSurface_bindingRight h red b s
  · exact D.outputSurface_bindingClosed h red c s
  · exact D.outputSurface_cornerSide h red i s

/-- The image of each ordered side is attached to the sewn component
of its original facet (BHPW l.478–487, 597–627). -/
theorem allBindingFacet_class (red : Bool) (s : FacetSide red)
    (x : F.AllBinding ⊕ G.AllBinding) :
    (D.webPrefoam h).allBindingFacet red s (D.allBindingClass h x) =
      Sum.elim (fun a => (D.sewing red).facetClass (.inl (F.allBindingFacet red s a)))
        (fun b => (D.sewing red).facetClass (.inr (G.allBindingFacet red s b))) x := by
  rw [D.allBindingFacet_partition h]
  change D.bindingAttachment h red
    (D.bindingPartition (D.bindingPartition.symm _), s) = _
  rw [Equiv.apply_symm_apply]
  rcases x with (a | i) | (b | j) <;> rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing

module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedEuler
public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindingRepresentatives
public import ExoticS4.Lib.Gl2.Blanchet.WebUniversalConstruction

/-!
# Symmetry of actual whole-web closure

Exchange the original bindings and facets in the constructed closed
prefoam, retaining ordered blue sides, genera and dots. This includes
webs with vertices (BHPW l.478–487, 597–627, 728–747).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

namespace FacetGraph

/-- Exchange the two original component sets in a sewing quotient
(BHPW l.597–627). -/
def exchange {A B E : Type} (f : E → A) (g : E → B) :
    Component f g ≃ Component g f where
  toFun := Quot.lift (component g f ∘ Sum.swap) (by
    rintro _ _ ⟨e, rfl, rfl⟩
    exact (component_circle g f e).symm)
  invFun := Quot.lift (component f g ∘ Sum.swap) (by
    rintro _ _ ⟨e, rfl, rfl⟩
    exact (component_circle f g e).symm)
  left_inv := Quot.ind (fun x => by cases x <;> rfl)
  right_inv := Quot.ind (fun x => by cases x <;> rfl)

end FacetGraph

namespace WebPrefoam

variable {W : BicoloredWeb} (F G : WebPrefoam W) (h : F.BlueCornersCompatible G)

/-- Exchange all actual closed binding circles via their original
binding representatives (BHPW Figure 1, l.478–487, 728–747). -/
def closedBindingExchange :
    (F.closedWebComposite G h).Binding ≃ (G.closedWebComposite F (h.symm F G)).Binding :=
  (F.closedBindingNormalization G h).trans
    ((FacetGraph.exchange _ _).trans (G.closedBindingNormalization F (h.symm F G)).symm)

/-- The closed binding exchange retains each original curve, including
bindings that close only after gluing (BHPW l.478–487, 728–747). -/
theorem closedBindingExchange_class (x : F.AllBinding ⊕ G.AllBinding) :
    F.closedBindingExchange G h (F.closedBindingClass G h x) =
      G.closedBindingClass F (h.symm F G) (Sum.swap x) := by
  simp only [closedBindingExchange, closedBindingClass, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

/-- The actual closed binding exchange preserves all three ordered
facet attachments (BHPW Figure 1, l.478–487, 728–747). -/
theorem closedBindingExchange_attachment (red : Bool) (s : FacetSide red)
    (b : (F.closedWebComposite G h).Binding) :
    F.gluedFacetSwap G red ((F.closedCutSurface G h red).boundary (.inl (b, s))) =
      (G.closedCutSurface F (h.symm F G) red).boundary
        (.inl (F.closedBindingExchange G h b, s)) := by
  obtain ⟨x, rfl⟩ := F.closedBindingClass_surjective G h b
  rw [closedBindingExchange_class]
  erw [closedBindingClass_attachment, closedBindingClass_attachment]
  cases x <;> rfl

/-- The actual closed cut surface realizes the original facet Euler
sum, including the regular-interval correction (BHPW l.597–613). -/
theorem closedCutSurface_euler_eq (red : Bool) (K : F.GluedFacet G red) :
    (F.closedCutSurface G h red).toNilPreFoam.eulerChar K = F.gluedEulerChar G red K := by
  classical
  rw [closedCutSurface_euler]
  simp [gluedEulerChar, facetSum, FiberSum.value, gluedEdgeCount, Fintype.card_subtype]

/-- The cut-boundary bijection exchanges the input pieces and retains
each ordered binding side (BHPW l.478–487, 597–627). -/
def closedCutBoundaryExchange (red : Bool) :=
  ((PartialComposition.webPrefoam F G.reverse (.refl W) (.refl W.reverse)
    ((PartialComposition.compatible_whole_iff F G).mpr h)).emptyBoundaryEquiv red).trans
    ((Equiv.prodCongr (F.closedBindingExchange G h) (Equiv.refl (FacetSide red))).trans
      ((PartialComposition.webPrefoam G F.reverse (.refl W) (.refl W.reverse)
        ((PartialComposition.compatible_whole_iff G F).mpr (h.symm F G))).emptyBoundaryEquiv
          red).symm)

/-- The full cut-boundary bijection respects actual facet attachments
(BHPW l.478–487, 597–627, 728–747). -/
theorem closedCutBoundaryExchange_attachment (red : Bool)
    (a : ((PartialComposition.webPrefoam F G.reverse (.refl W) (.refl W.reverse)
      ((PartialComposition.compatible_whole_iff F G).mpr h)).corners red).Boundary
        (F.closedWebComposite G h).Binding) :
    F.gluedFacetSwap G red ((F.closedCutSurface G h red).boundary a) =
      (G.closedCutSurface F (h.symm F G) red).boundary
        (F.closedCutBoundaryExchange G h red a) := by
  obtain ⟨⟨b, s⟩, rfl⟩ :=
    ((PartialComposition.webPrefoam F G.reverse (.refl W) (.refl W.reverse)
      ((PartialComposition.compatible_whole_iff F G).mpr h)).emptyBoundaryEquiv
        red).symm.surjective a
  exact F.closedBindingExchange_attachment G h red s b

/-- Exchanging the two pieces preserves genus on every actual closed
facet, including all regular-interval Euler corrections
(BHPW l.597–613, 728–747). -/
theorem closedCutSurface_genus_exchange (red : Bool) (K : F.GluedFacet G red) :
    (F.closedCutSurface G h red).genus K =
      (G.closedCutSurface F (h.symm F G) red).genus (F.gluedFacetSwap G red K) := by
  have hb := FacetSurface.boundaryCount_congr
    (S := F.closedCutSurface G h red) (T := G.closedCutSurface F (h.symm F G) red)
    (F.closedCutBoundaryExchange G h red) (F.gluedFacetSwap G red)
    (F.closedCutBoundaryExchange_attachment G h red) K
  have he := (F.closedCutSurface_euler_eq G h red K).trans
    ((F.gluedEulerChar_swap G red K).trans
      (G.closedCutSurface_euler_eq F (h.symm F G) red (F.gluedFacetSwap G red K)).symm)
  simp only [FacetSurface.toNilPreFoam_eulerChar] at he
  omega

/-- Actual reflected whole-web closure is symmetric for arbitrary
compatible prefoams, with all genera and bindings retained
(BHPW l.597–627, 728–747). -/
theorem closedWebComposite_eval_swap (R : Type*) [CommRing R] :
    (F.closedWebComposite G h).eval R =
      (G.closedWebComposite F (h.symm F G)).eval R :=
  ClosedPrefoam.eval_congr R (F.closedBindingExchange G h)
    (F.gluedFacetSwap G false) (F.gluedFacetSwap G true)
    (fun b j => F.closedBindingExchange_attachment G h false j b)
    (fun b => F.closedBindingExchange_attachment G h true () b)
    (F.closedCutSurface_genus_exchange G h false)
    (F.closedCutSurface_genus_exchange G h true)
    (F.facetSum_swap G false F.dots G.dots)

variable (P : WebPrefoam W) (R : Type*) [CommRing R]

/-- The bilinear extension of actual whole-web closure is symmetric,
including webs with interval bindings (BHPW l.597–627, 728–747). -/
theorem webClosurePairing_flip : (P.webClosurePairing R).flip = P.webClosurePairing R := by
  refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
  change (P.webClosurePairing R).flip (Finsupp.single F 1) =
    P.webClosurePairing R (Finsupp.single F 1)
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.flip_apply,
    webClosurePairing_single, one_mul] using
    G.val.closedWebComposite_eval_swap F.val
      (fun v j => (G.property v j).symm.trans (F.property v j)) R

/-- Whole-web closure of arbitrary linear combinations is symmetric
(BHPW l.597–627, 728–747). -/
theorem webClosurePairing_symmetric (x y : P.WebCombinations R) :
    P.webClosurePairing R x y = P.webClosurePairing R y x :=
  (LinearMap.congr_fun (LinearMap.congr_fun (P.webClosurePairing_flip R) x) y).symm

/-- Both evaluation radicals of actual whole-web closure coincide,
without restricting the web's vertices or the filling topology
(BHPW l.728–747). -/
theorem webClosingRadical_eq_webRadical : P.webClosingRadical R = P.webRadical R :=
  congrArg LinearMap.ker (P.webClosurePairing_flip R)

end WebPrefoam
end ExoticS4.Gl2.Blanchet

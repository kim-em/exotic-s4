module

public import ExoticS4.Lib.Gl2.Blanchet.BindingDotContraction
public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindingRepresentatives
public import ExoticS4.Lib.Gl2.Blanchet.WebLocalRelationInsertion

/-!
# Dot movement at interval and circular bindings

An original binding has a specified image in every actual whole-web
closure. Adding a dot commutes with sewing on its actual connected facet.
The closed contraction identity therefore gives BHPW (2.8), l.500–502,
at interval bindings against arbitrary compatible closing prefoams,
including all original genera, dots and internal bindings (l.762–767).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

namespace FacetSurface

open Classical in
/-- A dot contributes once to its image facet under sewing, even when
several original facets have the same image (BHPW l.597–613, 762–767). -/
theorem sum_fiber_update {A D : Type} [Fintype A] (f : A → D)
    (d : A → ℕ) (a : A) (y : D) :
    (∑ x : {x // f x = y}, Function.update d a (d a + 1) x.val) =
      (∑ x : {x // f x = y}, d x.val) + if f a = y then 1 else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => f x = y)) (by simp),
    ← Finset.sum_subtype (Finset.univ.filter (fun x => f x = y)) (by simp)]
  by_cases ha : f a = y
  · have h := Finset.sum_erase_add (Finset.univ.filter (fun x => f x = y)) d
      (show a ∈ Finset.univ.filter (fun x => f x = y) by simp [ha])
    simp only [Finset.sum_update_of_mem (show a ∈ Finset.univ.filter (fun x => f x = y)
      by simp [ha]), Finset.sdiff_singleton_eq_erase, ite_eq_left ha]
    omega
  · simp only [ite_eq_right ha, add_zero]
    exact Finset.sum_congr rfl (fun x hx =>
      Function.update_of_ne
        (fun h : x = a => ha ((congrArg f h).symm.trans (Finset.mem_filter.mp hx).2)) (d a + 1) d)

end FacetSurface

namespace WebPrefoam

variable {W : BicoloredWeb} (F G : WebPrefoam W) (h : F.BlueCornersCompatible G)

/-- Add one dot to a chosen original facet without changing any corner
or binding (BHPW l.500–502). -/
def addDot (K : (F.surface false).Component) : WebPrefoam W :=
  { F with dots := (F.surface false).addDot F.dots K }

open Classical in
/-- Whole-web sewing sends the added dot to the actual image facet
(BHPW l.597–613, 762–767). -/
theorem closedWebComposite_addDot_dots (K : (F.surface false).Component)
    (L : (F.closedWebComposite G h).blue.Component) :
    ((F.addDot K).closedWebComposite G h).dots L =
      ((F.closedWebComposite G h).addDot (F.facetClass G false (.inl K))).dots L := by
  change F.GluedFacet G false at L
  change (∑ v : {v // F.facetClass G false v = L},
    Sum.elim (Function.update F.dots K (F.dots K + 1)) G.dots v.val) =
      Function.update (F.facetSum G false F.dots G.dots)
        (F.facetClass G false (.inl K))
        (F.facetSum G false F.dots G.dots (F.facetClass G false (.inl K)) + 1) L
  have hd : Sum.elim (Function.update F.dots K (F.dots K + 1)) G.dots =
      @Function.update _ (fun _ => ℕ) (fun a b => Classical.propDecidable (a = b))
        (Sum.elim F.dots G.dots) (.inl K) (F.dots K + 1) := by
    funext v
    cases v <;> simp [Function.update_apply]
  rw [hd]
  refine (FacetSurface.sum_fiber_update (F.facetClass G false)
    (Sum.elim F.dots G.dots) (.inl K) L).trans ?_
  by_cases hL : L = F.facetClass G false (.inl K)
  · subst L
    simp only [Function.update_self, facetSum, ite_true]
  · simp only [Function.update_of_ne hL, ite_eq_right (Ne.symm hL), add_zero]
    rfl

variable (R : Type*) [CommRing R]

/-- Identify closed bindings by their original interval and circle
representatives after changing a dot (BHPW l.478–487, 762–767). -/
def dotBindingEquiv (K : (F.surface false).Component) :
    ((F.addDot K).closedWebComposite G h).Binding ≃ (F.closedWebComposite G h).Binding :=
  ((F.addDot K).closedBindingNormalization G h).trans (F.closedBindingNormalization G h).symm

/-- Every original binding represents the same closed binding under
the canonical identification (BHPW l.478–487, 762–767). -/
theorem dotBindingEquiv_class (K : (F.surface false).Component)
    (x : F.AllBinding ⊕ G.AllBinding) :
    F.dotBindingEquiv G h K ((F.addDot K).closedBindingClass G h x) =
      F.closedBindingClass G h x := by
  simp only [dotBindingEquiv, closedBindingClass, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The closed binding identification preserves its actual ordered
facet attachments (BHPW l.478–487, 762–767). -/
theorem dotBindingEquiv_attachment (K : (F.surface false).Component)
    (red : Bool) (j : FacetSide red)
    (s : ((F.addDot K).closedWebComposite G h).Binding) :
    ((PartialComposition.webPrefoam (F.addDot K) G.reverse (.refl W) (.refl W.reverse)
      ((PartialComposition.compatible_whole_iff (F.addDot K) G).mpr h)).surface red).boundary
        (.inl (s, j)) =
    ((PartialComposition.webPrefoam F G.reverse (.refl W) (.refl W.reverse)
      ((PartialComposition.compatible_whole_iff F G).mpr h)).surface red).boundary
        (.inl (F.dotBindingEquiv G h K s, j)) := by
  obtain ⟨x, rfl⟩ := (F.addDot K).closedBindingClass_surjective G h s
  rw [dotBindingEquiv_class]
  exact ((F.addDot K).closedBindingClass_attachment G h red j x).trans
    (F.closedBindingClass_attachment G h red j x).symm

/-- Adding a dot before actual whole-web sewing has the same evaluation
as adding it to the resulting connected facet (BHPW l.597–613, 762–767). -/
theorem closedWebComposite_addDot_eval (K : (F.surface false).Component) :
    ((F.addDot K).closedWebComposite G h).eval R =
      ((F.closedWebComposite G h).addDot (F.facetClass G false (.inl K))).eval R :=
  ClosedPrefoam.eval_congr R (F.dotBindingEquiv G h K) (Equiv.refl _) (Equiv.refl _)
    (fun s j => F.dotBindingEquiv_attachment G h K false j s)
    (F.dotBindingEquiv_attachment G h K true ())
    (fun _ => rfl) (fun _ => rfl) (F.closedWebComposite_addDot_dots G h K)

/-- Dot movement at every original interval or circular binding, tested
against an arbitrary whole-boundary closure. All ordered side incidences,
genera and dots of both prefoams remain unrestricted
(BHPW (2.8), l.500–502, l.762–767). -/
theorem closedWebComposite_dot_move (b : F.AllBinding) :
    ((F.addDot (F.allBindingFacet false (0 : Fin 2) b)).closedWebComposite G h).eval R +
      ((F.addDot (F.allBindingFacet false (1 : Fin 2) b)).closedWebComposite G h).eval R =
        (MvPolynomial.X 0 : Coeff R) * (F.closedWebComposite G h).eval R := by
  rw [closedWebComposite_addDot_eval, closedWebComposite_addDot_eval]
  have ha (j : Fin 2) : (F.closedWebComposite G h).blue.boundary
      (F.closedBindingClass G h (.inl b), j) =
      F.facetClass G false (.inl (F.allBindingFacet false j b)) :=
    F.closedBindingClass_attachment G h false j (.inl b)
  simpa only [ha] using (F.closedWebComposite G h).eval_addDot_binding R
    (F.closedBindingClass G h (.inl b))

variable (P : WebPrefoam W)

/-- Adding a dot retains the original ordered boundary compatibility
(BHPW l.478–487, 500–502). -/
def compatibleAddDot (J : P.CompatiblePrefoam) (K : (J.val.surface false).Component) :
    P.CompatiblePrefoam := ⟨J.val.addDot K, J.property⟩

/-- The literal dot-moving combination on an arbitrary original
interval or circular binding (BHPW (2.8), l.500–502). -/
def bindingDotRelation (J : P.CompatiblePrefoam) (b : J.val.AllBinding) :
    P.WebCombinations R :=
  Finsupp.single (P.compatibleAddDot J (J.val.allBindingFacet false (0 : Fin 2) b)) 1 +
    Finsupp.single (P.compatibleAddDot J (J.val.allBindingFacet false (1 : Fin 2) b)) 1 -
      (MvPolynomial.X 0 : Coeff R) • Finsupp.single J 1

/-- Dot movement at every original binding vanishes against all
compatible closing prefoams (BHPW l.500–502, 762–767). -/
theorem bindingDotRelation_mem_webRadical (J : P.CompatiblePrefoam)
    (b : J.val.AllBinding) : P.bindingDotRelation R J b ∈ P.webRadical R := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  refine (P.webStateSpace_mk_eq_zero_iff R _).mpr (fun H => ?_)
  simp only [bindingDotRelation, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, webClosurePairing_single, one_mul, smul_eq_mul]
  exact sub_eq_zero.mpr (J.val.closedWebComposite_dot_move H.val
    (fun v j => (J.property v j).symm.trans (H.property v j)) R b)

/-- The same actual dot-moving combination vanishes in both arguments
of the closed pairing (BHPW l.500–502, 728–774). -/
theorem bindingDotRelation_mem_radicals (J : P.CompatiblePrefoam)
    (b : J.val.AllBinding) :
    P.bindingDotRelation R J b ∈ P.webRadical R ⊓ P.webClosingRadical R := by
  simpa only [webClosingRadical_eq_webRadical, inf_idem] using
    P.bindingDotRelation_mem_webRadical R J b

/-- Dot movement on an arbitrary interval binding is an equality of
universal states on the original ordered web (BHPW l.500–502, 762–767).
It retains the equivariant correction and all other original dots. -/
theorem webState_interval_dot_move (J : P.CompatiblePrefoam) (b : J.val.intervals.Interval) :
    P.webState R (P.compatibleAddDot J (J.val.segmentFacet false (.inl (b, (0 : Fin 2))))) +
      P.webState R (P.compatibleAddDot J (J.val.segmentFacet false (.inl (b, (1 : Fin 2))))) =
        (MvPolynomial.X 0 : Coeff R) • P.webState R J := by
  have hzero := (Submodule.Quotient.mk_eq_zero (P.webRadical R)).mpr
    (P.bindingDotRelation_mem_webRadical R J (.inr b))
  simpa only [bindingDotRelation, ← Submodule.mkQ_apply, map_sub, map_add, map_smul,
    webState, allBindingFacet, Sum.elim_inr, sub_eq_zero] using hzero

open PartialComposition in
/-- Dot movement at an interval or circle survives insertion into an
arbitrary exterior along a closed common web, in both evaluation arguments
(BHPW l.500–502, 597–627, 728–774). -/
theorem inserted_bindingDotRelation_mem_radicals {Z U : BicoloredWeb}
    (J : P.CompatiblePrefoam) (b : J.val.AllBinding) (G : WebPrefoam U)
    (ι : Z.Embedding W) (κ : Z.reverse.Embedding U) (h : Compatible P G ι κ) :
    insertLinear P G ι κ h R (P.bindingDotRelation R J b) ∈
      (webPrefoam P G ι κ h).webRadical R ⊓ (webPrefoam P G ι κ h).webClosingRadical R :=
  insertLinear_mem_radicals P G ι κ h R _ (P.bindingDotRelation_mem_webRadical R J b)

end WebPrefoam

end ExoticS4.Gl2.Blanchet

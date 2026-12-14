module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryInputPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindingRepresentatives
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingRepresentatives
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRecutting
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling

/-!
# Closed binding components under marked complementary sewing

Compare the actual closure of a marked partial composite with the
actual closure of its input against the complementary prefoam.
Each of the three original families of binding curves is retained
(BHPW Figure 1, l.478–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (hH : (D.webPrefoam h).BlueCornersCompatible H)

/-- The binding identifications when the input and exterior are sewn first
(BHPW l.478–487, 597–627). -/
abbrev LeftBindingQuotient := FacetGraph.Recutting.Left
  D.selectedBindingLeft D.selectedBindingRight
  (fun v : {v : W.Vertex // v ∉ Set.range D.vertexLeft} =>
    (Sum.inr (F.intervals.intervalAt v.val) : F.AllBinding))
  (fun v => H.selectedBinding (.refl D.outputWeb) (.inl v))
  (fun v : D.ComplementaryVertex => (Sum.inr (G.intervals.intervalAt v.val) : G.AllBinding))
  (fun v => H.selectedBinding (.refl D.outputWeb) (.inr v))

/-- The binding identifications when the reflected exterior and test are
sewn first (BHPW l.478–487, 621–627). -/
abbrev RightBindingQuotient := FacetGraph.Recutting.Right
  D.selectedBindingLeft D.selectedBindingRight
  (fun v : {v : W.Vertex // v ∉ Set.range D.vertexLeft} =>
    (Sum.inr (F.intervals.intervalAt v.val) : F.AllBinding))
  (fun v => H.selectedBinding (.refl D.outputWeb) (.inl v))
  (fun v : D.ComplementaryVertex => (Sum.inr (G.intervals.intervalAt v.val) : G.AllBinding))
  (fun v => H.selectedBinding (.refl D.outputWeb) (.inr v))

/-- The actual first closure identifies precisely the original bindings
incident at sewn vertices (BHPW l.478–487, 597–627, 728–774). -/
def closedBindingNormalizationSewn :
    ((D.webPrefoam h).closedWebComposite H hH).Binding ≃ LeftBindingQuotient D H :=
  ((D.webPrefoam h).closedBindingNormalization H hH).trans
    (FacetGraph.relabel (D.allBindingQuotient h) (Equiv.refl _) (Equiv.refl _)
      (D.allBindingQuotient_vertex h) (fun v => by cases v <;> rfl))

/-- The complementary prefoam has the binding quotient of the original
exterior and test (BHPW l.478–487, 597–627, 728–774). -/
def complementaryBindingNormalization :
    (D.complementaryPrefoam h H hH).AllBinding ≃
      FacetGraph.Component
        (fun v : D.ComplementaryVertex => (Sum.inr (G.intervals.intervalAt v.val) : G.AllBinding))
        (fun v => H.selectedBinding (.refl D.outputWeb) (.inr v)) :=
  (Equiv.sumCongr (D.complementaryPrefoamIso h H hH).toIncidenceIso.bindingCircle
      (D.complementaryPrefoamIso h H hH).toIncidenceIso.interval).symm.trans
    ((D.complementaryMarkedWebSewing h H).allBindingQuotient
      (D.complementaryMarkedWebSewing_compatible h H hH))

private theorem complementaryBindingNormalization_vertex
    (v : (D.complementaryMarkedWebSewing h H).ExternalVertex) :
    complementaryBindingNormalization D h H hH
      ((D.complementaryPrefoam h H hH).selectedBinding (.refl W)
        (D.complementaryOutputVertexEquiv h H v)) =
      Sum.elim
        (fun v => FacetGraph.component _ _ (.inl (.inr (G.intervals.intervalAt v.val))))
        (fun v =>
          FacetGraph.component _ _ (.inr (H.selectedBinding (.refl D.outputWeb) v.val))) v := by
  rw [← D.complementaryOutputWebIso_vertex h H]
  change (D.complementaryMarkedWebSewing h H).allBindingQuotient
    (D.complementaryMarkedWebSewing_compatible h H hH) (.inr
      ((D.complementaryPrefoamIso h H hH).toIncidenceIso.interval.symm
        ((D.complementaryPrefoam h H hH).intervals.intervalAt
          ((D.complementaryPrefoamIso h H hH).web.vertex v)))) = _
  rw [(D.complementaryPrefoamIso h H hH).toIncidenceIso.intervalAt, Equiv.symm_apply_apply]
  exact ((D.complementaryMarkedWebSewing h H).allBindingQuotient_vertex
    (D.complementaryMarkedWebSewing_compatible h H hH) v).trans (by cases v <;> rfl)

/-- A sewn input vertex meets the original exterior binding in the
complementary prefoam (BHPW l.478–487, 597–627). -/
theorem complementaryBindingNormalization_selected (v : D.Vertex) :
    complementaryBindingNormalization D h H hH
      ((D.complementaryPrefoam h H hH).selectedBinding (.refl W) (D.vertexLeft v)) =
      FacetGraph.component _ _ (.inl (D.selectedBindingRight v)) := by
  obtain ⟨u, rfl⟩ := (ComplementaryWeb.doubleComplement D.vertexRight).surjective v
  exact (complementaryBindingNormalization_vertex D h H hH (.inl u)).trans
    (congrArg (fun w => FacetGraph.component _ _ (.inl
      (.inr (G.intervals.intervalAt w) : G.AllBinding)))
      (ComplementaryWeb.doubleComplement_apply D.vertexRight u).symm)

/-- An unsewn input vertex meets the original test binding in the
complementary prefoam (BHPW l.478–487, 597–627, 728–774). -/
theorem complementaryBindingNormalization_retained
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) :
    complementaryBindingNormalization D h H hH
      ((D.complementaryPrefoam h H hH).selectedBinding (.refl W) v.val) =
      FacetGraph.component _ _ (.inr (H.selectedBinding (.refl D.outputWeb) (.inl v))) := by
  have hv : (Sum.inl v : D.outputWeb.Vertex) ∉ Set.range D.complementaryVertexRight :=
    fun ⟨_, he⟩ => Sum.inr_ne_inl he
  exact complementaryBindingNormalization_vertex D h H hH (.inr ⟨.inl v, hv⟩)

/-- The second quotient gives the actual closure of the input against
the complementary prefoam (BHPW l.478–487, 597–627, 728–774). -/
def closedBindingNormalizationComplementary :
    RightBindingQuotient D H ≃
      (F.closedWebComposite (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH)).Binding :=
  (FacetGraph.relabel (Equiv.refl _) (complementaryBindingNormalization D h H hH).symm
    (ComplementaryWeb.partition D.vertexLeft)
    (fun v => by cases v <;> rfl)
    (fun v => match v with
      | .inl v => (Equiv.symm_apply_eq _).mpr
          (complementaryBindingNormalization_selected D h H hH v).symm
      | .inr v => (Equiv.symm_apply_eq _).mpr
          (complementaryBindingNormalization_retained D h H hH v).symm)).trans
    (F.closedBindingNormalization (D.complementaryPrefoam h H hH)
      (D.complementaryPrefoam_blueCornersCompatible h H hH)).symm

/-- Closing the marked partial composite and closing the input against
the complementary prefoam give the same binding circles, including
bindings that close during either first sewing. The proof uses the
same original trivalent identifications on both sides, even in the
presence of regular ports (BHPW l.478–487, 597–627, 728–774). -/
def complementaryClosedBindingEquiv :
    ((D.webPrefoam h).closedWebComposite H hH).Binding ≃
      (F.closedWebComposite (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH)).Binding :=
  (closedBindingNormalizationSewn D h H hH).trans
    ((FacetGraph.Recutting.equiv _ _ _ _ _ _).trans
      (closedBindingNormalizationComplementary D h H hH))

/-- Each original input, exterior or test binding represents the same
closed circle in the two sewing orders (BHPW l.478–487, 597–627, 728–774). -/
theorem complementaryClosedBindingEquiv_class
    (x : (F.AllBinding ⊕ G.AllBinding) ⊕ H.AllBinding) :
    D.complementaryClosedBindingEquiv h H hH
      ((D.webPrefoam h).closedBindingClass H hH
        (Sum.map (D.allBindingClass h) id x)) =
      F.closedBindingClass (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH)
        (match x with
          | .inl (.inl a) => .inl a
          | .inl (.inr b) => .inr ((D.complementaryBindingNormalization h H hH).symm
              (FacetGraph.component _ _ (.inl b)))
          | .inr c => .inr ((D.complementaryBindingNormalization h H hH).symm
              (FacetGraph.component _ _ (.inr c)))) := by
  simp only [complementaryClosedBindingEquiv, closedBindingNormalizationSewn,
    closedBindingNormalizationComplementary, WebPrefoam.closedBindingClass,
    Equiv.trans_apply, Equiv.apply_symm_apply, FacetGraph.relabel_component]
  rcases x with (a | b) | c <;>
    simp only [Sum.map_inl, Sum.map_inr, id_eq, Equiv.sumCongr_apply,
      D.allBindingQuotient_class h, Equiv.refl_apply] <;> rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing

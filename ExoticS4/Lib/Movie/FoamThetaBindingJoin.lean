module

public import ExoticS4.Lib.Movie.FoamPresentation
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingDotMovement
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryClosedBindings
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryReverse
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Joining the theta filling to its reflection at one vertex

Mark each of the three theta edges once and sew the halves incident to
the same trivalent vertex. The three other ends of the common web are
proper regular ports. The construction uses the ordered interval binding
of the elementary three-disk filling (BHPW l.478–487, 500–502, 616–627,
1555–1563).
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.ThetaBindingJoin

open ExoticS4.Gl2.Blanchet WebPrefoam.MarkedBoundary

private abbrev W := BicoloredWeb.theta
private abbrev F := ThetaPrefoam.foam

private abbrev Edge (red : Bool) := {e : W.Edge // W.redEdge e = red}
private abbrev circles (red : Bool) : Empty ↪ W.CircleOf red := Function.Embedding.ofIsEmpty
private abbrev marks (red : Bool) : Regular red (circles red) → ℕ := fun _ => 1

private def incidentPiece (red : Bool) : Edge red ↪ RegularPiece F red (circles red) (marks red) :=
  (show Edge red ↪ ((r : Regular red (circles red)) × Fin (marks red r + 1)) from
    ⟨fun e => ⟨.inl e, if red then 0 else 1⟩, fun _ _ eq =>
      Sum.inl.inj (congrArg Sigma.fst eq)⟩).trans
    (regularPieceEquiv F red (circles red) (marks red)).symm.toEmbedding

private theorem incidentPiece_separated (red : Bool) (a b : Edge red) :
    next F red (circles red) (marks red) (incidentPiece red a).val ≠
      (incidentPiece red b).val := by
  cases red
  · intro he
    exact next_edge_last_not_regular F false (circles false) (marks false) a
      (he.symm ▸ (incidentPiece false b).property)
  · intro he
    have hp := next_position F true (circles true) (marks true) (.inl a) 0 Nat.zero_lt_one
    have h := congrArg (fun x : Segment F true (circles true) (marks true) => x.2.val)
      (hp.symm.trans he)
    exact Nat.one_ne_zero h

private theorem incidentPiece_endpoint (red : Bool) (e : Edge red) (b : Bool) :
    endpoint F red (circles red) (marks red) (incidentPiece red e) b =
      if b = !red then some (e.val, b) else none := by
  cases red <;> cases b <;> rfl

private def sewColor (red : Bool) : MarkedSewing F F.reverse red where
  Circle := Empty
  Interval := Edge red
  fintypeInterval := Fintype.ofFinite _
  circleLeft := circles red
  circleRight := circles red
  marksLeft := marks red
  marksRight := marks red
  intervalLeft := incidentPiece red
  intervalRight := (incidentPiece red).trans
    (reversePiece F red (circles red) (marks red)).toEmbedding
  separatedLeft := incidentPiece_separated red
  separatedRight a b he := by
    have hp := (reversePiece_adjacency F red (circles red) (marks red)
      (incidentPiece red a) (incidentPiece red b)).mpr he
    exact incidentPiece_separated red b a ((Equiv.symm_apply_eq _).mp hp).symm

private theorem endpointRight (red : Bool) (e : Edge red) (b : Bool) :
    (sewColor red).endpointRight e b =
      (if b = !red then some (e.val, !b) else none) := by
  change endpoint F.reverse red (circles red) (marks red)
    (reversePiece F red (circles red) (marks red) (incidentPiece red e)) (!b) = _
  rw [reversePiece_endpoint, Bool.not_not, incidentPiece_endpoint]
  split <;> rfl

private def flags : Unit × Fin 3 ↪ (Σ red, (sewColor red).Interval × Bool) where
  toFun f := ⟨W.redEdge f.2, ⟨f.2, rfl⟩, !(W.redEdge f.2)⟩
  inj' _ _ he :=
    Prod.ext (Subsingleton.elim _ _) (congrArg (fun p => p.2.1.val) he)

private theorem flag_left (k : Fin 3) :
    (sewColor (flags ((), k)).1).endpointLeft (flags ((), k)).2.1 (flags ((), k)).2.2 =
      some (W.ends (false, k)) := by
  change endpoint F (W.redEdge k) (circles _) (marks _) (incidentPiece _ ⟨k, rfl⟩)
    (!(W.redEdge k)) = _
  rw [incidentPiece_endpoint, ite_eq_left rfl]
  fin_cases k <;> rfl

private theorem flag_right (k : Fin 3) :
    (sewColor (flags ((), k)).1).endpointRight (flags ((), k)).2.1 (flags ((), k)).2.2 =
      some (W.reverse.ends (false, k)) := by
  rw [endpointRight]
  change (if (!(W.redEdge k)) = (!(W.redEdge k)) then some (k, !(!(W.redEdge k))) else none) = _
  rw [ite_eq_left rfl]
  fin_cases k <;> rfl

private theorem port_not_at_vertex
    (p : Σ red, (sewColor red).Interval × Bool) (hp : p ∉ Set.range flags) :
    p.2.2 ≠ !p.1 := by
  rintro he
  rcases p with ⟨red, ⟨e, hred⟩, b⟩
  subst red
  refine hp ⟨((), e), ?_⟩
  change b = !(W.redEdge e) at he
  subst b
  rfl

/-- The specified proper boundary join of the theta filling and its
reflection (BHPW l.478–487, 616–627, 1555–1563). -/
def sewing : MarkedWebSewing ThetaPrefoam.foam ThetaPrefoam.foam.reverse where
  sewing := sewColor
  Vertex := Unit
  vertexLeft := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim _ _⟩
  vertexRight := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim _ _⟩
  ends := flags
  ends_left := fun ⟨⟩ k => flag_left k
  ends_right := fun ⟨⟩ k => flag_right k
  ports_left p hp := by
    change endpoint F p.1 (circles _) (marks _) (incidentPiece _ p.2.1) p.2.2 = none
    rw [incidentPiece_endpoint, ite_eq_right (port_not_at_vertex p hp)]
  ports_right p hp := by
    rw [endpointRight, ite_eq_right (port_not_at_vertex p hp)]

/-- The actual join preserves the two ordered blue sides
(BHPW Figure 1, l.478–487, 621–627). -/
theorem compatible : sewing.Compatible := by
  intro _ s
  let e := F.blueEdgeAt false s
  refine ⟨e.val, e.property, ?_, ?_⟩
  · exact (congrArg Prod.fst (TauCeti.ClosedWeb.theta_ends_apply false e.val)).symm
  · rw [WebPrefoam.reverse_blueEdgeAt]
    exact (congrArg Prod.fst (TauCeti.ClosedWeb.theta_ends_apply false e.val)).symm

/-- The proper join has one original trivalent vertex and three regular
ports (BHPW l.478–487, 616–627). -/
theorem card_port : Nat.card sewing.Port = 3 := by
  have h := sewing.card_ports
  change Nat.card sewing.Port + 3 * Nat.card Unit =
    2 * (Nat.card (Edge false) + Nat.card (Edge true)) at h
  simpa [Nat.card_eq_fintype_card, Edge] using h

/-- The joined red piece is a finite sewing presentation of the given
theta filling and its chronological reflection (BHPW l.616–627,
1555–1563). -/
@[expose] def sewn : PresentedFoam sewing.outputWeb :=
  PresentedFoam.binding.sew PresentedFoam.binding.reflect sewing compatible

/-- The binding of the original theta filling supplies the actual
contextual dot relation for the sewn presentation. Every compatible
test kills it in both pairing arguments (BHPW l.500–502, 616–627,
728–767). -/
theorem dotMovement_mem_radicals (R : Type*) [CommRing R] :
    sewing.contextualBindingDotRelation compatible R (.inr ()) ∈
      sewn.forget.webRadical R ⊓ sewn.forget.webClosingRadical R :=
  sewing.contextualBindingDotRelation_mem_radicals compatible R (.inr ())

/-- The contextual dot movement on the sewn red piece descends in each
argument of the universal pairing (BHPW l.500–502, 728–767). -/
theorem dotMovement_classes_eq_zero (R : Type*) [CommRing R] :
    (sewn.forget.webRadical R).mkQ
        (sewing.contextualBindingDotRelation compatible R (.inr ())) = 0 ∧
      (sewn.forget.webClosingRadical R).mkQ
        (sewing.contextualBindingDotRelation compatible R (.inr ())) = 0 :=
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr (dotMovement_mem_radicals R).1,
    (Submodule.Quotient.mk_eq_zero _).mpr (dotMovement_mem_radicals R).2⟩

/-- The blue cut boundary of the theta filling is finite (BHPW l.478–487). -/
local instance : Fintype ((ThetaPrefoam.foam.corners false).Boundary
    ThetaPrefoam.foam.BindingCircle) :=
  (ThetaPrefoam.foam.corners false).instFintypeBoundaryOfFinite _

/-- Dot reduction on either original blue facet of the theta filling
vanishes after the proper join, in each pairing argument
(BHPW l.500–502, 728–767). -/
theorem dotReduction_mem_radicals (R : Type*) [CommRing R]
    (K : (ThetaPrefoam.foam.surface false).Component) :
    sewing.contextualDotReduction compatible R ThetaPrefoam.foam.dots K ∈
      sewn.forget.webRadical R ⊓ sewn.forget.webClosingRadical R :=
  sewing.contextualDotReduction_mem_radicals compatible R ThetaPrefoam.foam.dots K

/-- The binding comparison applies to the proper theta join, with an
arbitrary test on its actual output boundary (BHPW l.478–487,
616–627, 728–774). -/
def closedBindingEquiv (H : WebPrefoam sewing.outputWeb)
    (hH : sewn.forget.BlueCornersCompatible H) :
    (sewn.forget.closedWebComposite H hH).Binding ≃
      (ThetaPrefoam.foam.closedWebComposite (sewing.complementaryPrefoam compatible H hH)
        (sewing.complementaryPrefoam_blueCornersCompatible compatible H hH)).Binding :=
  sewing.complementaryClosedBindingEquiv compatible H hH

end ExoticS4.Movie.ThetaBindingJoin

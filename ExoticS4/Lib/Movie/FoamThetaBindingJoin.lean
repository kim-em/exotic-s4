module

public import ExoticS4.Lib.Movie.FoamPresentation
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingDotMovement
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCircleClosure
public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalFlagPieces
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

private theorem theta_incident (red : Bool) (e : Edge red) (b : Bool) :
    W.toClosedWeb.incident (e.val, b) = (b == red) := by
  rcases e with ⟨e, rfl⟩
  change TauCeti.ClosedWeb.theta.incident (e, b) = (b == decide (e = 0))
  rw [TauCeti.ClosedWeb.incident_theta]
  split <;> simp_all

private theorem theta_reverse_incident (red : Bool) (e : Edge red) (b : Bool) :
    W.reverse.toClosedWeb.incident (e.val, b) = ((!b) == red) :=
  (TauCeti.ClosedWeb.incident_reverse _ _).trans (by
    change W.toClosedWeb.incident (e.val, !b) = ((!b) == red)
    exact theta_incident red e (!b))

private def exteriorEnd (red : Bool) (e : Edge red) :
    sewing.ExternalEnd red (!red) :=
  .inr ⟨e, fun ⟨⟨⟩, h⟩ => Bool.false_ne_true (h.trans (by
      simpa using theta_reverse_incident red e (!red)))⟩

private def exteriorEndEquiv (red : Bool) : Edge red ≃ sewing.ExternalEnd red (!red) :=
  Equiv.ofBijective (exteriorEnd red) (by
    constructor
    · intro e f h
      exact congrArg Subtype.val (Sum.inr.inj h)
    · rintro (e | e)
      · exact False.elim (e.property ⟨(), by
          change false = W.toClosedWeb.incident (e.val.val, !red)
          rw [theta_incident red e.val (!red)]
          cases red <;> rfl⟩)
      · exact ⟨e.val, rfl⟩)

private def outputEdge (red : Bool) :
    Edge red ≃ {e : sewing.outputWeb.Edge // sewing.outputWeb.redEdge e = red} :=
  (exteriorEndEquiv red).trans
    ((sewing.regularEndEquiv red (!red)).trans (sewing.outputEdgeEquiv red).symm)

private theorem selectedRight_flag (red : Bool) (e : Edge red) :
    (sewing.sewing red).intervalRight e = flagPiece F.reverse red (circles red) (marks red) e red :=
  eq_flagPiece F.reverse red (circles red) (marks red) e red (by
    have h := endpointRight red e (!red)
    rw [ite_eq_left rfl, Bool.not_not] at h
    cases red <;> exact h)

private def retainedRight (red : Bool) (e : Edge red) : sewing.RightResidual red := by
  refine ⟨flagPiece F.reverse red (circles red) (marks red) e (!red), ?_⟩
  rintro ⟨a, ha⟩
  rw [selectedRight_flag] at ha
  have hp := congrArg
    (fun x => (regularPieceEquiv F.reverse red (circles red) (marks red) x).2.val) ha
  simp only [flagPiece] at hp
  cases red <;> exact (by contradiction : False)

private theorem retainedRight_bijective (red : Bool) :
    Function.Bijective (retainedRight red) := by
  constructor
  · intro e f he
    exact Sum.inl.inj (congrArg (fun x : sewing.RightResidual red =>
      (regularPieceEquiv F.reverse red (circles red) (marks red) x.val).1) he)
  · intro x
    obtain ⟨⟨e | c, i⟩, he⟩ :=
      (regularPieceEquiv F.reverse red (circles red) (marks red)).symm.surjective x.val
    · have hi : i = (if !red then Fin.last 1 else 0) := by
        by_contra hn
        have hs : i = (if red then Fin.last 1 else 0) := by
          cases red <;> fin_cases i <;> first | rfl | contradiction
        apply x.property
        exact ⟨e, (selectedRight_flag red e).trans (by rw [← he, flagPiece, hs])⟩
      exact ⟨e, Subtype.ext (by simpa only [retainedRight, flagPiece, hi] using he)⟩
    · exact isEmptyElim c.val

private theorem retainedRight_initial (red : Bool) (e : Edge red) :
    ¬ sewing.ComplementaryRegular red
      ((sewing.complementaryInputNext red).symm (retainedRight red e).val.val) := by
  intro hp
  cases red
  · apply hp.2
    refine ⟨e, (Equiv.eq_symm_apply _).mpr ?_⟩
    change next F.reverse false (circles false) (marks false)
      ((sewing.sewing false).intervalRight e).val = (retainedRight false e).val.val
    rw [selectedRight_flag]
    exact next_position F.reverse false (circles false) (marks false) (.inl e) 0 Nat.zero_lt_one
  · exact (Option.some_ne_none (e.val, false))
      ((endpoint_flagPiece F.reverse true (circles true) (marks true) e false).symm.trans
        ((prev_regular_iff F.reverse true (circles true) (marks true) _).mp hp.1))

private def complementaryInterval (red : Bool) : Edge red ≃ sewing.ComplementaryInterval red :=
  Equiv.ofBijective
    (fun e => ⟨(sewing.complementaryInputEquiv red).symm (retainedRight red e),
      retainedRight_initial red e⟩)
    ⟨fun _ _ he => (retainedRight_bijective red).injective
      ((sewing.complementaryInputEquiv red).symm.injective (congrArg Subtype.val he)),
      fun x => ((retainedRight_bijective red).surjective
        (sewing.complementaryInputEquiv red x.val)).elim (fun e he =>
          ⟨e, Subtype.ext ((congrArg (sewing.complementaryInputEquiv red).symm he).trans
            ((sewing.complementaryInputEquiv red).symm_apply_apply x.val))⟩)⟩

private theorem residualRegular_outputEdge (red : Bool) (e : Edge red) :
    sewing.residualRegular compatible red (.inr (retainedRight red e)) =
      .inl (outputEdge red e) := by
  have h := sewing.retainedSubdivision_externalEndPiece red compatible (!red) (exteriorEnd red e)
  change sewing.retainedSubdivision compatible red
    (flagPiece (sewing.webPrefoam compatible) red (sewing.subdivisionCircle red)
      (sewing.subdivisionMarks red) (outputEdge red e) (!red)) =
    (sewing.sewing red).residualRight (retainedRight red e) at h
  change regularContainingPiece _ _ _ _ ((sewing.retainedSubdivision compatible red).symm
      ((sewing.sewing red).residualRight (retainedRight red e))) = _
  rw [← h, Equiv.symm_apply_apply]
  simp [regularContainingPiece, flagPiece]

/-- The ordered sides at a binding form a finite set (BHPW l.478–487). -/
local instance thetaSides (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- The unmarked cut boundary has finitely many corner segments (BHPW l.616–627). -/
local instance thetaSegments {V : BicoloredWeb} (P : WebPrefoam V) (red : Bool) :
    Fintype (P.intervals.Segment red) := Fintype.ofFinite _

/-- The marked theta boundary has finitely many pieces (BHPW l.616–627). -/
local instance thetaInputMarkedSegments (red : Bool) :
    Fintype (Segment ThetaPrefoam.foam red (sewing.sewing red).circleLeft
      (sewing.sewing red).marksLeft) := Fintype.ofFinite _

/-- The complementary exterior has finitely many marked pieces (BHPW l.616–627). -/
local instance thetaComplementaryMarkedSegments (H : WebPrefoam sewing.outputWeb) (red : Bool) :
    Fintype (Segment ThetaPrefoam.foam.reverse.reverse red
      (sewing.complementaryMarkedSewing compatible H red).circleLeft
      (sewing.complementaryMarkedSewing compatible H red).marksLeft) := Fintype.ofFinite _

private theorem selectedFacet (red : Bool) (a : (sewing.sewing red).Interval) :
    F.regularFacet red (.inl a) =
      PartialSewing.leftFacet (sewing.sewing red).leftPiece
        (sewing.sewing red).leftSurface (.inl a) :=
  (regularContainingPiece_facet F red (circles red) (marks red) (incidentPiece red a)).symm

private theorem outputEdge_facet (H : WebPrefoam sewing.outputWeb) (red : Bool) (e : Edge red) :
    (sewing.webPrefoam compatible).regularFacet red (.inl (outputEdge red e)) =
      (sewing.sewing red).facetClass (.inr (PartialSewing.leftFacet
        (sewing.complementaryMarkedSewing compatible H red).leftPiece
        (sewing.complementaryMarkedSewing compatible H red).leftSurface
        (.inl (complementaryInterval red e)))) := by
  let x := retainedRight red e
  let a := complementaryInterval red e
  calc
    _ = (sewing.webPrefoam compatible).regularFacet red
        (sewing.residualRegular compatible red (.inr x)) :=
      congrArg ((sewing.webPrefoam compatible).regularFacet red)
        (residualRegular_outputEdge red e).symm
    _ = (sewing.sewing red).facetClass (.inr (sewing.rightResidualFacet red x)) :=
      sewing.residualRegular_facet compatible red (.inr x)
    _ = _ := congrArg (fun b => (sewing.sewing red).facetClass (.inr b))
      ((sewing.complementaryLeftSurface_interval red a).symm.trans
        (sewing.complementaryMarkedSewing_leftFacet compatible H red (.inl a)).symm)

/-- The proper marked theta join and its complementary closure have
the same Euler characteristic on every corresponding cut facet.
Each original theta edge contributes its selected half in the first
sewing and its whole interval in the input closure. Each output edge
contributes the interval indexed by its retained exterior half
(BHPW l.597–627, l.728–740, l.1555–1563). -/
theorem closedEulerChar (H : WebPrefoam sewing.outputWeb)
    (hH : sewn.forget.BlueCornersCompatible H) (red : Bool)
    (K : sewn.forget.GluedFacet H red) :
    (sewn.forget.closedCutSurface H hH red).toNilPreFoam.eulerChar K =
      TauCeti.NilPreFoam.eulerChar
        (ThetaPrefoam.foam.closedCutSurface (sewing.complementaryPrefoam compatible H hH)
          (sewing.complementaryPrefoam_blueCornersCompatible compatible H hH) red).toNilPreFoam
        (sewing.complementaryClosedFacetEquiv compatible H red hH K) :=
  sewing.complementaryClosed_eulerChar_of_intervalEquivs compatible H hH red
    (Equiv.refl _) ((complementaryInterval red).symm.trans (outputEdge red))
    (selectedFacet red)
    (fun a => by
      obtain ⟨e, rfl⟩ := (complementaryInterval red).surjective a
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using outputEdge_facet H red e) K

/-- Moving the exterior of the actual proper theta join to the closing
test preserves the evaluation used in the red-piece comparison
(BHPW l.616–627, l.728–747, l.960–977). -/
theorem closedEval (R : Type*) [CommRing R] (H : WebPrefoam sewing.outputWeb)
    (hH : sewn.forget.BlueCornersCompatible H) :
    (sewn.forget.closedWebComposite H hH).eval R =
      (ThetaPrefoam.foam.closedWebComposite (sewing.complementaryPrefoam compatible H hH)
        (sewing.complementaryPrefoam_blueCornersCompatible compatible H hH)).eval R :=
  sewing.complementaryClosed_eval compatible H hH R (closedEulerChar H hH)

end ExoticS4.Movie.ThetaBindingJoin

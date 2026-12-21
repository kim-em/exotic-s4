module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryFacetClosure
public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr

/-!
# Complementary closure along whole circles

The arbitrary marked incidence comparison retains all original facet
contributions. When both sewings use whole circles on vertex-free
webs, there are no interval Euler corrections, so the two actual
closures have the same genera and evaluation
(BHPW l.458–487, l.597–627, l.728–747).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

open PartialComposition in
/-- A whole-web closure has just the ordered sides of its binding
circles as its cut boundary (BHPW Figure 1, l.478–487, l.728–740). -/
def wholeCutBoundaryEquiv {W : BicoloredWeb} (F G : WebPrefoam W)
    (h : F.BlueCornersCompatible G) (red : Bool) :=
  (webPrefoam F G.reverse (.refl W) (.refl W.reverse)
    ((compatible_whole_iff _ _).mpr h)).emptyBoundaryEquiv red

end ExoticS4.Gl2.Blanchet.WebPrefoam

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (hH : (D.webPrefoam h).BlueCornersCompatible H) (red : Bool)

/-- Finite ordered binding sides (BHPW l.478–487). -/
local instance (priority := high) circularClosureSideFintype : Fintype (FacetSide red) :=
  Fintype.ofFinite _
/-- Finite original input pieces (BHPW l.616–627). -/
local instance circleClosureLeftFintype :
    Fintype (Segment F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :=
  Fintype.ofFinite _
/-- Finite original exterior pieces (BHPW l.616–627). -/
local instance circleClosureRightFintype :
    Fintype (Segment G red (D.sewing red).circleRight (D.sewing red).marksRight) :=
  Fintype.ofFinite _
/-- Finite original test cut boundary (BHPW l.616–627). -/
local instance circleClosureTestFintype : Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite _
/-- Finite complementary test pieces (BHPW l.616–627). -/
local instance circleClosureComplementaryTestFintype :
    Fintype (Segment H red (D.complementaryMarkedSewing h H red).circleRight
      (D.complementaryMarkedSewing h H red).marksRight) := Fintype.ofFinite _
/-- Finite complementary exterior pieces (BHPW l.616–627). -/
local instance circleClosureComplementaryExteriorFintype :
    Fintype (Segment G.reverse red (D.complementaryMarkedSewing h H red).circleLeft
      (D.complementaryMarkedSewing h H red).marksLeft) := Fintype.ofFinite _

/-- The original exterior and test representatives in the transported
complementary prefoam (BHPW l.616–627, l.728–740). -/
def complementaryFacetClass
    (x : (G.surface red).Component ⊕ (H.surface red).Component) :
    ((D.complementaryPrefoam h H hH).surface red).Component :=
  (D.complementaryPrefoamIso h H hH).facet red
    ((D.complementaryMarkedSewing h H red).facetClass x)

/-- Transporting a representative and normalizing its facet indices give
the same complementary facet (BHPW l.616–627, l.728–740). -/
theorem complementaryFacetClass_eq
    (x : (G.surface red).Component ⊕ (H.surface red).Component) :
    D.complementaryFacetClass h H hH red x =
      (D.complementaryFacetNormalization h H red hH).symm (FacetGraph.component _ _ x) :=
  (Equiv.eq_symm_apply _).mpr (D.complementaryFacetNormalization_class h H red hH x)

/-- Every additive original facet contribution is assigned to the
same connected component in both closure orders
(BHPW l.458–464, l.616–627, l.728–740). -/
theorem complementaryOriginalFacetSum {M : Type} [AddCommMonoid M]
    (f : (F.surface red).Component → M) (g : (G.surface red).Component → M)
    (t : (H.surface red).Component → M) (K : (D.webPrefoam h).GluedFacet H red) :
    FiberSum.value ((D.webPrefoam h).facetClass H red)
        (Sum.elim (FiberSum.value (D.sewing red).facetClass (Sum.elim f g)) t) K =
      FiberSum.value (F.facetClass (D.complementaryPrefoam h H hH) red)
        (Sum.elim f (FiberSum.value (D.complementaryFacetClass h H hH red) (Sum.elim g t)))
        (D.complementaryClosedFacetEquiv h H red hH K) := by
  refine FiberSum.reassociate (D.sewing red).facetClass ((D.webPrefoam h).facetClass H red)
    (D.complementaryFacetClass h H hH red) (F.facetClass (D.complementaryPrefoam h H hH) red)
    (D.complementaryClosedFacetEquiv h H red hH) ?_ ?_ ?_ f g t K
  · intro a
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inl (.inl a))
  · intro b
    rw [D.complementaryFacetClass_eq h H hH red]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inl (.inr b))
  · intro c
    rw [D.complementaryFacetClass_eq h H hH red]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inr c)

/-- The specified component keeps all marks from the complementary
exterior and test (BHPW l.458–464, l.616–627). -/
theorem complementaryFacetSum {M : Type} [AddCommMonoid M]
    (g : (G.surface red).Component → M) (t : (H.surface red).Component → M)
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    PartialSewing.facetSum (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryMarkedSewing h H red).leftSurface
        (D.complementaryMarkedSewing h H red).rightSurface g t K =
      FiberSum.value (D.complementaryFacetClass h H hH red) (Sum.elim g t)
        ((D.complementaryPrefoamIso h H hH).facet red K) :=
  FiberSum.equiv (D.complementaryMarkedSewing h H red).facetClass (Sum.elim g t)
    ((D.complementaryPrefoamIso h H hH).facet red) K

/-- With no regular edges and no selected intervals in the exterior,
every retained complementary piece lies on a whole regular circle
(BHPW l.616–627). -/
theorem complementaryInterval_isEmpty [IsEmpty V.Edge] [IsEmpty (D.sewing red).Interval] :
    IsEmpty (D.ComplementaryInterval red) := by
  refine ⟨fun a => a.property ⟨?_, ?_⟩⟩
  · apply (prev_regular_iff G red _ _ ⟨a.val.val, a.val.property.1⟩).mpr
    rcases a.val with ⟨⟨((s | e) | c), i⟩, hr, _⟩
    · exact hr.elim
    · exact isEmptyElim e.val
    · rfl
  · exact fun ⟨i, _⟩ => isEmptyElim i

/-- If both original webs are vertex-free, the sewn web is vertex-free
and has no regular edges (BHPW l.430–432, l.616–627). -/
theorem outputEdge_isEmpty [IsEmpty W.Vertex] [IsEmpty V.Vertex] : IsEmpty D.outputWeb.Edge :=
  ⟨fun e => ((D.outputWeb.ends.symm (e, false)).1).elim
    (fun x => isEmptyElim x.val) (fun y => isEmptyElim y.val)⟩

/-- Every original dot appears on the same connected facet in both
closure orders (BHPW l.458–464, l.616–627, l.728–747). -/
theorem complementaryClosed_dots (K : (D.webPrefoam h).GluedFacet H false) :
    ((D.webPrefoam h).closedWebComposite H hH).dots K =
      (F.closedWebComposite (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH)).dots
          (D.complementaryClosedFacetEquiv h H false hH K) := by
  have he (x : ((D.complementaryPrefoam h H hH).surface false).Component) :
      (D.complementaryPrefoam h H hH).dots x =
        FiberSum.value (D.complementaryFacetClass h H hH false) (Sum.elim G.dots H.dots) x := by
    let e := (D.complementaryPrefoamIso h H hH).facet false
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ((D.complementaryPrefoamIso h H hH).dots x).symm.trans
      (D.complementaryFacetSum h H hH false G.dots H.dots x)
  change FiberSum.value ((D.webPrefoam h).facetClass H false)
    (Sum.elim (D.webPrefoam h).dots H.dots) K =
    FiberSum.value (F.facetClass (D.complementaryPrefoam h H hH) false)
      (Sum.elim F.dots (D.complementaryPrefoam h H hH).dots)
      (D.complementaryClosedFacetEquiv h H false hH K)
  rw [funext he]
  exact D.complementaryOriginalFacetSum h H hH false F.dots G.dots H.dots K

/-- Finite cut boundaries before transport of the complementary
prefoam (BHPW l.616–627). -/
local instance circleClosureBeforeTransportFintype :
    Fintype (((D.complementarySewnPrefoam h H hH).corners red).Boundary
      (D.complementarySewnPrefoam h H hH).BindingCircle) :=
  ((D.complementarySewnPrefoam h H hH).corners red).instFintypeBoundaryOfFinite _
/-- Finite cut boundaries after transport to the original input web
(BHPW l.616–627). -/
local instance circleClosureAfterTransportFintype :
    Fintype (((D.complementaryPrefoam h H hH).corners red).Boundary
      (D.complementaryPrefoam h H hH).BindingCircle) :=
  ((D.complementaryPrefoam h H hH).corners red).instFintypeBoundaryOfFinite _
/-- Finite original sewn cut boundaries (BHPW l.616–627). -/
local instance circleClosureSewnFintype :
    Fintype (((D.webPrefoam h).corners red).Boundary (D.webPrefoam h).BindingCircle) :=
  ((D.webPrefoam h).corners red).instFintypeBoundaryOfFinite _

/-- The interval correction is the sum of one over the intervals on the
given sewn facet (BHPW l.597–627). -/
private theorem markedIntervalCount_eq_fiberSum {W V : BicoloredWeb}
    {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
    (S : MarkedSewing F G red)
    [Fintype (Segment F red S.circleLeft S.marksLeft)]
    [Fintype (Segment G red S.circleRight S.marksRight)]
    (K : S.Facet) :
    (PartialSewing.intervalCount S.leftPiece S.rightPiece S.leftSurface S.rightSurface K : ℤ) =
      FiberSum.value (fun e : S.Interval => S.facetClass
        (.inl (PartialSewing.leftFacet S.leftPiece S.leftSurface (.inl e))))
        (fun _ => (1 : ℤ)) K := by
  classical
  simp only [PartialSewing.intervalCount, FiberSum.value, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  erw [Nat.card_eq_fintype_card]
  rfl

/-- The marked Euler calculation when the selected input intervals and
the complementary exterior intervals each continue to distinct whole
edges in the respective closures (BHPW l.597–627, l.728–740). -/
theorem complementaryClosed_eulerChar_of_intervalEquivs
    (i : (D.sewing red).Interval ≃ {e : W.Edge // W.redEdge e = red})
    (j : D.ComplementaryInterval red ≃ {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red})
    (hi : ∀ a, F.regularFacet red (.inl (i a)) =
      PartialSewing.leftFacet (D.sewing red).leftPiece (D.sewing red).leftSurface (.inl a))
    (hj : ∀ a, (D.webPrefoam h).regularFacet red (.inl (j a)) =
      (D.sewing red).facetClass (.inr (PartialSewing.leftFacet
        (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).leftSurface (.inl a))))
    (K : (D.webPrefoam h).GluedFacet H red) :
    ((D.webPrefoam h).closedCutSurface H hH red).toNilPreFoam.eulerChar K =
      (F.closedCutSurface (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).toNilPreFoam.eulerChar
          (D.complementaryClosedFacetEquiv h H red hH K) := by
  let : Fintype {e : W.Edge // W.redEdge e = red} := Fintype.ofFinite _
  let : Fintype {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red} := Fintype.ofFinite _
  let S := D.complementaryMarkedSewing h H red
  let : Fintype (D.ComplementaryInterval red) := S.fintypeInterval
  let E := D.complementaryMarkedWebSewing h H
  let hE := D.complementaryMarkedWebSewing_compatible h H hH
  let e := D.complementaryPrefoamIso h H hH
  let f := (F.surface red).toNilPreFoam.eulerChar
  let g := (G.surface red).toNilPreFoam.eulerChar
  let t := (H.surface red).toNilPreFoam.eulerChar
  let l (a : (D.sewing red).Interval) :=
    PartialSewing.leftFacet (D.sewing red).leftPiece (D.sewing red).leftSurface (.inl a)
  let r (a : S.Interval) := PartialSewing.leftFacet S.leftPiece S.leftSurface (.inl a)
  have hl (L : (D.sewing red).Facet) :
      ((D.webPrefoam h).surface red).toNilPreFoam.eulerChar L =
        FiberSum.value (D.sewing red).facetClass (Sum.elim f g) L -
        FiberSum.value (fun a => (D.sewing red).facetClass (.inl (l a))) (fun _ => (1 : ℤ)) L :=
    (D.webPrefoam_eulerChar h red L).trans
      (congrArg (_ - ·) (markedIntervalCount_eq_fiberSum (D.sewing red) L))
  have hr (L : ((D.complementaryPrefoam h H hH).surface red).Component) :
      ((D.complementaryPrefoam h H hH).surface red).toNilPreFoam.eulerChar L =
        FiberSum.value (D.complementaryFacetClass h H hH red) (Sum.elim g t) L -
        FiberSum.value (fun a => D.complementaryFacetClass h H hH red (.inl (r a)))
          (fun _ => (1 : ℤ)) L := by
    obtain ⟨L, rfl⟩ := (e.facet red).surjective L
    have hb := FacetSurface.boundaryCount_congr (e.toIncidenceIso.boundary red)
      (e.facet red) (e.attachment red) L
    have hg := e.genus red L
    have he : ((D.complementaryPrefoam h H hH).surface red).toNilPreFoam.eulerChar (e.facet red L) =
        ((D.complementarySewnPrefoam h H hH).surface red).toNilPreFoam.eulerChar L := by
      rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar, hg, hb]
    rw [he]
    change ((E.webPrefoam hE).surface red).toNilPreFoam.eulerChar L = _
    rw [E.webPrefoam_eulerChar hE red L, markedIntervalCount_eq_fiberSum]
    erw [funext (WebPrefoam.reverse_surface_eulerChar G red)]
    exact congrArg₂ (· - ·) (D.complementaryFacetSum h H hH red g t L)
      (FiberSum.equiv _ (fun _ => (1 : ℤ)) (e.facet red) L)
  rw [WebPrefoam.closedCutSurface_euler, WebPrefoam.closedCutSurface_euler, funext hl, funext hr]
  rw [FiberSum.reindex j, FiberSum.reindex i]
  simp only [Function.comp_def, hi, hj]
  refine FiberSum.reassociate_euler (D.sewing red).facetClass ((D.webPrefoam h).facetClass H red)
    (D.complementaryFacetClass h H hH red) (F.facetClass (D.complementaryPrefoam h H hH) red)
    (D.complementaryClosedFacetEquiv h H red hH) ?_ ?_ ?_ f g t l r K
  · intro a
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inl (.inl a))
  · intro b
    rw [D.complementaryFacetClass_eq h H hH red]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inl (.inr b))
  · intro c
    rw [D.complementaryFacetClass_eq h H hH red]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inr c)

/-- For whole-circle complementary seams, Euler contributions add
without correction on each complementary facet
(BHPW l.597–627, l.728–740). -/
theorem complementaryCirclePrefoam_eulerChar [IsEmpty V.Edge]
    [IsEmpty (D.sewing red).Interval]
    (K : ((D.complementaryPrefoam h H hH).surface red).Component) :
    ((D.complementaryPrefoam h H hH).surface red).toNilPreFoam.eulerChar K =
      FiberSum.value (D.complementaryFacetClass h H hH red)
        (Sum.elim (G.surface red).toNilPreFoam.eulerChar
          (H.surface red).toNilPreFoam.eulerChar) K := by
  let E := D.complementaryMarkedWebSewing h H
  let hE := D.complementaryMarkedWebSewing_compatible h H hH
  let e := D.complementaryPrefoamIso h H hH
  let : IsEmpty (E.sewing red).Interval := D.complementaryInterval_isEmpty red
  obtain ⟨K, rfl⟩ := (e.facet red).surjective K
  have hb := FacetSurface.boundaryCount_congr (e.toIncidenceIso.boundary red) (e.facet red)
    (e.attachment red) K
  have hg := e.genus red K
  have he : ((D.complementaryPrefoam h H hH).surface red).toNilPreFoam.eulerChar (e.facet red K) =
      ((D.complementarySewnPrefoam h H hH).surface red).toNilPreFoam.eulerChar K := by
    rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar, hg, hb]
  rw [he]
  change ((E.webPrefoam hE).surface red).toNilPreFoam.eulerChar K = _
  rw [E.webPrefoam_eulerChar hE red K]
  simp only [PartialSewing.intervalCount, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero]
  erw [funext (WebPrefoam.reverse_surface_eulerChar G red)]
  exact D.complementaryFacetSum h H hH red _ _ K

/-- For a marked whole-circle join, closing in either order retains
the same componentwise Euler characteristic
(BHPW l.597–627, l.728–740). -/
theorem complementaryCircleClosed_eulerChar [IsEmpty W.Vertex] [IsEmpty V.Vertex]
    [IsEmpty (D.sewing red).Interval] (K : (D.webPrefoam h).GluedFacet H red) :
    ((D.webPrefoam h).closedCutSurface H hH red).toNilPreFoam.eulerChar K =
      (F.closedCutSurface (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).toNilPreFoam.eulerChar
          (D.complementaryClosedFacetEquiv h H red hH K) := by
  let : IsEmpty W.Edge := ⟨fun e => isEmptyElim (W.ends.symm (e, false)).1⟩
  let : IsEmpty V.Edge := ⟨fun e => isEmptyElim (V.ends.symm (e, false)).1⟩
  let : IsEmpty D.outputWeb.Edge := D.outputEdge_isEmpty
  let : Fintype {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red} := Fintype.ofFinite _
  let : Fintype {e : W.Edge // W.redEdge e = red} := Fintype.ofFinite _
  rw [WebPrefoam.closedCutSurface_euler, WebPrefoam.closedCutSurface_euler]
  have hzero {A B : Type} [Fintype A] [IsEmpty A] (p : A → B) (b : B) :
      FiberSum.value p (fun _ => (1 : ℤ)) b = 0 := by simp [FiberSum.value]
  rw [hzero, hzero, sub_zero, sub_zero]
  have he (L : (D.sewing red).Facet) :
      ((D.webPrefoam h).surface red).toNilPreFoam.eulerChar L =
        FiberSum.value (D.sewing red).facetClass
          (Sum.elim (F.surface red).toNilPreFoam.eulerChar
          (G.surface red).toNilPreFoam.eulerChar) L := by
    have hh := D.webPrefoam_eulerChar h red L
    simp only [PartialSewing.intervalCount, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero] at hh
    exact hh
  rw [funext he, funext (D.complementaryCirclePrefoam_eulerChar h H hH red)]
  exact D.complementaryOriginalFacetSum h H hH red _ _ _ K

open PartialComposition in
/-- The full closed cut-boundary bijection retains the ordered sides
of each actual binding (BHPW Figure 1, l.478–487, l.728–740). -/
def complementaryClosedCutBoundaryEquiv :=
  ((D.webPrefoam h).wholeCutBoundaryEquiv H hH red).trans
    ((Equiv.prodCongr (D.complementaryClosedBindingEquiv h H hH) (Equiv.refl (FacetSide red))).trans
      (F.wholeCutBoundaryEquiv (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).symm)

open PartialComposition in
/-- The ordered binding attachments determine the boundary count of
each corresponding closed facet (BHPW l.478–487, l.728–740). -/
theorem complementaryClosed_genus (K : (D.webPrefoam h).GluedFacet H red)
    (he : ((D.webPrefoam h).closedCutSurface H hH red).toNilPreFoam.eulerChar K =
      (F.closedCutSurface (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).toNilPreFoam.eulerChar
          (D.complementaryClosedFacetEquiv h H red hH K)) :
    ((D.webPrefoam h).closedCutSurface H hH red).genus K =
      (F.closedCutSurface (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).genus
          (D.complementaryClosedFacetEquiv h H red hH K) := by
  have hb := FacetSurface.boundaryCount_congr
    (S := (D.webPrefoam h).closedCutSurface H hH red)
    (T := F.closedCutSurface (D.complementaryPrefoam h H hH)
      (D.complementaryPrefoam_blueCornersCompatible h H hH) red)
    (D.complementaryClosedCutBoundaryEquiv h H hH red)
    (D.complementaryClosedFacetEquiv h H red hH)
    (fun b => by
      obtain ⟨⟨a, s⟩, rfl⟩ := ((D.webPrefoam h).wholeCutBoundaryEquiv H hH red).symm.surjective b
      exact D.complementaryClosedFacet_attachment h H red hH s a) K
  erw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar] at he
  omega

/-- The corresponding closed facet data compute the same evaluation
when the componentwise Euler corrections agree (BHPW l.728–747). -/
theorem complementaryClosed_eval (R : Type*) [CommRing R]
    (hχ : ∀ (c : Bool) (K : (D.webPrefoam h).GluedFacet H c),
      ((D.webPrefoam h).closedCutSurface H hH c).toNilPreFoam.eulerChar K =
        (F.closedCutSurface (D.complementaryPrefoam h H hH)
          (D.complementaryPrefoam_blueCornersCompatible h H hH) c).toNilPreFoam.eulerChar
            (D.complementaryClosedFacetEquiv h H c hH K)) :
    ((D.webPrefoam h).closedWebComposite H hH).eval R =
      (F.closedWebComposite (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH)).eval R := by
  exact ClosedPrefoam.eval_congr R (D.complementaryClosedBindingEquiv h H hH)
    (D.complementaryClosedFacetEquiv h H false hH) (D.complementaryClosedFacetEquiv h H true hH)
    (fun b s => D.complementaryClosedFacet_attachment h H false hH s b)
    (fun b => D.complementaryClosedFacet_attachment h H true hH () b)
    (fun K => D.complementaryClosed_genus h H hH false K (hχ false K))
    (fun K => D.complementaryClosed_genus h H hH true K (hχ true K))
    (D.complementaryClosed_dots h H hH)

/-- Whole-circle closures have the same genera facet by facet
(BHPW l.597–627, l.728–740). -/
theorem complementaryCircleClosed_genus [IsEmpty W.Vertex] [IsEmpty V.Vertex]
    [IsEmpty (D.sewing red).Interval] (K : (D.webPrefoam h).GluedFacet H red) :
    ((D.webPrefoam h).closedCutSurface H hH red).genus K =
      (F.closedCutSurface (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).genus
          (D.complementaryClosedFacetEquiv h H red hH K) :=
  D.complementaryClosed_genus h H hH red K (D.complementaryCircleClosed_eulerChar h H hH red K)

/-- The actual complementary whole-circle closures agree in evaluation
against every compatible test (BHPW l.597–627, l.728–747). -/
theorem complementaryCircleClosed_eval (R : Type*) [CommRing R]
    [IsEmpty W.Vertex] [IsEmpty V.Vertex] (hI : ∀ red, IsEmpty (D.sewing red).Interval) :
    ((D.webPrefoam h).closedWebComposite H hH).eval R =
      (F.closedWebComposite (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH)).eval R :=
  D.complementaryClosed_eval h H hH R (fun red K =>
    letI := hI red
    D.complementaryCircleClosed_eulerChar h H hH red K)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing

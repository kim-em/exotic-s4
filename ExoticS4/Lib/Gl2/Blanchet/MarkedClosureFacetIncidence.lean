module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryClosedBindings
public import ExoticS4.Lib.Gl2.Blanchet.MarkedUntouchedAttachments

/-!
# Closed facet incidence on the original marked pieces

Use the original regular sewing intervals and circles for the first
identifications, and use the individual retained regular pieces for the
identifications with the closing test. Passing from the retained pieces
to the whole output intervals and circles preserves exactly the facet
quotient (BHPW l.458–487, l.616–627, l.728–740).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

namespace FacetGraph

/-- Refining the seam index by a surjective map gives the same
identifications of actual facets (BHPW l.597–627, l.728–740). -/
def refineSeam {A B E I : Type} (f : E → A) (g : E → B)
    (p : I → E) (hp : Function.Surjective p) :
    Component (f ∘ p) (g ∘ p) ≃ Component f g :=
  Quot.congrRight (fun x y =>
    ⟨fun ⟨i, hx, hy⟩ => ⟨p i, hx, hy⟩,
     fun ⟨e, hx, hy⟩ => by obtain ⟨i, rfl⟩ := hp e; exact ⟨i, hx, hy⟩⟩)

end FacetGraph

namespace WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool) {C : Type} [Fintype C]
  (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- The ordered binding sides are finite (BHPW l.478–487). -/
local instance (priority := high) closureFacetMarkedSideFintype : Fintype (FacetSide red) :=
  Fintype.ofFinite _
/-- The original corner segments are finite (BHPW l.458–487). -/
local instance closureFacetCornersFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- The whole regular edge or circle containing an actual marked piece
(BHPW l.616–627). -/
def regularContainingPiece (x : RegularPiece F red circle n) : W.Regular red :=
  Sum.map id Subtype.val (regularPieceEquiv F red circle n x).1

/-- The marked boundary facet is exactly the facet of the regular edge
or circle on which the piece lies (BHPW l.458–487, l.616–627). -/
theorem regularContainingPiece_facet (x : RegularPiece F red circle n) :
    (surface F red circle n).boundary (.inr (.inr ⟦x.val⟧)) =
      F.regularFacet red (regularContainingPiece F red circle n x) := by
  obtain ⟨⟨r, i⟩, rfl⟩ := (regularPieceEquiv F red circle n).symm.surjective x
  simp only [regularContainingPiece, Equiv.apply_symm_apply]
  cases r with
  | inl e => exact surface_boundary_segment F red circle n (.inr e) i
  | inr c => exact surface_boundary_circle_piece F red circle n c i

omit [Fintype C] in
/-- With every original circle retained, each regular edge or circle
has a marked piece (BHPW l.616–627). -/
theorem regularContainingPiece_surjective (hempty : IsEmpty C) :
    Function.Surjective (regularContainingPiece F red circle n) := by
  intro e
  let r : Regular red circle := Sum.elim Sum.inl
    (fun c => .inr ⟨c, fun ⟨i, _⟩ => hempty.false i⟩) e
  refine ⟨(regularPieceEquiv F red circle n).symm ⟨r, 0⟩, ?_⟩
  simp only [regularContainingPiece, Equiv.apply_symm_apply]
  cases e <;> rfl

variable (R : Segment F red circle n → Prop) (hR : ∀ x, R x → IsRegular F red circle n x)
  {B : Type} [Fintype B] (b : B ↪ W.CircleOf red)
  (hb : Set.range b = Set.range (wholeCircleSelection F red circle n R hR))

/-- Contracting adjacent complementary pieces leaves the original facet
attachment at each untouched regular occurrence (BHPW l.616–627, l.728–740). -/
theorem coarsenedRetainedPiece_facet (x : {x : RegularPiece F red circle n // ¬ R x.val}) :
    (surface F red b (coarsenedMarks F red circle n R hR b hb)).boundary
        (.inr (.inr ⟦(coarsenedRetainedPiece F red circle n R hR b hb x).val⟧)) =
      (surface F red circle n).boundary (.inr (.inr ⟦x.val.val⟧)) := by
  simpa only [coarsenedRetainedPiece, Function.Embedding.coeFn_mk, contractedStart_interface] using
    globalCoarseningEquiv_facet F red circle n R hR b hb
      (contractedInterface (next F red circle n) R ⟨x.val.val, x.property⟩)

end WebPrefoam.MarkedBoundary

namespace MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible) (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The unselected marked first-input intervals and circle pieces
(BHPW l.616–627). -/
abbrev LeftResidual := {x : RegularPiece F red (D.sewing red).circleLeft
  (D.sewing red).marksLeft // x ∉ Set.range (D.sewing red).intervalLeft}

/-- The unselected marked exterior intervals and circle pieces
(BHPW l.616–627). -/
abbrev RightResidual := {x : RegularPiece G red (D.sewing red).circleRight
  (D.sewing red).marksRight // x ∉ Set.range (D.sewing red).intervalRight}

/-- The output edge or circle containing an original retained piece
(BHPW l.616–627). -/
def residualRegular (x : D.LeftResidual red ⊕ D.RightResidual red) : D.outputWeb.Regular red :=
  regularContainingPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
    ((D.retainedSubdivision h red).symm ((D.sewing red).residualPiecesEquiv x))

/-- Every regular output edge and circle contains a retained marked piece
(BHPW l.616–627). -/
theorem residualRegular_surjective : Function.Surjective (D.residualRegular h red) :=
  (regularContainingPiece_surjective (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.subdivisionMarks red) inferInstance).comp
    ((D.retainedSubdivision h red).symm.surjective.comp
      (D.sewing red).residualPiecesEquiv.surjective)

/-- The ordered binding sides are finite (BHPW l.478–487). -/
local instance (priority := high) closureFacetSideFintype : Fintype (FacetSide red) :=
  Fintype.ofFinite _
/-- The marked input boundary is finite (BHPW l.616–627). -/
local instance closureFacetLeftFintype :
    Fintype (Segment F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :=
  Fintype.ofFinite _
/-- The marked exterior boundary is finite (BHPW l.616–627). -/
local instance closureFacetRightFintype :
    Fintype (Segment G red (D.sewing red).circleRight (D.sewing red).marksRight) :=
  Fintype.ofFinite _

/-- The first-input facet incident to the retained piece
(BHPW l.616–627, l.728–740). -/
def leftResidualFacet (x : D.LeftResidual red) : (F.surface red).Component :=
  (D.sewing red).leftSurface.boundary (.inr (.inr ⟦x.val.val⟧))

/-- The exterior facet incident to the retained piece
(BHPW l.616–627, l.728–740). -/
def rightResidualFacet (x : D.RightResidual red) : (G.surface red).Component :=
  (D.sewing red).rightSurface.boundary (.inr (.inr ⟦x.val.val⟧))

/-- The output regular piece attaches to the original facet on
whichever side supplied that piece (BHPW l.616–627, l.728–740). -/
theorem residualRegular_facet (x : D.LeftResidual red ⊕ D.RightResidual red) :
    (D.webPrefoam h).regularFacet red (D.residualRegular h red x) =
      (D.sewing red).facetClass
        (Sum.map (D.leftResidualFacet red) (D.rightResidualFacet red) x) := by
  let y := (D.retainedSubdivision h red).symm ((D.sewing red).residualPiecesEquiv x)
  have hy := D.retainedSubdivision_facet h red y
  rw [show D.retainedSubdivision h red y = (D.sewing red).residualPiecesEquiv x from
    (D.retainedSubdivision h red).apply_symm_apply _] at hy
  refine (regularContainingPiece_facet (D.webPrefoam h) red
    (D.subdivisionCircle red) (D.subdivisionMarks red) y).symm.trans (hy.symm.trans ?_)
  cases x with
  | inl x => exact (D.sewing red).residualLeft_facet x
  | inr x => exact (D.sewing red).residualRight_facet x

/-- The first closure quotient on all original cut facets, with
the actual regular pieces as indices (BHPW l.616–627, l.728–740). -/
abbrev LeftFacetQuotient := FacetGraph.Recutting.Left
  (PartialSewing.leftFacet (D.sewing red).leftPiece (D.sewing red).leftSurface)
  (PartialSewing.rightFacet (D.sewing red).rightPiece (D.sewing red).rightSurface)
  (D.leftResidualFacet red) (fun a => H.regularFacet red (D.residualRegular h red (.inl a)))
  (D.rightResidualFacet red) (fun a => H.regularFacet red (D.residualRegular h red (.inr a)))

/-- The actual closure in the first order identifies precisely the
original input, exterior and test facets along the marked pieces
and circles (BHPW l.616–627, l.728–740). -/
def closedFacetNormalizationSewn :
    D.LeftFacetQuotient h H red ≃ (D.webPrefoam h).GluedFacet H red :=
  (FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (f' := (D.webPrefoam h).regularFacet red ∘ D.residualRegular h red)
    (g' := H.regularFacet red ∘ D.residualRegular h red)
    (fun x => by
      have he := (D.residualRegular_facet h red x).symm
      cases x <;> exact he)
    (fun x => by cases x <;> rfl)).trans
    (FacetGraph.refineSeam ((D.webPrefoam h).regularFacet red) (H.regularFacet red)
      (D.residualRegular h red) (D.residualRegular_surjective h red))

/-- The test cut boundary is finite (BHPW l.616–627). -/
local instance closureFacetTestFintype : Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite _
/-- The complementary exterior boundary pieces are finite (BHPW l.616–627). -/
local instance closureFacetComplementaryLeftFintype : Fintype (Segment G.reverse red
    (D.complementaryMarkedSewing h H red).circleLeft
    (D.complementaryMarkedSewing h H red).marksLeft) := Fintype.ofFinite _
/-- The complementary test boundary pieces are finite (BHPW l.616–627). -/
local instance closureFacetComplementaryRightFintype :
    Fintype (Segment H red (D.complementaryMarkedSewing h H red).circleRight
    (D.complementaryMarkedSewing h H red).marksRight) := Fintype.ofFinite _

/-- The contracted closing boundary is finite (BHPW l.616–627). -/
local instance closureFacetContractedFintype : Fintype
    (ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :=
  Fintype.ofFinite _

/-- Every original facet representative maps to its actual class in
the first closure order (BHPW l.616–627, l.728–740). -/
theorem closedFacetNormalizationSewn_class
    (x : (D.sewing red).Facet ⊕ (H.surface red).Component) :
    D.closedFacetNormalizationSewn h H red (FacetGraph.component _ _ x) =
      (D.webPrefoam h).facetClass H red x := by cases x <;> rfl

/-- A retained exterior piece determines a maximal complementary
interval or a whole complementary circle (BHPW l.616–627, l.728–740). -/
def complementarySeamIndex (x : D.RightResidual red) :
    D.ComplementaryInterval red ⊕ D.ComplementaryCircle red :=
  (((piecePartition (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
    ((D.complementaryInputEquiv red).symm x))).elim
      (fun a => .inl a.1) (fun c => .inr ⟦c⟧)

/-- Every regular component in the complementary seam contains an
actual retained original exterior piece (BHPW l.616–627, l.728–740). -/
theorem complementarySeamIndex_surjective : Function.Surjective (D.complementarySeamIndex red) := by
  rintro (a | c)
  · refine ⟨D.complementaryInputEquiv red
      (piecePartition _ _ (.inl ⟨a, ⟨0, intervalLength_pos _ _ a⟩⟩)), ?_⟩
    simp only [complementarySeamIndex, Equiv.symm_apply_apply, Sum.elim_inl]
  · obtain ⟨u, rfl⟩ := Quotient.mk_surjective c
    refine ⟨D.complementaryInputEquiv red (piecePartition _ _ (.inr u)), ?_⟩
    simp only [complementarySeamIndex, Equiv.symm_apply_apply, Sum.elim_inr]

/-- The original exterior facet is constant along the maximal
complementary interval (BHPW l.616–627, l.728–740). -/
theorem complementaryMarkedLeftFacet_eq (x : D.RightResidual red) :
    PartialSewing.leftFacet (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).leftSurface (D.complementarySeamIndex red x) =
      D.rightResidualFacet red x := by
  rw [D.complementaryMarkedSewing_leftFacet h H red]
  obtain ⟨x, rfl⟩ := (D.complementaryInputEquiv red).surjective x
  obtain ⟨x, rfl⟩ := (piecePartition (D.complementaryInputNext red)
    (D.ComplementaryRegular red)).surjective x
  simp only [complementarySeamIndex, Equiv.symm_apply_apply]
  rcases x with ⟨a, i⟩ | u
  · change (D.complementaryLeftSurface red).boundary
      (.inr (.inr ⟦D.complementaryLeftSelection red a⟧)) =
        (D.sewing red).rightSurface.boundary
          (.inr (.inr ⟦(intervalPiece _ _ a i).val⟧))
    rw [D.complementaryLeftSurface_interval red]
    exact (intervalPiece_preserves _ _
      (fun u => (D.sewing red).rightSurface.boundary (.inr (.inr ⟦u⟧)))
      (fun u => congrArg (fun c => (D.sewing red).rightSurface.boundary (.inr (.inr c)))
        (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (x := u)))) a i.val i.isLt).symm
  · exact D.complementaryLeftSurface_circle red u

/-- The original marked attachment of the closing test is the
attachment at the corresponding position in the output web
(BHPW l.616–627, l.728–740). -/
theorem complementaryTestPiece_facet (x : Piece (D.ComplementaryRegular red)) :
    (surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
        (.inr (.inr ⟦(D.complementaryTestPiece h H red x).val⟧)) =
      H.regularFacet red (D.residualRegular h red (.inr (D.complementaryInputEquiv red x))) := by
  rw [regularContainingPiece_facet H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.complementaryTestPiece h H red x)]
  apply congrArg (H.regularFacet red)
  unfold complementaryTestPiece regularFillingEquiv regularContainingPiece residualRegular
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, MarkedSewing.residualPiecesEquiv_right]
  rfl

/-- Every retained piece of a complementary interval or whole circle has
the closing facet of that actual component (BHPW l.616–627, l.728–740). -/
theorem complementaryMarkedRightFacet_eq (x : D.RightResidual red) :
    PartialSewing.rightFacet (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryMarkedSewing h H red).rightSurface (D.complementarySeamIndex red x) =
      H.regularFacet red (D.residualRegular h red (.inr x)) := by
  rw [D.complementaryMarkedSewing_rightFacet h H red]
  obtain ⟨x, rfl⟩ := (D.complementaryInputEquiv red).surjective x
  rw [← D.complementaryTestPiece_facet h H red x, ← D.complementaryTestEquiv_val h H red x]
  obtain ⟨x, rfl⟩ := (piecePartition (D.complementaryInputNext red)
    (D.ComplementaryRegular red)).surjective x
  simp only [complementarySeamIndex, Equiv.symm_apply_apply]
  rcases x with ⟨a, i⟩ | u
  · change PartialSewing.rightFacet (D.complementaryRightSelection h H red)
      (D.complementaryRightSurface h H red) (.inl a) = _
    rw [show PartialSewing.rightFacet (D.complementaryRightSelection h H red)
        (D.complementaryRightSurface h H red) (.inl a) =
        (surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
          (.inr (.inr ⟦(D.complementaryTestEquiv h H red a.val).val⟧)) from
      D.complementaryRightSurface_interval h H red a]
    have hp := map_path _ _ _ _ _ (D.complementaryTestEquiv_adjacency h H red)
      (intervalPiece_path (D.complementaryInputNext red) (D.ComplementaryRegular red)
        a i.val i.isLt)
    let label (x : Piece (D.ComplementaryTestRegular h H red)) :=
      (surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
        (.inr (.inr ⟦x.val⟧))
    have hl {x y : Piece (D.ComplementaryTestRegular h H red)}
        (q : Path (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red) x y) :
        label x = label y := by
      induction q with
      | refl => rfl
      | @tail y z p he ih =>
        have hc : (⟦z.val⟧ : BoundaryCycles (D.complementaryTestNext H red)) = ⟦y.val⟧ := by
          rw [← he]
          exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (x := y.val))
        exact ih.trans (congrArg (fun c => (surface H red (D.subdivisionCircle red)
          (D.subdivisionMarks red)).boundary (.inr (.inr c))) hc.symm)
    exact hl hp
  · let v := loopEquiv _ _ _ _ _ (D.complementaryTestEquiv_adjacency h H red) u
    have hv : (D.complementaryTestCircleEquiv h H red).symm ⟦v⟧ = ⟦u⟧ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have ha := D.complementaryRightSurface_circle h H red v
    rw [hv] at ha
    exact ha

/-- The actual complementary prefoam has the original exterior and test
facet quotient on every individual regular piece, regardless of the
contraction into maximal intervals and circles (BHPW l.616–627, l.728–740). -/
def complementaryFacetNormalization (hH : (D.webPrefoam h).BlueCornersCompatible H) :
    ((D.complementaryPrefoam h H hH).surface red).Component ≃
      FacetGraph.Component (D.rightResidualFacet red)
        (fun x => H.regularFacet red (D.residualRegular h red (.inr x))) :=
  ((D.complementaryPrefoamIso h H hH).surfaceIso red).component.symm.trans
    ((FacetGraph.refineSeam
      (PartialSewing.leftFacet (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).leftSurface)
      (PartialSewing.rightFacet (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryMarkedSewing h H red).rightSurface)
      (D.complementarySeamIndex red) (D.complementarySeamIndex_surjective red)).symm.trans
      (FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
        (D.complementaryMarkedLeftFacet_eq h H red) (D.complementaryMarkedRightFacet_eq h H red)))

/-- The complementary facet normalization retains every original
exterior and test representative (BHPW l.616–627, l.728–740). -/
theorem complementaryFacetNormalization_class
    (hH : (D.webPrefoam h).BlueCornersCompatible H)
    (x : (G.surface red).Component ⊕ (H.surface red).Component) :
    D.complementaryFacetNormalization h H red hH
      ((D.complementaryPrefoamIso h H hH).facet red
        (((D.complementaryMarkedWebSewing h H).sewing red).facetClass x)) =
      FacetGraph.component _ _ x := by
  unfold complementaryFacetNormalization
  simp only [Equiv.trans_apply, WebPrefoam.Iso.surfaceIso]
  cases x <;> rfl

/-- At a retained occurrence of an original sewn interval the second
sewing has the original exterior facet from that interval
(BHPW l.616–627, l.728–740). -/
theorem complementarySelected_facet (a : (D.sewing red).Interval) :
    (D.complementaryMarkedSewing h H red).remainingFacet
        (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a))).val =
      (D.complementaryMarkedSewing h H red).facetClass (.inl
        (PartialSewing.rightFacet (D.sewing red).rightPiece
          (D.sewing red).rightSurface (.inl a))) := by
  rw [D.complementaryInputPieceEquiv_selected, MarkedSewing.residualLeft_facet]
  apply congrArg (fun K => (D.complementaryMarkedSewing h H red).facetClass (.inl K))
  let y := D.complementaryReflectedSelectedEquiv red a
  have hy := coarsenedRetainedPiece_facet G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) y
  exact hy.trans (reverseSegment_facet G red (D.sewing red).circleRight
    (D.sewing red).marksRight ((D.sewing red).rightPiece a))

/-- At a restored whole circle the second sewing has precisely the
original exterior facet from that circle (BHPW l.616–627, l.728–740). -/
theorem complementaryRestored_facet (c : (D.sewing red).Circle) :
    (D.complementaryMarkedSewing h H red).remainingFacet
        (D.complementaryInputPieceEquiv h H red (.inr c)).val =
      (D.complementaryMarkedSewing h H red).facetClass (.inl
        (PartialSewing.rightFacet (D.sewing red).rightPiece
          (D.sewing red).rightSurface (.inr c))) := by
  rw [D.complementaryInputPieceEquiv_circle, MarkedSewing.residualLeft_facet]
  exact congrArg (fun K => (D.complementaryMarkedSewing h H red).facetClass (.inl K))
    (coarsenedRestoredPiece_facet G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCircle_range red) c)

/-- At a retained first-input piece the second sewing has the closing
test facet at its original regular position (BHPW l.616–627, l.728–740). -/
theorem complementaryInputResidual_facet (x : D.LeftResidual red) :
    (D.complementaryMarkedSewing h H red).remainingFacet
        (D.complementaryInputPieceEquiv h H red (.inl x.val)).val =
      (D.complementaryMarkedSewing h H red).facetClass
        (.inr (H.regularFacet red (D.residualRegular h red (.inl x)))) := by
  rw [D.complementaryInputPieceEquiv_residual, MarkedSewing.residualRight_facet]
  apply congrArg (fun K => (D.complementaryMarkedSewing h H red).facetClass (.inr K))
  let y := D.closingResidualEquiv h H red x
  refine (coarsenedRetainedPiece_facet H red (D.subdivisionCircle red)
    (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
    (D.complementaryTest_regular h H red) (D.complementaryClosingCircle h H red)
    (D.complementaryClosingCircle_range h H red) y).trans ?_
  rw [regularContainingPiece_facet H red (D.subdivisionCircle red) (D.subdivisionMarks red) y.val]
  apply congrArg (H.regularFacet red)
  rw [show y.val = D.closingInputResidual h H red x from rfl]
  change regularContainingPiece H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (regularFillingEquiv (D.webPrefoam h) H red (D.subdivisionCircle red)
        (D.subdivisionMarks red) _) =
    regularContainingPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) _
  simp only [regularContainingPiece, regularFillingEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet

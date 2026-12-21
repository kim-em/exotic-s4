module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedClosureFacetIncidence
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedEuler

/-!
# Cut facets of both marked complementary closures

Use individual marked regular pieces for the closed facet comparison.
The two actual closures use the same identifications of the input,
exterior, and test facets. Intervals containing regular ports and
vertex-free circles retain their full incidence
(BHPW l.458–487, l.616–627, l.728–740).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

namespace WebPrefoam.Iso

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} (e : F.Iso G)

/-- Relabeling a prefoam retains the facet meeting each regular interval
or circle (BHPW l.458–487, l.616–627). -/
theorem regularFacet_eq (red : Bool) (x : W.Regular red) :
    e.facet red (F.regularFacet red x) =
      G.regularFacet red ((Equiv.sumCongr (e.toIncidenceIso.edge red)
        (e.toIncidenceIso.circle red)) x) := by
  cases x with
  | inl x => exact e.attachment red (.inr (.inr ⟦.inr x⟧))
  | inr x => exact e.attachment red (.inr (.inl x))

end WebPrefoam.Iso

namespace MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible) (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Complete the original marked input with all the whole regular
circles retained (BHPW l.616–627). -/
abbrev inputMarks :=
  completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft

/-- Actual regular pieces of the completed marking of the first input
(BHPW l.616–627). -/
abbrev InputPiece := RegularPiece F red (completedCircle (W := W) red) (D.inputMarks red)

variable (hH : (D.webPrefoam h).BlueCornersCompatible H)

/-- The recovered complementary edge has precisely the corresponding
regular facet on the original input web (BHPW l.616–627, l.728–740). -/
theorem complementaryRegularFacet_edge (e : {e : W.Edge // W.redEdge e = red}) :
    (D.complementaryPrefoam h H hH).regularFacet red (.inl e) =
      (D.complementaryPrefoamIso h H hH).facet red
        ((D.complementarySewnPrefoam h H hH).regularFacet red
          (.inl (D.complementaryOutputEdgeEquiv h H red e))) := by
  have he := (D.complementaryPrefoamIso h H hH).regularFacet_eq red
    (.inl (D.complementaryOutputEdgeEquiv h H red e))
  have hw : (D.complementaryPrefoamIso h H hH).toIncidenceIso.edge red
      (D.complementaryOutputEdgeEquiv h H red e) = e := by
    apply Subtype.ext
    rcases e with ⟨e, he⟩
    subst red
    change (D.complementaryOutputWebIso h H).edge (D.complementaryInputEdgeEquiv h H e) = e
    rw [complementaryOutputWebIso, TauCeti.ClosedWeb.Iso.symm_edge]
    exact (D.complementaryInputEdgeEquiv h H).symm_apply_apply e
  exact (he.trans (congrArg ((D.complementaryPrefoam h H hH).regularFacet red)
    (congrArg Sum.inl hw))).symm

/-- The recovered complementary circle has precisely the corresponding
regular facet on the original input web (BHPW l.616–627, l.728–740). -/
theorem complementaryRegularFacet_circle (c : W.CircleOf red) :
    (D.complementaryPrefoam h H hH).regularFacet red (.inr c) =
      (D.complementaryPrefoamIso h H hH).facet red
        ((D.complementarySewnPrefoam h H hH).regularFacet red
          (.inr (D.complementaryOutputCircleEquiv h H red c))) := by
  have he := (D.complementaryPrefoamIso h H hH).regularFacet_eq red
    (.inr (D.complementaryOutputCircleEquiv h H red c))
  have hw : (D.complementaryPrefoamIso h H hH).toIncidenceIso.circle red
      (D.complementaryOutputCircleEquiv h H red c) = c := by
    apply Subtype.ext
    rcases c with ⟨c, hc⟩
    subst red
    change (D.complementaryOutputWebIso h H).circle (D.complementaryInputCircleEquiv h H c) = c
    rw [complementaryOutputWebIso, TauCeti.ClosedWeb.Iso.symm_circle]
    exact (D.complementaryInputCircleEquiv h H).symm_apply_apply c
  exact (he.trans (congrArg ((D.complementaryPrefoam h H hH).regularFacet red)
    (congrArg Sum.inr hw))).symm

/-- The original completed corner symbols are finite (BHPW l.616–627). -/
local instance completedCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- The original completed regular circles are finite (BHPW l.616–627). -/
local instance completedCircleFintype :
    Fintype (UnselectedCircle red (completedCircle (W := W) red)) := Fintype.ofFinite _

/-- The facet of each original regular component on the complementary
prefoam attaches to its actual retained piece in the second sewing
(BHPW l.616–627, l.728–740). -/
theorem complementaryCompletedPiece_facet (x : D.InputPiece red) :
    (D.complementaryPrefoam h H hH).regularFacet red
        (regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red) x) =
      (D.complementaryPrefoamIso h H hH).facet red
        ((D.complementaryMarkedSewing h H red).remainingFacet
          (D.complementaryCompletedPieceEquiv h H red x).val) := by
  let E := D.complementaryMarkedWebSewing h H
  let hE := D.complementaryMarkedWebSewing_compatible h H hH
  let p := next F red (completedCircle (W := W) red) (D.inputMarks red)
  let R := IsRegular F red (completedCircle (W := W) red) (D.inputMarks red)
  let e := D.complementaryCompletedPieceEquiv h H red
  let he := D.complementaryCompletedPiece_adjacency h H red
  obtain ⟨x, rfl⟩ := (piecePartition p R).surjective x
  rcases x with ⟨a, i⟩ | u
  · obtain ⟨w, rfl⟩ := (originalInitialEquiv F red (completedCircle (W := W) red)
      (D.inputMarks red)).surjective a
    let a := originalInitialEquiv F red (completedCircle (W := W) red) (D.inputMarks red) w
    let w' := D.complementaryOutputEdgeEquiv h H red w
    have hp := map_path _ _ _ _ e he (intervalPiece_path p R a i.val i.isLt)
    have hw : E.outputEdgeEquiv red w' = initialEquiv _ _ _ _ e he a := by
      rw [D.complementaryCompletedInitial_original h H red w]
      exact (E.outputEdgeEquiv red).apply_symm_apply _
    have hf : (E.sewing red).remainingFacet (E.outputEdgeEquiv red w').val.val =
        (E.sewing red).remainingFacet (e (intervalPiece p R a i)).val := by
      rw [hw]
      have hh {x y : Piece (E.sewing red).IsRegular}
          (q : Path (E.sewing red).remainingNext (E.sewing red).IsRegular x y) :
          (E.sewing red).remainingFacet x.val = (E.sewing red).remainingFacet y.val := by
        induction q with
        | refl => rfl
        | @tail y z q hy ih =>
          exact ih.trans (((E.sewing red).remainingFacet_next y.val).symm.trans
            (congrArg (E.sewing red).remainingFacet hy))
      exact hh hp
    have hproj {x y : Piece R} (hxy : p x.val = y.val) :
        regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red) x =
          regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red) y := by
      let c := completedCircle (W := W) red
      let n := D.inputMarks red
      obtain ⟨⟨r, j⟩, rfl⟩ := (regularPieceEquiv F red c n).symm.surjective x
      obtain ⟨⟨t, k⟩, rfl⟩ := (regularPieceEquiv F red c n).symm.surjective y
      change regularContainingPiece F red c n ((regularPieceEquiv F red c n).symm ⟨r, j⟩) =
        regularContainingPiece F red c n ((regularPieceEquiv F red c n).symm ⟨t, k⟩)
      simp only [regularContainingPiece, Equiv.apply_symm_apply]
      change next F red c n ((regularPieceEquiv F red c n).symm ⟨r, j⟩).val =
        ((regularPieceEquiv F red c n).symm ⟨t, k⟩).val at hxy
      by_cases hj : j.val < n r
      · rw [next_position F red c n r j hj] at hxy
        have ht : r = t := congrArg Sigma.fst
          ((position_val_eq_iff F red c n ⟨r, ⟨j.val + 1, by omega⟩⟩ ⟨t, k⟩).mp hxy)
        exact congrArg (Sum.map id Subtype.val) ht
      · have hLast : j = Fin.last (n r) := Fin.ext (by dsimp; omega)
        subst j
        cases r with
        | inl w =>
          exact False.elim (next_edge_last_not_regular F red c n w
            (hxy.symm ▸ ((regularPieceEquiv F red c n).symm ⟨t, k⟩).property))
        | inr w =>
          rw [next_circle_last F red c n w] at hxy
          have ht : Sum.inr w = t := congrArg Sigma.fst
            ((position_val_eq_iff F red c n ⟨.inr w, 0⟩ ⟨t, k⟩).mp hxy)
          exact congrArg (Sum.map id Subtype.val) ht
    have hpath {x y : Piece R} (q : Path p R x y) :
        regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red) x =
          regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red) y := by
      induction q with
      | refl => rfl
      | tail _ hy ih => exact ih.trans (hproj hy)
    have hi : regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red)
        (intervalPiece p R a i) = .inl w :=
      (hpath (intervalPiece_path p R a i.val i.isLt)).symm.trans (by
        simp [a, regularContainingPiece, originalInitialEquiv, flagPiece]
        rfl)
    rw [piecePartition_interval, hi, D.complementaryRegularFacet_edge h H red hH w]
    exact congrArg ((D.complementaryPrefoamIso h H hH).facet red)
      ((E.outputSurface_cornerEdge hE red w').trans hf)
  · let v := loopEquiv _ _ _ _ e he u
    let w := completedRegularCircleEquiv F red (D.sewing red).circleLeft
      (D.sewing red).marksLeft ⟦u⟧
    let w' := D.complementaryOutputCircleEquiv h H red w
    have hw : E.outputCircleEquiv red w' = ⟦v⟧ := by
      change E.outputCircleEquiv red ((E.outputCircleEquiv red).symm
        (D.complementaryRegularCircleEquiv h H red w)) = _
      rw [Equiv.apply_symm_apply]
      change componentCircleEquiv p _ R _ e he
        ((completedRegularCircleEquiv F red (D.sewing red).circleLeft
          (D.sewing red).marksLeft).symm w) = _
      rw [Equiv.symm_apply_apply, componentCircleEquiv_mk]
      rfl
    have hu : regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red)
        u.val = .inr w := by
      have hc := regularCircleEmbedding_boundary F red (completedCircle (W := W) red)
        (D.inputMarks red) R (fun _ h => h) ⟦u⟧
      rcases hpos : u.val.val with ⟨((s | s) | c), i⟩
      · have hr := u.val.property
        rw [hpos] at hr
        exact False.elim hr
      · exact False.elim (loop_ne_edge F red (completedCircle (W := W) red)
          (D.inputMarks red) R (fun _ h => h) u s i hpos)
      · have hbase : originalCircleIndex F red (completedCircle (W := W) red) (D.inputMarks red)
            (circleBoundary p R ⟦u⟧) = .inl c := by
          rw [circleBoundary_mk, hpos]
          unfold originalCircleIndex
          rw [Equiv.trans_apply, RegularSubdivision.circle_piece]
          simp [baseCircleEquiv]
        have hlabel := Sum.inl.inj (hc.symm.trans hbase)
        unfold regularContainingPiece
        change Sum.map id Subtype.val (regularPieceEquiv F red (completedCircle (W := W) red)
          (D.inputMarks red) u.val).1 = .inr w
        have hs : u.val = (regularPieceEquiv F red (completedCircle (W := W) red)
            (D.inputMarks red)).symm ⟨.inr c, i⟩ := Subtype.ext hpos
        rw [hs, Equiv.apply_symm_apply]
        exact congrArg (Sum.inr ∘ Subtype.val) hlabel.symm
    rw [piecePartition_loop, hu, D.complementaryRegularFacet_circle h H red hH w]
    apply congrArg ((D.complementaryPrefoamIso h H hH).facet red)
    rw [show (D.complementarySewnPrefoam h H hH).regularFacet red (.inr w') =
      (E.sewing red).regularCircleFacet (E.outputCircleEquiv red w') from
      E.outputSurface_regularCircle hE red w', hw]
    exact circleAttachment_mk _ _ _ _ v

/-- Original retained pieces, selected intervals and selected circles
partition the input marking (BHPW l.616–627). -/
def inputClosurePieces :
    ((D.sewing red).Interval ⊕ (D.sewing red).Circle) ⊕ D.LeftResidual red ≃
      RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft ⊕
        (D.sewing red).Circle :=
  (((Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))).trans
      (Equiv.sumAssoc _ _ _).symm).trans
        (Equiv.sumCongr (D.inputRegularPiecesEquiv red) (Equiv.refl _))

/-- Identify each original marked input occurrence with its whole
regular interval or circle for the second closure (BHPW l.616–627). -/
def inputRegular (x : ((D.sewing red).Interval ⊕ (D.sewing red).Circle) ⊕ D.LeftResidual red) :
    W.Regular red :=
  regularContainingPiece F red (completedCircle (W := W) red) (D.inputMarks red)
    (completedPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      (D.inputClosurePieces red x))

/-- Every original input interval or circle contains a completed
marked occurrence (BHPW l.616–627). -/
theorem inputRegular_surjective : Function.Surjective (D.inputRegular red) :=
  (regularContainingPiece_surjective F red (completedCircle (W := W) red)
    (D.inputMarks red) inferInstance).comp
    ((completedPieceEquiv F red (D.sewing red).circleLeft
      (D.sewing red).marksLeft).surjective.comp (D.inputClosurePieces red).surjective)

/-- The ordered facet sides at a binding are finite (BHPW l.478–487). -/
local instance (priority := high) complementaryClosureSideFintype : Fintype (FacetSide red) :=
  Fintype.ofFinite _
/-- The original input pieces are finite (BHPW l.616–627). -/
local instance complementaryClosureInputFintype :
    Fintype (Segment F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :=
  Fintype.ofFinite _
/-- The original exterior pieces are finite (BHPW l.616–627). -/
local instance complementaryClosureExteriorFintype :
    Fintype (Segment G red (D.sewing red).circleRight (D.sewing red).marksRight) :=
  Fintype.ofFinite _

/-- The original input facet at each marked occurrence is the facet
of the completed regular interval or circle (BHPW l.616–627, l.728–740). -/
theorem inputRegular_facet
    (x : ((D.sewing red).Interval ⊕ (D.sewing red).Circle) ⊕ D.LeftResidual red) :
    F.regularFacet red (D.inputRegular red x) =
      Sum.elim (PartialSewing.leftFacet (D.sewing red).leftPiece (D.sewing red).leftSurface)
        (D.leftResidualFacet red) x := by
  let c := D.sewing red |>.circleLeft
  let n := D.sewing red |>.marksLeft
  let b := completedCircle (W := W) red
  let m := D.inputMarks red
  let hb := completedCircle_range F red c n
  unfold inputRegular
  rw [← regularContainingPiece_facet]
  rcases x with (a | a) | x
  · exact coarsenedRetainedPiece_facet F red c n (fun _ => False) (fun _ h => h.elim)
      b hb ⟨(D.sewing red).intervalLeft a, not_false⟩
  · exact coarsenedRestoredPiece_facet F red c n (fun _ => False) (fun _ h => h.elim) b hb a
  · exact coarsenedRetainedPiece_facet F red c n (fun _ => False) (fun _ h => h.elim)
      b hb ⟨x.val, not_false⟩

/-- The second closure quotient on the same original input, exterior
and test facets, recutting at the complementary seam
(BHPW l.616–627, l.728–740). -/
abbrev RightFacetQuotient := FacetGraph.Recutting.Right
  (PartialSewing.leftFacet (D.sewing red).leftPiece (D.sewing red).leftSurface)
  (PartialSewing.rightFacet (D.sewing red).rightPiece (D.sewing red).rightSurface)
  (D.leftResidualFacet red) (fun a => H.regularFacet red (D.residualRegular h red (.inl a)))
  (D.rightResidualFacet red) (fun a => H.regularFacet red (D.residualRegular h red (.inr a)))

/-- At each actual input occurrence, the corresponding complementary
facet carries the original exterior or closing representative
(BHPW l.616–627, l.728–740). -/
theorem inputRegular_complementaryFacet
    (x : ((D.sewing red).Interval ⊕ (D.sewing red).Circle) ⊕ D.LeftResidual red) :
    D.complementaryFacetNormalization h H red hH
      ((D.complementaryPrefoam h H hH).regularFacet red (D.inputRegular red x)) =
      Sum.elim
        (fun a => FacetGraph.component _ _
          (.inl (PartialSewing.rightFacet (D.sewing red).rightPiece
            (D.sewing red).rightSurface a)))
        (fun a => FacetGraph.component _ _
          (.inr (H.regularFacet red (D.residualRegular h red (.inl a))))) x := by
  unfold inputRegular
  rw [D.complementaryCompletedPiece_facet h H red hH, D.complementaryCompletedPieceEquiv_apply]
  rcases x with (a | a) | x
  · change D.complementaryFacetNormalization h H red hH
        ((D.complementaryPrefoamIso h H hH).facet red
          ((D.complementaryMarkedSewing h H red).remainingFacet
          (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a))).val)) = _
    exact (congrArg (fun K => D.complementaryFacetNormalization h H red hH
      ((D.complementaryPrefoamIso h H hH).facet red K))
        (D.complementarySelected_facet h H red a)).trans
          (D.complementaryFacetNormalization_class h H red hH _)
  · change D.complementaryFacetNormalization h H red hH
        ((D.complementaryPrefoamIso h H hH).facet red
          ((D.complementaryMarkedSewing h H red).remainingFacet
          (D.complementaryInputPieceEquiv h H red (.inr a)).val)) = _
    exact (congrArg (fun K => D.complementaryFacetNormalization h H red hH
      ((D.complementaryPrefoamIso h H hH).facet red K))
        (D.complementaryRestored_facet h H red a)).trans
          (D.complementaryFacetNormalization_class h H red hH _)
  · change D.complementaryFacetNormalization h H red hH
        ((D.complementaryPrefoamIso h H hH).facet red
          ((D.complementaryMarkedSewing h H red).remainingFacet
          (D.complementaryInputPieceEquiv h H red (.inl x.val)).val)) = _
    exact (congrArg (fun K => D.complementaryFacetNormalization h H red hH
      ((D.complementaryPrefoamIso h H hH).facet red K))
        (D.complementaryInputResidual_facet h H red x)).trans
          (D.complementaryFacetNormalization_class h H red hH _)

/-- The recut incidence quotient gives the actual closure against the
complementary prefoam (BHPW l.616–627, l.728–740). -/
def closedFacetNormalizationComplementary :
    D.RightFacetQuotient h H red ≃
      F.GluedFacet (D.complementaryPrefoam h H hH) red :=
  (FacetGraph.relabel (Equiv.refl _) (D.complementaryFacetNormalization h H red hH).symm
    (Equiv.refl _) (f' := F.regularFacet red ∘ D.inputRegular red)
    (g' := (D.complementaryPrefoam h H hH).regularFacet red ∘ D.inputRegular red)
    (fun x => (D.inputRegular_facet red x).symm)
    (fun x => (Equiv.symm_apply_eq _).mpr
      (D.inputRegular_complementaryFacet h H red hH x).symm)).trans
    (FacetGraph.refineSeam (F.regularFacet red) ((D.complementaryPrefoam h H hH).regularFacet red)
      (D.inputRegular red) (D.inputRegular_surjective red))

/-- The two actual closed prefoams have precisely the same connected
cut facets, using the original input, exterior, and test incidences
(BHPW l.616–627, l.728–740). -/
def complementaryClosedFacetEquiv :
    (D.webPrefoam h).GluedFacet H red ≃ F.GluedFacet (D.complementaryPrefoam h H hH) red :=
  (D.closedFacetNormalizationSewn h H red).symm.trans
    ((FacetGraph.Recutting.equiv _ _ _ _ _ _).trans
      (D.closedFacetNormalizationComplementary h H red hH))

/-- The original test cut boundary has finitely many circles (BHPW l.616–627). -/
local instance complementaryClosureTestBoundaryFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite _

/-- Each original facet represents the same connected closed facet
in the two orders of closure (BHPW l.616–627, l.728–740). -/
theorem complementaryClosedFacetEquiv_class
    (x : ((F.surface red).Component ⊕ (G.surface red).Component) ⊕
      (H.surface red).Component) :
    D.complementaryClosedFacetEquiv h H red hH
      ((D.webPrefoam h).facetClass H red (Sum.map (D.sewing red).facetClass id x)) =
      F.facetClass (D.complementaryPrefoam h H hH) red
        (match x with
          | .inl (.inl a) => .inl a
          | .inl (.inr b) => .inr ((D.complementaryFacetNormalization h H red hH).symm
              (FacetGraph.component _ _ (.inl b)))
          | .inr c => .inr ((D.complementaryFacetNormalization h H red hH).symm
              (FacetGraph.component _ _ (.inr c)))) := by
  rw [← D.closedFacetNormalizationSewn_class h H red (Sum.map (D.sewing red).facetClass id x)]
  simp only [complementaryClosedFacetEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases x with (a | b) | c <;> rfl

/-- Transport the ordered facet at either kind of binding
(BHPW Figure 1, l.478–487). -/
theorem transportedBindingFacet (s : FacetSide red)
    (x : (D.complementarySewnPrefoam h H hH).AllBinding) :
    (D.complementaryPrefoam h H hH).allBindingFacet red s
      (Equiv.sumCongr (D.complementaryPrefoamIso h H hH).bindingCircle
        (D.complementaryPrefoamIso h H hH).interval x) =
    (D.complementaryPrefoamIso h H hH).facet red
      ((D.complementarySewnPrefoam h H hH).allBindingFacet red s x) := by
  cases x with
  | inl b => exact ((D.complementaryPrefoamIso h H hH).attachment red (.inl (b, s))).symm
  | inr b =>
    exact ((D.complementaryPrefoamIso h H hH).attachment red
      (.inr (.inr ⟦.inl (b, s)⟧))).symm

/-- Each representative of a complementary binding retains its
original ordered exterior or test facet (BHPW l.478–487, l.616–627). -/
theorem complementaryRepresentative_attachment (s : FacetSide red)
    (x : G.AllBinding ⊕ H.AllBinding) :
    (D.complementaryPrefoam h H hH).allBindingFacet red s
      ((D.complementaryBindingNormalization h H hH).symm (FacetGraph.component _ _ x)) =
      (D.complementaryFacetNormalization h H red hH).symm
        (FacetGraph.component _ _
          (Sum.map (G.allBindingFacet red s) (H.allBindingFacet red s) x)) := by
  let E := D.complementaryMarkedWebSewing h H
  let hE := D.complementaryMarkedWebSewing_compatible h H hH
  let e := D.complementaryPrefoamIso h H hH
  have hw : (D.complementaryBindingNormalization h H hH).symm (FacetGraph.component _ _ x) =
      Equiv.sumCongr e.bindingCircle e.interval (E.allBindingClass hE x) := by
    apply (D.complementaryBindingNormalization h H hH).injective
    simp only [Equiv.apply_symm_apply]
    change _ = (E.allBindingQuotient hE)
      ((Equiv.sumCongr e.bindingCircle e.interval).symm
        ((Equiv.sumCongr e.bindingCircle e.interval) (E.allBindingClass hE x)))
    rw [Equiv.symm_apply_apply, E.allBindingQuotient_class]
    rfl
  rw [hw, D.transportedBindingFacet h H red hH s]
  have he := E.allBindingFacet_class hE red s x
  cases x with
  | inl a =>
    exact (congrArg (e.facet red) he).trans
      ((Equiv.eq_symm_apply _).mpr (D.complementaryFacetNormalization_class h H red hH _))
  | inr b =>
    exact (congrArg (e.facet red) he).trans
      ((Equiv.eq_symm_apply _).mpr (D.complementaryFacetNormalization_class h H red hH _))

/-- The closed facet bijection respects both ordered blue sides and
the red side of the actual closed binding bijection
(BHPW Figure 1, l.478–487, l.616–627, l.728–740). -/
theorem complementaryClosedFacet_attachment (s : FacetSide red)
    (b : ((D.webPrefoam h).closedWebComposite H hH).Binding) :
    D.complementaryClosedFacetEquiv h H red hH
      (((D.webPrefoam h).closedCutSurface H hH red).boundary (.inl (b, s))) =
      (F.closedCutSurface (D.complementaryPrefoam h H hH)
        (D.complementaryPrefoam_blueCornersCompatible h H hH) red).boundary
          (.inl (D.complementaryClosedBindingEquiv h H hH b, s)) := by
  have hs : Function.Surjective (fun x : (F.AllBinding ⊕ G.AllBinding) ⊕ H.AllBinding =>
      (D.webPrefoam h).closedBindingClass H hH (Sum.map (D.allBindingClass h) id x)) :=
    ((D.webPrefoam h).closedBindingClass_surjective H hH).comp
      (Function.Surjective.sumMap ((D.allBindingQuotient h).symm.surjective.comp
        Quot.mk_surjective) Function.surjective_id)
  obtain ⟨x, rfl⟩ := hs b
  erw [D.complementaryClosedBindingEquiv_class h H hH x]
  rcases x with (a | a) | a
  · erw [WebPrefoam.closedBindingClass_attachment, WebPrefoam.closedBindingClass_attachment]
    erw [Sum.elim_inl, Sum.elim_inl, D.allBindingFacet_class h, Sum.elim_inl]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inl (.inl (F.allBindingFacet red s a)))
  · erw [WebPrefoam.closedBindingClass_attachment, WebPrefoam.closedBindingClass_attachment]
    erw [Sum.elim_inl, Sum.elim_inr, D.allBindingFacet_class h, Sum.elim_inr,
      D.complementaryRepresentative_attachment h H red hH s (.inl a)]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inl (.inr (G.allBindingFacet red s a)))
  · erw [WebPrefoam.closedBindingClass_attachment, WebPrefoam.closedBindingClass_attachment]
    erw [Sum.elim_inr, Sum.elim_inr, D.complementaryRepresentative_attachment h H red hH s (.inr a)]
    exact D.complementaryClosedFacetEquiv_class h H red hH (.inr (H.allBindingFacet red s a))

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet

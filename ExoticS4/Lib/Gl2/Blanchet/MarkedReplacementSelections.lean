module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleReplacement
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRestrictedSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRefinementPositions
public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalComponents

/-!
# Interval selections after replacing a whole-circle family

Restore old whole circles and remove a disjoint new family, retaining all
selected intervals outside both families at their original positions.
This is needed for the other first sewing in open associativity
(BHPW Figure 1, l.478–487, 616–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C S : Type} (circle : C ↪ W.CircleOf red) (selected : S ↪ W.CircleOf red)
  (h : Disjoint (Set.range selected) (Set.range circle))

/-- The disjoint union of the two original whole-circle families
(BHPW l.430–432, 616–627). -/
def combinedCircles : C ⊕ S ↪ W.CircleOf red where
  toFun := Sum.elim circle selected
  inj' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (circle.injective he)
    · exact (Set.disjoint_left.mp h ⟨b, rfl⟩ ⟨a, he⟩).elim
    · exact (Set.disjoint_left.mp h ⟨a, he⟩ ⟨b, rfl⟩).elim
    · exact congrArg Sum.inr (selected.injective he)

/-- The original whole circles are among the combined family
(BHPW l.430–432, 616–627). -/
theorem circle_subset_combined :
    Set.range circle ⊆ Set.range (combinedCircles red circle selected h) :=
  fun _ ⟨c, hc⟩ => ⟨.inl c, hc⟩

/-- The new whole circles are among the combined family
(BHPW l.430–432, 616–627). -/
theorem selected_subset_combined :
    Set.range selected ⊆ Set.range (combinedCircles red circle selected h) :=
  fun _ ⟨c, hc⟩ => ⟨.inr c, hc⟩

/-- Outside both whole-circle families, the restricted original and
replacement markings coincide (BHPW l.430–432, 616–627). -/
theorem replacementMarks_restricted (n : Regular red circle → ℕ) :
    restrictedMarks red circle (combinedCircles red circle selected h)
        (circle_subset_combined red circle selected h) n =
      restrictedMarks red selected (combinedCircles red circle selected h)
        (selected_subset_combined red circle selected h)
        (replacementMarks red circle selected n) := by
  funext r
  rcases r with e | c
  · rfl
  · exact (replacementMarks_unselected red circle selected n
      (restrictCircle red selected (combinedCircles red circle selected h)
        (selected_subset_combined red circle selected h) c)
      (fun hc => c.property (circle_subset_combined red circle selected h hc))).symm

/-- Avoiding the new circles is equivalent to avoiding their union with
already removed circles (BHPW l.430–432, 616–627). -/
theorem avoids_combined (n : Regular red circle → ℕ)
    (x : RegularPiece F red circle n) (hx : AvoidsCircles F red circle selected n x) :
    AvoidsCircles F red circle (combinedCircles red circle selected h) n x := by
  rintro c hc ⟨a | a, ha⟩
  · exact c.property ⟨a, ha⟩
  · exact hx c hc ⟨a, ha⟩

/-- The actual surviving interval selection after replacing the family
of whole circles, retaining original finite positions
(BHPW Figure 1, l.478–487, 616–627). -/
def replacementSelection (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) :
    I ↪ RegularPiece F red selected (replacementMarks red circle selected n) :=
  (restrictedSelection F red circle (combinedCircles red circle selected h)
    (circle_subset_combined red circle selected h) n ι
    (fun i => avoids_combined F red circle selected h n (ι i) (hι i))).trans
      ((markingPieceEquiv F red (combinedCircles red circle selected h)
        (replacementMarks_restricted red circle selected h n)).toEmbedding.trans
          (restrictPiece F red selected (combinedCircles red circle selected h)
            (selected_subset_combined red circle selected h)
            (replacementMarks red circle selected n)))

variable {n m : Regular red circle → ℕ}

/-- Equality of marking counts preserves actual regular adjacency
(BHPW l.616–627). -/
theorem markingPieceEquiv_adjacency (he : n = m)
    (x y : RegularPiece F red circle n) :
    next F red circle m (markingPieceEquiv F red circle he x).val =
        (markingPieceEquiv F red circle he y).val ↔
      next F red circle n x.val = y.val := by
  subst m
  rfl

/-- Equality of marking counts preserves trivalent endpoints and regular
boundary points (BHPW Figure 1, l.478–487, 616–627). -/
theorem markingPieceEquiv_endpoint (he : n = m)
    (x : RegularPiece F red circle n) (b : Bool) :
    endpoint F red circle m (markingPieceEquiv F red circle he x) b =
      endpoint F red circle n x b := by
  subst m
  rfl

/-- Replacement of disjoint whole-circle families retains every
selected interval endpoint (BHPW Figure 1, l.478–487, 616–627). -/
theorem replacementSelection_endpoint (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) (b : Bool) :
    endpoint F red selected (replacementMarks red circle selected n)
        (replacementSelection F red circle selected h n ι hι i) b =
      endpoint F red circle n (ι i) b := by
  exact (restrictPiece_endpoint F red selected (combinedCircles red circle selected h)
    (selected_subset_combined red circle selected h) (replacementMarks red circle selected n)
    _ b).trans ((markingPieceEquiv_endpoint F red (combinedCircles red circle selected h)
      (replacementMarks_restricted red circle selected h n) _ b).trans
        (restrictedSelection_endpoint F red circle (combinedCircles red circle selected h)
          (circle_subset_combined red circle selected h) n ι
          (fun i => avoids_combined F red circle selected h n (ι i) (hι i)) i b))

/-- Replacing disjoint whole-circle families preserves and reflects
adjacency of the surviving original intervals, including circular
last-to-first steps (BHPW l.430–432, 616–627). -/
theorem replacementSelection_adjacency (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (a b : I) :
    next F red selected (replacementMarks red circle selected n)
        (replacementSelection F red circle selected h n ι hι a).val =
      (replacementSelection F red circle selected h n ι hι b).val ↔
    next F red circle n (ι a).val = (ι b).val := by
  refine (restrictPiece_adjacency F red selected (combinedCircles red circle selected h)
    (selected_subset_combined red circle selected h)
    (replacementMarks red circle selected n) _ _).trans
      ((markingPieceEquiv_adjacency F red (combinedCircles red circle selected h)
        (replacementMarks_restricted red circle selected h n) _ _).trans ?_)
  simpa only [restrictedSelection_include] using
    (restrictPiece_adjacency F red circle (combinedCircles red circle selected h)
      (circle_subset_combined red circle selected h) n
      (restrictedSelection F red circle (combinedCircles red circle selected h)
        (circle_subset_combined red circle selected h) n ι
        (fun i => avoids_combined F red circle selected h n (ι i) (hι i)) a)
      (restrictedSelection F red circle (combinedCircles red circle selected h)
        (circle_subset_combined red circle selected h) n ι
        (fun i => avoids_combined F red circle selected h n (ι i) (hι i)) b)).symm

/-- Original separation gives separated actual replacement intervals;
no output separation condition is assumed (BHPW l.616–627). -/
theorem replacementSelection_separated (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i))
    (hsep : ∀ a b, next F red circle n (ι a).val ≠ (ι b).val) (a b : I) :
    next F red selected (replacementMarks red circle selected n)
        (replacementSelection F red circle selected h n ι hι a).val ≠
      (replacementSelection F red circle selected h n ι hι b).val :=
  fun he => hsep a b ((replacementSelection_adjacency F red circle selected h n ι hι a b).mp he)

/-- Inclusion of a restricted piece retains its original web component
(BHPW l.616–627). -/
theorem restrictPiece_original
    (hs : Set.range circle ⊆ Set.range selected) (n : Regular red circle → ℕ)
    (x : RegularPiece F red selected (restrictedMarks red circle selected hs n)) :
    originalRegular red circle (regularPieceEquiv F red circle n
      (restrictPiece F red circle selected hs n x)).1 =
    originalRegular red selected
      (regularPieceEquiv F red selected (restrictedMarks red circle selected hs n) x).1 := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩ <;> first | exact False.elim hx | rfl

/-- The replacement selection retains the original edge or circle
of every interval (BHPW Figure 1, l.478–487, 616–627). -/
theorem replacementSelection_original (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) :
    originalRegular red selected
      (regularPieceEquiv F red selected (replacementMarks red circle selected n)
        (replacementSelection F red circle selected h n ι hι i)).1 =
    originalRegular red circle (regularPieceEquiv F red circle n (ι i)).1 := by
  refine (restrictPiece_original F red selected
    (combinedCircles red circle selected h) (selected_subset_combined red circle selected h)
    (replacementMarks red circle selected n) _).trans ?_
  simp only [Equiv.toEmbedding_apply, markingPieceEquiv_component]
  simpa only [restrictedSelection_include] using
    (restrictPiece_original F red circle (combinedCircles red circle selected h)
      (circle_subset_combined red circle selected h) n
      (restrictedSelection F red circle (combinedCircles red circle selected h)
        (circle_subset_combined red circle selected h) n ι
        (fun i => avoids_combined F red circle selected h n (ι i) (hι i)) i)).symm

/-- Transport all surviving pieces together, independently of any
particular interval selection (BHPW l.616–627). -/
def replacementPiece (n : Regular red circle → ℕ) :
    {x : RegularPiece F red circle n // AvoidsCircles F red circle selected n x} ↪
      RegularPiece F red selected (replacementMarks red circle selected n) :=
  replacementSelection F red circle selected h n (Function.Embedding.subtype _) Subtype.property

/-- Interval transport is restriction of the same piece embedding
for every selected family (BHPW l.616–627). -/
theorem replacementSelection_apply (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) :
    replacementSelection F red circle selected h n ι hι i =
      replacementPiece F red circle selected h n ⟨ι i, hι i⟩ := rfl

/-- Distinct original interval families remain disjoint in the restored
marking (BHPW l.616–627). -/
theorem replacementSelection_disjoint (n : Regular red circle → ℕ) {I J : Type}
    (ι : I ↪ RegularPiece F red circle n) (κ : J ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i))
    (hκ : ∀ j, AvoidsCircles F red circle selected n (κ j))
    (hd : Disjoint (Set.range ι) (Set.range κ)) :
    Disjoint (Set.range (replacementSelection F red circle selected h n ι hι))
      (Set.range (replacementSelection F red circle selected h n κ hκ)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  change replacementPiece F red circle selected h n ⟨κ j, hκ j⟩ =
    replacementPiece F red circle selected h n ⟨ι i, hι i⟩ at hj
  exact Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, congrArg Subtype.val
    ((replacementPiece F red circle selected h n).injective hj)⟩

/-- An unselected original regular component cannot be a selected
whole circle (BHPW l.430–432, 616–627). -/
theorem originalRegular_ne_selectedCircle (r : Regular red circle) (c : C) :
    originalRegular red circle r ≠ .inr (circle c) := by
  rcases r with e | d
  · exact Sum.inl_ne_inr
  · exact fun he => d.property ⟨c, (Sum.inr.inj he).symm⟩

/-- No transported surviving interval lies on a restored old whole
circle (BHPW l.430–432, 616–627). -/
theorem replacementSelection_avoids_restored (n : Regular red circle → ℕ) {I : Type}
    (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) (c : C) :
    (regularPieceEquiv F red selected (replacementMarks red circle selected n)
      (replacementSelection F red circle selected h n ι hι i)).1 ≠
        .inr (replacedCircle red circle selected h c) := by
  intro he
  exact originalRegular_ne_selectedCircle red circle _ c
    ((replacementSelection_original F red circle selected h n ι hι i).symm.trans
      (congrArg (originalRegular red selected) he))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

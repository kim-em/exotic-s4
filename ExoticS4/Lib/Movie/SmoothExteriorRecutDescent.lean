/- Common refinement at an actual regular-square port (F l.596–605, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorRecut
public import ExoticS4.Lib.Movie.SmoothDiagramFraming
public import ExoticS4.Lib.Movie.TraceSubdivision
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutGeometry

/-! # Common refinement of cuts at a regular-square port -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set Gl2.Tangle
open scoped ContDiff

variable {L : FramedLink} {p : LinkPole L}
  {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

local notation "A" => ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)
local notation "Verts" => projectionVertices L p
local notation "v₀" => Equiv.symm (Finite.equivFin Verts)
local notation "BoundaryAt" => fun i : Fin (Nat.card Verts) =>
  VertexPiece.Boundary (vertexPiece hK (v₀ i))

/-- Insert the cut strictly inside the regular leaf, keeping the exterior as supplied.
Both contexts retain the same physical port bijection (F l.1195–1196, 1272–1275). -/
def localSubdivision (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i))
    (c : BoundaryAt i) (O : FoamCat P k A) :
    MovieTool.Recut ((globalVertexContextWithExterior hK hdisj P k i O).plug (.flat X))
      ((globalVertexContextWithExterior hK hdisj P k i O).plug
        (.flat (X.cutStrand c true))) :=
  .inContext _ (flatRecut P k (X.cutRecut c true))

/-- The common refinement retains both cuts. The two orders of insertion give the
same signed chain map in the actual closed exterior (F l.599–605, 1272–1283). -/
theorem subdivision_square (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i))
    (c : BoundaryAt i) (q : ℤ) :
    let O : FoamCat P k A := {exteriorObject P k with shift := q}
    let O' := subdividedExterior hK hdisj P k i c q
    (localSubdivision hK hdisj P k i X c O).iso.hom ≫
        (exteriorSubdivision hK hdisj P k i c q (.flat (X.cutStrand c true))).iso.hom =
      (exteriorSubdivision hK hdisj P k i c q (.flat X)).iso.hom ≫
        (localSubdivision hK hdisj P k i X c O').iso.hom := by
  exact exteriorSubdivision_naturality hK hdisj P k i c q
    (flatRecut P k (X.cutRecut c true)).iso.hom

/-- The ordered signs of the crossing leaves (F l.1272–1283). -/
def crossingSigns {C : Type} (D : Diagram P k C) :
    Σ n, Fin n → CrossingSign :=
  ⟨D.crossings, ExoticS4.Movie.Diagram.crossingSign D⟩

/-- Follow the tensor order of signs in the two factors (F l.1280–1283). -/
def appendSigns (x y : Σ n, Fin n → CrossingSign) :
    Σ n, Fin n → CrossingSign :=
  ⟨x.1 + y.1, Fin.addCases x.2 y.2⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Replacing a flat leaf in a fixed context preserves every crossing sign (F l.1272–1283). -/
theorem flat_signs_in_context {C D : Type} (H : DiagramContext P k C D)
    (X Y : FoamCat P k C) :
    crossingSigns P k (H.plug (.flat X)) = crossingSigns P k (H.plug (.flat Y)) := by
  induction H with
  | hole => rfl
  | left H Z ih => exact congrArg (fun s => appendSigns s (crossingSigns P k Z)) ih
  | right Z H ih => exact congrArg (appendSigns (crossingSigns P k Z)) ih
  | reglue _ _ ih => exact ih
  | close _ _ ih => exact ih

/-- Moving the cut through the common refinement gives the original
cylinder across the regular port (F l.599–605, 1272–1283). -/
theorem through_refinement (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i))
    (c : BoundaryAt i) (q : ℤ) :
    let O' := subdividedExterior hK hdisj P k i c q
    (exteriorSubdivision hK hdisj P k i c q (.flat (X.cutStrand c true))).iso.hom ≫
        (localSubdivision hK hdisj P k i X c O').iso.inv =
      (moveSubdivisionToExterior hK hdisj P k i X c q).iso.hom := by
  let O : FoamCat P k A := {exteriorObject P k with shift := q}
  let O' := subdividedExterior hK hdisj P k i c q
  let left :
      ((globalVertexContext hK hdisj P k i q).plug (.flat X)).complex ≅
        ((globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true))).complex :=
    (localSubdivision hK hdisj P k i X c O).iso
  let right := (localSubdivision hK hdisj P k i X c O').iso
  let top := (exteriorSubdivision hK hdisj P k i c q (.flat (X.cutStrand c true))).iso
  let bottom := (exteriorSubdivision hK hdisj P k i c q (.flat X)).iso
  have square : left.hom ≫ top.hom = bottom.hom ≫ right.hom :=
    subdivision_square hK hdisj P k i X c q
  change top.hom ≫ right.inv = left.inv ≫ bottom.hom
  apply (cancel_epi left.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, square, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The regular square and its adjacent exterior interval share a source
parameter. Both cut positions are chosen in that parameter (F l.1272–1279). -/
structure RegularPort (i : Fin (Nat.card Verts)) where
  /-- Radius of the original square in the regular arc coordinates (F l.1195–1196). -/
  radius : ℝ
  positive_radius : 0 < radius
  regular : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val
  within_coordinates :
    Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) radius ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target
  square : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
    Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) radius
  trace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) radius,
    arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
      range (projectedPoint L p) ↔ u.2 = 0
  piece : vertexPiece hK (v₀ i) =
    VertexPiece.regular radius positive_radius regular within_coordinates square trace

namespace RegularPort

variable {hK} {i : Fin (Nat.card (projectionVertices L p))} (g : RegularPort hK i)

/-- The original outgoing strand label on the regular square (F l.1195–1196). -/
def label : BoundaryAt i := VertexPiece.regularLabel g.piece

/-- The exterior interval attached at that physical port (F l.1195–1196). -/
def arc : A := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, g.label⟩

/-- The regular flat leaf with its optional subdivision (F l.1272–1275). -/
def leaf (cut : Bool) : FoamCat P k (BoundaryAt i) :=
  let X := VertexPiece.regularFoam P k g.piece
  if cut then X.cutStrand g.label true else X

/-- Keep the original shift on the flat exterior with its optional
subdivision (F l.1272–1283). -/
def exterior (cut : Bool) : FoamCat P k A :=
  if cut then subdividedExterior hK hdisj P k i g.label (normalFramingShift L p)
  else {exteriorObject P k with shift := normalFramingShift L p}

/-- The closed expression with the two cut choices (F l.1272–1275). -/
def diagram (inside outside : Bool) : Diagram P k Empty :=
  (globalVertexContextWithExterior hK hdisj P k i (g.exterior hdisj P k outside)).plug
    (.flat (g.leaf P k inside))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The diagram without either extra cut is the original global expression (F l.1272–1275). -/
theorem diagram_uncut :
    g.diagram hdisj P k false false = (globalFramedDiagram hK hdisj P k).diagram := by
  exact (congrArg (fun D => (globalVertexContext hK hdisj P k i (normalFramingShift L p)).plug D)
    (VertexPiece.regularFoam_diagram P k g.piece).symm).trans
    (globalVertexContext_plug hK hdisj P k i (normalFramingShift L p))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Neither cut relabels or changes a crossing (F l.1272–1283). -/
theorem diagram_signs (inside outside : Bool) :
    crossingSigns P k (g.diagram hdisj P k inside outside) =
      crossingSigns P k (globalFramedDiagram hK hdisj P k).diagram := by
  let H := indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i
  let C : DiagramContext P k A Empty :=
    .close Function.Embedding.ofIsEmpty (.reglue (physicalGluing hK hdisj)
      (.right (H.plug (.flat (g.leaf P k false))) .hole))
  exact (flat_signs_in_context P k
    (globalVertexContextWithExterior hK hdisj P k i (g.exterior hdisj P k outside))
    (g.leaf P k inside) (g.leaf P k false)).trans
      ((flat_signs_in_context P k C
        (g.exterior hdisj P k outside) (g.exterior hdisj P k false)).trans
          (congrArg (crossingSigns P k) (g.diagram_uncut hdisj P k)))

/-- Read the same decorated projection with either, both, or neither subdivision.
The crossings use exactly the original indexing (F l.1272–1283). -/
def framed (inside outside : Bool) : FramedDiagram P k MorseModel.closedBoundary :=
  let D := globalFramedDiagram hK hdisj P k
  let e := congrArg Sigma.fst (g.diagram_signs hdisj P k inside outside)
  ⟨g.diagram hdisj P k inside outside,
    { components := D.decoration.components
      boundaryComponent := D.decoration.boundaryComponent
      boundary_shape := D.decoration.boundary_shape
      overComponent := D.decoration.overComponent ∘ Fin.cast e
      underComponent := D.decoration.underComponent ∘ Fin.cast e
      correction := D.decoration.correction }⟩

private theorem signs_apply {s t : Σ n, Fin n → CrossingSign} (h : s = t) (j : Fin s.1) :
    s.2 j = t.2 (Fin.cast (congrArg Sigma.fst h) j) := by
  cases h
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The self-writhe on each original component is preserved (F l.1276–1283). -/
theorem framed_writhe (inside outside : Bool)
    (j : Fin (SphericalLinkCircles.count L)) :
    (g.framed hdisj P k inside outside).decoration.selfWrithe j =
      (globalFramedDiagram hK hdisj P k).decoration.selfWrithe j := by
  exact Fintype.sum_equiv (Fin.castOrderIso (congrArg Sigma.fst
    (g.diagram_signs hdisj P k inside outside))).toEquiv _ _ (fun a => by
      have hs := signs_apply (g.diagram_signs hdisj P k inside outside) a
      change ExoticS4.Movie.Diagram.crossingSign (g.diagram hdisj P k inside outside) a =
        ExoticS4.Movie.Diagram.crossingSign (globalFramedDiagram hK hdisj P k).diagram
          (Fin.cast _ a) at hs
      simp only [DiagramDecoration.crossingContribution, framed]
      erw [hs]
      rfl)

/-- A subdivision preserves each component label, self-writhe and its original
normal correction, for all four choices of the cuts (F l.1272–1283). -/
def transport (inside outside inside' outside' : Bool) :
    BlackboardTransport (g.framed hdisj P k inside outside)
      (g.framed hdisj P k inside' outside') where
  component := Equiv.refl _
  boundary := fun b => nomatch b
  writhe j := (g.framed_writhe hdisj P k inside' outside' j).trans
    (g.framed_writhe hdisj P k inside outside j).symm
  correction _ := rfl

local notation "x₀" => Subtype.val (vertexRepresentative L p (v₀ i))

/-- Choose the subdivisions on either side of the port in a single angular
coordinate, at a distance small enough to stay within each piece (F l.1272–1279). -/
def cutDistance : ℝ :=
  min (min (2 * g.radius) ((g.arc hdisj).interval.upper - (g.arc hdisj).interval.lower))
    Real.pi / 2

/-- The two original intervals both have positive length (F l.1195–1196). -/
theorem cutDistance_pos : 0 < g.cutDistance hdisj := by
  exact div_pos (lt_min (lt_min (mul_pos two_pos g.positive_radius)
    (sub_pos.mpr (g.arc hdisj).interval.lower_lt_upper)) Real.pi_pos) two_pos

/-- The angular displacement is less than half a turn (F l.1195–1196). -/
theorem cutDistance_lt_pi : g.cutDistance hdisj < Real.pi := by
  exact (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le).trans_lt
    (half_lt_self Real.pi_pos)

/-- Use the checkerboard direction at the outgoing port (F l.1195–1196). -/
def portDirection : Bool := regularCheckerboardForward x₀ g.positive_radius g.trace

/-- Direct the displacement from the square towards the exterior (F l.1195–1196). -/
def signedDistance : ℝ :=
  if g.portDirection then g.cutDistance hdisj else -g.cutDistance hdisj

/-- Both cuts are strictly in the interiors of their own pieces
(F l.1195–1196, 1272–1279). -/
theorem cutAngles_mem :
    (arcSquarePort x₀ g.radius g.portDirection).1 - g.signedDistance hdisj ∈
      Ioo (Complex.arg x₀.2 - g.radius) (Complex.arg x₀.2 + g.radius) ∧
    (g.arc hdisj).incomingAngle + g.signedDistance hdisj ∈
      Ioo (g.arc hdisj).interval.lower (g.arc hdisj).interval.upper := by
  exact regularSubdivision_positions hK hdisj i g.piece (g.cutDistance hdisj)
    ⟨g.cutDistance_pos hdisj,
      (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le).trans_lt
        (half_lt_self (lt_min (mul_pos two_pos g.positive_radius)
          (sub_pos.mpr (g.arc hdisj).interval.lower_lt_upper)))⟩

/-- The selected cuts as points of the original source circle. The exterior cut uses the
same extended angular chart as the interior cut (F l.1195–1196, 1272–1279). -/
def cutParameter (outside : Bool) : Parameter L :=
  ⟨x₀.1, Circle.exp ((arcSquarePort x₀ g.radius g.portDirection).1 +
    if outside then g.signedDistance hdisj else -g.signedDistance hdisj)⟩

/-- The outside mark uses the original exterior parameter (F l.1195–1196). -/
theorem cutParameter_outside :
    g.cutParameter hdisj true =
      ⟨(g.arc hdisj).component,
        Circle.exp ((g.arc hdisj).incomingAngle + g.signedDistance hdisj)⟩ :=
  regularSubdivision_source hK hdisj i g.piece (g.signedDistance hdisj)

/-- Both marked points can be retained in one refinement, since the displacement
between the cuts in the original circle is strictly between zero and one turn
in absolute value (F l.1195–1196, 1272–1279). -/
theorem cutParameter_ne : g.cutParameter hdisj false ≠ g.cutParameter hdisj true := by
  intro h
  let angle := (arcSquarePort x₀ g.radius g.portDirection).1
  let distance := g.cutDistance hdisj
  let d := g.signedDistance hdisj
  have hd := g.cutDistance_pos hdisj
  have hp := g.cutDistance_lt_pi hdisj
  have ha : |d| = distance := by
    unfold d signedDistance
    split <;> simp only [abs_neg, abs_of_pos hd, distance]
  have hb := abs_le.mp ha.le
  have he : Circle.exp (angle - d) = Circle.exp (angle + d) :=
    congrArg (fun t : Parameter L => t.2) h
  have hinj : InjOn Circle.exp (Icc (angle - distance) (angle + distance)) :=
    Circle.exp_injOn_Icc (by dsimp only [distance]; linarith)
  have hl : angle - d ∈ Icc (angle - distance) (angle + distance) :=
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hr : angle + d ∈ Icc (angle - distance) (angle + distance) :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hz : d = 0 := by linarith [hinj hl hr he]
  exact hd.ne' (ha.symm.trans (by rw [hz, abs_zero]))

/-- The full stationary band in the existing pole coordinates. Inserting cuts
only adds marked arc endpoints and leaves this defining equation unchanged
(F l.596–605, 1272–1279). -/
def stationaryTrace (a b : ℝ) :
    SurfaceData (SlabSpace (EuclideanSpace ℝ (Fin 3))) :=
  productTrace ⟨range (point L p), normalEquation L p⟩ (Icc a b)

/-- The identity ambient path realizes the stationary band even with the entire
ambient space protected. Its action preserves the full defining germ (F l.596–601). -/
def stationaryRealization (a b : ℝ) :
    RelativeSlabRealization (stationaryTrace (L := L) (p := p) a b)
      (stationaryTrace (L := L) (p := p) a b) univ where
  motion := TauCeti.Diffeotopy.refl (slabModel _) ∞ _
  support := ∅
  compact := isCompact_empty
  outside _ _ _ := TauCeti.Diffeotopy.refl_apply _
  fixed _ _ _ := TauCeti.Diffeotopy.refl_apply _
  height t z := by simp only [TauCeti.Diffeotopy.refl_apply]
  germ := by
    simpa [TauCeti.Diffeotopy.final_refl, SurfaceData.map] using
      SurfaceData.SameGerm.refl (stationaryTrace (L := L) (p := p) a b)

/-- Mark the specified physical cuts on the original source. Both subdivisions
restrict the same embedded product and the same ordered normal equation
(F l.596–605, 1272–1279). -/
def markedBand (a b : ℝ) (inside outside : Bool) :
    SurfaceData (SlabSpace (EuclideanSpace ℝ (Fin 3))) × Set (Parameter L) :=
  (stationaryTrace (L := L) (p := p) a b,
    (if inside then {g.cutParameter hdisj false} else ∅) ∪
      (if outside then {g.cutParameter hdisj true} else ∅))

/-- The two single-cut presentations have a common physical refinement whose cuts are
their union. Both preserve the germ of the entire product, including outside the
carrier at the two cuts (F l.596–605, 1272–1279). -/
theorem commonRefinement (a b : ℝ) :
    let left := g.markedBand hdisj a b true false
    let right := g.markedBand hdisj a b false true
    let both := g.markedBand hdisj a b true true
    both.2 = left.2 ∪ right.2 ∧ left.1.SameGerm both.1 ∧ right.1.SameGerm both.1 := by
  exact ⟨by simp [markedBand], SurfaceData.SameGerm.refl _, SurfaceData.SameGerm.refl _⟩

/-- A stationary subdivision at either of the two physical positions. The
link, pole, vertex squares, regular port and hence full ordered normal
equation are fixed in this family (F l.596–605, 1272–1279). -/
inductive Subdivision :
    {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type
  | inside (outside : Bool) : Subdivision MorseModel.closedBoundary .planarIsotopy
      (g.framed hdisj P k false outside) (g.framed hdisj P k true outside)
  | outside (inside : Bool) : Subdivision MorseModel.closedBoundary .planarIsotopy
      (g.framed hdisj P k inside false) (g.framed hdisj P k inside true)
  | removeInside (outside : Bool) : Subdivision MorseModel.closedBoundary .planarIsotopy
      (g.framed hdisj P k true outside) (g.framed hdisj P k false outside)

/-- The in-context subdivision matrices computed from the actual local and
exterior webs (F l.1272–1283). -/
def Subdivision.algebra {C : Type} {B : DiagramBoundary C} {kind : AdditionalKind Empty}
    {D E : FramedDiagram P k B} :
    Subdivision hdisj P k g B kind D E → MovieTool.Recut D.diagram E.diagram
  | .inside alreadyOutside => localSubdivision hK hdisj P k i (g.leaf P k false) g.label
      (g.exterior hdisj P k alreadyOutside)
  | .outside alreadyInside => exteriorSubdivision hK hdisj P k i g.label (normalFramingShift L p)
      (.flat (g.leaf P k alreadyInside))
  | .removeInside alreadyOutside =>
    (localSubdivision hK hdisj P k i (g.leaf P k false) g.label
      (g.exterior hdisj P k alreadyOutside)).reverse

/-- The framed vocabulary restricted to the two subdivisions
(F l.596–605, 1272–1279). -/
def templates : LocalTemplates P k Empty where
  additional := Subdivision hdisj P k g
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- The two insertions are actual planar presentation changes, with their
component and framing transports and their finite subdivision cylinders
(F l.596–605, 1272–1283). -/
def Subdivision.planarRecut {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (cell : Subdivision hdisj P k g B .planarIsotopy D E) :
    PlanarRecut (g.templates hdisj P k) B D E :=
  ⟨cell.algebra, match cell with
    | .inside alreadyOutside =>
      ⟨g.transport hdisj P k false alreadyOutside true alreadyOutside, .inside alreadyOutside⟩
    | .outside alreadyInside =>
      ⟨g.transport hdisj P k alreadyInside false alreadyInside true, .outside alreadyInside⟩
    | .removeInside alreadyOutside =>
      ⟨g.transport hdisj P k true alreadyOutside false alreadyOutside,
        .removeInside alreadyOutside⟩⟩

/-- The signed evaluator of these subdivisions is the cylinder computed on
each resolution of the given webs (F l.1272–1283). -/
def signedEvaluator : (g.templates hdisj P k).SignedEvaluator := fun template =>
  template.model.algebra.iso.hom

/-- Remove the interior cut and insert the exterior cut, as in the direct
recut of the regular port (F l.596–605, 1272–1283). -/
def throughUncut : FramedMovie (g.templates hdisj P k)
    (g.framed hdisj P k true false) (g.framed hdisj P k false true) :=
  (Subdivision.removeInside false).planarRecut.toFramedMovie.then
    (Subdivision.outside false).planarRecut.toFramedMovie

/-- Pass through the common refinement with both marked cuts before removing
the interior cut (F l.596–605, 1272–1283). -/
def throughRefinement : FramedMovie (g.templates hdisj P k)
    (g.framed hdisj P k true false) (g.framed hdisj P k false true) :=
  (Subdivision.outside true).planarRecut.toFramedMovie.then
    (Subdivision.removeInside true).planarRecut.toFramedMovie

/-- With their common framed endpoints, the two routes give a local comparison
inside any common attaching words. The factorization holds for every evaluator
(F l.596–605). -/
def sphericalLocalMove {D E : FramedDiagram P k MorseModel.closedBoundary}
    (before : FramedMovie (g.templates hdisj P k) D (g.framed hdisj P k true false))
    (after : FramedMovie (g.templates hdisj P k) (g.framed hdisj P k false true) E) :
    SphericalLocalMove (before.then ((g.throughRefinement hdisj P k).then after))
      (before.then ((g.throughUncut hdisj P k).then after)) where
  Port := Empty
  exterior := .hole
  source := (g.framed hdisj P k true false).diagram
  target := (g.framed hdisj P k false true).diagram
  left := (g.throughRefinement hdisj P k).toAlgebra
  right := (g.throughUncut hdisj P k).toAlgebra
  before := before.toAlgebra
  after := after.toAlgebra
  left_word _ := rfl
  right_word _ := rfl

/-- Both words give the same chain map between the two single-cut diagrams,
before applying link homology (F l.599–605, 1272–1283). -/
theorem rawMap_eq :
    let eval : ∀ {C : Type} {X Y : Diagram P k C},
        TemplateEvent (g.templates hdisj P k) X Y → (X.complex ⟶ Y.complex) :=
      LocalTemplates.SignedEvaluator.eventMap (g.signedEvaluator hdisj P k)
    (g.throughRefinement hdisj P k).rawMap eval = (g.throughUncut hdisj P k).rawMap eval :=
  through_refinement hK hdisj P k i (g.leaf P k false) g.label (normalFramingShift L p)

/-- The common refinement gives the local chain homotopy required by the
spherical movie comparison, also with the attaching words present
(F l.599–605, 1272–1283). -/
theorem homotopic {D E : FramedDiagram P k MorseModel.closedBoundary}
    (before : FramedMovie (g.templates hdisj P k) D (g.framed hdisj P k true false))
    (after : FramedMovie (g.templates hdisj P k) (g.framed hdisj P k false true) E) :
    let eval : ∀ {C : Type} {X Y : Diagram P k C},
        TemplateEvent (g.templates hdisj P k) X Y → (X.complex ⟶ Y.complex) :=
      LocalTemplates.SignedEvaluator.eventMap (g.signedEvaluator hdisj P k)
    Cx.Homotopic ((before.then ((g.throughRefinement hdisj P k).then after)).rawMap eval)
      ((before.then ((g.throughUncut hdisj P k).then after)).rawMap eval) :=
  (g.sphericalLocalMove hdisj P k before after).homotopic
    (Cx.Homotopic.of_eq (g.rawMap_eq hdisj P k))

end RegularPort
end ExoticS4.Movie.SmoothSphericalCrossings

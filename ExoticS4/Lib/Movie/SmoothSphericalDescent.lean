/- Smooth geometric completeness and spherical movie descent, F l.582–605. -/
module

public import ExoticS4.Lib.Movie.SmoothFramedMovies
public import ExoticS4.Lib.Movie.SphericalEvaluation
public import ExoticS4.Lib.Movie.SplitDeath
public import ExoticS4.Lib.Movie.SplitSaddle
public import ExoticS4.Lib.Movie.PlacedNegativeCurl
public import ExoticS4.Lib.Movie.PlacedParallelBigon
public import ExoticS4.Lib.Movie.PlacedBraidReidemeisterThree

/-!
# Translation from smooth framed movies to spherical presentations

G is geometric completeness of the smooth framed projection–height relation.
T assigns the actual finite decorated words and realizes each elementary
analytic comparison by the supplied spherical local moves, recuts and pole
changes. A is `SignedSphericalMovies`, with its signed local homotopies and
sweep comparison. This file proves their assembly; none of G, T or A is
asserted to exist.

The normal-germ framing is kept in G and T. Unframed Carter–Saito completeness
alone is insufficient for this construction (F l.596–601, 1272–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle
open scoped Manifold ContDiff Topology

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B}

/-- The framed relative geometric theorem, with the source surface allowed
to depend on the cobordism. This hypothesis is not supplied by the unframed
Carter–Saito theorem; see `blueprint/paper-issues.md`, PI-d-carter-saito-smooth. -/
def FramedSmoothCompleteness : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M], FramedSmoothDiagramMovie.Complete (M := M)

/-- Layer T for one comparison of spherical presentations. Its source
surface can vary with genus and component count. `translate` assigns finite
decorated words in the prescribed spherical endpoint diagrams; `step`
retains the local models, unchanged exteriors, and any required pole
changes. These remain explicit geometric construction requirements.

This structure supplies no chain maps or homotopies (F l.582–605). -/
structure SphericalSmoothComparison (D : SphericalMovieData T B realizesLink)
    {ℓ ℓ' : FramedLink} {q : ℤ} (m n : D.Presentation ℓ ℓ' q) where
  /-- A common smooth continued source for the two isotopic surfaces. -/
  Source : Type
  [top : TopologicalSpace Source]
  [charted : ChartedSpace FlagSourcePlane Source]
  [smooth : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source]
  /-- The first actual smooth framed movie. -/
  left : FramedSmoothDiagramMovie Source
  /-- The second actual smooth framed movie. -/
  right : FramedSmoothDiagramMovie Source
  isotopy : left.IsotopicRelEnds right
  /-- The finite decorated word with the prescribed spherical endpoints. -/
  translate : FramedSmoothDiagramMovie Source → D.Presentation ℓ ℓ' q
  initial : translate left = m
  final : translate right = n
  step : ∀ a b, FramedSmoothDiagramMovie.Step a b →
    Relation.EqvGen (fun p q => ∃ kind, D.move kind p q) (translate a) (translate b)

attribute [instance] SphericalSmoothComparison.top SphericalSmoothComparison.charted
  SphericalSmoothComparison.smooth

namespace SphericalSmoothComparison

/-- G supplies a finite sequence of smooth comparisons; T translates every
member of that sequence into the existing spherical move relation. -/
theorem complete {D : SphericalMovieData T B realizesLink}
    {ℓ ℓ' : FramedLink} {q : ℤ} {m n : D.Presentation ℓ ℓ' q}
    (C : SphericalSmoothComparison D m n) (hG : FramedSmoothCompleteness) :
    Relation.EqvGen (fun p q => ∃ kind, D.move kind p q) m n := by
  have h := hG C.Source C.left C.right C.isotopy
  have ht : Relation.EqvGen (fun p q => ∃ kind, D.move kind p q)
      (C.translate C.left) (C.translate C.right) := by
    exact Relation.EqvGen.rec (fun a b h => C.step a b h)
      (fun _ => .refl _) (fun _ _ _ ih => .symm _ _ ih)
      (fun _ _ _ _ _ ih₁ ih₂ => .trans _ _ _ ih₁ ih₂) h
  simpa only [C.initial, C.final] using ht

end SphericalSmoothComparison

namespace SphericalMovieData

/-- Assemble the spherical geometric consumer from presentation existence,
framed smooth completeness G and the explicit relative translation T.
`SignedSphericalMovies.evaluate_eq_of_isotopic` then uses only the algebraic
comparisons A to obtain signed movie invariance (F l.599–605, 1272–1302).
The disk, ball-marking and gluing existence obligations remain separate. -/
def ofSmooth (D : SphericalMovieData T B realizesLink)
    (presents : ∀ (ℓ ℓ') (S : SphericalCobordism ℓ ℓ'),
      ∃ m : D.Presentation ℓ ℓ' (D.quantumDegree S), D.represents m S)
    (hG : FramedSmoothCompleteness)
    (hT : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'}
      {m n : D.Presentation ℓ ℓ' q}, D.represents m S → D.represents n S' →
      S.Isotopic S' → Nonempty (SphericalSmoothComparison D m n)) :
    SphericalMovieGeometry T B realizesLink where
  toSphericalMovieData := D
  presents := presents
  complete hm hn h := (Classical.choice (hT hm hn h)).complete hG

/-- The signed spherical cobordism map is invariant under relative isotopy
once the explicit G, T and A inputs are supplied. This is the movie-move
invariance used by the ordinary ball marking in `DerivedGluingTheory`
(F l.599–605, 1294–1302). -/
theorem ofSmooth_mapCobordism_eq_of_isotopic (D : SphericalMovieData T B realizesLink)
    (presents : ∀ (ℓ ℓ') (S : SphericalCobordism ℓ ℓ'),
      ∃ m : D.Presentation ℓ ℓ' (D.quantumDegree S), D.represents m S)
    (hG : FramedSmoothCompleteness)
    (hT : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'}
      {m n : D.Presentation ℓ ℓ' q}, D.represents m S → D.represents n S' →
      S.Isotopic S' → Nonempty (SphericalSmoothComparison D m n))
    (A : SignedSphericalMovies (D.ofSmooth presents hG hT))
    {ℓ ℓ' : FramedLink} {S S' : SphericalCobordism ℓ ℓ'} (h : S.Isotopic S') :
    A.mapCobordism S = A.mapCobordism S' :=
  A.mapCobordism_eq_of_isotopic h

end SphericalMovieData

namespace SmoothSphericalCrossings

open CategoryTheory Set

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))

local notation "v₀" => Equiv.symm (Finite.equivFin (projectionVertices L p))

set_option maxHeartbeats 1000000 in
-- The two dependent contexts expand the entire original vertex tensor.
/-- Moving the subdivision through the outgoing port of the actual regular
square commutes with the split cup and its outgoing normalization.
The same recut is used on the stationary factor at both ends (F l.1272–1283). -/
theorem splitBirth_moveRegularSubdivision (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let c := VertexPiece.regularLabel hw
    let X := VertexPiece.regularFoam P k hw
    let q := normalFramingShift L p
    let D := (globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true))
    let E := (globalVertexContextWithExterior hK hdisj P k i
      (subdividedExterior hK hdisj P k i c q)).plug ((vertexPiece hK (v₀ i)).diagram P k)
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw q
    (SplitBirth.context D).map (MorseModel.birth 0).map ≫ (SplitBirth.targetNormalization D).hom ≫
        (FoamCat.shiftCx (-1)).map
          (SplitBirth.recut r (MorseModel.roundDiagram 0 0).diagram).iso.hom =
      (SplitBirth.recut r (MorseModel.emptyDiagram 0).diagram).iso.hom ≫
        (SplitBirth.context E).map (MorseModel.birth 0).map ≫
          (SplitBirth.targetNormalization E).hom := by
  intro c X q D E r
  rw [← SplitBirth.recut_targetNormalization r, ← Category.assoc, SplitBirth.recut_naturality r,
    Category.assoc]

set_option maxHeartbeats 1000000 in
-- The dependent contexts expand the original vertex tensor.
/-- The cap commutes with moving the subdivision through the same physical
regular port, with the outgoing degree on the entire complex (F l.1272–1283). -/
theorem splitDeath_moveRegularSubdivision (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let c := VertexPiece.regularLabel hw
    let X := VertexPiece.regularFoam P k hw
    let q := normalFramingShift L p
    let D := (globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true))
    let E := (globalVertexContextWithExterior hK hdisj P k i
      (subdividedExterior hK hdisj P k i c q)).plug ((vertexPiece hK (v₀ i)).diagram P k)
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw q
    (SplitBirth.context D).map (MorseModel.death ((0 : ℤ) + (-1))).map ≫
        (SplitDeath.targetNormalization D).hom ≫
        (FoamCat.shiftCx (-1)).map
          (SplitBirth.recut r (MorseModel.emptyDiagram 0).diagram).iso.hom =
      (SplitBirth.recut r
          (MorseModel.roundDiagram ((0 : ℤ) + (-1)) 1).diagram).iso.hom ≫
        (SplitBirth.context E).map (MorseModel.death ((0 : ℤ) + (-1))).map ≫
          (SplitDeath.targetNormalization E).hom :=
  SplitDeath.recut_naturality _

set_option maxHeartbeats 1000000 in
-- The dependent contexts expand the original vertex tensor and the four-port closure.
/-- Moving the subdivision through the physical regular port commutes with
the signed saddle and its outgoing normalization (F l.1272–1283). -/
theorem splitSaddle_moveRegularSubdivision (split : Bool)
    (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let c := VertexPiece.regularLabel hw
    let X := VertexPiece.regularFoam P k hw
    let q := normalFramingShift L p
    let D := (globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true))
    let E := (globalVertexContextWithExterior hK hdisj P k i
      (subdividedExterior hK hdisj P k i c q)).plug ((vertexPiece hK (v₀ i)).diagram P k)
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw q
    (SplitSaddle.context split D).map (MorseModel.saddle 0).map ≫
        (SplitSaddle.targetNormalization split D).hom ≫
        (FoamCat.shiftCx 1).map
          (SplitSaddle.recut split r (MorseModel.saddleDiagram true 0).diagram).iso.hom =
      (SplitSaddle.recut split r
          (MorseModel.saddleDiagram false 0).diagram).iso.hom ≫
        (SplitSaddle.context split E).map (MorseModel.saddle 0).map ≫
          (SplitSaddle.targetNormalization split E).hom :=
  SplitSaddle.recut_naturality split _

/-- Moving a subdivision through the physical outgoing regular port
commutes with both time directions of the normalized positive curl,
as chain maps (F l.1272–1283). -/
theorem positiveCurl_moveRegularSubdivision
    (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    PositiveCurl.RecutCommutes
      (moveRegularSubdivisionToExterior hK hdisj P k i hw (normalFramingShift L p)) :=
  PositiveCurl.recut_normalized _

/-- Moving a subdivision through the same physical outgoing regular
port of the stationary exterior commutes with both time directions of
the normalized negative curl as chain maps (F l.1272–1283). -/
theorem negativeCurl_moveRegularSubdivision
    (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw (normalFramingShift L p)
    NegativeCurl.recutSquare (U := NegativeCurl.diagram false) (V := NegativeCurl.diagram true)
      r (NegativeCurl.evaluator NegativeCurl.insertion) ∧
    NegativeCurl.recutSquare (U := NegativeCurl.diagram true) (V := NegativeCurl.diagram false)
      r (NegativeCurl.evaluator NegativeCurl.removal) :=
  NegativeCurl.recut_normalized _

/-- Moving a subdivision through the same physical outgoing regular
port of the stationary exterior commutes with both time directions of
the antiparallel Reidemeister II band as chain maps (F l.1272–1283). -/
theorem antiparallelBigon_moveRegularSubdivision
    (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw (normalFramingShift L p)
    AntiparallelBigon.recutSquare (U := AntiparallelBigon.diagram false)
      (V := AntiparallelBigon.diagram true)
      r (AntiparallelBigon.evaluator AntiparallelBigon.insertion) ∧
    AntiparallelBigon.recutSquare (U := AntiparallelBigon.diagram true)
      (V := AntiparallelBigon.diagram false)
      r (AntiparallelBigon.evaluator AntiparallelBigon.removal) :=
  AntiparallelBigon.recut_insertion_removal _

/-- Moving a subdivision through the same physical outgoing regular
port of the stationary exterior commutes with both time directions of
the parallel Reidemeister II band as chain maps (F l.1272–1283). -/
theorem parallelBigon_moveRegularSubdivision
    (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw (normalFramingShift L p)
    ParallelBigon.recutSquare (U := ParallelBigon.diagram false)
      (V := ParallelBigon.diagram true)
      r (ParallelBigon.evaluator ParallelBigon.insertion) ∧
    ParallelBigon.recutSquare (U := ParallelBigon.diagram true)
      (V := ParallelBigon.diagram false)
      r (ParallelBigon.evaluator ParallelBigon.removal) :=
  ParallelBigon.recut_insertion_removal _

/-- Moving a subdivision through the same physical outgoing regular
port of the stationary exterior commutes with both time directions of
the upward braid Reidemeister III band as chain maps (F l.1272–1283). -/
theorem braidReidemeisterThree_moveRegularSubdivision
    (order : BraidReidemeisterThree.DepthOrder) (left : Bool)
    (i : Fin (Nat.card (projectionVertices L p)))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) :
    let r := moveRegularSubdivisionToExterior hK hdisj P k i hw (normalFramingShift L p)
    BraidReidemeisterThree.recutSquare
      (U := (BraidReidemeisterThree.endpoint order left).diagram)
      (V := (BraidReidemeisterThree.endpoint order (!left)).diagram)
      r (BraidReidemeisterThree.evaluator (BraidReidemeisterThree.template order left)) :=
  BraidReidemeisterThree.recut_map _ order left

end SmoothSphericalCrossings

end ExoticS4.Movie

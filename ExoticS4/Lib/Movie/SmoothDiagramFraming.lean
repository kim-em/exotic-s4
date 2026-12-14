module

public import ExoticS4.Lib.Movie.SmoothGlobalDiagram
public import ExoticS4.Lib.Movie.SmoothLinkFraming
public import ExoticS4.Lib.Movie.FramedDiagramShift
public import ExoticS4.Lib.Movie.FramedWrithe
public import ExoticS4.Lib.Movie.SphericalEvaluation

/-! # Crossing incidence and normal framing of the closed projected diagram -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set TauCeti

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)

/-- The stored quantum shift contributed by the normal framing in F's convention.
The crossing complexes already include their own shifts (F l.1276–1283). -/
def normalFramingShift (L : FramedLink) (p : LinkPole L) : ℤ :=
  ∑ i, framingCorrection L p i

/-- Equip the actual projection with its positive component parameters, physical crossing
sheets and transported normal-framing degree (F l.1272–1283). -/
def globalFramedDiagram : FramedDiagram P k MorseModel.closedBoundary :=
  let e := globalCrossingEquiv hK hdisj P k (normalFramingShift L p)
  { diagram := globalDiagram hK hdisj P k (normalFramingShift L p)
    decoration :=
      { components := SphericalLinkCircles.count L
        boundaryComponent := Sum.elim Empty.elim Empty.elim
        boundary_shape := fun _ => Or.inl (fun x => nomatch x)
        overComponent := fun i => (overSheet (e i)).1
        underComponent := fun i => (underSheet (e i)).1
        correction := framingCorrection L p } }

/-- The actual normal phase on the same projected components gives the stored correction
(F l.1276–1282). -/
theorem globalFramedDiagram_correction (i : Fin (SphericalLinkCircles.count L)) :
    (globalFramedDiagram hK hdisj P k).decoration.correction i =
      -(blackboardPhase L p i).circleDegree :=
  framingCorrection_eq_blackboardDegree L p i

open Classical in
/-- The self-writhe of the assembled expression sums the signs of precisely the physical
mirrored self-crossings of the specified component (F l.1273–1282). -/
theorem globalFramedDiagram_selfWrithe (i : Fin (SphericalLinkCircles.count L)) :
    letI := Fintype.ofFinite (Crossing L p)
    (globalFramedDiagram hK hdisj P k).decoration.selfWrithe i =
      ∑ c : Crossing L p, if (overSheet c).1 = i ∧ (underSheet c).1 = i then
        (mirroredSign c).value else 0 := by
  let _ := Fintype.ofFinite (Crossing L p)
  apply Fintype.sum_equiv (globalCrossingEquiv hK hdisj P k (normalFramingShift L p))
  intro j
  simp only [DiagramDecoration.crossingContribution, globalFramedDiagram,
    globalDiagram_crossingSign]

open Classical in
/-- The full writhe of the closed framed diagram includes every physical crossing and
each component's transported normal correction (F l.1273–1283). -/
theorem globalFramedDiagram_totalWrithe :
    letI := Fintype.ofFinite (Crossing L p)
    (globalFramedDiagram hK hdisj P k).totalWrithe =
      (∑ c : Crossing L p, (mirroredSign c).value) + normalFramingShift L p := by
  let _ := Fintype.ofFinite (Crossing L p)
  apply congrArg (· + normalFramingShift L p)
  apply Fintype.sum_equiv (globalCrossingEquiv hK hdisj P k (normalFramingShift L p))
  exact fun j => congrArg CrossingSign.value (globalDiagram_crossingSign hK hdisj P k j)

/-- The normal correction shifts every term in the framed complex by its prescribed
integer in the stored grading (F l.1276–1283). -/
theorem globalFramedDiagram_term_shift [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (i : (globalDiagram hK hdisj P k 0).complex.X.ι) :
    ((globalFramedDiagram hK hdisj P k).diagram.complex.X.X i).shift =
      ((globalDiagram hK hdisj P k 0).complex.X.X i).shift + normalFramingShift L p :=
  globalDiagram_term_shift hK hdisj P k (normalFramingShift L p) i

/-- The sum of the normal framing corrections on the exterior gives exactly the
common quantum shift of the closed complex (F l.1276–1283). -/
def globalFramedDiagramShiftIso [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    (globalFramedDiagram hK hdisj P k).diagram.complex ≅
      (Gl2.Tangle.FoamCat.shiftCx (normalFramingShift L p)).obj
        (globalDiagram hK hdisj P k 0).complex :=
  Gl2.Tangle.Diagram.composeFlatShiftIso (physicalGluing hK hdisj) Function.Embedding.ofIsEmpty
    (indexedTensor (fun v => (vertexPiece hK v).diagram P k)) (exteriorObject P k)
    (normalFramingShift L p)

/-- A realization using the whole smooth projection with its physical seams
and transported normal framing (F l.1189–1196, 1272–1283). -/
def realizesGlobalDiagram : SphericalLinkRealization P k MorseModel.closedBoundary :=
  fun L p D => (L = FramedLink.empty ∧ D = MorseModel.emptyDiagram 0) ∨
    ∃ (K : projectionVertices L p → Set (ℝ × ℝ))
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w))),
        D = globalFramedDiagram hK hdisj P k

open Classical in
/-- Use the vacuum for the empty link and the simultaneous disjoint squares for every other link
(F l.1272–1275, 1287–1298). -/
def referenceDiagram (L : FramedLink) (p : LinkPole L) :
    FramedDiagram P k MorseModel.closedBoundary :=
  if L = FramedLink.empty then MorseModel.emptyDiagram 0 else
    let h := (exists_disjoint_vertex_squares L p).choose_spec
    globalFramedDiagram h.1 h.2 P k

/-- Every link at its specified pole admits the closed realization above
(F l.1272–1283). -/
theorem referenceDiagram_represents (L : FramedLink) (p : LinkPole L) :
    realizesGlobalDiagram P k L p (referenceDiagram P k L p) := by
  by_cases hv : L = FramedLink.empty
  · exact Or.inl ⟨hv, by simp only [referenceDiagram, hv, ite_true]⟩
  · let h := exists_disjoint_vertex_squares L p
    exact Or.inr ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by
      simp only [referenceDiagram, hv, ite_false]⟩

/-- The reference diagram for the empty link computes the literal vacuum complex
(F l.1287–1298). -/
theorem referenceDiagram_empty_complex [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (p : LinkPole FramedLink.empty) :
    (referenceDiagram P k FramedLink.empty p).diagram.complex =
      Gl2.Tangle.Diagram.vacuum := by
  simp only [referenceDiagram, ite_true, Gl2.Tangle.Diagram.vacuum]
  rfl

end ExoticS4.Movie.SmoothSphericalCrossings

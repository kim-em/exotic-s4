module

public import ExoticS4.Lib.Movie.SmoothCollaredCrossing
public import ExoticS4.Lib.Movie.SmoothRegularExterior

/-! # Local diagram pieces in the simultaneous vertex squares -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti

variable {L : FramedLink} {p : LinkPole L}

/-- Witnesses of the already proved vertex-square alternatives, retaining
the original square and its full-link trace (F l.1189–1195, 1272–1275). -/
inductive VertexPiece (v : projectionVertices L p) (K : Set (ℝ × ℝ))
  | regular (δ : ℝ) (hδ : 0 < δ)
      (hx : IsRegularArcPoint L p (vertexRepresentative L p v).val)
      (ht : Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ ⊆
        (arcCoordinates L p (vertexRepresentative L p v).val).target)
      (hKv : K = arcParametrization L p (vertexRepresentative L p v).val ''
        Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ)
      (htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ,
        arcParametrization L p (vertexRepresentative L p v).val u ∈
          range (projectedPoint L p) ↔ u.2 = 0) : VertexPiece v K
  | crossing (c : Crossing L p) (δ : ℝ)
      (hc : projectedPoint L p (overSheet c) = v.val) (hδ : 0 < δ)
      (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
      (hKv : K = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
      (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
        crossingParametrization c u ∈ range (projectedPoint L p) ↔
          u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2) : VertexPiece v K

namespace VertexPiece

open Classical in
/-- Choose witnesses from `IsVertexSquare`; no geometric existence
hypothesis is added (F l.1189–1195, 1272–1275). -/
def ofSquare {v : projectionVertices L p} {K : Set (ℝ × ℝ)}
    (h : IsVertexSquare L p v K) : VertexPiece v K :=
  if hr : ∃ δ : ℝ, 0 < δ ∧ IsRegularArcPoint L p (vertexRepresentative L p v).val ∧
      Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ ⊆
        (arcCoordinates L p (vertexRepresentative L p v).val).target ∧
      K = arcParametrization L p (vertexRepresentative L p v).val ''
        Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ ∧
      ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ,
        arcParametrization L p (vertexRepresentative L p v).val u ∈
          range (projectedPoint L p) ↔ u.2 = 0 then
    let H := hr.choose_spec
    .regular hr.choose H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
  else
    let H := (h.resolve_left hr).choose_spec
    let J := H.choose_spec
    .crossing (h.resolve_left hr).choose H.choose J.1 J.2.1 J.2.2.1 J.2.2.2.1 J.2.2.2.2

variable {v : projectionVertices L p} {S : Set (ℝ × ℝ)}

/-- Half the cut boundary labels of the actual local piece
(F l.1189–1195, 1272–1282). -/
def Boundary : VertexPiece v S → Type
  | .regular .. => Fin 1
  | .crossing .. => Fin 2

/-- The previously constructed leaf, with its original sign and smoothing
(F l.1189–1195, 1281–1282). -/
def diagram {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (s : VertexPiece v S) : Gl2.Tangle.Diagram P k s.Boundary :=
  match s with
  | .regular .. => regularPieceDiagram P k
  | .crossing c _ _ hδ _ _ htrace =>
      crossingDiagram P k c (clockwiseCrossingSectorParity c hδ htrace)

variable {K : projectionVertices L p → Set (ℝ × ℝ)}

/-- The two regular labels use the actual winding parity to select the
outgoing and incoming physical ports (F l.1189–1195, 1272–1275). -/
def regularPortSide (f : Bool) : Fin 1 ⊕ Fin 1 → Bool := Sum.elim (fun _ => f) (fun _ => !f)

/-- Local labels as original physical ports of the simultaneous square
family (F l.1189–1195, 1272–1275). -/
def port (s : VertexPiece v (K v)) : s.Boundary ⊕ s.Boundary → squarePorts L p K :=
  match s with
  | .regular _ hδ _ ht hKv htrace => fun i =>
      regularSquarePort (vertexRepresentative L p v).val hδ ht hKv
        (regularPortSide (regularCheckerboardForward _ hδ htrace) i)
  | .crossing c _ _ hδ ht hKv htrace =>
      crossingSquarePort c hδ ht hKv (clockwiseCrossingSectorParity c hδ htrace)

/-- Both labels belong to the frontier of their own original square
(F l.1189–1195, 1272–1275). -/
theorem port_mem_frontier (s : VertexPiece v (K v)) (i : s.Boundary ⊕ s.Boundary) :
    (s.port i).val ∈ frontier (K v) :=
  match s, i with
  | .regular _ hδ _ ht hKv htrace, i =>
      let x := (vertexRepresentative L p v).val
      let b := regularPortSide (regularCheckerboardForward x hδ htrace) i
      show arcParametrization L p x (arcSquarePort x _ b) ∈ frontier (K v) from
        hKv.symm ▸ ((frontier_arc_square L p x hδ ht).symm ▸
          (show arcParametrization L p x (arcSquarePort x _ b) ∈
            arcParametrization L p x '' Metric.sphere (arcParameter L x) _ from
            ⟨_, ((square_boundary_axes (arcParameter L x) hδ _).mpr
              ⟨if b then 0 else 2, (arcSquarePort_eq_squarePort x _ b).symm⟩).1, rfl⟩))
  | .crossing c _ _ hδ ht hKv htrace, i =>
      show crossingMarkedPort c (clockwiseCrossingSectorParity c hδ htrace) _ i ∈
        frontier (K v) from
        hKv.symm ▸ clockwiseCrossingSide_mem_frontier c hδ ht _
          (by simpa only [abs_zero] using hδ.le)

/-- The regular outgoing and incoming labels select different sides
(F l.1189–1195, 1272–1275). -/
theorem regularPortSide_injective : ∀ f, Injective (regularPortSide f) := by decide

/-- The original regular physical ports are distinct (F l.1189–1195, 1272–1275). -/
theorem regularSquarePort_injective (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (hKv : K v = arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ) :
    Injective (regularSquarePort x hδ ht hKv) :=
  let r (b : Bool) : Metric.closedBall (arcParameter L x) δ :=
    ⟨arcSquarePort x δ b, Metric.sphere_subset_closedBall
      (((square_boundary_axes _ hδ _).mpr
        ⟨if b then 0 else 2, (arcSquarePort_eq_squarePort x δ b).symm⟩).1)⟩
  have hi : Injective (fun b : Bool => (if b then 0 else 2 : Fin 4)) := by decide
  fun a b hab =>
    have hr : r a = r b := (isClosedEmbedding_arc_square L p x ht).injective
      (congrArg Subtype.val hab)
    hi (squarePort_injective _ hδ ((arcSquarePort_eq_squarePort x δ a).symm.trans
      ((congrArg Subtype.val hr).trans (arcSquarePort_eq_squarePort x δ b))))

/-- Every local label is a distinct physical port of that same square
(F l.1189–1195, 1272–1275). -/
theorem port_injective (s : VertexPiece v (K v)) : Injective s.port :=
  match s with
  | .regular _ hδ _ ht hKv _ =>
      (regularSquarePort_injective _ hδ ht hKv).comp (regularPortSide_injective _)
  | .crossing c _ _ hδ ht hKv _ => crossingSquarePort_injective c hδ ht hKv _

/-- All two regular ends are retained by the checkerboard labelling
(F l.1189–1195, 1272–1275). -/
def regularPortSideEquiv (f : Bool) : Fin 1 ⊕ Fin 1 ≃ Bool :=
  have h : ∀ b, Bijective (regularPortSide b) := by decide
  Equiv.ofBijective (regularPortSide f) (h f)

/-- The marked crossing port is the original coordinate port indexed
by the previously proved marked order (F l.1189–1195, 1272–1275). -/
theorem crossingMarkedPort_eq_coordinate (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (δ : ℝ) (i : Fin 2 ⊕ Fin 2) :
    crossingMarkedPort c color δ i =
      crossingParametrization c (squarePort (crossingParameter c) δ
        (crossingCoordinatePorts c color i)) := by
  simpa only [crossingMarkedPort, crossingCoordinatePorts_eq] using
    clockwiseCrossingSide_zero c δ (markedSquareOrder color (fourBoundaryOrder i))

/-- The local labels cover precisely all original ports of their square
(F l.1189–1195, 1272–1275). -/
theorem exists_port (s : VertexPiece v (K v)) {y : ℝ × ℝ}
    (hy : y ∈ frontier (K v) ∩ range (projectedPoint L p)) :
    ∃ i, (s.port i).val = y :=
  match s with
  | .regular δ hδ _ ht hKv htrace =>
      let x := (vertexRepresentative L p v).val
      let e := regularPortSideEquiv (regularCheckerboardForward x hδ htrace)
      have heq := (congrArg (fun U => frontier U ∩ range (projectedPoint L p)) hKv).trans
        (frontier_arc_square_trace L p x hδ ht htrace)
      have H : y = arcParametrization L p x (squarePort (arcParameter L x) δ 0) ∨
          y = arcParametrization L p x (squarePort (arcParameter L x) δ 2) :=
        mem_insert_iff.mp (show y ∈
          {arcParametrization L p x (squarePort (arcParameter L x) δ 0),
           arcParametrization L p x (squarePort (arcParameter L x) δ 2)} from heq ▸ hy)
      have ep (b : Bool) : arcParametrization L p x
          (arcSquarePort x δ (regularPortSide _ (e.symm b))) =
          arcParametrization L p x (arcSquarePort x δ b) :=
        congrArg (fun r => arcParametrization L p x (arcSquarePort x δ r))
          (e.apply_symm_apply b)
      H.elim
        (fun h => ⟨e.symm true, (ep true).trans
          ((congrArg (arcParametrization L p x) (arcSquarePort_eq_squarePort x δ true)).trans
            h.symm)⟩)
        (fun h => ⟨e.symm false, (ep false).trans
          ((congrArg (arcParametrization L p x) (arcSquarePort_eq_squarePort x δ false)).trans
            h.symm)⟩)
  | .crossing c δ _ hδ ht hKv htrace =>
      let color := clockwiseCrossingSectorParity c hδ htrace
      let e := crossingCoordinatePorts c color
      have heq := (congrArg (fun U => frontier U ∩ range (projectedPoint L p)) hKv).trans
        (frontier_crossing_square_trace L p c hδ ht htrace)
      (show y ∈ range (crossingParametrization c ∘ squarePort (crossingParameter c) δ) from
        heq ▸ hy).elim fun j hj => ⟨e.symm j,
          (crossingMarkedPort_eq_coordinate c color δ (e.symm j)).trans
            ((congrArg (fun i => crossingParametrization c (squarePort (crossingParameter c) δ i))
              (e.apply_symm_apply j)).trans hj)⟩

/-- The whole unsmoothed trace in a square, using the regular arc or the two branches
through the physical crossing (F l.1272–1275). -/
def projectedTrace : VertexPiece v S → Set (ℝ × ℝ)
  | .regular δ .. => range (fun t : unitInterval =>
      regularPieceArc (p := p) (vertexRepresentative L p v).val δ t)
  | .crossing c δ .. => crossingParametrization c ''
      (Metric.closedBall (crossingParameter c) δ ∩
        {u | u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2})

/-- The local trace includes every point of the original projection in the closed square
(F l.1272–1275). -/
theorem projectedTrace_eq (s : VertexPiece v S) :
    s.projectedTrace = S ∩ range (projectedPoint L p) := by
  cases s with
  | regular δ hδ hx ht hKv htrace =>
    exact (range_regularPieceArc (vertexRepresentative L p v).val hδ htrace).trans
      (congrArg (fun U => U ∩ range (projectedPoint L p)) hKv.symm)
  | crossing c δ hc hδ ht hKv htrace =>
    change crossingParametrization c '' (Metric.closedBall (crossingParameter c) δ ∩
      {u | u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2}) = _
    rw [hKv]
    exact Subset.antisymm
      (fun _ ⟨u, ⟨hu, ha⟩, he⟩ => he ▸ ⟨⟨u, hu, rfl⟩, (htrace u hu).mpr ha⟩)
      (fun _ ⟨⟨u, hu, he⟩, hy⟩ => ⟨u, ⟨hu, (htrace u hu).mp (he.symm ▸ hy)⟩, he⟩)

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- Return the higher and lower sheets of the unique crossing of a crossing leaf
(F l.1272–1283). -/
def physicalCrossing (s : VertexPiece v S) (i : Fin (s.diagram P k).crossings) : Crossing L p :=
  match s, i with
  | .regular .., i => Fin.elim0 i
  | .crossing c .., _ => c

/-- The crossing leaf lies at the original projected vertex (F l.1272–1275). -/
theorem physicalCrossing_projects (s : VertexPiece v S) (i : Fin (s.diagram P k).crossings) :
    projectedPoint L p (overSheet (s.physicalCrossing i)) = v.val :=
  match s, i with
  | .regular .., i => Fin.elim0 i
  | .crossing _ _ hc .., _ => hc

/-- A square contributes at most one crossing leaf (F l.1272–1275). -/
theorem crossingIndex_subsingleton (s : VertexPiece v S) :
    Subsingleton (Fin (s.diagram P k).crossings) := by
  cases s with
  | regular => exact inferInstanceAs (Subsingleton (Fin 0))
  | crossing c δ hc hδ ht hKv htrace =>
    exact (congrArg (fun n => Subsingleton (Fin n))
      (crossingDiagram_crossings P k c (clockwiseCrossingSectorParity c hδ htrace))).mpr
      (inferInstanceAs (Subsingleton (Fin 1)))

/-- The sign at the leaf is the mirrored sign of its physical crossing (F l.1273–1282). -/
theorem crossingSign_eq_mirroredSign (s : VertexPiece v S) (i : Fin (s.diagram P k).crossings) :
    Diagram.crossingSign (s.diagram P k) i = mirroredSign (s.physicalCrossing i) :=
  match s, i with
  | .regular .., i => Fin.elim0 i
  | .crossing c _ _ hδ _ _ htrace, i =>
      crossingDiagram_crossingSign P k c (clockwiseCrossingSectorParity c hδ htrace) i

end VertexPiece

end ExoticS4.Movie.SmoothSphericalCrossings

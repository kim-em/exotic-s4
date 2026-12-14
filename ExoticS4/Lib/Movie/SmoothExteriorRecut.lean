/- A subdivision at an actual regular-square attachment (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothGlobalDiagram
public import ExoticS4.Lib.Movie.FramedDiagramShift

/-! # Moving a subdivision across an actual square port -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set Gl2.Tangle

variable {L : FramedLink} {p : LinkPole L}
  {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)

local notation "A" => ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)
local notation "Verts" => projectionVertices L p
local notation "v₀" => Equiv.symm (Finite.equivFin Verts)
local notation "BoundaryAt" => fun i : Fin (Nat.card Verts) => VertexPiece.Boundary (vertexPiece hK (v₀ i))

namespace ExteriorArc

variable {hK hdisj}

/-- The angle of the actual incoming checkerboard port, in the positive component
parameter of the exterior interval (F l.1195–1196, 1272–1275). -/
def incomingAngle (a : A) : ℝ :=
  if a.checkerboardForward then a.interval.lower else a.interval.upper

/-- The incoming angle is an endpoint of the closed exterior interval
(F l.1195–1196, 1272–1275). -/
theorem incomingAngle_mem (a : A) : a.incomingAngle ∈ Icc a.interval.lower a.interval.upper := by
  unfold incomingAngle
  split
  · exact left_mem_Icc.mpr a.interval.lower_lt_upper.le
  · exact right_mem_Icc.mpr a.interval.lower_lt_upper.le

/-- The same exact planar endpoint is used by the physical port equivalence
(F l.1195–1196, 1272–1275). -/
theorem incomingAngle_point (a : A) :
    angularProjection L p a.component a.incomingAngle = (exteriorWebPort (a, false)).val := by
  cases h : a.checkerboardForward <;>
    simp only [incomingAngle, h, exteriorWebPort, checkerboardExteriorPortEquiv, Equiv.trans_apply,
      Equiv.prodCongrRight_apply, checkerboardEndOrder, Bool.false_eq_true, ↓reduceIte] <;> rfl

end ExteriorArc

/-- The two incident intervals use the same original circle parameter at a regular port,
with the same continuation on both sides. In particular the original normal framing can
be restricted using either parametrization (F l.1195–1196, 1272–1279). -/
theorem exteriorSubdivision_source (i : Fin (Nat.card Verts)) (c : BoundaryAt i)
    (x : Parameter L) (δ : ℝ) (right : Bool)
    (hport : ((vertexPiece hK (v₀ i)).port (.inl c)).val =
      arcParametrization L p x (arcSquarePort x δ right)) (s : ℝ) :
    let a := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩
    (⟨x.1, Circle.exp ((arcSquarePort x δ right).1 + s)⟩ : Parameter L) =
      ⟨a.component, Circle.exp (a.incomingAngle + s)⟩ := by
  let a := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩
  have he := congrArg Subtype.val (vertexExteriorArcEquiv_port hK hdisj false ⟨v₀ i, c⟩)
  have ha := a.arcSquareSource_eq_of_attachment a.incomingAngle_mem x δ right
    (a.incomingAngle_point.trans (he.trans hport))
  simpa only [Circle.exp_add] using
    congrArg (fun z : Parameter L => (⟨z.1, z.2 * Circle.exp s⟩ : Parameter L)) ha

section RegularSquare

variable {v : projectionVertices L p} {δ : ℝ} {hδ : 0 < δ}
  {hx : IsRegularArcPoint L p (vertexRepresentative L p v).val}
  {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ ⊆
    (arcCoordinates L p (vertexRepresentative L p v).val).target}
  {hKv : K v = arcParametrization L p (vertexRepresentative L p v).val ''
    Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ}
  {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ,
    arcParametrization L p (vertexRepresentative L p v).val u ∈ range (projectedPoint L p) ↔
      u.2 = 0}


/-- The single outgoing strand label of an actual regular vertex square
(F l.1195–1196, 1272–1275). -/
def VertexPiece.regularLabel {w : VertexPiece v (K v)} (hw : w = VertexPiece.regular δ hδ hx ht hKv htrace) : w.Boundary :=
  cast (congrArg VertexPiece.Boundary hw).symm (0 : Fin 1)

/-- The outgoing regular label lands at the port given by the original winding colours
(F l.1195–1196, 1272–1275). -/
theorem VertexPiece.regularLabel_port {w : VertexPiece v (K v)} (hw : w = VertexPiece.regular δ hδ hx ht hKv htrace) :
    w.port (.inl (VertexPiece.regularLabel hw)) =
      regularSquarePort (vertexRepresentative L p v).val hδ ht hKv
        (regularCheckerboardForward (vertexRepresentative L p v).val hδ htrace) := by
  subst w
  rfl

/-- At the selected regular square the two subdivisions use one continuation of the
original link. The equality holds in the source, before projection or forgetting the
framing (F l.1195–1196, 1272–1279). -/
theorem regularSubdivision_source (i : Fin (Nat.card Verts))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) (s : ℝ) :
    let x := (vertexRepresentative L p (v₀ i)).val
    let right := regularCheckerboardForward x hδ htrace
    let a := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, VertexPiece.regularLabel hw⟩
    (⟨x.1, Circle.exp ((arcSquarePort x δ right).1 + s)⟩ : Parameter L) =
      ⟨a.component, Circle.exp (a.incomingAngle + s)⟩ :=
  exteriorSubdivision_source hK hdisj i (VertexPiece.regularLabel hw) _ δ _
    (congrArg Subtype.val (VertexPiece.regularLabel_port hw)) s

end RegularSquare

/-- The same context as `globalVertexContext`, using an exterior web with the original
physical boundary labels (F l.1195–1196, 1274–1275). -/
def globalVertexContextWithExterior (i : Fin (Nat.card Verts)) (X : FoamCat P k A) :
    DiagramContext P k (BoundaryAt i) Empty :=
  .close Function.Embedding.ofIsEmpty
    (.reglue (physicalGluing hK hdisj)
      (.left (indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i) (.flat X)))

/-- The context with the original exterior specializes to the existing global context
(F l.1274–1283). -/
theorem globalVertexContextWithExterior_original (i : Fin (Nat.card Verts)) (q : ℤ) :
    globalVertexContextWithExterior hK hdisj P k i { exteriorObject P k with shift := q } =
      globalVertexContext hK hdisj P k i q := rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Inserting the finite subdivision cylinder in a flat leaf (F l.1272–1275). -/
def flatRecut {B : Type} {X Y : FoamCat P k B} (r : FoamCat.WebRecut X Y) :
    MovieTool.Recut (.flat X) (.flat Y) := .cube (.single r 0)

/-- Insert an uncut arc into the exterior interval attached to the outgoing end of the
selected local strand. The original incoming exterior port keeps its label
(F l.1195–1196, 1272–1275). -/
def subdividedExterior (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ) : FoamCat P k A :=
  ({ exteriorObject P k with shift := q } : FoamCat P k A).cutStrand
    (vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩) false

/-- The cylinder from the original global expression with a local insertion to the expression
subdivided at the adjacent exterior interval (F l.1272–1283). -/
def exteriorSubdivision (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ) (D : Diagram P k (BoundaryAt i)) :
    MovieTool.Recut ((globalVertexContext hK hdisj P k i q).plug D)
      ((globalVertexContextWithExterior hK hdisj P k i
        (subdividedExterior hK hdisj P k i c q)).plug D) :=
  let H := indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i
  let J : DiagramContext P k A Empty :=
    .close Function.Embedding.ofIsEmpty (.reglue (physicalGluing hK hdisj)
      (.right (H.plug D) .hole))
  .inContext J (flatRecut P k (({ exteriorObject P k with shift := q } : FoamCat P k A).cutRecut
    (vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩) false))

/-- Move one subdivision from the outgoing end of a flat local strand to the attached
exterior interval. Both cylinders are computed by subdividing the same unrefined
closed diagram (F l.1195–1196, 1272–1283). -/
def moveSubdivisionToExterior (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i)) (c : BoundaryAt i) (q : ℤ) :
    MovieTool.Recut ((globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true)))
      ((globalVertexContextWithExterior hK hdisj P k i
        (subdividedExterior hK hdisj P k i c q)).plug (.flat X)) :=
  (MovieTool.Recut.inContext (globalVertexContext hK hdisj P k i q)
    (flatRecut P k (X.cutRecut c true))).reverse.then
      (exteriorSubdivision hK hdisj P k i c q (.flat X))

set_option maxHeartbeats 800000 in
-- The disjoint interchange unfolds the tensor, regluing and closure contexts.
/-- Moving the cut in the exterior commutes with a local map inserted in the actual
vertex square. This includes an inserted Morse map and uses the signed differential
on the full closed diagram (F l.1272–1283). -/
theorem exteriorSubdivision_naturality (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    {D E : Diagram P k (BoundaryAt i)} (f : D.complex ⟶ E.complex) :
    (globalVertexContext hK hdisj P k i q).map f ≫
        (exteriorSubdivision hK hdisj P k i c q E).iso.hom =
      (exteriorSubdivision hK hdisj P k i c q D).iso.hom ≫
        (globalVertexContextWithExterior hK hdisj P k i
          (subdividedExterior hK hdisj P k i c q)).map f := by
  let H := indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i
  let O : FoamCat P k A := { exteriorObject P k with shift := q }
  let r := flatRecut P k (O.cutRecut (vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩) false)
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (physicalGluing hK hdisj)) ⋙
    Cx.map (FoamCat.reindex (P := P) (k := k) (Function.Embedding.ofIsEmpty : Empty ↪ _))
  have h := congrArg F.map (DiagramContext.disjoint_naturality (X := H.plug D) (Y := H.plug E)
    (U := .flat O) (V := .flat (subdividedExterior hK hdisj P k i c q)) (H.map f) r.iso.hom)
  let U := Diagram.flat O
  let W := Diagram.flat (subdividedExterior hK hdisj P k i c q)
  let u := (DiagramContext.left .hole U).map (X := H.plug D) (Y := H.plug E) (H.map f)
  let w := (DiagramContext.left .hole W).map (X := H.plug D) (Y := H.plug E) (H.map f)
  let rD := (DiagramContext.right (H.plug D) .hole).map (X := U) (Y := W) r.iso.hom
  let rE := (DiagramContext.right (H.plug E) .hole).map (X := U) (Y := W) r.iso.hom
  exact (F.map_comp u rE).symm.trans (h.trans (F.map_comp rD w))

end ExoticS4.Movie.SmoothSphericalCrossings

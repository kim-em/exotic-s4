/- A subdivision at an actual regular-square attachment (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramTensorSwap
public import ExoticS4.Lib.Movie.FiniteDiagramReordering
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
local notation "BoundaryAt" => fun i : Fin (Nat.card Verts) =>
  VertexPiece.Boundary (vertexPiece hK (v₀ i))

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
def VertexPiece.regularLabel {w : VertexPiece v (K v)}
    (hw : w = VertexPiece.regular δ hδ hx ht hKv htrace) : w.Boundary :=
  cast (congrArg VertexPiece.Boundary hw).symm (0 : Fin 1)

/-- The outgoing regular label lands at the port given by the original winding colours
(F l.1195–1196, 1272–1275). -/
theorem VertexPiece.regularLabel_port {w : VertexPiece v (K v)}
    (hw : w = VertexPiece.regular δ hδ hx ht hKv htrace) :
    w.port (.inl (VertexPiece.regularLabel hw)) =
      regularSquarePort (vertexRepresentative L p v).val hδ ht hKv
        (regularCheckerboardForward (vertexRepresentative L p v).val hδ htrace) := by
  subst w
  rfl


/-- The original flat web of the selected regular square (F l.1272–1275). -/
def VertexPiece.regularFoam {w : VertexPiece v (K v)}
    (hw : w = VertexPiece.regular δ hδ hx ht hKv htrace) : FoamCat P k w.Boundary :=
  cast (congrArg (fun s => FoamCat P k (VertexPiece.Boundary s)) hw).symm (regularPieceObject P k)

/-- The flat web gives the exact diagram leaf of the selected regular square
(F l.1272–1275). -/
theorem VertexPiece.regularFoam_diagram {w : VertexPiece v (K v)}
    (hw : w = VertexPiece.regular δ hδ hx ht hKv htrace) :
    w.diagram P k = .flat (VertexPiece.regularFoam P k hw) := by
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

/-- A sufficiently small angular displacement in either direction from the shared port
places the two possible subdivisions strictly inside the regular square and the original
exterior interval, respectively (F l.1195–1196, 1272–1279). -/
theorem regularSubdivision_positions (i : Fin (Nat.card Verts))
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
    let x := (vertexRepresentative L p (v₀ i)).val
    let right := regularCheckerboardForward x hδ htrace
    let a := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, VertexPiece.regularLabel hw⟩
    ∀ ε ∈ Ioo 0 (min (2 * δ) (a.interval.upper - a.interval.lower)),
      let d := if right then ε else -ε
      (arcSquarePort x δ right).1 - d ∈ Ioo (Complex.arg x.2 - δ) (Complex.arg x.2 + δ) ∧
        a.incomingAngle + d ∈ Ioo a.interval.lower a.interval.upper := by
  intro x right a ε hε
  have he := congrArg Subtype.val (vertexExteriorArcEquiv_port hK hdisj false
    ⟨v₀ i, VertexPiece.regularLabel hw⟩)
  have hp := congrArg Subtype.val (VertexPiece.regularLabel_port hw)
  have hf : a.checkerboardForward = right :=
    a.checkerboardForward_at_regular a.incomingAngle_mem x hδ ht htrace right
      (a.incomingAngle_point.trans (he.trans hp))
  have hlocal := hε.2.trans_le (min_le_left _ _)
  have hexterior := hε.2.trans_le (min_le_right _ _)
  have hpos := hε.1
  rcases hr : right with _ | _ <;>
    simp only [hr, Bool.false_eq_true, ↓reduceIte, arcSquarePort, ExteriorArc.incomingAngle, hf,
      mem_Ioo] <;> constructor <;> constructor <;> linarith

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

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
open Classical in
/-- Subdivision changes only the arc incident to the incoming port at the selected
attachment. Every old boundary label still has its original polarity and pairing
(F l.1195–1196, 1272–1275). -/
theorem subdividedExterior_ports (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    (b : A) :
    let a := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩
    let W := (subdividedExterior hK hdisj P k i c q).web
    W.out b = some b ∧ W.next (W.out b) = (if b = a then none else some b) ∧
      W.next none = some a := by
  classical
  let a := vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩
  let W : Web A A := exteriorWeb
  change (W.cutStrand a false).out b = some b ∧
    (W.cutStrand a false).next ((W.cutStrand a false).out b) =
      (if b = a then none else some b) ∧ (W.cutStrand a false).next none = some a
  refine ⟨rfl, ?_, W.cutStrand_next_none a false⟩
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl]
    exact W.cutStrand_next_out a false
  · rw [ite_eq_right h]
    exact W.cutStrand_next_of_ne a false h

/-- The cylinder from the original global expression with a local insertion to the expression
subdivided at the adjacent exterior interval (F l.1272–1283). -/
def exteriorSubdivision (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    (D : Diagram P k (BoundaryAt i)) :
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
def moveSubdivisionToExterior (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i))
    (c : BoundaryAt i) (q : ℤ) :
    MovieTool.Recut ((globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true)))
      ((globalVertexContextWithExterior hK hdisj P k i
        (subdividedExterior hK hdisj P k i c q)).plug (.flat X)) :=
  (MovieTool.Recut.inContext (globalVertexContext hK hdisj P k i q)
    (flatRecut P k (X.cutRecut c true))).reverse.then
      (exteriorSubdivision hK hdisj P k i c q (.flat X))

/-- The recut across the selected regular-square port starts at the subdivision of
its actual flat leaf and ends at the original leaf with its adjacent exterior interval
subdivided (F l.1195–1196, 1272–1283). -/
def moveRegularSubdivisionToExterior (i : Fin (Nat.card Verts))
    {δ : ℝ} {hδ : 0 < δ}
    {hx : IsRegularArcPoint L p (vertexRepresentative L p (v₀ i)).val}
    {ht : Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p (v₀ i)).val).target}
    {hKv : K (v₀ i) = arcParametrization L p (vertexRepresentative L p (v₀ i)).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ}
    {htrace : ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p (v₀ i)).val) δ,
      arcParametrization L p (vertexRepresentative L p (v₀ i)).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0}
    (hw : vertexPiece hK (v₀ i) = VertexPiece.regular δ hδ hx ht hKv htrace) (q : ℤ) :
    let c := VertexPiece.regularLabel hw
    let X := VertexPiece.regularFoam P k hw
    MovieTool.Recut ((globalVertexContext hK hdisj P k i q).plug (.flat (X.cutStrand c true)))
      ((globalVertexContextWithExterior hK hdisj P k i
        (subdividedExterior hK hdisj P k i c q)).plug ((vertexPiece hK (v₀ i)).diagram P k)) := by
  simpa only [VertexPiece.regularFoam_diagram P k hw] using
    moveSubdivisionToExterior hK hdisj P k i (VertexPiece.regularFoam P k hw)
      (VertexPiece.regularLabel hw) q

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

/-- The actual local birth matrix has the same two closed composites with the exterior
subdivision cylinder. The circle carries the stored shift `-1` of the birth
(F l.1274–1279). -/
theorem exteriorSubdivision_birth (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    (X : FoamCat P k (BoundaryAt i)) :
    (globalVertexContext hK hdisj P k i q).map (Morse.birth X).map ≫
        (exteriorSubdivision hK hdisj P k i c q (.flat (X.withCircle (-1)))).iso.hom =
      (exteriorSubdivision hK hdisj P k i c q (.flat X)).iso.hom ≫
        (globalVertexContextWithExterior hK hdisj P k i
          (subdividedExterior hK hdisj P k i c q)).map (Morse.birth X).map :=
  exteriorSubdivision_naturality hK hdisj P k i c q (Morse.birth X).map

/-- The exterior subdivision commutes with the evaluation of a local framed word
for every additional-event evaluator (F l.582–605, 1272–1283). -/
theorem exteriorSubdivision_framedMovie (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary (BoundaryAt i)}
    {D E : FramedDiagram P k B} (m : FramedMovie T D E)
    (eventMap : ∀ {C : Type} {U W : Diagram P k C}, TemplateEvent T U W →
      (U.complex ⟶ W.complex)) :
    (globalVertexContext hK hdisj P k i q).map (m.rawMap eventMap) ≫
        (exteriorSubdivision hK hdisj P k i c q E.diagram).iso.hom =
      (exteriorSubdivision hK hdisj P k i c q D.diagram).iso.hom ≫
        (globalVertexContextWithExterior hK hdisj P k i
          (subdividedExterior hK hdisj P k i c q)).map (m.rawMap eventMap) :=
  exteriorSubdivision_naturality hK hdisj P k i c q (m.rawMap eventMap)

/-- Reorder the finite set of vertex pieces after plugging any local diagram. Both
orders use the original exterior and the same physical port bijection; the chain
isomorphism uses the inversion sign at each resolution (F l.1195–1196, 1274–1283). -/
def globalVertexContextReordering (i : Fin (Nat.card Verts))
    (X : FoamCat P k A) (D : Diagram P k (BoundaryAt i)) (e : Fin (Nat.card Verts) ≃ Verts) :
    ((globalVertexContextWithExterior hK hdisj P k i X).plug D).Reordering
      (.compose (physicalGluing hK hdisj) Function.Embedding.ofIsEmpty
        (tensorInOrder (@Function.update Verts _ (Classical.decEq Verts)
          (fun v => (vertexPiece hK v).diagram P k) (v₀ i) D) e)
        (.flat X)) := by
  let d := fun v => (vertexPiece hK v).diagram P k
  let F : Empty ↪ VertexLabel hK ⊕ A := Function.Embedding.ofIsEmpty
  let d' := @Function.update Verts _ (Classical.decEq Verts) d (v₀ i) D
  let g := physicalGluing hK hdisj
  have h : (indexedTensorContext d i).plug D = tensorInOrder d' v₀ :=
    indexedTensorContext_plug_update d i D
  change (Diagram.compose g F ((indexedTensorContext d i).plug D) (.flat X)).Reordering
    (Diagram.compose g F (tensorInOrder d' e) (.flat X))
  exact (congrArg (fun U => Diagram.compose g F U (.flat X)) h).symm ▸
    tensorInOrderReordering d' v₀ e g F X

/-- Exchange the flat exterior with the tensor of the vertex pieces, keeping the
permutation of physical ports expressed in the new order (F l.1195–1196, 1274–1283). -/
def globalVertexContextSwapExterior (i : Fin (Nat.card Verts))
    (X : FoamCat P k A) (D : Diagram P k (BoundaryAt i)) :
    ((globalVertexContextWithExterior hK hdisj P k i X).plug D).Reordering
      (.compose ((Equiv.sumComm (VertexLabel hK) A).permCongr (physicalGluing hK hdisj))
        ((Function.Embedding.ofIsEmpty : Empty ↪ _).trans
          (Equiv.sumComm (VertexLabel hK) A).toEmbedding) (.flat X)
        ((indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i).plug D)) :=
  Diagram.swapTensorFactors (physicalGluing hK hdisj) Function.Embedding.ofIsEmpty
    ((indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i).plug D) (.flat X)

/-- The inversion sign for swapping the exterior with the other factors is one at every
resolution because the flat exterior has homological degree zero (F l.1283). -/
theorem globalVertexContextSwapExterior_sign (i : Fin (Nat.card Verts))
    (X : FoamCat P k A) (D : Diagram P k (BoundaryAt i))
    (j : ((globalVertexContextWithExterior hK hdisj P k i X).plug D).complex.X.ι) :
    let r := globalVertexContextSwapExterior hK hdisj P k i X D
    r.sign (r.vertex j) = 1 := by
  let H := indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i
  have hs := Diagram.swapTensorFactors_sign (physicalGluing hK hdisj)
    (Function.Embedding.ofIsEmpty : Empty ↪ _) (H.plug D) (.flat X) j
  exact hs.trans (by
    change ((H.plug D).complex.deg j.1 * 0).negOnePow = 1
    rw [mul_zero, Int.negOnePow_zero])

/-- The inverse subdivision cylinders on one web, with the same port permutation and
closure as the global context (F l.1272–1283). -/
def exteriorSubdivisionTerm (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    (X : FoamCat P k (VertexLabel hK)) :
    let F := FoamCat.reglue (P := P) (k := k) (physicalGluing hK hdisj) ⋙
      FoamCat.reindex (Function.Embedding.ofIsEmpty : Empty ↪ _)
    F.obj (FoamCat.tensorObj X { exteriorObject P k with shift := q }) ≅
      F.obj (FoamCat.tensorObj X (subdividedExterior hK hdisj P k i c q)) :=
  let F := FoamCat.reglue (P := P) (k := k) (physicalGluing hK hdisj) ⋙
    FoamCat.reindex (Function.Embedding.ofIsEmpty : Empty ↪ _)
  let T := FoamCat.tensor (P := P) (k := k) (C₁ := VertexLabel hK) (C₂ := A)
  let O : FoamCat P k A := { exteriorObject P k with shift := q }
  let e := (O.cutRecut (vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩) false).iso
  F.mapIso
    { hom := T.map (𝟙 X) e.hom
      inv := T.map (𝟙 X) e.inv
      hom_inv_id := (T.map_comp (𝟙 X) (𝟙 X) e.hom e.inv).symm.trans (by
        rw [Category.id_comp, e.hom_inv_id, T.map_id]
        rfl)
      inv_hom_id := (T.map_comp (𝟙 X) (𝟙 X) e.inv e.hom).symm.trans (by
        rw [Category.id_comp, e.inv_hom_id, T.map_id]
        rfl) }

set_option maxHeartbeats 800000 in
-- The entry comparison unfolds the dependent tensor, regluing, and closure matrices.
/-- On each resolution the global chain isomorphism uses the stated subdivision
foam and its inverse (F l.1272–1283). -/
theorem exteriorSubdivision_entries (i : Fin (Nat.card Verts)) (c : BoundaryAt i) (q : ℤ)
    (D : Diagram P k (BoundaryAt i)) :
    let H := indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i
    ∀ j : (H.plug D).complex.X.ι,
      let e := (exteriorSubdivision hK hdisj P k i c q D).iso
      let eWeb := exteriorSubdivisionTerm hK hdisj P k i c q ((H.plug D).complex.X.X j)
      e.hom.f (j, ()) (j, ()) = eWeb.hom ∧ e.inv.f (j, ()) (j, ()) = eWeb.inv := by
  intro H j
  let O : FoamCat P k A := { exteriorObject P k with shift := q }
  let r := MovieTool.CubeRecut.single
    (O.cutRecut (vertexExteriorArcEquiv hK hdisj false ⟨v₀ i, c⟩) false) 0
  let F := FoamCat.reglue (P := P) (k := k) (physicalGluing hK hdisj) ⋙
    FoamCat.reindex (Function.Embedding.ofIsEmpty : Empty ↪ _)
  let X := (H.plug D).complex.X.X j
  have hh : r.matrix () () = (r.term ()).iso.hom := r.matrix_vertex ()
  have hi : r.inverse () () = (r.term ()).iso.inv := r.inverse_vertex ()
  constructor
  · simp only [exteriorSubdivision, MovieTool.Recut.iso, DiagramContext.mapIso,
      DiagramContext.map, Cx.map, Functor.mapMat_, Pairing.tensorMap, Pairing.matMap,
      Cx.id_f, Mat_.id_apply_self, flatRecut, MovieTool.CubeRecut.iso,
      exteriorSubdivisionTerm, Functor.mapIso_hom]
    exact congrArg (fun g => F.map (FoamCat.tensor.map (𝟙 X) g)) hh
  · simp only [exteriorSubdivision, MovieTool.Recut.iso, DiagramContext.mapIso,
      DiagramContext.map, Cx.map, Functor.mapMat_, Pairing.tensorMap, Pairing.matMap,
      Cx.id_f, Mat_.id_apply_self, flatRecut, MovieTool.CubeRecut.iso,
      exteriorSubdivisionTerm, Functor.mapIso_inv]
    exact congrArg (fun g => F.map (FoamCat.tensor.map (𝟙 X) g)) hi

end ExoticS4.Movie.SmoothSphericalCrossings

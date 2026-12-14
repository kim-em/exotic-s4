module

public import ExoticS4.Lib.Movie.FiniteDiagramTensor
public import ExoticS4.Lib.Movie.SmoothVertexPieces

/-! # The closed diagram obtained by gluing actual checkerboard ports -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))

/-- The selected piece in each of the simultaneous vertex squares (F l.1272–1275). -/
def vertexPiece (v : projectionVertices L p) : VertexPiece v (K v) :=
  VertexPiece.ofSquare (hK v)

/-- The labels of one polarity, indexed by the original vertex (F l.1195–1196, 1272–1275). -/
abbrev VertexLabel := Σ v, (vertexPiece hK v).Boundary

/-- The boundary labels from all squares enumerate exactly the physical ports
(F l.1195–1196, 1272–1275). -/
def vertexPortEquiv :
    (Σ v, (vertexPiece hK v).Boundary ⊕ (vertexPiece hK v).Boundary) ≃ squarePorts L p K :=
  Equiv.ofBijective (fun i => (vertexPiece hK i.1).port i.2) ⟨by
    rintro ⟨v, i⟩ ⟨w, j⟩ he
    have hvw : v = w := by
      by_contra hne
      have hm (u : projectionVertices L p) (a :
          (vertexPiece hK u).Boundary ⊕ (vertexPiece hK u).Boundary) :
          ((vertexPiece hK u).port a).val ∈ K u := by
        simpa only [(hK u).isClosed.closure_eq] using
          frontier_subset_closure ((vertexPiece hK u).port_mem_frontier a)
      exact Set.disjoint_left.mp (hdisj hne) (hm v i)
        (show ((vertexPiece hK v).port i).val ∈ K w from
          (congrArg Subtype.val he).symm ▸ hm w j)
    subst w
    exact congrArg (Sigma.mk v) ((vertexPiece hK v).port_injective he)
  , by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv⟩ := mem_iUnion.mp hy
    obtain ⟨i, hi⟩ := (vertexPiece hK v).exists_port hv
    exact ⟨⟨v, i⟩, Subtype.ext hi⟩⟩

/-- Every vertex label is glued to an exterior label of the opposite checkerboard polarity
(F l.1195–1196, 1272–1275). -/
theorem vertexPiece_exterior_polarity {v : projectionVertices L p}
    (s : VertexPiece v (K v)) (i : s.Boundary ⊕ s.Boundary) :
    ((exteriorWebPort (hK := hK) (hdisj := hdisj)).symm (s.port i)).2 =
      Sum.elim (fun _ => false) (fun _ => true) i := by
  cases s with
  | regular δ hδ hx ht hKv htrace =>
    let x := (vertexRepresentative L p v).val
    have h := exteriorWebPort_regular (hK := hK) (hdisj := hdisj) x hδ ht hKv htrace
    cases i with
    | inl i =>
      have e := congrArg (exteriorWebPort (hK := hK) (hdisj := hdisj)).symm
        (h (regularCheckerboardForward x hδ htrace))
      change ((exteriorWebPort (hK := hK) (hdisj := hdisj)).symm
        (regularSquarePort x hδ ht hKv (regularCheckerboardForward x hδ htrace))).2 = false
      simpa using (congrArg Prod.snd e).symm
    | inr i =>
      have e := congrArg (exteriorWebPort (hK := hK) (hdisj := hdisj)).symm
        (h (!regularCheckerboardForward x hδ htrace))
      change ((exteriorWebPort (hK := hK) (hdisj := hdisj)).symm
        (regularSquarePort x hδ ht hKv (!regularCheckerboardForward x hδ htrace))).2 = true
      simpa using (congrArg Prod.snd e).symm
  | crossing c δ hc hδ ht hKv htrace =>
    have hcolors := crossingSectorParity_ne hK hdisj c hc hδ ht hKv htrace
    cases i with
    | inl i =>
      exact (congrArg Prod.snd ((Equiv.symm_apply_eq _).mpr
        (exteriorWebPort_crossing_out c hδ ht hKv htrace hcolors i).symm)).trans rfl
    | inr i =>
      exact (congrArg Prod.snd ((Equiv.symm_apply_eq _).mpr
        (exteriorWebPort_crossing_in c hδ ht hKv htrace hcolors i).symm)).trans rfl

local notation "A" => ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)

/-- Read the exterior end incident to each of the two labels at a vertex
(F l.1195–1196, 1272–1275). -/
def vertexExteriorEquiv : VertexLabel hK ⊕ VertexLabel hK ≃ A × Bool :=
  ((Equiv.sigmaSumDistrib _ _).symm.trans (vertexPortEquiv hK hdisj)).trans
    exteriorWebPort.symm

/-- Choose the vertex end opposite to the specified exterior polarity (F l.1195–1196). -/
def vertexEnd {C : Type} (exteriorOut : Bool) (i : C) : C ⊕ C :=
  if exteriorOut then Sum.inr i else Sum.inl i

private theorem vertexExteriorEquiv_polarity (i : VertexLabel hK ⊕ VertexLabel hK) :
    (vertexExteriorEquiv hK hdisj i).2 = Sum.elim (fun _ => false) (fun _ => true) i := by
  rcases i with (⟨v, i⟩ | ⟨v, i⟩)
  · exact vertexPiece_exterior_polarity hK hdisj (vertexPiece hK v) (.inl i)
  · exact vertexPiece_exterior_polarity hK hdisj (vertexPiece hK v) (.inr i)

private theorem vertexExteriorEquiv_vertexEnd (exteriorOut : Bool) (i : VertexLabel hK) :
    (vertexExteriorEquiv hK hdisj (vertexEnd exteriorOut i)).2 = exteriorOut := by
  cases exteriorOut <;> exact vertexExteriorEquiv_polarity hK hdisj _

/-- At each polarity the physical joins give a bijection of the vertex and exterior labels.
True selects outgoing exterior ends (F l.1195–1196, 1272–1275). -/
def vertexExteriorArcEquiv (exteriorOut : Bool) : VertexLabel hK ≃ A :=
  Equiv.ofBijective (fun i => (vertexExteriorEquiv hK hdisj (vertexEnd exteriorOut i)).1) ⟨by
    intro i j he
    have h := (vertexExteriorEquiv hK hdisj).injective (Prod.ext he
      ((vertexExteriorEquiv_vertexEnd hK hdisj exteriorOut i).trans
        (vertexExteriorEquiv_vertexEnd hK hdisj exteriorOut j).symm))
    cases exteriorOut
    · exact Sum.inl_injective h
    · exact Sum.inr_injective h
  , by
    intro a
    let i := (vertexExteriorEquiv hK hdisj).symm (a, exteriorOut)
    have hi := (vertexExteriorEquiv hK hdisj).apply_symm_apply (a, exteriorOut)
    have hs := (vertexExteriorEquiv_polarity hK hdisj i).symm.trans (congrArg Prod.snd hi)
    have hv (j : VertexLabel hK ⊕ VertexLabel hK) (hj :
        Sum.elim (fun _ => false) (fun _ => true) j = exteriorOut) :
        vertexEnd exteriorOut (Sum.elim id id j) = j := by
      cases exteriorOut <;> cases j <;> simp_all [vertexEnd]
    exact ⟨Sum.elim id id i, congrArg Prod.fst
      ((congrArg (vertexExteriorEquiv hK hdisj) (hv i hs)).trans hi)⟩⟩

/-- Each vertex endpoint and its paired exterior endpoint are the same physical port
(F l.1195–1196, 1272–1275). -/
theorem vertexExteriorArcEquiv_port (exteriorOut : Bool) (i : VertexLabel hK) :
    exteriorWebPort (vertexExteriorArcEquiv hK hdisj exteriorOut i, exteriorOut) =
      (vertexPiece hK i.1).port (vertexEnd exteriorOut i.2) := by
  have he : (vertexExteriorArcEquiv hK hdisj exteriorOut i, exteriorOut) =
      vertexExteriorEquiv hK hdisj (vertexEnd exteriorOut i) :=
    Prod.ext rfl (vertexExteriorEquiv_vertexEnd hK hdisj exteriorOut i).symm
  rw [he]
  cases exteriorOut <;> exact exteriorWebPort.apply_symm_apply _

/-- The incoming label paired with each outgoing label at its actual planar point
(F l.1195–1196, 1272–1275). -/
def physicalGluing : Equiv.Perm (VertexLabel hK ⊕ A) :=
  (Equiv.sumCongr (vertexExteriorArcEquiv hK hdisj false)
    (vertexExteriorArcEquiv hK hdisj true).symm).trans (Equiv.sumComm _ _)

/-- The original planar point of each cut label. True chooses the outgoing end
(F l.1195–1196, 1272–1275). -/
def physicalPort (out : Bool) (i : VertexLabel hK ⊕ A) : squarePorts L p K :=
  i.elim (fun j => (vertexPiece hK j.1).port (vertexEnd (!out) j.2))
    (fun a => exteriorWebPort (a, out))

/-- Regluing uses the same physical point at its outgoing and incoming ends
(F l.1195–1196, 1272–1275). -/
theorem physicalGluing_port (i : VertexLabel hK ⊕ A) :
    physicalPort hK hdisj true i = physicalPort hK hdisj false (physicalGluing hK hdisj i) := by
  cases i with
  | inl i => exact (vertexExteriorArcEquiv_port hK hdisj false i).symm
  | inr a =>
    let e := vertexExteriorArcEquiv hK hdisj true
    have h := vertexExteriorArcEquiv_port hK hdisj true (e.symm a)
    change exteriorWebPort (a, true) = (vertexPiece hK (e.symm a).1).port
      (vertexEnd true (e.symm a).2)
    simpa only [e, Equiv.apply_symm_apply] using h

/-- A closed expression for the actual projection, with all regular and crossing squares
and the whole exterior. The exterior object carries the common stored quantum
shift (F l.1195–1196, 1272–1283). -/
def globalDiagram {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (shift : ℤ := 0) : Gl2.Tangle.Diagram P k Empty :=
  .compose (physicalGluing hK hdisj) Function.Embedding.ofIsEmpty
    (indexedTensor (fun v => (vertexPiece hK v).diagram P k))
    (.flat { exteriorObject P k with shift })

/-- Keep the full physical gluing and every other piece when inserting a movie in one square
(F l.1195–1196, 1274–1275). -/
def globalVertexContext {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (i : Fin (Nat.card (projectionVertices L p))) (shift : ℤ := 0) :
    Gl2.Tangle.DiagramContext P k
      (vertexPiece hK ((Finite.equivFin (projectionVertices L p)).symm i)).Boundary Empty :=
  .close Function.Embedding.ofIsEmpty
    (.reglue (physicalGluing hK hdisj)
      (.left (indexedTensorContext (fun v => (vertexPiece hK v).diagram P k) i)
        (.flat { exteriorObject P k with shift })))

/-- Inserting the original local piece recovers the closed global expression
(F l.1195–1196, 1274–1275). -/
theorem globalVertexContext_plug {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (i : Fin (Nat.card (projectionVertices L p))) (shift : ℤ := 0) :
    (globalVertexContext hK hdisj P k i shift).plug
      ((vertexPiece hK ((Finite.equivFin (projectionVertices L p)).symm i)).diagram P k) =
        globalDiagram hK hdisj P k shift :=
  congrArg (fun D => Gl2.Tangle.Diagram.compose (physicalGluing hK hdisj)
    Function.Embedding.ofIsEmpty D (.flat { exteriorObject P k with shift }))
    (indexedTensorContext_plug (fun v => (vertexPiece hK v).diagram P k) i)

/-- The original closed projected link is the union of the exterior and the
unsmoothed vertex pieces (F l.1272–1275). -/
theorem range_exterior_union_vertices :
    range (exteriorWebMap (hK := hK) (hdisj := hdisj)) ∪
      (⋃ v, (vertexPiece hK v).projectedTrace) = range (projectedPoint L p) := by
  rw [range_exteriorWebMap]
  simp only [VertexPiece.projectedTrace_eq]
  apply Subset.antisymm
  · exact union_subset sdiff_subset (iUnion_subset fun _ => inter_subset_right)
  · intro y hy
    by_cases hi : y ∈ ⋃ v, interior (K v)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hi
      exact Or.inr (mem_iUnion.mpr ⟨v, interior_subset hv, hy⟩)
    · exact Or.inl ⟨hy, hi⟩

variable {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)

/-- A crossing leaf in a vertex square retains its actual over and under sheets
(F l.1272–1283). -/
def vertexCrossingEquiv :
    (Σ v, Fin ((vertexPiece hK v).diagram P k).crossings) ≃ Crossing L p :=
  Equiv.ofBijective (fun j => (vertexPiece hK j.1).physicalCrossing j.2) ⟨by
    rintro ⟨v, i⟩ ⟨w, j⟩ he
    have hv : v = w := Subtype.ext (((vertexPiece hK v).physicalCrossing_projects i).symm.trans
      ((congrArg (fun c => projectedPoint L p (overSheet c)) he).trans
        ((vertexPiece hK w).physicalCrossing_projects j)))
    subst w
    exact congrArg (Sigma.mk v)
      ((vertexPiece hK v).crossingIndex_subsingleton.elim i j)
  , by
    intro c
    let v : projectionVertices L p :=
      ⟨projectedPoint L p (overSheet c), ⟨overVertex L p c, rfl⟩⟩
    have hv (s : VertexPiece v (K v)) :
        ∃ i : Fin (s.diagram P k).crossings, s.physicalCrossing i = c := by
      cases s with
      | regular δ hδ hx ht hKv htrace =>
        have he := projected_vertexRepresentative L p v
        have ho := hx (overSheet c) (congrArg Complex.equivRealProdCLM.symm he.symm)
        have hu := hx (underSheet c) (congrArg Complex.equivRealProdCLM.symm
          ((projected_over_eq_under c).symm.trans he.symm))
        exact (over_ne_under c (ho.trans hu.symm)).elim
      | crossing d δ hd hδ ht hKv htrace =>
        exact ⟨(Fin.cast (crossingDiagram_crossings P k d
          (clockwiseCrossingSectorParity d hδ htrace)).symm) 0,
          crossing_projection_injective L p hd⟩
    obtain ⟨j, hj⟩ := hv (vertexPiece hK v)
    exact ⟨⟨v, j⟩, hj⟩⟩

/-- The closed expression has exactly the physical crossings, in the order of
its tensor factors (F l.1272–1283). -/
def globalCrossingEquiv (shift : ℤ := 0) :
    Fin (globalDiagram hK hdisj P k shift).crossings ≃ Crossing L p :=
  (finCongr (Nat.add_zero _)).trans
    ((indexedTensorCrossingEquiv _).trans (vertexCrossingEquiv hK P k))

/-- The crossing sign of the assembled diagram is the mirrored sign of the same
physical crossing (F l.1273–1283). -/
theorem globalDiagram_crossingSign {shift : ℤ}
    (i : Fin (globalDiagram hK hdisj P k shift).crossings) :
    Diagram.crossingSign (globalDiagram hK hdisj P k shift) i =
      mirroredSign (globalCrossingEquiv hK hdisj P k shift i) := by
  let D := fun v => (vertexPiece hK v).diagram P k
  let e := indexedTensorCrossingEquiv D
  let j : Fin (indexedTensor D).crossings := Fin.cast (Nat.add_zero _) i
  have hi : i = Fin.castAdd 0 j := Fin.ext rfl
  rw [hi]
  have hs := crossingSign_indexedTensor D (e j)
  rw [e.symm_apply_apply] at hs
  have hlocal := (vertexPiece hK (e j).1).crossingSign_eq_mirroredSign (e j).2
  change @Fin.addCases (indexedTensor D).crossings 0 (fun _ => CrossingSign)
    (Diagram.crossingSign (indexedTensor D)) Fin.elim0 (Fin.castAdd 0 j) = _
  exact (Fin.addCases_left j).trans (hs.trans hlocal)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The shift of the flat exterior adds the prescribed integer to every cube term
(F l.1276–1283). -/
theorem globalDiagram_term_shift (n : ℤ) (i : (globalDiagram hK hdisj P k 0).complex.X.ι) :
    ((globalDiagram hK hdisj P k n).complex.X.X i).shift =
      ((globalDiagram hK hdisj P k 0).complex.X.X i).shift + n := by
  change _ + n = (_ + 0) + n
  rw [add_zero]

end ExoticS4.Movie.SmoothSphericalCrossings

import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutManifold
import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryConnected

/-! # Incidence of the cut surface and the real-gap annuli

A cuff joins the two cut components that contain its two end circles. Gluing the
annuli back gives the connected handlebody boundary (X 1489–1496).
-/

open Set Function Topology
open scoped Manifold BigOperators

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The original angular parametrization at either end of the excised annulus
(X 1489–1496). -/
def drawingGapCutSide {n : ℕ} (e : Pants.Edge n) (side : Bool) (u : Circle) :
    drawingGapCut n :=
  ⟨drawingGapCollar e (u, if side then 1 else -1), by
    change (u, if side then 1 else -1) ∈ drawingGapCollar e ⁻¹' drawingGapCut n
    rw [drawingGapCollar_preimage_cut]
    cases side <;> norm_num⟩

private theorem continuous_gapCollar {n : ℕ} (e : Pants.Edge n) :
    Continuous (drawingGapCollar e) :=
  continuousOn_univ.mp ((drawingGapCollar_source e) ▸ (drawingGapCollar e).contMDiffOn.continuousOn)

/-- The cut component incident to a specified side of a cuff (X 1489–1496). -/
def drawingGapCutSideComponent {n : ℕ} (e : Pants.Edge n) (side : Bool) :
    ConnectedComponents (drawingGapCut n) :=
  (drawingGapCutSide e side 1 : drawingGapCut n)

/-- The incidence is independent of the angular parameter (X 1489–1496). -/
theorem drawingGapCutSide_component {n : ℕ} (e : Pants.Edge n) (side : Bool) (u : Circle) :
    ConnectedComponents.mk (drawingGapCutSide e side u) = drawingGapCutSideComponent e side := by
  have hc : Continuous (drawingGapCutSide e side) :=
    ((continuous_gapCollar e).comp (continuous_id.prodMk continuous_const)).subtype_mk _
  apply ConnectedComponents.coe_eq_coe'.2
  exact (isPreconnected_range hc).subset_connectedComponent (mem_range_self (1 : Circle))
    (mem_range_self u)

/-- The labelled cuffs give edges between cut components, allowing both ends
of an edge on the same component (X 1489–1496). -/
def drawingGapCutIncidence {n : ℕ} (v w : ConnectedComponents (drawingGapCut n)) : Prop :=
  ∃ e : Pants.Edge n,
    drawingGapCutSideComponent e false = v ∧ drawingGapCutSideComponent e true = w

private abbrev Pieces (n : ℕ) := ConnectedComponents (drawingGapCut n) ⊕ Pants.Edge n

private def closedAnnulus {n : ℕ} (e : Pants.Edge n) : Set (Boundary (Pants.genus n)) :=
  drawingGapCollar e '' (univ ×ˢ Icc (-1 : ℝ) 1)

private def piece {n : ℕ} : Pieces n → Set (Boundary (Pants.genus n))
  | .inl v => Subtype.val '' (ConnectedComponents.mk ⁻¹' {v})
  | .inr e => closedAnnulus e

private theorem piece_closed {n : ℕ} (i : Pieces n) : IsClosed (piece i) := by
  cases i with
  | inl v =>
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    apply (isCompact_drawingGapCut n).isClosed.isClosedMap_subtypeVal
    convert (isClosed_connectedComponent (x := x)) using 1
    ext y
    exact ConnectedComponents.coe_eq_coe'
  | inr e =>
    exact ((isCompact_univ.prod isCompact_Icc).image (continuous_gapCollar e)).isClosed

private theorem pieces_cover {n : ℕ} :
    (univ : Set (Boundary (Pants.genus n))) ⊆ ⋃ i : Pieces n, piece i := by
  intro x _
  by_cases hx : x ∈ drawingGapCut n
  · let p : drawingGapCut n := ⟨x, hx⟩
    exact mem_iUnion_of_mem (.inl (ConnectedComponents.mk p)) ⟨p, by simp, rfl⟩
  · rw [drawingGapCut, mem_compl_iff, not_not] at hx
    obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion_of_mem (.inr e) ⟨p, ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩

private def pieceComponent {n : ℕ} : Pieces n → ConnectedComponents (drawingGapCut n)
  | .inl v => v
  | .inr e => drawingGapCutSideComponent e false

private theorem closedAnnulus_subset_target {n : ℕ} (e : Pants.Edge n) :
    closedAnnulus e ⊆ (drawingGapCollar e).target :=
  fun _ ⟨_, _, hp⟩ ↦ hp ▸ (drawingGapCollar e).toPartialEquiv.map_source
    (drawingGapCollar_source e ▸ trivial)

private theorem piece_inl_inr_related {n : ℕ} (v : ConnectedComponents (drawingGapCut n))
    (e : Pants.Edge n) {x : Boundary (Pants.genus n)}
    (hv : x ∈ piece (.inl v)) (he : x ∈ piece (.inr e)) :
    Relation.EqvGen drawingGapCutIncidence v (drawingGapCutSideComponent e false) := by
  obtain ⟨z, hz, rfl⟩ := hv
  obtain ⟨⟨u, t⟩, ht, heq⟩ := he
  have hc : (u, t) ∈ drawingGapCollar e ⁻¹' drawingGapCut n := by
    change drawingGapCollar e (u, t) ∈ drawingGapCut n
    exact heq.symm ▸ z.property
  rw [drawingGapCollar_preimage_cut] at hc
  have ht' : t = -1 ∨ t = 1 := by
    rcases not_and_or.mp hc.2 with hl | hr
    · exact Or.inl (le_antisymm (le_of_not_gt hl) ht.2.1)
    · exact Or.inr (le_antisymm ht.2.2 (le_of_not_gt hr))
  have hs (side : Bool) (heq' : t = if side then 1 else -1) :
      drawingGapCutSideComponent e side = v := by
    rw [← drawingGapCutSide_component e side u, ← hz]
    congr 1
    exact Subtype.ext (by simpa [drawingGapCutSide, heq'] using heq)
  rcases ht' with hn | hp
  · rw [hs false hn]
    exact .refl _
  · rw [← hs true hp]
    exact .symm _ _ (.rel _ _ ⟨e, rfl, rfl⟩)

private theorem piece_inter_related {n : ℕ} (i j : Pieces n)
    {x : Boundary (Pants.genus n)} (hi : x ∈ piece i) (hj : x ∈ piece j) :
    Relation.EqvGen drawingGapCutIncidence (pieceComponent i) (pieceComponent j) := by
  cases i with
  | inl v =>
    cases j with
    | inl w =>
      obtain ⟨p, hp, rfl⟩ := hi
      obtain ⟨q, hq, he⟩ := hj
      have heq : q = p := Subtype.ext he
      subst q
      have hvw : v = w := hp.symm.trans hq
      exact hvw.symm ▸ Relation.EqvGen.refl (pieceComponent (.inl w : Pieces n))
    | inr e => exact piece_inl_inr_related v e hi hj
  | inr e =>
    cases j with
    | inl v => exact .symm _ _ (piece_inl_inr_related v e hj hi)
    | inr f =>
      have hef : e = f := by
        by_contra h
        exact (disjoint_left.mp (drawingGapCollars_pairwise_disjoint n h))
          (closedAnnulus_subset_target e hi) (closedAnnulus_subset_target f hj)
      subst f
      exact .refl _

/-- The cuff incidence graph of the cut surface is connected, with each cuff
traversable in either direction (X 1489–1496). -/
theorem drawingGapCutIncidence_connected {n : ℕ}
    (v w : ConnectedComponents (drawingGapCut n)) :
    Relation.EqvGen drawingGapCutIncidence v w := by
  classical
  by_contra h
  let L := ⋃ i : {i : Pieces n // Relation.EqvGen drawingGapCutIncidence v (pieceComponent i)},
    piece i.val
  let R := ⋃ i : {i : Pieces n // ¬ Relation.EqvGen drawingGapCutIncidence v (pieceComponent i)},
    piece i.val
  have hcover : univ ⊆ L ∪ R := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (pieces_cover (n := n) hx)
    by_cases hv : Relation.EqvGen drawingGapCutIncidence v (pieceComponent i)
    · exact Or.inl (mem_iUnion_of_mem ⟨i, hv⟩ hi)
    · exact Or.inr (mem_iUnion_of_mem ⟨i, hv⟩ hi)
  obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe v
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe w
  have hL : (univ ∩ L).Nonempty :=
    ⟨p.val, trivial, mem_iUnion_of_mem ⟨.inl v, .refl _⟩ ⟨p, hp, rfl⟩⟩
  have hR : (univ ∩ R).Nonempty :=
    ⟨q.val, trivial, mem_iUnion_of_mem ⟨.inl w, h⟩ ⟨q, hq, rfl⟩⟩
  obtain ⟨x, -, hx, hy⟩ := isPreconnected_closed_iff.mp isPreconnected_univ L R
    (isClosed_iUnion_of_finite fun i ↦ piece_closed i.val)
    (isClosed_iUnion_of_finite fun i ↦ piece_closed i.val) hcover hL hR
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact j.property (.trans _ _ _ i.property (piece_inter_related i.val j.val hi hj))

/-- Every cut component meets one of the specified cut circles (X 1489–1496).
This rules out boundaryless components in the pants count. -/
theorem exists_drawingGapCutSideComponent {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) :
    ∃ (e : Pants.Edge n) (side : Bool), drawingGapCutSideComponent e side = v := by
  let Meets := fun w : ConnectedComponents (drawingGapCut n) ↦
    ∃ (e : Pants.Edge n) (side : Bool), drawingGapCutSideComponent e side = w
  let e₀ : Pants.Edge n := .inl 0
  have h (a b) (hab : Relation.EqvGen drawingGapCutIncidence a b) : Meets a ↔ Meets b := by
    induction hab with
    | rel _ _ hab =>
      obtain ⟨e, ha, hb⟩ := hab
      exact iff_of_true ⟨e, false, ha⟩ ⟨e, true, hb⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (h _ _ (drawingGapCutIncidence_connected (drawingGapCutSideComponent e₀ false) v)).mp
    ⟨e₀, false, rfl⟩

/-- Each incident collar circle lies on the intrinsic boundary of the cut
surface (X 1489–1496). -/
theorem drawingGapCutSide_mem_boundary {n : ℕ} (e : Pants.Edge n) (side : Bool) (u : Circle) :
    drawingGapCutSide e side u ∈ (𝓡∂ (1 + 1)).boundary (drawingGapCut n) := by
  rw [drawingGapCut_boundary]
  change (u, if side then 1 else -1) ∈ drawingGapCollar e ⁻¹' frontier (drawingGapCut n)
  rw [drawingGapCollar_preimage_frontier_cut]
  cases side <;> simp

private abbrev CutBoundary (n : ℕ) := (𝓡∂ (1 + 1)).boundary (drawingGapCut n)

private def boundaryCircle {n : ℕ} (s : Pants.Edge n × Bool) (u : Circle) : CutBoundary n :=
  ⟨drawingGapCutSide s.1 s.2 u, drawingGapCutSide_mem_boundary s.1 s.2 u⟩

private theorem continuous_boundaryCircle {n : ℕ} (s : Pants.Edge n × Bool) :
    Continuous (boundaryCircle s) :=
  (((continuous_gapCollar s.1).comp (continuous_id.prodMk continuous_const)).subtype_mk _
    ).subtype_mk _

private theorem boundaryCircle_labels_eq {n : ℕ} {s t : Pants.Edge n × Bool}
    {u v : Circle} (h : boundaryCircle s u = boundaryCircle t v) : s = t := by
  have he : drawingGapCollar s.1 (u, if s.2 then 1 else -1) =
      drawingGapCollar t.1 (v, if t.2 then 1 else -1) :=
    congrArg (fun x : CutBoundary n ↦ x.val.val) h
  have htarget (e : Pants.Edge n) (p : Circle × ℝ) :
      drawingGapCollar e p ∈ (drawingGapCollar e).target :=
    (drawingGapCollar e).toPartialEquiv.map_source (drawingGapCollar_source e ▸ trivial)
  obtain ⟨e, side⟩ := s
  obtain ⟨f, other⟩ := t
  have hef : e = f := by
    by_contra hn
    exact (disjoint_left.mp (drawingGapCollars_pairwise_disjoint n hn))
      (htarget e _) (he.symm ▸ htarget f _)
  subst f
  have hd := congrArg Prod.snd ((drawingGapCollar e).toPartialEquiv.injOn
    (drawingGapCollar_source e ▸ trivial) (drawingGapCollar_source e ▸ trivial) he)
  cases side <;> cases other <;> first | rfl | norm_num at hd

private theorem exists_boundaryCircle {n : ℕ} (x : CutBoundary n) :
    ∃ (s : Pants.Edge n × Bool) (u : Circle), boundaryCircle s u = x := by
  have hx : x.val ∈ (𝓡∂ (1 + 1)).boundary (drawingGapCut n) := x.property
  rw [drawingGapCut_boundary, mem_preimage, drawingGapCut_frontier] at hx
  obtain ⟨e, ⟨u, r⟩, hr, he⟩ := mem_iUnion.mp hx
  have hr' : r = -1 ∨ r = 1 := by simpa using hr.2
  rcases hr' with rfl | rfl
  · exact ⟨⟨e, false⟩, u, Subtype.ext (Subtype.ext he)⟩
  · exact ⟨⟨e, true⟩, u, Subtype.ext (Subtype.ext he)⟩

private theorem isClopen_boundaryCircle_range {n : ℕ} (s : Pants.Edge n × Bool) :
    IsClopen (range (boundaryCircle s)) := by
  refine ⟨(isCompact_range (continuous_boundaryCircle s)).isClosed, ?_⟩
  have h : (range (boundaryCircle s))ᶜ =
      ⋃ t : {t : Pants.Edge n × Bool // t ≠ s}, range (boundaryCircle t.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, u, rfl⟩ := exists_boundaryCircle x
      have ht : t ≠ s := fun he ↦ hx ⟨u, congrArg (fun t ↦ boundaryCircle t u) he.symm⟩
      exact mem_iUnion_of_mem ⟨t, ht⟩ (mem_range_self u)
    · intro hx hs
      obtain ⟨t, u, hu⟩ := mem_iUnion.mp hx
      obtain ⟨v, hv⟩ := hs
      exact t.property (boundaryCircle_labels_eq (hu.trans hv.symm))
  have hc : IsClosed (range (boundaryCircle s))ᶜ := h.symm ▸
    isClosed_iUnion_of_finite fun t ↦ (isCompact_range (continuous_boundaryCircle t.val)).isClosed
  simpa only [compl_compl] using hc.isOpen_compl

private theorem boundaryCircle_component {n : ℕ} (s : Pants.Edge n × Bool) :
    connectedComponent (boundaryCircle s 1) = range (boundaryCircle s) :=
  subset_antisymm ((isClopen_boundaryCircle_range s).connectedComponent_subset (mem_range_self 1))
    ((isPreconnected_range (continuous_boundaryCircle s)).subset_connectedComponent
      (mem_range_self 1))

/-- Every boundary component of the cut surface is precisely one of the two
parametrized circles of a cuff (X 1489–1496). -/
def drawingGapCutBoundaryComponents (n : ℕ) :
    (Pants.Edge n × Bool) ≃ ConnectedComponents (CutBoundary n) :=
  Equiv.ofBijective (fun s ↦ (boundaryCircle s 1 : CutBoundary n)) ⟨by
    intro s t h
    have hh := ConnectedComponents.coe_eq_coe.mp h
    rw [boundaryCircle_component, boundaryCircle_component] at hh
    obtain ⟨u, hu⟩ := hh ▸ mem_range_self (f := boundaryCircle s) (1 : Circle)
    exact (boundaryCircle_labels_eq hu).symm, by
    intro w
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe w
    obtain ⟨s, u, rfl⟩ := exists_boundaryCircle x
    refine ⟨s, ?_⟩
    apply Eq.symm
    exact ConnectedComponents.coe_eq_coe'.2
      ((boundaryCircle_component s).symm ▸ mem_range_self u)⟩

/-- The number of labelled cut circles incident to a component (X 1489–1496). -/
def drawingGapCutSideCount {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) : ℕ :=
  Nat.card {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}

/-- The half-space charts make the cut surface locally connected. -/
instance drawingGapCutLocallyConnectedSpace (n : ℕ) : LocallyConnectedSpace (drawingGapCut n) :=
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (1 + 1)) (drawingGapCut n)

set_option backward.isDefEq.respectTransparency false in
/-- The two cut sides of each cuff label the actual parametrized boundary
circles of every component (X 1489–1496). -/
def drawingGapCutComponentBoundaryHomeomorph {n : ℕ}
    (v : ConnectedComponents (drawingGapCut n)) :
    (Σ _ : {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}, Circle) ≃ₜ
      (𝓡∂ (1 + 1)).boundary (↥v.opens) := by
  let f (s : {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}) (u : Circle) :
      (𝓡∂ (1 + 1)).boundary (↥v.opens) :=
    ⟨⟨drawingGapCutSide s.val.1 s.val.2 u,
      (drawingGapCutSide_component s.val.1 s.val.2 u).trans s.property⟩,
      by
        rw [ModelWithCorners.boundary_open]
        exact drawingGapCutSide_mem_boundary s.val.1 s.val.2 u⟩
  have hcont (s : {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}) :
      Continuous (f s) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_gapCollar s.val.1).comp (continuous_id.prodMk continuous_const)
  let F : C((Σ _ : {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}, Circle),
      (𝓡∂ (1 + 1)).boundary (↥v.opens)) :=
    ⟨fun p ↦ f p.1 p.2, continuous_sigma hcont⟩
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨s, u⟩ ⟨t, w⟩ h
      have hst : s = t := Subtype.ext (boundaryCircle_labels_eq
        (Subtype.ext (congrArg (fun x : (𝓡∂ (1 + 1)).boundary (↥v.opens) ↦ x.val.val) h)))
      subst t
      have hp := (drawingGapCollar s.val.1).toPartialEquiv.injOn
        (drawingGapCollar_source s.val.1 ▸ trivial) (drawingGapCollar_source s.val.1 ▸ trivial)
        (congrArg (fun x : (𝓡∂ (1 + 1)).boundary (↥v.opens) ↦ x.val.val.val) h)
      exact congrArg (Sigma.mk s) (congrArg Prod.fst hp)
    · intro x
      have hx : x.val.val ∈ (𝓡∂ (1 + 1)).boundary (drawingGapCut n) :=
        (Set.ext_iff.mp ModelWithCorners.boundary_open x.val).mp x.property
      obtain ⟨s, u, hu⟩ := exists_boundaryCircle ⟨x.val.val, hx⟩
      have hc : drawingGapCutSideComponent s.1 s.2 = v :=
        (drawingGapCutSide_component s.1 s.2 u).symm.trans
          ((congrArg (fun z : CutBoundary n ↦ ConnectedComponents.mk z.val) hu).trans
            (ConnectedComponents.mem_opens.mp x.val.property))
      exact ⟨⟨⟨s, hc⟩, u⟩, Subtype.ext (Subtype.ext (congrArg (fun z : CutBoundary n ↦ z.val) hu))⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hf) F.continuous

/-- The side labels count the connected circles in the boundary of a cut
component (X 1489–1496). -/
def drawingGapCutComponentBoundaryLabels {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) :
    ConnectedComponents ((𝓡∂ (1 + 1)).boundary (↥v.opens)) ≃
      {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v} := by
  let S := {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}
  let e := drawingGapCutComponentBoundaryHomeomorph v
  letI : DiscreteTopology S := inferInstance
  have hfst : Continuous (Sigma.fst : (Σ _ : S, Circle) → S) :=
    continuous_sigma fun _ ↦ continuous_const
  let f : ConnectedComponents (Σ _ : S, Circle) → S := hfst.connectedComponentsLift
  let g (s : S) : ConnectedComponents (Σ _ : S, Circle) := .mk ⟨s, 1⟩
  have hgf : LeftInverse g f := by
    intro x
    obtain ⟨⟨s, u⟩, rfl⟩ := ConnectedComponents.surjective_coe x
    apply ConnectedComponents.coe_eq_coe'.2
    have hm : Continuous (@Sigma.mk S (fun _ ↦ Circle) s) := continuous_sigmaMk
    have h := isPreconnected_range hm
    exact h.subset_connectedComponent (mem_range_self u) (mem_range_self (1 : Circle))
  let labels : ConnectedComponents (Σ _ : S, Circle) ≃ S :=
    ⟨f, g, hgf, fun _ ↦ rfl⟩
  have hfibre (y : (𝓡∂ (1 + 1)).boundary (↥v.opens)) :
      IsConnected (e ⁻¹' {y}) := by
    have heq : e ⁻¹' {y} = {e.symm y} := by
      ext x
      exact e.toEquiv.eq_symm_apply.symm
    rw [heq]
    exact isConnected_singleton
  let components := e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hfibre
  exact components.symm.toEquiv.trans labels

/-- Every cuff contributes two labelled cut circles to the total count (X 1489–1496). -/
theorem drawingGapCutSideCount_sum (n : ℕ) :
    let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
    ∑ v, drawingGapCutSideCount (n := n) v = 2 * (3 * Pants.genus n - 3) := by
  classical
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  let f : Pants.Edge n × Bool → ConnectedComponents (drawingGapCut n) :=
    fun s ↦ drawingGapCutSideComponent s.1 s.2
  have h (v) : drawingGapCutSideCount v = (Finset.univ.filter (fun s ↦ f s = v)).card := by
    rw [drawingGapCutSideCount, Nat.card_eq_fintype_card]
    simp [f, Fintype.card_subtype]
  simp only [h]
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f]
  simp [Fintype.card_prod, (Pants.cell_counts n).2.1, mul_comm]

end ExoticS4.KnotBar.PlanarHandlebody

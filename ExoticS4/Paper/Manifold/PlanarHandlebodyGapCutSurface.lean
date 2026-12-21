import ExoticS4.Paper.Manifold.PlanarHandlebodyGapAnnuli

/-! # Cutting the planar handlebody boundary along the real-gap annuli

For the compact complement of the open annuli of X 1493–1496, the original
collar coordinates describe both sides of every cut at depth `±1`.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

/-- The compact cut is the complement of the open subannuli at depths between
`-1` and `1` (X 1493–1496). -/
def drawingGapCut (n : ℕ) : Set (Boundary (Pants.genus n)) :=
  (⋃ e : Pants.Edge n, drawingGapCollar e '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ

private theorem drawingGapCollar_mem_target {n : ℕ} (e : Pants.Edge n) (p : Circle × ℝ) :
    drawingGapCollar e p ∈ (drawingGapCollar e).target :=
  (drawingGapCollar e).toPartialEquiv.map_source (by rw [drawingGapCollar_source]; trivial)

private theorem drawingGapCollar_injective {n : ℕ} (e : Pants.Edge n) :
    Injective (drawingGapCollar e) := by
  intro p q hpq
  exact (drawingGapCollar e).toPartialEquiv.injOn
    (by rw [drawingGapCollar_source]; trivial) (by rw [drawingGapCollar_source]; trivial) hpq

private theorem drawingGapCollar_isOpenMap {n : ℕ} (e : Pants.Edge n) :
    IsOpenMap (drawingGapCollar e) := by
  intro s hs
  exact (drawingGapCollar e).toOpenPartialHomeomorph.isOpen_image_of_subset_source hs
    (show s ⊆ (drawingGapCollar e).source by rw [drawingGapCollar_source]; exact subset_univ s)

private theorem drawingGapCollar_continuous {n : ℕ} (e : Pants.Edge n) :
    Continuous (drawingGapCollar e) :=
  continuousOn_univ.mp ((drawingGapCollar_source e) ▸ (drawingGapCollar e).contMDiffOn.continuousOn)

/-- The cut has compact underlying space (X 1493–1496). -/
theorem isCompact_drawingGapCut (n : ℕ) : IsCompact (drawingGapCut n) := by
  apply IsClosed.isCompact
  apply IsOpen.isClosed_compl
  exact isOpen_iUnion fun e =>
    drawingGapCollar_isOpenMap e _ (isOpen_univ.prod isOpen_Ioo)

/-- In each given collar the cut retains precisely the two closed sides,
with the original angular coordinate on both (X 1493–1496). -/
theorem drawingGapCollar_preimage_cut {n : ℕ} (e : Pants.Edge n) :
    drawingGapCollar e ⁻¹' drawingGapCut n = univ ×ˢ (Ioo (-1 : ℝ) 1)ᶜ := by
  ext p
  simp only [mem_preimage, drawingGapCut, mem_compl_iff, mem_prod, mem_univ, true_and]
  apply not_congr
  refine ⟨?_, fun h => mem_iUnion.mpr ⟨e, ⟨p, ⟨trivial, h⟩, rfl⟩⟩⟩
  intro h
  obtain ⟨f, q, hq, heq⟩ := mem_iUnion.mp h
  by_cases hef : e = f
  · subst f
    rw [(drawingGapCollar_injective e) heq] at hq
    exact hq.2
  · exact (disjoint_left.mp (drawingGapCollars_pairwise_disjoint n hef)
      (drawingGapCollar_mem_target e p) (heq ▸ drawingGapCollar_mem_target f q)).elim

/-- On the positive side the boundary coordinate is `t - 1`, while
on the negative side it is `-t - 1` (X 1493–1496). -/
private theorem drawingGapCollar_mem_cut_iff {n : ℕ} (e : Pants.Edge n) (u : Circle) (t : ℝ)
    (positive : Bool) (ht : 0 < if positive then t else -t) :
    drawingGapCollar e (u, t) ∈ drawingGapCut n ↔ 0 ≤ (if positive then t else -t) - 1 := by
  change (u, t) ∈ drawingGapCollar e ⁻¹' drawingGapCut n ↔ _
  rw [drawingGapCollar_preimage_cut]
  simp only [mem_prod, mem_univ, true_and, mem_compl_iff, mem_Ioo, not_and_or, not_lt]
  cases positive <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ht ⊢ <;> grind

private def cutDepth (positive : Bool) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun t := (if positive then t else -t) - 1
  invFun s := if positive then s + 1 else -(s + 1)
  left_inv t := by cases positive <;> simp
  right_inv s := by cases positive <;> simp
  contMDiff_toFun := by
    cases positive
    · exact contMDiff_id.neg.sub contMDiff_const
    · exact contMDiff_id.sub contMDiff_const
  contMDiff_invFun := by
    cases positive
    · exact (contMDiff_id.add contMDiff_const).neg
    · exact contMDiff_id.add contMDiff_const

/-- Smooth product coordinates near each side of a cut, with the original angle
and signed depth measured from that boundary circle (X 1493–1496). -/
def drawingGapCutSideCoordinates {n : ℕ} (e : Pants.Edge n) (positive : Bool) :
    PartialDiffeomorph (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) (Boundary (Pants.genus n)) (Circle × ℝ) ∞ :=
  (drawingGapCollar e).symm.trans
    ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (cutDepth positive)).toPartialDiffeomorph

/-- Each coordinate map is defined on the entire open annulus (X 1493–1496). -/
@[simp] theorem drawingGapCutSideCoordinates_source {n : ℕ} (e : Pants.Edge n)
    (positive : Bool) :
    (drawingGapCutSideCoordinates e positive).source = (drawingGapCollar e).target := by
  change (drawingGapCollar e).target ∩ _ ⁻¹' univ = _
  rw [preimage_univ, inter_univ]

private theorem drawingGapCutSideCoordinates_apply {n : ℕ} (e : Pants.Edge n)
    (positive : Bool) (p : Circle × ℝ) :
    drawingGapCutSideCoordinates e positive (drawingGapCollar e p) =
      (p.1, (if positive then p.2 else -p.2) - 1) := by
  have hp : (drawingGapCollar e).toPartialEquiv.symm (drawingGapCollar e p) = p :=
    (drawingGapCollar e).toPartialEquiv.left_inv (by rw [drawingGapCollar_source]; trivial)
  unfold drawingGapCutSideCoordinates
  rw [PartialDiffeomorph.coe_trans, comp_apply, show
    (drawingGapCollar e).symm (drawingGapCollar e p) = p from hp]
  rfl

/-- Near either cut boundary, the remaining surface is the region of nonnegative
depth in these smooth coordinates (X 1493–1496). -/
theorem drawingGapCutSideCoordinates_mem_iff {n : ℕ} (e : Pants.Edge n) (positive : Bool)
    {x : Boundary (Pants.genus n)} (hx : x ∈ (drawingGapCutSideCoordinates e positive).source)
    (hside : -1 < (drawingGapCutSideCoordinates e positive x).2) :
    x ∈ drawingGapCut n ↔ 0 ≤ (drawingGapCutSideCoordinates e positive x).2 := by
  rw [drawingGapCutSideCoordinates_source] at hx
  let p := (drawingGapCollar e).symm x
  have hp : drawingGapCollar e p = x := (drawingGapCollar e).toPartialEquiv.right_inv hx
  rw [← hp, drawingGapCutSideCoordinates_apply] at hside ⊢
  exact drawingGapCollar_mem_cut_iff e p.1 p.2 positive (by linarith)

/-- At each cut boundary the angular parameter is unchanged (X 1493–1496). -/
@[simp] theorem drawingGapCutSideCoordinates_at_boundary {n : ℕ} (e : Pants.Edge n)
    (positive : Bool) (u : Circle) :
    drawingGapCutSideCoordinates e positive (drawingGapCollar e (u, if positive then 1 else -1)) =
      (u, 0) := by
  rw [drawingGapCutSideCoordinates_apply]
  cases positive <;> simp

/-- In a collar the frontier consists exactly of the two circles at
depths `-1` and `1` (X 1493–1496). -/
theorem drawingGapCollar_preimage_frontier_cut {n : ℕ} (e : Pants.Edge n) :
    drawingGapCollar e ⁻¹' frontier (drawingGapCut n) =
      univ ×ˢ ({-1, 1} : Set ℝ) := by
  rw [(drawingGapCollar_isOpenMap e).preimage_frontier_eq_frontier_preimage
    (drawingGapCollar_continuous e), drawingGapCollar_preimage_cut, frontier_univ_prod_eq,
    frontier_compl, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]

/-- The two circles in each collar exhaust the frontier of the compact cut
(X 1493–1496). -/
theorem drawingGapCut_frontier (n : ℕ) :
    frontier (drawingGapCut n) =
      ⋃ e : Pants.Edge n, drawingGapCollar e '' (univ ×ˢ ({-1, 1} : Set ℝ)) := by
  let closedAnnuli := ⋃ e : Pants.Edge n, drawingGapCollar e '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hclosed : IsClosed closedAnnuli := isClosed_iUnion_of_finite fun e =>
    ((isCompact_univ.prod isCompact_Icc).image (drawingGapCollar_continuous e)).isClosed
  have hsubset : (drawingGapCut n)ᶜ ⊆ closedAnnuli := by
    rw [drawingGapCut, compl_compl]
    exact iUnion_mono fun _ => image_mono (prod_mono_right Ioo_subset_Icc_self)
  have hfront : frontier (drawingGapCut n) ⊆ closedAnnuli := by
    rw [← frontier_compl (drawingGapCut n)]
    exact frontier_subset_closure.trans (closure_minimal hsubset hclosed)
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨e, p, _, rfl⟩ := mem_iUnion.mp (hfront hx)
    refine mem_iUnion.mpr ⟨e, p, ?_, rfl⟩
    rw [← drawingGapCollar_preimage_frontier_cut e]
    exact hx
  · intro x hx
    obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.mp hx
    rwa [← drawingGapCollar_preimage_frontier_cut e] at hp

end ExoticS4.KnotBar.PlanarHandlebody

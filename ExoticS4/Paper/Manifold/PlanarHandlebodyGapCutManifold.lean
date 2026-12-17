import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutSurface
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.HalfSpaceChart
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-! # Smooth structure on the cut planar handlebody boundary

The compact complement of the real-gap annuli has half-space charts at both ends
of every excised annulus (X 1489–1496).
-/

open TauCeti Set Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private abbrev circleDepthModel := (𝓡 1).prod 𝓘(ℝ)

private def sideCoordinates {n : ℕ} (e : Pants.Edge n) (side : Bool) (u : Circle) :
    PartialDiffeomorph (𝓡 2) (𝓡 2) (Boundary (Pants.genus n)) Plane ∞ :=
  let P := drawingGapCutSideCoordinates e side
  let Q := (extChartPartialDiffeomorph circleDepthModel ∞ (u, (0 : ℝ))).trans
    ((euclideanHalfSpaceBoundaryNormalEquiv 1).toDiffeomorph.toPartialDiffeomorph)
  (P.trans Q).restrOpen (P.source ∩ P ⁻¹' (univ ×ˢ Ioi (-1 : ℝ)))
    (P.contMDiffOn.continuousOn.isOpen_inter_preimage P.open_source
      (isOpen_univ.prod isOpen_Ioi))

private theorem sideCoordinates_normal {n : ℕ} (e : Pants.Edge n) (side : Bool)
    (u : Circle) (x : Boundary (Pants.genus n)) :
    sideCoordinates e side u x 0 = (drawingGapCutSideCoordinates e side x).2 := by
  simp [sideCoordinates,
    PartialEquiv.prod_coe, extChartAt, chartAt_self_eq]

private theorem mem_sideCoordinates_source {n : ℕ} (e : Pants.Edge n) (side : Bool)
    (u : Circle) :
    drawingGapCollar e (u, if side then 1 else -1) ∈ (sideCoordinates e side u).source := by
  simp [sideCoordinates, PartialDiffeomorph.restrOpen_source,
    drawingGapCutSideCoordinates_source, BoundarylessManifold.isInteriorPoint]

private theorem sideCoordinates_mem_iff {n : ℕ} (e : Pants.Edge n) (side : Bool) (u : Circle)
    {x : Boundary (Pants.genus n)} (hx : x ∈ (sideCoordinates e side u).source) :
    x ∈ drawingGapCut n ↔ 0 ≤ sideCoordinates e side u x 0 :=
  (drawingGapCutSideCoordinates_mem_iff e side hx.2.1 hx.2.2.2).trans
    (by rw [sideCoordinates_normal])

private def interiorTranslation (x : Plane) : Plane ≃ₘ⟮𝓡 2, 𝓡 2⟯ Plane where
  toEquiv := (Homeomorph.addRight (EuclideanSpace.single 0 (1 - x 0))).toEquiv
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

private def interiorCoordinates {n : ℕ} (x : drawingGapCut n) :
    PartialDiffeomorph (𝓡 2) (𝓡 2) (Boundary (Pants.genus n)) Plane ∞ :=
  let P := extChartPartialDiffeomorph (𝓡 2) ∞ x.val
  let Q := P.trans (interiorTranslation (P x.val)).toPartialDiffeomorph
  (Q.restrOpen (interior (drawingGapCut n)) isOpen_interior).trans
    (PartialDiffeomorph.ofOpenPartialHomeomorph
      (OpenPartialHomeomorph.ofSet {v : Plane | 0 < v 0}
        (isOpen_lt continuous_const (by fun_prop)))
      contDiff_id.contDiffOn contDiff_id.contDiffOn)

private theorem mem_interiorCoordinates_source {n : ℕ} (x : drawingGapCut n)
    (hx : x.val ∈ interior (drawingGapCut n)) : x.val ∈ (interiorCoordinates x).source := by
  simp [interiorCoordinates, interiorTranslation, PartialDiffeomorph.restrOpen_source, hx,
    BoundarylessManifold.isInteriorPoint, PartialDiffeomorph.ofOpenPartialHomeomorph]

private theorem interiorCoordinates_spec {n : ℕ} {x : drawingGapCut n}
    {w : Boundary (Pants.genus n)} (hw : w ∈ (interiorCoordinates x).source) :
    w ∈ interior (drawingGapCut n) ∧ 0 < interiorCoordinates x w 0 := by
  exact ⟨hw.1.2, hw.2⟩

private theorem exists_cutCoordinates {n : ℕ} (x : drawingGapCut n) :
    ∃ P : PartialDiffeomorph (𝓡 2) (𝓡 2) (Boundary (Pants.genus n)) Plane ∞,
      x.val ∈ P.source ∧
      (∀ w ∈ P.source, w ∈ drawingGapCut n ↔ 0 ≤ P w 0) ∧
      (P x.val 0 = 0 ↔ x.val ∈ frontier (drawingGapCut n)) := by
  by_cases hx : x.val ∈ interior (drawingGapCut n)
  · refine ⟨interiorCoordinates x, mem_interiorCoordinates_source x hx, ?_, ?_⟩
    · intro w hw
      exact iff_of_true (interior_subset (interiorCoordinates_spec hw).1)
        (interiorCoordinates_spec hw).2.le
    · exact iff_of_false (interiorCoordinates_spec (mem_interiorCoordinates_source x hx)).2.ne'
        (fun h ↦ h.2 hx)
  · have hf : x.val ∈ frontier (drawingGapCut n) := ⟨subset_closure x.property, hx⟩
    rw [drawingGapCut_frontier] at hf
    obtain ⟨e, ⟨u, t⟩, ht, he⟩ := mem_iUnion.mp hf
    have ht' : t = -1 ∨ t = 1 := by simpa using ht.2
    have hside : ∃ side : Bool, drawingGapCollar e (u, if side then 1 else -1) = x.val := by
      rcases ht' with rfl | rfl
      · exact ⟨false, he⟩
      · exact ⟨true, he⟩
    obtain ⟨side, hside⟩ := hside
    refine ⟨sideCoordinates e side u, hside ▸ mem_sideCoordinates_source e side u,
      fun _ ↦ sideCoordinates_mem_iff e side u, ?_⟩
    exact iff_of_true (by rw [← hside, sideCoordinates_normal,
      drawingGapCutSideCoordinates_at_boundary]) ⟨subset_closure x.property, hx⟩

private def cutAmbientChart {n : ℕ} (x : drawingGapCut n) :
    OpenPartialHomeomorph (Boundary (Pants.genus n)) Plane :=
  (exists_cutCoordinates x).choose.toOpenPartialHomeomorph

private theorem cutAmbientChart_mem_iff {n : ℕ} (x : drawingGapCut n) :
    ∀ w ∈ (cutAmbientChart x).source, w ∈ drawingGapCut n ↔ 0 ≤ cutAmbientChart x w 0 :=
  (exists_cutCoordinates x).choose_spec.2.1

private theorem mem_cutAmbientChart_source {n : ℕ} (x : drawingGapCut n) :
    x.val ∈ (cutAmbientChart x).source := (exists_cutCoordinates x).choose_spec.1

private def cutChartAt {n : ℕ} (x : drawingGapCut n) :
    OpenPartialHomeomorph (drawingGapCut n) (EuclideanHalfSpace (1 + 1)) :=
  (cutAmbientChart x).halfSpaceChart (cutAmbientChart_mem_iff x) x

/-- The compact cut has half-space charts with normal coordinate given by signed
collar depth at the two ends of each removed annulus (X 1489–1496). -/
instance drawingGapCutChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanHalfSpace (1 + 1)) (drawingGapCut n) where
  atlas := range cutChartAt
  chartAt := cutChartAt
  mem_chart_source x := by
    rw [cutChartAt, OpenPartialHomeomorph.halfSpaceChart_source]
    exact mem_cutAmbientChart_source x
  chart_mem_atlas x := mem_range_self x

private theorem cutAtlas_halfSpace {n : ℕ}
    (e : OpenPartialHomeomorph (drawingGapCut n) (EuclideanHalfSpace (1 + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (1 + 1)) (drawingGapCut n)) :
    ∃ (c : OpenPartialHomeomorph (Boundary (Pants.genus n)) Plane)
      (hc : ∀ w ∈ c.source, w ∈ drawingGapCut n ↔ 0 ≤ c w 0) (x : drawingGapCut n),
      c.IsExtendTransChart (𝓡 2) ∞ ∧ e = c.halfSpaceChart hc x := by
  obtain ⟨x, rfl⟩ := he
  let P := (exists_cutCoordinates x).choose
  let c := cutAmbientChart x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Boundary (Pants.genus n)) :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn c).2
      ⟨P.contMDiffOn, P.symm.contMDiffOn⟩
  exact ⟨c, cutAmbientChart_mem_iff x, x,
    ⟨c, Homeomorph.refl _, hc, contDiff_id, contDiff_id,
      (OpenPartialHomeomorph.extendTrans_modelWithCornersSelf_refl c).symm⟩, rfl⟩

/-- The actual cut of the planar handlebody surface is a smooth surface with
boundary (X 1489–1496). -/
instance drawingGapCutIsManifold (n : ℕ) : IsManifold (𝓡∂ (1 + 1)) ∞ (drawingGapCut n) :=
  isManifold_of_forall_mem_atlas_halfSpaceChart cutAtlas_halfSpace

/-- The inclusion preserves the smooth structure up to the cut boundary (X 1489–1496). -/
theorem contMDiff_drawingGapCut_val (n : ℕ) :
    ContMDiff (𝓡∂ (1 + 1)) (𝓡 2) ∞ (Subtype.val : drawingGapCut n → Boundary (Pants.genus n)) :=
  contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart cutAtlas_halfSpace

/-- The boundary of the planar handlebody induces an orientation on the cut
surface, including at the cut circles (X 1489–1496). -/
def drawingGapCutOrientation (n : ℕ) :
    TauCeti.Manifold.Orientation (𝓡∂ (1 + 1)) (drawingGapCut n) (Fin 2) :=
  (boundaryOrientation (Pants.genus n)).pullback
    ((contMDiff_drawingGapCut_val n).of_le (by simp))
    (isInvertible_mfderiv_subtypeVal_of_forall_mem_atlas_halfSpaceChart
      (by simp) (by simp) cutAtlas_halfSpace) (by simp)

/-- The intrinsic boundary is exactly the ambient frontier, hence has the two
specified circles of every collar as its full set of points (X 1489–1496). -/
theorem drawingGapCut_boundary (n : ℕ) :
    (𝓡∂ (1 + 1)).boundary (drawingGapCut n) = Subtype.val ⁻¹' frontier (drawingGapCut n) := by
  ext x
  rw [ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
    (mem_chart_source (EuclideanHalfSpace (1 + 1)) x)]
  change (cutChartAt x x).val 0 = 0 ↔ _
  rw [cutChartAt, OpenPartialHomeomorph.coe_halfSpaceChart_apply _ _
    (mem_cutAmbientChart_source x)]
  exact (exists_cutCoordinates x).choose_spec.2.2

/-- The compact cut surface has finitely many connected components (X 1489–1496). -/
instance drawingGapCutFiniteComponents (n : ℕ) : Finite (ConnectedComponents (drawingGapCut n)) :=
  letI : CompactSpace (drawingGapCut n) := isCompact_iff_compactSpace.mp (isCompact_drawingGapCut n)
  letI := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (1 + 1)) (drawingGapCut n)
  inferInstance

end ExoticS4.KnotBar.PlanarHandlebody

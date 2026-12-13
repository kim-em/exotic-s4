import ExoticS4.Paper.Manifold.RelativeHeegaardCollar
import TauCeti.Geometry.Manifold.Instances.Icc.Boundary

/-! # The topological product after negative complete compression

Reparametrize the product supplied by the exterior splitting so that its
zero face is the original boundary pointwise (X l.1445–1451, 3421–3425).
No smoothness of the complete-compression homeomorphism is needed or asserted.
The upper face still includes the question of the retained co-core end disks.
-/

open Set Topology TauCeti
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {b g : ℕ} (S : RelativeHeegaardSplitting M b g)

private theorem closure_diskProduct :
    closure (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) =
      Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rw [closure_prod_eq, Metric.isClosed_closedBall.closure_eq, closure_Ioo (by norm_num)]

/-- Every closed co-core neighborhood is in the closure of the removed
open normal slices, including both retained end disks (X l.1445–1451). -/
theorem RelativeHeegaardDiskSystem.neighborhoods_subset_closure_removed
    {k n : ℕ} {T : RelativeHeegaardSurface M k} {side : Set M}
    (D : RelativeHeegaardDiskSystem T side n) :
    D.neighborhoods ⊆ closure
      (⋃ i, D.disk i '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)) := by
  apply iUnion_subset
  intro i
  have hc : ContinuousOn (D.disk i)
      (closure (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)) :=
    (D.disk i).continuousOn.mono (closure_diskProduct.symm ▸ D.source_contains i)
  rw [← closure_diskProduct]
  exact hc.image_closure.trans (closure_mono (subset_iUnion
    (fun j : Fin n ↦ D.disk j '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)) i))

/-- The ambient interior of the cut-open side avoids the whole old
closed co-core neighborhoods, not only their removed open slices
(X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardDiskSystem.interior_cutSide_disjoint_neighborhoods
    {k n : ℕ} {T : RelativeHeegaardSurface M k} {side : Set M}
    (D : RelativeHeegaardDiskSystem T side n) :
    Disjoint (interior D.cutSide) D.neighborhoods := by
  apply disjoint_left.mpr
  intro x hx hd
  have hn : x ∈ interior
      (⋃ i, D.disk i '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1))ᶜ :=
    interior_mono (show D.cutSide ⊆
      (⋃ i, D.disk i '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1))ᶜ from
        fun _ h ↦ h.2) hx
  rw [interior_compl] at hn
  exact hn (D.neighborhoods_subset_closure_removed hd)

/-- The original boundary survives complete negative compression
(X l.1445–1451). The co-core neighborhoods lie in the intrinsic interior. -/
theorem RelativeHeegaardSplitting.boundary_subset_negativeCut :
    (𝓡∂ 3).boundary M ⊆ S.negativeDisks.cutSide := by
  exact fun x hx ↦ ⟨S.boundary_negative hx, fun h ↦
    disjoint_left.mp S.negativeDisks.neighborhoods_disjoint_boundary
      ((mem_iUnion.mp h).elim fun i hi ↦ mem_iUnion.mpr
        ⟨i, image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) hi⟩) hx⟩

private def boundaryInNegativeCut (x : (𝓡∂ 3).boundary M) : S.negativeDisks.cutSide :=
  ⟨x.val, S.boundary_subset_negativeCut x.property⟩

private def boundaryFromZero (x : (𝓡∂ 3).boundary M) : (𝓡∂ 3).boundary M :=
  ⟨(S.negativeComplete.symm (x, 0)).val,
    (S.negative_boundary _).mpr (by simp)⟩

private theorem boundaryInNegativeCut_image (x : (𝓡∂ 3).boundary M) :
    S.negativeComplete (boundaryInNegativeCut S x) =
      ((S.negativeComplete (boundaryInNegativeCut S x)).1, 0) :=
  Prod.ext rfl ((S.negative_boundary _).mp x.property)

/-- The boundary reparametrization of the given complete-compression map
(X l.1445–1451). It is topological; its inverse is the zero slice. -/
def RelativeHeegaardSplitting.negativeBoundaryHomeomorph :
    ↥((𝓡∂ 3).boundary M) ≃ₜ ↥((𝓡∂ 3).boundary M) where
  toFun x := (S.negativeComplete (boundaryInNegativeCut S x)).1
  invFun := boundaryFromZero S
  left_inv := by
    exact fun x ↦ Subtype.ext (congrArg (fun y : S.negativeDisks.cutSide ↦ y.val)
      ((congrArg S.negativeComplete.symm (boundaryInNegativeCut_image S x).symm).trans
        (S.negativeComplete.symm_apply_apply _)))
  right_inv := by
    exact fun x ↦ congrArg Prod.fst (S.negativeComplete.apply_symm_apply (x, 0))
  continuous_toFun := by fun_prop [boundaryInNegativeCut]
  continuous_invFun := by fun_prop [boundaryFromZero]

/-- The complete negative product, with the original boundary fixed
pointwise at time zero (X l.1445–1451, 3421–3425). -/
def RelativeHeegaardSplitting.negativeProductHomeomorph :
    ↥((𝓡∂ 3).boundary M) × I ≃ₜ S.negativeDisks.cutSide :=
  (S.negativeBoundaryHomeomorph.prodCongr (Homeomorph.refl I)).trans
    S.negativeComplete.symm

/-- The inclusion of that entire topological product in the original
exterior, without changing its smooth structure (X l.1445–1451). -/
def RelativeHeegaardSplitting.negativeProduct :
    C(↥((𝓡∂ 3).boundary M) × I, M) :=
  ⟨fun q ↦ (S.negativeProductHomeomorph q).val,
    continuous_subtypeVal.comp S.negativeProductHomeomorph.continuous⟩

/-- The normalized zero face is the original boundary pointwise,
rather than an unspecified self-homeomorphism of it (X l.1445–1451). -/
@[simp] theorem RelativeHeegaardSplitting.negativeProduct_zero
    (x : (𝓡∂ 3).boundary M) : S.negativeProduct (x, 0) = x.val := by
  exact congrArg (fun y : S.negativeDisks.cutSide ↦ y.val)
    ((congrArg S.negativeComplete.symm (boundaryInNegativeCut_image S x).symm).trans
      (S.negativeComplete.symm_apply_apply _))

/-- The whole cut-open negative side, including its end disks, is
parametrized by the product (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.range_negativeProduct :
    range S.negativeProduct = S.negativeDisks.cutSide := by
  exact Subset.antisymm
    (fun _ ⟨q, hq⟩ ↦ hq ▸ (S.negativeProductHomeomorph q).property)
    (fun x hx ↦ ⟨S.negativeProductHomeomorph.symm ⟨x, hx⟩,
      congrArg (fun y : S.negativeDisks.cutSide ↦ y.val)
        (S.negativeProductHomeomorph.apply_symm_apply ⟨x, hx⟩)⟩)

/-- The product is embedded in the original exterior (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.negativeProduct_embedding :
    IsEmbedding S.negativeProduct :=
  IsEmbedding.subtypeVal.comp S.negativeProductHomeomorph.isEmbedding

/-- Every product track is on the negative side (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.negativeProduct_mem_negative
    (q : ↥((𝓡∂ 3).boundary M) × I) : S.negativeProduct q ∈ S.negative :=
  (S.negativeProductHomeomorph q).property.1

private theorem negativeProductHomeomorph_complete (q : ↥((𝓡∂ 3).boundary M) × I) :
    S.negativeComplete (S.negativeProductHomeomorph q) =
      (S.negativeBoundaryHomeomorph q.1, q.2) :=
  S.negativeComplete.apply_symm_apply _

/-- All positive-time points of the complete negative product are in the
intrinsic interior of the original exterior (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.negativeProduct_mem_boundary_iff
    (q : ↥((𝓡∂ 3).boundary M) × I) :
    S.negativeProduct q ∈ (𝓡∂ 3).boundary M ↔ q.2 = 0 := by
  exact (S.negative_boundary _).trans (by rw [negativeProductHomeomorph_complete])

/-- Positive times are intrinsic interior points; no smoothness of the
product map is used (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.negativeProduct_mem_interior
    (x : (𝓡∂ 3).boundary M) {t : I} (ht : t ≠ 0) :
    S.negativeProduct (x, t) ∈ (𝓡∂ 3).interior M := by
  exact Classical.byContradiction fun h ↦ ht
    ((S.negativeProduct_mem_boundary_iff (x, t)).mp
      (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mpr h))

/-- The product avoids the removed open normal slices of every old
negative co-core. This does not assert avoidance of their retained closed
end disks (X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardSplitting.negativeProduct_notMem_removed
    (q : ↥((𝓡∂ 3).boundary M) × I) (i : Fin (g - b)) :
    S.negativeProduct q ∉
      S.negativeDisks.disk i '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
  fun h ↦ (S.negativeProductHomeomorph q).property.2 (mem_iUnion.mpr ⟨i, h⟩)

private local instance boundaryCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥((𝓡∂ 3).boundary M) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2))
    ↥((𝓡∂ (2 + 1)).boundary M))

private abbrev productModel := (𝓡 2).prod (𝓡∂ 1)

/-- Interior times in the negative product are ambient interior points
of the cut-open negative side, by invariance of domain. This is purely
topological (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.negativeProduct_mem_interior_cut
    (q : ↥((𝓡∂ 3).boundary M) × I) (ht : q.2.val ∈ Ioo (0 : ℝ) 1) :
    S.negativeProduct q ∈ interior S.negativeDisks.cutSide := by
  have hp : productModel.IsInteriorPoint q := by
    change q ∈ productModel.interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior ht⟩
  have hn := S.negativeProduct.continuous.continuousOn.image_mem_nhds_of_injOn
    («I» := productModel) (𝓡∂ 3) (by simp [finrank_euclideanSpace])
    Filter.univ_mem S.negativeProduct_embedding.injective.injOn hp
  exact mem_interior_iff_mem_nhds.mpr (by
    simpa only [image_univ, S.range_negativeProduct] using hn)

/-- Before the upper face the negative product misses the exterior
Heegaard surface (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.negativeProduct_notMem_surface
    (q : ↥((𝓡∂ 3).boundary M) × I) (ht : q.2.val ∈ Ioo (0 : ℝ) 1) :
    S.negativeProduct q ∉ range S.surface.incl := by
  exact fun h ↦ (show S.negativeProduct q ∈ frontier S.negative from
    S.negative_frontier.symm ▸ h).2
      (interior_mono sdiff_subset (S.negativeProduct_mem_interior_cut q ht))

private theorem negativeProduct_surface_ne_zero
    (q : ↥((𝓡∂ 3).boundary M) × I)
    (hq : S.negativeProduct q ∈ range S.surface.incl) : q.2 ≠ 0 :=
  fun ht ↦ ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mp
    ((S.negativeProduct_mem_boundary_iff q).mpr ht) (S.surface.range_interior hq)

/-- Every point of the exterior Heegaard surface retained after complete
negative compression occurs at the upper product face. This conclusion
needs only topology (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.negativeProduct_surface_time
    (q : ↥((𝓡∂ 3).boundary M) × I)
    (hq : S.negativeProduct q ∈ range S.surface.incl) : q.2 = 1 := by
  apply Subtype.ext
  exact le_antisymm q.2.property.2 (le_of_not_gt fun ht ↦
    S.negativeProduct_notMem_surface q
      ⟨lt_of_le_of_ne q.2.property.1 (fun hz ↦
        negativeProduct_surface_ne_zero S q hq (Subtype.ext hz.symm)), ht⟩ hq)

/-- The upper product face reaches the entire uncut part of the actual
exterior Heegaard surface (X l.1445–1451, 3421–3425). Its other points
are not identified by this assertion. -/
theorem RelativeHeegaardSplitting.surface_subset_negativeProduct_top :
    range S.surface.incl ∩ S.negativeDisks.cutSide ⊆
      range (fun x : (𝓡∂ 3).boundary M ↦ S.negativeProduct (x, 1)) := by
  intro x hx
  obtain ⟨q, hq⟩ := (S.range_negativeProduct.symm ▸ hx.2 : x ∈ range S.negativeProduct)
  exact ⟨q.1, (congrArg S.negativeProduct
    (show (q.1, (1 : I)) = q from
      Prod.ext rfl (S.negativeProduct_surface_time q (hq.symm ▸ hx.1)).symm)).trans hq⟩

/-- All interior times of the negative product avoid every old closed
co-core neighborhood, including its end disks. Invariance of domain
supplies the stronger avoidance (X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardSplitting.negativeProduct_notMem_neighborhoods
    (q : ↥((𝓡∂ 3).boundary M) × I) (ht : q.2.val ∈ Ioo (0 : ℝ) 1) :
    S.negativeProduct q ∉ S.negativeDisks.neighborhoods :=
  fun h ↦ disjoint_left.mp S.negativeDisks.interior_cutSide_disjoint_neighborhoods
    (S.negativeProduct_mem_interior_cut q ht) h

/-- If the upper endpoint avoids the old handles, its entire product
track avoids their closed neighborhoods (X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardSplitting.negativeProduct_track_avoids_neighborhoods
    (x : (𝓡∂ 3).boundary M)
    (hx : S.negativeProduct (x, 1) ∉ S.negativeDisks.neighborhoods) (t : I) :
    S.negativeProduct (x, t) ∉ S.negativeDisks.neighborhoods := by
  by_cases ht0 : t = 0
  · exact fun h ↦ disjoint_left.mp S.negativeDisks.neighborhoods_disjoint_boundary
      h ((S.negativeProduct_mem_boundary_iff (x, t)).mpr ht0)
  · by_cases ht1 : t = 1
    · simpa only [ht1] using hx
    · exact S.negativeProduct_notMem_neighborhoods (x, t)
        ⟨lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm)),
          lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))⟩

/-- The part of the exterior splitting surface outside the old negative
closed co-core neighborhoods (X l.1445–1451, 3421–3425). -/
def RelativeHeegaardSplitting.surfaceAwayNegativeDisks : Set S.surface.carrier :=
  S.surface.incl ⁻¹' S.negativeDisks.neighborhoodsᶜ

private def surfaceInNegativeCut (x : S.surfaceAwayNegativeDisks) :
    S.negativeDisks.cutSide :=
  ⟨S.surface.incl x.val,
    (show S.surface.incl x.val ∈ S.positive ∩ S.negative from
      S.meets.symm ▸ mem_range_self x.val).2,
    fun h ↦ x.property ((mem_iUnion.mp h).elim fun i hi ↦
      mem_iUnion.mpr ⟨i, image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) hi⟩)⟩

private theorem surfaceInNegativeCut_continuous : Continuous (surfaceInNegativeCut S) :=
  (S.surface.incl.continuous.comp continuous_subtypeVal).subtype_mk _

private theorem surfaceInNegativeCut_embedding : IsEmbedding (surfaceInNegativeCut S) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp (S.surface.embedding.comp IsEmbedding.subtypeVal)

/-- The original boundary point below each uncut exterior surface point,
in the normalized negative product (X l.1445–1451, 3421–3425). -/
def RelativeHeegaardSplitting.uncutSurfaceBoundary :
    C(S.surfaceAwayNegativeDisks, ↥((𝓡∂ 3).boundary M)) :=
  ⟨fun x ↦ (S.negativeProductHomeomorph.symm (surfaceInNegativeCut S x)).1,
    continuous_fst.comp
      (S.negativeProductHomeomorph.symm.continuous.comp (surfaceInNegativeCut_continuous S))⟩

private theorem surfaceInNegativeCut_product (x : S.surfaceAwayNegativeDisks) :
    S.negativeProduct (S.negativeProductHomeomorph.symm (surfaceInNegativeCut S x)) =
      S.surface.incl x.val :=
  congrArg (fun y : S.negativeDisks.cutSide ↦ y.val)
    (S.negativeProductHomeomorph.apply_symm_apply (surfaceInNegativeCut S x))

private theorem uncutSurfaceBoundary_pair (x : S.surfaceAwayNegativeDisks) :
    (S.uncutSurfaceBoundary x, (1 : I)) =
      S.negativeProductHomeomorph.symm (surfaceInNegativeCut S x) := by
  exact Prod.ext rfl (S.negativeProduct_surface_time _
    ((surfaceInNegativeCut_product S x).symm ▸ mem_range_self x.val)).symm

/-- The boundary coordinates of the uncut surface form an embedding,
as follows by restricting the complete-compression homeomorphism
(X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.uncutSurfaceBoundary_embedding :
    IsEmbedding S.uncutSurfaceBoundary := by
  have he := S.negativeProductHomeomorph.symm.isEmbedding.comp
    (surfaceInNegativeCut_embedding S)
  have hp : (fun x ↦ (S.uncutSurfaceBoundary x, (1 : I))) =
      S.negativeProductHomeomorph.symm ∘ surfaceInNegativeCut S :=
    funext (uncutSurfaceBoundary_pair S)
  have hprod : IsEmbedding (fun x ↦ (S.uncutSurfaceBoundary x, (1 : I))) := hp.symm ▸ he
  exact (isEmbedding_prodMkLeft (1 : I)).of_comp_iff.mp hprod

/-- A topological product reaching the actual exterior splitting surface
outside its old negative handle neighborhoods. Its upper face is fixed
pointwise, and its entire image avoids those neighborhoods
(X l.1445–1451, 3421–3425, 3532–3541). -/
def RelativeHeegaardSplitting.uncutSurfaceProduct : C(S.surfaceAwayNegativeDisks × I, M) :=
  S.negativeProduct.comp
    ⟨fun q ↦ (S.uncutSurfaceBoundary q.1, q.2),
      (S.uncutSurfaceBoundary.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- The product to the uncut splitting surface is embedded in the
original exterior (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.uncutSurfaceProduct_embedding :
    IsEmbedding S.uncutSurfaceProduct :=
  S.negativeProduct_embedding.comp (S.uncutSurfaceBoundary_embedding.prodMap IsEmbedding.id)

/-- The upper product face is the original exterior Heegaard surface
pointwise on the uncut part (X l.3421–3425). -/
@[simp] theorem RelativeHeegaardSplitting.uncutSurfaceProduct_one
    (x : S.surfaceAwayNegativeDisks) :
    S.uncutSurfaceProduct (x, 1) = S.surface.incl x.val := by
  exact (congrArg S.negativeProduct (uncutSurfaceBoundary_pair S x)).trans
    (surfaceInNegativeCut_product S x)

/-- The lower product face lies on the original exterior boundary,
with its explicit normalized coordinate (X l.1445–1451). -/
@[simp] theorem RelativeHeegaardSplitting.uncutSurfaceProduct_zero
    (x : S.surfaceAwayNegativeDisks) :
    S.uncutSurfaceProduct (x, 0) = (S.uncutSurfaceBoundary x).val :=
  S.negativeProduct_zero _

/-- The whole product to the uncut exterior surface avoids all old
negative closed co-core neighborhoods, including their end disks
(X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardSplitting.uncutSurfaceProduct_notMem_neighborhoods
    (x : S.surfaceAwayNegativeDisks) (t : I) :
    S.uncutSurfaceProduct (x, t) ∉ S.negativeDisks.neighborhoods := by
  exact S.negativeProduct_track_avoids_neighborhoods (S.uncutSurfaceBoundary x)
    ((S.uncutSurfaceProduct_one x).symm ▸ x.property) t

/-- The product meets the old positive handlebody exactly at its
upper splitting-surface face (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.uncutSurfaceProduct_mem_positive_iff
    (x : S.surfaceAwayNegativeDisks) (t : I) :
    S.uncutSurfaceProduct (x, t) ∈ S.positive ↔ t = 1 := by
  constructor
  · intro hp
    exact S.negativeProduct_surface_time (S.uncutSurfaceBoundary x, t)
      (S.meets ▸ ⟨hp, S.negativeProduct_mem_negative (S.uncutSurfaceBoundary x, t)⟩)
  · rintro rfl
    exact (S.uncutSurfaceProduct_one x).symm ▸
      (show S.surface.incl x.val ∈ S.positive from
        (show S.surface.incl x.val ∈ S.positive ∩ S.negative from
          S.meets.symm ▸ mem_range_self x.val).1)

end ExoticS4.KnotBar

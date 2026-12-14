import ExoticS4.Paper.Manifold.RelativeHeegaardDisks
import ExoticS4.Paper.Manifold.RelativeHeegaardProduct
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! # Selecting surface disks for the additional boundary handle

X l.1445–1451, 3421–3425. Smooth coordinates on the exterior splitting
surface can be chosen away from every old negative co-core neighborhood.
The associated topological negative products reach the actual surface.
This does not identify the selected lower disks with the satellite feet.
-/

open Set Topology Manifold TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {b g : ℕ}
  (S : RelativeHeegaardSplitting M b g)

/-- There are smooth surface coordinates defined beyond a closed radius-four
disk, whose entire disk avoids the old negative co-core neighborhoods.
These are coordinates in the original smooth surface (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.exists_uncutSurfaceCoordinates :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S.surface.carrier ∞,
      closedBall (0 : ℂ) 4 ⊆ e.source ∧
      e '' closedBall (0 : ℂ) 4 ⊆ S.surfaceAwayNegativeDisks := by
  obtain ⟨x, hx⟩ := S.negativeDisks.surface_compl_neighborhoods_nonempty
  have hU : IsOpen S.surfaceAwayNegativeDisks :=
    S.negativeDisks.isCompact_neighborhoods.isClosed.isOpen_compl.preimage
      S.surface.incl.continuous
  let κ := ((chartAt ℂ x).toPartialDiffeomorphOfMemMaximalAtlas
    (IsManifold.chart_mem_maximalAtlas («I» := 𝓘(ℝ, ℂ)) (n := ∞) x)).restrOpen
      S.surfaceAwayNegativeDisks hU
  have hxκ : x ∈ κ.source := ⟨by simp, hx⟩
  obtain ⟨r, hr, hrκ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (κ.open_target.mem_nhds (κ.map_source hxκ))
  let a := Diffeomorph.smulAdd (𝕜 := ℝ) ∞ (r / 4) (κ x) (ne_of_gt (by positivity))
  have ha : ∀ z ∈ closedBall (0 : ℂ) 4, a z ∈ κ.target := fun z hz ↦ hrκ (by
    simp only [mem_closedBall, dist_eq_norm, a, Diffeomorph.smulAdd_apply,
      add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < r / 4 by positivity)]
    nlinarith [show ‖z‖ ≤ 4 from (mem_closedBall_zero_iff.mp hz)])
  refine ⟨a.toPartialDiffeomorph.trans κ.symm, fun z hz ↦ ⟨mem_univ _, ha z hz⟩, ?_⟩
  exact fun _ ⟨z, hz, he⟩ ↦ he ▸ (κ.map_target (ha z hz)).2

/-- Chosen smooth coordinates for the two surface disks of the additional
boundary handle, away from the old negative co-cores (X l.1445–1451). -/
def RelativeHeegaardSplitting.uncutSurfaceCoordinates :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S.surface.carrier ∞ :=
  S.exists_uncutSurfaceCoordinates.choose

/-- The chosen coordinates extend beyond the full closed radius-four disk
(X l.1445–1451). -/
theorem RelativeHeegaardSplitting.uncutSurfaceCoordinates_source :
    closedBall (0 : ℂ) 4 ⊆ S.uncutSurfaceCoordinates.source :=
  S.exists_uncutSurfaceCoordinates.choose_spec.1

/-- All points of that coordinate disk avoid the old closed negative
co-core neighborhoods (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.uncutSurfaceCoordinates_image :
    S.uncutSurfaceCoordinates '' closedBall (0 : ℂ) 4 ⊆ S.surfaceAwayNegativeDisks :=
  S.exists_uncutSurfaceCoordinates.choose_spec.2

private def diskCenter (i : Fin 2) : ℂ := if i = 0 then -2 else 2

private theorem norm_diskCenter (i : Fin 2) : ‖diskCenter i‖ = 2 := by
  simp [diskCenter, apply_ite]

private def diskTranslation (i : Fin 2) : ℂ ≃ₘ[ℝ] ℂ :=
  Diffeomorph.smulAdd ∞ (1 : ℝ) (diskCenter i) one_ne_zero

private theorem diskTranslation_apply (i : Fin 2) (z : ℂ) :
    diskTranslation i z = z + diskCenter i := by
  simp [diskTranslation]

private theorem diskTranslation_mem (i : Fin 2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskTranslation i z ∈ closedBall (0 : ℂ) 4 := by
  exact mem_closedBall_zero_iff.mpr ((diskTranslation_apply i z).symm ▸
    (norm_add_le z (diskCenter i)).trans ((add_le_add (mem_closedBall_zero_iff.mp hz)
      (norm_diskCenter i).le).trans (by norm_num)))

private theorem diskTranslation_mem_two (i : Fin 2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2) :
    diskTranslation i z ∈ closedBall (0 : ℂ) 4 := by
  exact mem_closedBall_zero_iff.mpr ((diskTranslation_apply i z).symm ▸
    (norm_add_le z (diskCenter i)).trans ((add_le_add (mem_closedBall_zero_iff.mp hz)
      (norm_diskCenter i).le).trans (by norm_num)))

/-- Smooth coordinates extending each selected surface disk. The two disks
lie in one smooth surface coordinate neighborhood, at centers `-2` and `2`
before rescaling (X l.1445–1451). -/
def RelativeHeegaardSplitting.surfaceDiskCoordinates (i : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S.surface.carrier ∞ :=
  (diskTranslation i).toPartialDiffeomorph.trans S.uncutSurfaceCoordinates

private theorem surfaceDiskCoordinates_source_two (i : Fin 2) :
    closedBall (0 : ℂ) 2 ⊆ (S.surfaceDiskCoordinates i).source :=
  fun _ hz ↦ ⟨mem_univ _, S.uncutSurfaceCoordinates_source (diskTranslation_mem_two i hz)⟩

/-- Extend each selected disk to the open disk of radius two in its
original smooth coordinates, still away from the old negative co-cores
(X l.1445–1451). -/
def RelativeHeegaardSplitting.surfaceDiskExtension (i : Fin 2) :
    C(ball (0 : ℂ) 2, S.surfaceAwayNegativeDisks) where
  toFun z := ⟨S.surfaceDiskCoordinates i z.val,
    S.uncutSurfaceCoordinates_image ⟨diskTranslation i z.val,
      diskTranslation_mem_two i (ball_subset_closedBall z.property), rfl⟩⟩
  continuous_toFun :=
    ((S.surfaceDiskCoordinates i).contMDiffOn.continuousOn.comp_continuous
      continuous_subtypeVal (fun z ↦ surfaceDiskCoordinates_source_two S i
        (ball_subset_closedBall z.property))).subtype_mk _

/-- The lower-disk coordinates extend to embedded open neighborhoods of
the entire selected disks; no smoothness of the negative product is used
(X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskExtension_embedding (i : Fin 2) :
    IsEmbedding (S.surfaceDiskExtension i) := by
  exact IsEmbedding.subtypeVal.of_comp_iff.mp
    ((S.surfaceDiskCoordinates i).toOpenPartialHomeomorph.isEmbedding_restrict.comp
      (IsEmbedding.inclusion (fun _ hz ↦ surfaceDiskCoordinates_source_two S i
        (ball_subset_closedBall hz))))

private theorem diskCenters_distance {i j : Fin 2} (hij : i ≠ j) :
    2 + 2 ≤ dist (diskCenter i) (diskCenter j) := by
  fin_cases i <;> fin_cases j <;> norm_num [diskCenter, dist_eq_norm] at *

/-- The enlarged open disk neighborhoods of the two selected disks are
disjoint, allowing independent supported boundary motions (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskExtension_disjoint : Pairwise fun i j ↦
    Disjoint (range (S.surfaceDiskExtension i)) (range (S.surfaceDiskExtension j)) :=
  fun i j hij ↦ disjoint_range_iff.mpr fun x y h ↦
    have he : diskTranslation i x.val = diskTranslation j y.val :=
      S.uncutSurfaceCoordinates.toPartialEquiv.injOn
        (S.uncutSurfaceCoordinates_source
          (diskTranslation_mem_two i (ball_subset_closedBall x.property)))
        (S.uncutSurfaceCoordinates_source
          (diskTranslation_mem_two j (ball_subset_closedBall y.property)))
        (congrArg Subtype.val h)
    have hx : diskTranslation i x.val ∈ ball (diskCenter i) 2 := by
      simpa only [diskTranslation_apply, mem_ball, dist_eq_norm, add_sub_cancel_right]
        using (mem_ball_zero_iff.mp x.property)
    have hy : diskTranslation j y.val ∈ ball (diskCenter j) 2 := by
      simpa only [diskTranslation_apply, mem_ball, dist_eq_norm, add_sub_cancel_right]
        using (mem_ball_zero_iff.mp y.property)
    disjoint_left.mp (ball_disjoint_ball (diskCenters_distance hij)) hx (he.symm ▸ hy)

/-- Each selected disk has smooth coordinates on a neighborhood of the
entire closed disk (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskCoordinates_source (i : Fin 2) :
    closedBall (0 : ℂ) 1 ⊆ (S.surfaceDiskCoordinates i).source :=
  fun _ hz ↦ ⟨mem_univ _, S.uncutSurfaceCoordinates_source (diskTranslation_mem i hz)⟩

/-- Each selected surface disk avoids every old negative closed co-core
neighborhood (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskCoordinates_image (i : Fin 2) :
    S.surfaceDiskCoordinates i '' closedBall (0 : ℂ) 1 ⊆ S.surfaceAwayNegativeDisks :=
  fun _ ⟨z, hz, he⟩ ↦ he ▸
    S.uncutSurfaceCoordinates_image ⟨diskTranslation i z, diskTranslation_mem i hz, rfl⟩

private theorem diskCenters_separated : Pairwise fun i j : Fin 2 ↦
    Disjoint (closedBall (diskCenter i) 1) (closedBall (diskCenter j) 1) := by
  intro i j hij
  apply closedBall_disjoint_closedBall
  fin_cases i <;> fin_cases j <;> norm_num [diskCenter, dist_eq_norm] at *

/-- The two selected smooth surface disks are disjoint, including their
whole boundary circles (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskCoordinates_disjoint : Pairwise fun i j ↦
    Disjoint (S.surfaceDiskCoordinates i '' closedBall (0 : ℂ) 1)
      (S.surfaceDiskCoordinates j '' closedBall (0 : ℂ) 1) := by
  intro i j hij
  apply disjoint_image_image
  intro z hz w hw he
  have he' : diskTranslation i z = diskTranslation j w :=
    S.uncutSurfaceCoordinates.toPartialEquiv.injOn
      (S.uncutSurfaceCoordinates_source (diskTranslation_mem i hz))
      (S.uncutSurfaceCoordinates_source (diskTranslation_mem j hw)) he
  have hzi : diskTranslation i z ∈ closedBall (diskCenter i) 1 := by
    simpa only [diskTranslation_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      using mem_closedBall_zero_iff.mp hz
  have hwj : diskTranslation j w ∈ closedBall (diskCenter j) 1 := by
    simpa only [diskTranslation_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      using mem_closedBall_zero_iff.mp hw
  exact disjoint_left.mp (diskCenters_separated hij) hzi (he'.symm ▸ hwj)

/-- The selected closed surface disk, with codomain restricted to the part
away from all old negative co-core neighborhoods (X l.1445–1451). -/
def RelativeHeegaardSplitting.surfaceDisk (i : Fin 2) :
    C(closedBall (0 : ℂ) 1, S.surfaceAwayNegativeDisks) where
  toFun z := ⟨S.surfaceDiskCoordinates i z.val,
    S.surfaceDiskCoordinates_image i ⟨z.val, z.property, rfl⟩⟩
  continuous_toFun :=
    ((S.surfaceDiskCoordinates i).contMDiffOn.continuousOn.comp_continuous
      continuous_subtypeVal (fun z ↦ S.surfaceDiskCoordinates_source i z.property)).subtype_mk _

/-- Each complete selected disk embeds as a closed subset of the uncut
surface (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDisk_closed (i : Fin 2) :
    IsClosedEmbedding (S.surfaceDisk i) := by
  apply (S.surfaceDisk i).continuous.isClosedEmbedding
  exact fun x y h ↦ Subtype.ext ((S.surfaceDiskCoordinates i).toPartialEquiv.injOn
    (S.surfaceDiskCoordinates_source i x.property)
    (S.surfaceDiskCoordinates_source i y.property) (congrArg Subtype.val h))

/-- The selected surface coordinates are smooth as maps to the original
exterior on an open neighborhood of the whole disk (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskCoordinates_ambient_smooth (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞
      (S.surface.incl ∘ S.surfaceDiskCoordinates i) (S.surfaceDiskCoordinates i).source :=
  S.surface.incl_smooth.comp_contMDiffOn (S.surfaceDiskCoordinates i).contMDiffOn

/-- The selected surface disks have injective ambient differential,
using the original exterior surface immersion (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskCoordinates_ambient_immersive (i : Fin 2)
    {z : ℂ} (hz : z ∈ (S.surfaceDiskCoordinates i).source) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3)
      (S.surface.incl ∘ S.surfaceDiskCoordinates i) z) := by
  rw [mfderiv_comp z (S.surface.incl_smooth.mdifferentiable (by simp) _)
    ((S.surfaceDiskCoordinates i).mdifferentiableAt (by simp) hz)]
  exact (S.surface.incl_immersive _).comp
    ((S.surfaceDiskCoordinates i).isInvertible_mfderiv (by simp) hz).injective

/-- The two selected closed disks are disjoint in the uncut surface
(X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDisk_disjoint : Pairwise fun i j ↦
    Disjoint (range (S.surfaceDisk i)) (range (S.surfaceDisk j)) := by
  exact fun _ _ hij ↦ disjoint_range_iff.mpr fun x y h ↦
    disjoint_left.mp (S.surfaceDiskCoordinates_disjoint hij)
      ⟨x.val, x.property, rfl⟩
      ⟨y.val, y.property, (congrArg Subtype.val h).symm⟩

/-- The topological product carrying a selected boundary disk to the
corresponding smooth exterior surface disk (X l.1445–1451, 3421–3425). -/
def RelativeHeegaardSplitting.surfaceDiskProduct (i : Fin 2) :
    C(closedBall (0 : ℂ) 1 × I, M) :=
  S.uncutSurfaceProduct.comp ((S.surfaceDisk i).prodMap (ContinuousMap.id I))

/-- The whole product to each selected disk is a closed embedding in the
original exterior (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.surfaceDiskProduct_closed (i : Fin 2) :
    IsClosedEmbedding (S.surfaceDiskProduct i) := by
  exact (S.surfaceDiskProduct i).continuous.isClosedEmbedding
    (S.uncutSurfaceProduct_embedding.comp
      ((S.surfaceDisk_closed i).isEmbedding.prodMap IsEmbedding.id)).injective

/-- The two complete products are disjoint, including both end disks
(X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardSplitting.surfaceDiskProduct_disjoint : Pairwise fun i j ↦
    Disjoint (range (S.surfaceDiskProduct i)) (range (S.surfaceDiskProduct j)) := by
  exact fun _ _ hij ↦ disjoint_range_iff.mpr fun x y h ↦
    disjoint_range_iff.mp (S.surfaceDisk_disjoint hij) x.1 y.1
      (congrArg Prod.fst (S.uncutSurfaceProduct_embedding.injective h))

/-- Every selected disk product avoids all old closed negative co-core
neighborhoods for its entire length (X l.1445–1451, 3532–3541). -/
theorem RelativeHeegaardSplitting.surfaceDiskProduct_notMem_neighborhoods (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) :
    S.surfaceDiskProduct i q ∉ S.negativeDisks.neighborhoods :=
  S.uncutSurfaceProduct_notMem_neighborhoods (S.surfaceDisk i q.1) q.2

/-- The upper product face is exactly the selected smooth surface disk,
with its parametrization retained pointwise (X l.3421–3425). -/
@[simp] theorem RelativeHeegaardSplitting.surfaceDiskProduct_one (i : Fin 2)
    (z : closedBall (0 : ℂ) 1) :
    S.surfaceDiskProduct i (z, 1) = S.surface.incl (S.surfaceDiskCoordinates i z.val) :=
  S.uncutSurfaceProduct_one (S.surfaceDisk i z)

/-- Each selected disk product meets the positive handlebody exactly at
its upper face (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.surfaceDiskProduct_mem_positive_iff (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) :
    S.surfaceDiskProduct i q ∈ S.positive ↔ q.2 = 1 :=
  S.uncutSurfaceProduct_mem_positive_iff (S.surfaceDisk i q.1) q.2

/-- The selected disks on the original exterior boundary, obtained from
the normalized negative product (X l.1445–1451). -/
def RelativeHeegaardSplitting.surfaceDiskBoundary (i : Fin 2) :
    C(closedBall (0 : ℂ) 1, ↥((𝓡∂ 3).boundary M)) :=
  S.uncutSurfaceBoundary.comp (S.surfaceDisk i)

/-- Each selected lower disk is closed embedded in the original exterior
boundary. Its parametrization need only be topological (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskBoundary_closed (i : Fin 2) :
    IsClosedEmbedding (S.surfaceDiskBoundary i) := by
  exact (S.surfaceDiskBoundary i).continuous.isClosedEmbedding
    (S.uncutSurfaceBoundary_embedding.comp (S.surfaceDisk_closed i).isEmbedding).injective

/-- The selected lower disks are disjoint on the original exterior
boundary (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskBoundary_disjoint : Pairwise fun i j ↦
    Disjoint (range (S.surfaceDiskBoundary i)) (range (S.surfaceDiskBoundary j)) := by
  exact fun _ _ hij ↦ disjoint_range_iff.mpr fun x y h ↦
    disjoint_range_iff.mp (S.surfaceDisk_disjoint hij) x y
      (S.uncutSurfaceBoundary_embedding.injective h)

/-- The lower product face is the selected original boundary disk,
pointwise with the same disk parameter (X l.1445–1451). -/
@[simp] theorem RelativeHeegaardSplitting.surfaceDiskProduct_zero (i : Fin 2)
    (z : closedBall (0 : ℂ) 1) :
    S.surfaceDiskProduct i (z, 0) = (S.surfaceDiskBoundary i z).val :=
  S.uncutSurfaceProduct_zero (S.surfaceDisk i z)

/-- The selected products lie entirely in the old negative compression
body (X l.1445–1451, 3421–3425). -/
theorem RelativeHeegaardSplitting.surfaceDiskProduct_mem_negative (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) : S.surfaceDiskProduct i q ∈ S.negative :=
  S.negativeProduct_mem_negative (S.surfaceDiskBoundary i q.1, q.2)

/-- Only the lower face of each selected product lies on the original
exterior boundary (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.surfaceDiskProduct_mem_boundary_iff (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) :
    S.surfaceDiskProduct i q ∈ (𝓡∂ 3).boundary M ↔ q.2 = 0 :=
  S.negativeProduct_mem_boundary_iff (S.surfaceDiskBoundary i q.1, q.2)

end ExoticS4.KnotBar

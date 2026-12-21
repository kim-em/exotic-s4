import ExoticS4.Lib.Simplicial.ShrunkStar
import ExoticS4.Paper.Manifold.KnotBarPantsSphereFaces
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Ball.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Closed disks in the C7 sphere faces

For X 1489–1496, shrink each closed vertex star in the finite stellar
triangulation by `x ↦ x/4 + 3v/4`. The spherical link gives a parametrization
by the closed two-ball, with its complete boundary retained. Transport to
the existing sphere is topological. Smooth parametrizations and rounding
of the graph exterior are not supplied by these homeomorphisms.
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set
open ExoticS4.FiniteSimplicial

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The original finite realization in the same unit sphere as the dual
graph (X 1489–1496). -/
def originalSphereHomeomorph (n : ℕ) : Realization (sphereAbstractComplex n) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (sphereIntrinsicHomeomorph n).trans (sphereHomeomorph n)

/-- The actual link of each original vertex is a circle, by the proved
stellar sphere construction (X 1489–1504). -/
def vertexLinkSphereHomeomorph {n : ℕ} (v : Vertex n) :
    geometricLink (sphereAbstractComplex n) v ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.setCongr
    (t := {x : Realization (sphereAbstractComplex n) |
      x.val.support ∈ link (sphereAbstractComplex n).toPreAbstractSimplicialComplex {v}})
    (Set.ext (mem_geometricLink_iff (sphereAbstractComplex n) v))).trans
    (Classical.choice (((isCombinatorialSphere_sphereComplex n).isCombinatorialSphere_link_singleton
      (n := 1) (singleton_mem_sphereComplex v)).nonempty_homeomorph_sphere link_le))

/-- Radial closed-ball coordinates on the entire closed vertex star
(X 1489–1496). This is a homeomorphism, with no smooth assertion. -/
def vertexStarBallHomeomorph {n : ℕ} (v : Vertex n) :
    (sphereAbstractComplex n).closedStarRealization {v} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  closedStarHomeomorphClosedBall
    ((sphereAbstractComplex n).isCompact_closedStarRealization (Set.toFinite _))
    (vertexLinkSphereHomeomorph v)

/-- The closed face region is the image of the shrunken finite closed
star, rather than the open complementary face (X 1489–1496). -/
def sphereClosedFaceDisk {n : ℕ} (v : Vertex n) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  originalSphereHomeomorph n '' shrunkStar (sphereAbstractComplex n) v

/-- The full closed unit disk parametrizes the chosen face region
(X 1489–1496). -/
def closedFaceDiskHomeomorph {n : ℕ} (v : Vertex n) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphereClosedFaceDisk v :=
  ((vertexStarBallHomeomorph v).symm.trans
    (shrinkStarHomeomorph (sphereAbstractComplex n) v)).trans
      ((originalSphereHomeomorph n).image _)

/-- The closed disk is compact in the specified sphere (X 1489–1496). -/
theorem isCompact_sphereClosedFaceDisk {n : ℕ} (v : Vertex n) :
    IsCompact (sphereClosedFaceDisk v) :=
  (isCompact_shrunkStar (sphereAbstractComplex n) v).image
    (originalSphereHomeomorph n).continuous

/-- All chosen closed face disks are pairwise disjoint (X 1489–1496). -/
theorem pairwise_disjoint_sphereClosedFaceDisk (n : ℕ) :
    Pairwise (fun v w : Vertex n => Disjoint (sphereClosedFaceDisk v) (sphereClosedFaceDisk w)) :=
  fun _ _ h => Set.disjoint_image_of_injective (originalSphereHomeomorph n).injective
    (pairwise_disjoint_shrunkStar (sphereAbstractComplex n) h)

/-- The closed face disk parametrization as a map into the actual sphere
(X 1489–1496). -/
def closedFaceDiskParam {n : ℕ} (v : Vertex n) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Subtype.val ∘ closedFaceDiskHomeomorph v

/-- The full disk parametrization is a closed embedding (X 1489–1496). -/
theorem isClosedEmbedding_closedFaceDiskParam {n : ℕ} (v : Vertex n) :
    Topology.IsClosedEmbedding (closedFaceDiskParam v) :=
  (isCompact_sphereClosedFaceDisk v).isClosed.isClosedEmbedding_subtypeVal.comp
    (closedFaceDiskHomeomorph v).isClosedEmbedding

/-- The chosen sphere parametrization agrees pointwise with the affine
contraction in the original finite geometry (X 1489–1496). -/
theorem closedFaceDiskParam_eq {n : ℕ} (v : Vertex n)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    closedFaceDiskParam v z = originalSphereHomeomorph n
      (shrinkStar (sphereAbstractComplex n) v ((vertexStarBallHomeomorph v).symm z)) := rfl

/-- The radial ball coordinates measure the mass outside the vertex
(X 1489–1496). -/
theorem vertexStarBallHomeomorph_norm {n : ℕ} (v : Vertex n)
    (x : (sphereAbstractComplex n).closedStarRealization {v}) :
    ‖(vertexStarBallHomeomorph v x).val‖ = 1 - x.val.val v :=
  norm_closedStarHomeomorphClosedBall _ _ x

/-- The inverse radial coordinates retain the whole sphere boundary
(X 1489–1496). -/
theorem vertexStarBallHomeomorph_symm_coordinate {n : ℕ} (v : Vertex n)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((vertexStarBallHomeomorph v).symm z).val.val v = 1 - ‖z.val‖ := by
  linarith [show ‖z.val‖ = 1 - ((vertexStarBallHomeomorph v).symm z).val.val v from
    by simpa using vertexStarBallHomeomorph_norm v ((vertexStarBallHomeomorph v).symm z)]

private theorem singleton_subdivisionFace_set {n : ℕ} (v : Vertex n) :
    {σ : TauCeti.SetLike.Face (sphereAbstractComplex n) | σ.val ∈ simplex {v}} =
      {dualFaceVertex v} := by
  ext σ
  change σ.val ∈ (simplex {v}).faces ↔ σ = dualFaceVertex v
  simp [faces_simplex_singleton, dualFaceVertex, Subtype.ext_iff]

/-- The original face label agrees with the corresponding barycentric
open dual face (X 1493–1496). -/
theorem subdivision_mem_dualFace_iff {n : ℕ} (v : Vertex n)
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex)) :
    x ∈ openDualFace v ↔ barycentricSubdivisionRealizationHomeomorph (sphereAbstractComplex n) x ∈
      (sphereAbstractComplex n).openSimplicialNeighborhood (simplex {v}) := by
  simp only [barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff
      (sphereAbstractComplex n),
    singleton_subdivisionFace_set v, openStarRealizationSet_singleton, openDualFace]

private theorem shrinkStar_mem_faceNeighborhood {n : ℕ} (v : Vertex n)
    (x : (sphereAbstractComplex n).closedStarRealization {v}) :
    shrinkStar (sphereAbstractComplex n) v x ∈
      (sphereAbstractComplex n).openSimplicialNeighborhood (simplex {v}) :=
  ⟨{v}, singleton_mem_simplex.mpr (Finset.mem_singleton_self v),
    fun w => Finset.mem_singleton.trans (shrinkStar_max_iff (sphereAbstractComplex n) v x w).symm⟩

/-- The shrunken finite star lies in the correctly labelled barycentric
dual face (X 1493–1496). -/
theorem shrinkStar_mem_openDualFace {n : ℕ} (v : Vertex n)
    (x : (sphereAbstractComplex n).closedStarRealization {v}) :
    (barycentricSubdivisionRealizationHomeomorph (sphereAbstractComplex n)).symm
      (shrinkStar (sphereAbstractComplex n) v x) ∈ openDualFace v := by
  simpa only [subdivision_mem_dualFace_iff, Homeomorph.apply_symm_apply] using
    shrinkStar_mem_faceNeighborhood v x

/-- Each closed disk lies inside its own original open dual face
(X 1493–1496). In particular the disks are genuinely shrunken faces. -/
theorem sphereClosedFaceDisk_subset_dualFace {n : ℕ} (v : Vertex n) :
    sphereClosedFaceDisk v ⊆ sphereDualFace v :=
  fun _ ⟨a, ⟨x, hx⟩, hy⟩ =>
    ⟨(barycentricSubdivisionRealizationHomeomorph (sphereAbstractComplex n)).symm
      (shrinkStar (sphereAbstractComplex n) v x), shrinkStar_mem_openDualFace v x,
      by simpa only [subdivisionSphereHomeomorph, originalSphereHomeomorph,
        Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using
          (congrArg (originalSphereHomeomorph n) hx).trans hy⟩

/-- Every point of every closed face disk avoids the specified embedded
dual graph (X 1493–1496). -/
theorem sphereClosedFaceDisk_subset_graphComplement {n : ℕ} (v : Vertex n) :
    sphereClosedFaceDisk v ⊆ (Set.range (dualGraphInSphere n))ᶜ :=
  fun x hx => (Set.ext_iff.mp (compl_range_dualGraphInSphere n) x).mpr
    (Set.mem_iUnion.mpr ⟨v, sphereClosedFaceDisk_subset_dualFace v hx⟩)

/-- The disk radius has an exact formula in the original finite
barycentric coordinates (X 1489–1496). -/
theorem closedFaceDiskParam_coordinate {n : ℕ} (v : Vertex n)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((originalSphereHomeomorph n).symm (closedFaceDiskParam v z)).val v =
      1 - ‖z.val‖ / 4 := by
  simp only [closedFaceDiskParam_eq, Homeomorph.symm_apply_apply, shrinkStar_apply,
    ite_true, vertexStarBallHomeomorph_symm_coordinate]
  ring

/-- The full boundary circle is detected by an exact barycentric
coordinate equation (X 1489–1496). -/
theorem closedFaceDiskParam_boundary_iff {n : ℕ} (v : Vertex n)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((originalSphereHomeomorph n).symm (closedFaceDiskParam v z)).val v = 3 / 4 ↔
      ‖z.val‖ = 1 :=
  ⟨fun h => by linarith [closedFaceDiskParam_coordinate v z],
    fun h => by linarith [closedFaceDiskParam_coordinate v z]⟩

/-- The complete boundary circle of the closed disk parametrization
(X 1489–1496). -/
def closedFaceCircleParam {n : ℕ} (v : Vertex n)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  closedFaceDiskParam v ⟨q.val, mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp q.property).le⟩

/-- Every complete boundary circle is closed embedded (X 1489–1496). -/
theorem isClosedEmbedding_closedFaceCircleParam {n : ℕ} (v : Vertex n) :
    Topology.IsClosedEmbedding (closedFaceCircleParam v) :=
  ((isClosedEmbedding_closedFaceDiskParam v).continuous.comp
    (continuous_subtypeVal.subtype_mk _)).isClosedEmbedding
      (fun _ _ h => Subtype.ext (congrArg
        (fun z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => z.val)
        ((isClosedEmbedding_closedFaceDiskParam v).injective h)))

/-- The original face centre has exactly its original vertex label
(X 1493–1496). -/
theorem sphereFaceCentre_eq_original_vertex {n : ℕ} (v : Vertex n) :
    sphereFaceCentre v = originalSphereHomeomorph n (vertex (sphereAbstractComplex n) v) :=
  congrArg (originalSphereHomeomorph n) (Subtype.ext
    ((barycentricSubdivisionRealizationMap_vertex
      (sphereAbstractComplex n) (dualFaceVertex v)).trans
      (Finsupp.ext fun w => by
        simp [faceBarycenter_apply, dualFaceVertex, Finsupp.single_apply, eq_comm])))

/-- Each original face-crossing point belongs to its closed face disk
(X 1493–1496). -/
theorem sphereFaceCentre_mem_closedDisk {n : ℕ} (v : Vertex n) :
    sphereFaceCentre v ∈ sphereClosedFaceDisk v :=
  ⟨vertex (sphereAbstractComplex n) v,
    ⟨starApex (sphereAbstractComplex n) v, shrinkStar_apex (sphereAbstractComplex n) v⟩,
    (sphereFaceCentre_eq_original_vertex v).symm⟩

/-- Every point of the complete parametrized circle belongs to its closed
face disk (X 1489–1496). -/
theorem closedFaceCircleParam_mem_disk {n : ℕ} (v : Vertex n)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    closedFaceCircleParam v q ∈ sphereClosedFaceDisk v :=
  (closedFaceDiskHomeomorph v ⟨q.val, mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp q.property).le⟩).property

/-- The exact original coordinate on every point of the parametrized
circle (X 1489–1496). -/
theorem closedFaceCircleParam_coordinate {n : ℕ} (v : Vertex n)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((originalSphereHomeomorph n).symm (closedFaceCircleParam v q)).val v = 3 / 4 :=
  (closedFaceDiskParam_boundary_iff v _).mpr (mem_sphere_zero_iff_norm.mp q.property)

/-- The parametrized circle exhausts exactly the radius-one points of
the closed face disk, with no omitted arc (X 1489–1496). -/
theorem range_closedFaceCircleParam {n : ℕ} (v : Vertex n) :
    range (closedFaceCircleParam v) = {x | x ∈ sphereClosedFaceDisk v ∧
      ((originalSphereHomeomorph n).symm x).val v = 3 / 4} :=
  Set.Subset.antisymm
    (fun _ ⟨q, hq⟩ => hq ▸ ⟨closedFaceCircleParam_mem_disk v q,
      closedFaceCircleParam_coordinate v q⟩)
    (fun x ⟨hx, hc⟩ =>
      let z := (closedFaceDiskHomeomorph v).symm ⟨x, hx⟩
      let he : closedFaceDiskParam v z = x := congrArg
        (fun y : sphereClosedFaceDisk v => y.val)
          ((closedFaceDiskHomeomorph v).apply_symm_apply ⟨x, hx⟩)
      let hn : ‖z.val‖ = 1 := (closedFaceDiskParam_boundary_iff v z).mp
        (Eq.mp (congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          ((originalSphereHomeomorph n).symm y).val v = 3 / 4) he.symm) hc)
      ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr hn⟩, he⟩)

end ExoticS4.KnotBar.Pants

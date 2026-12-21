import ExoticS4.Paper.Manifold.KnotBarModelWalls
import ExoticS4.Paper.Manifold.KnotBarPantsBasis
import ExoticS4.Paper.Manifold.PlanarHandlebodyCutCircles

/-!
# C7 product disks and their circular representatives

At every genus `27+n` of X 1489–1504 the chosen thickening has actual
pairwise disjoint topological product disks and smooth interior circles
meeting the corresponding disk exactly once. Their labels agree with the
existing nonreference-vertex labels. Neither a complete smooth co-core
system nor a face-zero fundamental-group basis is asserted here.
-/

open TauCeti Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Pants

open PlanarHandlebody

private def nonreferenceHoleEquiv (n : ℕ) :
    {v : Vertex n // v ≠ .inl 0} ≃ Fin (genus n) :=
  ((vertexEquiv n).subtypeEquiv (fun v => by
    simpa only [vertexEquiv_zero] using
      (not_congr (show vertexEquiv n v = vertexEquiv n (.inl 0) ↔ v = .inl 0 from
        (vertexEquiv n).injective.eq_iff)).symm)).trans
    (finSuccAboveEquiv (0 : Fin (genus n + 1))).symm

/-- The existing basis positions label the actual holes through their
nonreference vertices (X 1493–1495). This is an equivalence of finite labels. -/
def basisHoleEquiv (n : ℕ) : BasisLabel n ≃ Fin (genus n) :=
  (basisVertexEquiv n).trans (nonreferenceHoleEquiv n)

/-- Hole index `j` has conventional nonreference vertex index `j+1`
(X 1493–1495). -/
theorem basisHoleEquiv_succ {n : ℕ} (j : BasisLabel n) :
    (basisHoleEquiv n j).succ = vertexEquiv n (basisVertex j) := by
  change ((finSuccAboveEquiv (0 : Fin (genus n + 1)))
    ((finSuccAboveEquiv (0 : Fin (genus n + 1))).symm _)).val = _
  exact congrArg Subtype.val ((finSuccAboveEquiv (0 : Fin (genus n + 1))).apply_symm_apply _)

/-- Basis labels select exactly the inner wall of their nonreference vertex
(X 1493–1495). -/
theorem vertexWallEquiv_basisVertex {n : ℕ} (j : BasisLabel n) :
    vertexWallEquiv n (basisVertex j) = some (basisHoleEquiv n j) := by
  apply (vertexWallEquiv n).symm.injective
  rw [Equiv.symm_apply_apply, vertexWallEquiv_symm_some]
  exact (vertexEquiv n).eq_symm_apply.mpr (basisHoleEquiv_succ j).symm

/-- Actual unit-disk parametrizations in the chosen C7 model, with the
existing nonreference-vertex labels (X 1489–1496). -/
def modelCutDisk {n : ℕ} (j : BasisLabel n) :
    Metric.closedBall (0 : ℂ) 1 → ModelHandlebody n :=
  cutUnitDisk (basisHoleEquiv n j)

/-- Each entire C7 product disk is a closed embedding (X 1489–1496). -/
theorem modelCutDisk_isClosedEmbedding {n : ℕ} (j : BasisLabel n) :
    IsClosedEmbedding (modelCutDisk j) :=
  cutUnitDisk_isClosedEmbedding (basisHoleEquiv n j)

/-- Distinct C7 basis labels give disjoint actual closed disks
(X 1489–1496). -/
theorem modelCutDisks_disjoint {n : ℕ} {j k : BasisLabel n} (hjk : j ≠ k) :
    Disjoint (range (modelCutDisk j)) (range (modelCutDisk k)) := by
  simpa only [modelCutDisk, range_cutUnitDisk] using
    cutDisks_disjoint ((basisHoleEquiv n).injective.ne hjk)

/-- The C7 disks meet the intrinsic boundary exactly along their domain
circles (X 1489–1496). -/
theorem modelCutDisk_boundary_iff {n : ℕ} (j : BasisLabel n)
    (z : Metric.closedBall (0 : ℂ) 1) :
    modelCutDisk j z ∈ (𝓡∂ (2 + 1)).boundary (ModelHandlebody n) ↔ ‖(z : ℂ)‖ = 1 :=
  cutUnitDisk_boundary_iff (basisHoleEquiv n j) z

/-- The smooth circular representative associated to a C7 basis position
(X 1493–1496). Its based fundamental-group class is not prescribed. -/
def modelCutCircle {n : ℕ} (j : BasisLabel n) : Circle → ModelHandlebody n :=
  cutCircle (basisHoleEquiv n j)

/-- Each C7 circular representative is smooth (X 1493–1496). -/
theorem modelCutCircle_smooth {n : ℕ} (j : BasisLabel n) :
    ContMDiff (𝓡 1) (𝓡∂ (2 + 1)) ∞ (modelCutCircle j) :=
  cutCircle_smooth (basisHoleEquiv n j)

/-- Each C7 circular representative is a closed embedding (X 1493–1496). -/
theorem modelCutCircle_isClosedEmbedding {n : ℕ} (j : BasisLabel n) :
    IsClosedEmbedding (modelCutCircle j) :=
  cutCircle_isClosedEmbedding (basisHoleEquiv n j)

/-- The circular representatives lie in the interior of the actual C7 solid
(X 1493–1496). -/
theorem modelCutCircle_not_mem_boundary {n : ℕ} (j : BasisLabel n) (u : Circle) :
    modelCutCircle j u ∉ (𝓡∂ (2 + 1)).boundary (ModelHandlebody n) :=
  cutCircle_not_mem_boundary (basisHoleEquiv n j) u

/-- Actual geometric intersection with the labelled disks is exactly the
Kronecker incidence, at a single circular parameter (X 1493–1496). -/
theorem modelCutCircle_mem_modelCutDisk_iff {n : ℕ} (j k : BasisLabel n) (u : Circle) :
    modelCutCircle j u ∈ range (modelCutDisk k) ↔ j = k ∧ u = cutCircleNorth := by
  simpa only [modelCutCircle, modelCutDisk, range_cutUnitDisk,
    (basisHoleEquiv n).injective.eq_iff] using
      cutCircle_mem_cutDisk_iff (basisHoleEquiv n j) (basisHoleEquiv n k) u

end ExoticS4.KnotBar.Pants

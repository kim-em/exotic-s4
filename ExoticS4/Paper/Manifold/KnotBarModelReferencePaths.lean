import ExoticS4.Paper.Manifold.KnotBarModelFreeGroup
import ExoticS4.Paper.Manifold.PlanarHandlebodyReferencePaths

/-!
# Vertex-indexed reference paths on the chosen C7 solid

At X 1493–1496 a reference path gives `x₀=1` by cancellation. We construct
an actual family of paths on the chosen solid, including the nonconstant
reference, and compare every relative class with the disk-dual free basis.
The ordered two-path loops then have the prescribed difference words.
There is no realized triangulated sphere here: identifying these paths with
its face crossings and identifying two-path loops with boundary cuffs are
still geometric obligations.
-/

open TauCeti Set Topology
open scoped unitInterval OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.Pants

open PlanarHandlebody

/-- The second endpoint for all vertex-indexed paths (X 1493–1496). -/
def modelReferenceEnd (n : ℕ) : ModelHandlebody n := (cutReferenceEnd (genus n)).val

/-- The actual nonconstant reference path on the chosen solid
(X 1494–1495). -/
def modelReferencePath (n : ℕ) : Path (modelCutBasepoint n) (modelReferenceEnd n) :=
  cutReferencePath (genus n)

/-- The reference endpoints are distinct (X 1494–1495). -/
theorem modelReferenceEnd_ne_basepoint (n : ℕ) :
    modelReferenceEnd n ≠ modelCutBasepoint n :=
  cutReferenceEnd_ne_basepoint (genus n)

/-- An actual path for every C7 vertex, with vertex zero assigned the central
reference and all other vertices assigned their disk-crossing paths
(X 1493–1496). No face placement is inferred from these labels. -/
def modelVertexPath {n : ℕ} (v : Vertex n) :
    Path (modelCutBasepoint n) (modelReferenceEnd n) :=
  if hv : v = .inl 0 then modelReferencePath n else
    cutGeneratorPath (basisHoleEquiv n ((basisVertexEquiv n).symm ⟨v, hv⟩))

/-- Vertex zero uses the entire reference path (X 1494–1495). -/
@[simp] theorem modelVertexPath_zero (n : ℕ) :
    modelVertexPath (n := n) (.inl 0) = modelReferencePath n := by
  simp [modelVertexPath]

/-- The nonreference labels select the original disk-crossing paths
(X 1493–1496). -/
@[simp] theorem modelVertexPath_basisVertex {n : ℕ} (j : BasisLabel n) :
    modelVertexPath (basisVertex j) = cutGeneratorPath (basisHoleEquiv n j) := by
  simp only [modelVertexPath, dite_eq_right (basisVertex_ne_zero j)]
  exact congrArg (fun k => cutGeneratorPath (basisHoleEquiv n k))
    ((basisVertexEquiv n).symm_apply_apply j)

/-- The based class relative to the actual reference path (X 1493–1496). -/
def modelVertexLoop {n : ℕ} (v : Vertex n) :
    PathGroup (ModelHandlebody n) (modelCutBasepoint n) :=
  toLoop (Path.Homotopic.Quotient.mk (modelVertexPath v) ▷
    (Path.Homotopic.Quotient.mk (modelReferencePath n)).symm)

/-- The reference generator is trivial by cancellation of its actual path
(X 1494–1495). -/
@[simp] theorem modelVertexLoop_zero (n : ℕ) :
    modelVertexLoop (n := n) (.inl 0) = 1 := by
  simp [modelVertexLoop]

/-- Every nonreference path gives exactly its original disk-dual class
(X 1493–1496). -/
@[simp] theorem modelVertexLoop_basisVertex {n : ℕ} (j : BasisLabel n) :
    modelVertexLoop (basisVertex j) = modelCutDualLoop j := by
  simpa only [modelVertexLoop, modelVertexPath_basisVertex, modelReferencePath,
    modelCutDualLoop] using
    cutGeneratorPath_reference (basisHoleEquiv n j)

/-- All relative vertex classes agree with the free words, including vertex
zero (X 1493–1496). This compares actual paths, not a triangulated sphere. -/
theorem modelVertexLoop_eq_basis {n : ℕ} (v : Vertex n) :
    modelVertexLoop v = modelCutFreeBasis n (vertexWord v) := by
  by_cases hv : v = .inl 0
  · simp [hv]
  · have he : basisVertex ((basisVertexEquiv n).symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val ((basisVertexEquiv n).apply_symm_apply ⟨v, hv⟩)
    rw [← he, modelVertexLoop_basisVertex, vertexWord_basisVertex, modelCutFreeBasis_of]

/-- Every point of the reference path avoids every original model disk,
with its original unit-disk parameter (X 1493–1496). -/
theorem modelReferencePath_avoids_disk {n : ℕ} (j : BasisLabel n)
    (z : Metric.closedBall (0 : ℂ) 1) (t : I) :
    modelReferencePath n t ≠ modelCutDisk j z :=
  cutReferencePath_avoids_disk (basisHoleEquiv n j)
    ((squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z) t

/-- The entire path at a nonreference vertex meets precisely its own disk,
once at time `5/8`, in the original unit-disk coordinates (X 1493–1496). -/
theorem modelVertexPath_basisVertex_disk_iff {n : ℕ} (j k : BasisLabel n)
    (z : Metric.closedBall (0 : ℂ) 1) (t : I) :
    modelVertexPath (basisVertex j) t = modelCutDisk k z ↔
      j = k ∧ cutDiskCenter = (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z ∧
        (t : ℝ) = 5 / 8 := by
  simpa only [modelVertexPath_basisVertex, modelCutDisk, cutUnitDisk, Function.comp_apply,
    (basisHoleEquiv n).injective.eq_iff] using
    cutGeneratorPath_disk_iff (basisHoleEquiv n j) (basisHoleEquiv n k)
      ((squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z) t

/-- The ordered concatenation of the paths at two vertices, as an actual
loop in the solid (X 1493–1496). It is not asserted to be an embedded cuff. -/
def modelVertexDifferencePath {n : ℕ} (v w : Vertex n) :
    Path (modelCutBasepoint n) (modelCutBasepoint n) :=
  (modelVertexPath v).trans (modelVertexPath w).symm

/-- The ordered two-path loop has exactly the ordered difference word
(X 1493–1496). Identifying it with a boundary meridian remains geometric. -/
theorem modelVertexDifferencePath_word {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk (modelVertexDifferencePath v w)) =
      modelCutFreeBasis n (vertexWord v * (vertexWord w)⁻¹) := by
  have h := referencePath_difference
    (Path.Homotopic.Quotient.mk (modelVertexPath v))
    (Path.Homotopic.Quotient.mk (modelVertexPath w))
    (Path.Homotopic.Quotient.mk (modelReferencePath n))
  change toLoop (Path.Homotopic.Quotient.mk (modelVertexPath v) ▷
    (Path.Homotopic.Quotient.mk (modelVertexPath w)).symm) =
      modelVertexLoop v * (modelVertexLoop w)⁻¹ at h
  simpa only [modelVertexDifferencePath, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, modelVertexLoop_eq_basis, map_mul, map_inv] using h

/-- For an oriented edge, the endpoint order is exactly that in the existing
C7 cuff word (X 1493–1496). The remaining comparison is with the actual
boundary cuff, not with another free-group convention. -/
theorem modelVertexDifferencePath_edge_word {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk
      (modelVertexDifferencePath (edge e).1 (edge e).2)) =
        modelCutFreeBasis n (cuffWord e) :=
  modelVertexDifferencePath_word (edge e).1 (edge e).2

/-- The concrete paths relative to the actual reference form a free basis
in every C7 genus. This requires no ball-complement identification and no
handlebody automorphism (X 1493–1496). -/
theorem exists_modelReferenceFreeBasis (n : ℕ) :
    ∃ e : FreeGroup (BasisLabel n) ≃*
        PathGroup (ModelHandlebody n) (modelCutBasepoint n),
      ∀ j, e (FreeGroup.of j) = modelVertexLoop (basisVertex j) :=
  ⟨modelCutFreeBasis n, fun j =>
    (modelCutFreeBasis_of j).trans (modelVertexLoop_basisVertex j).symm⟩

end ExoticS4.KnotBar.Pants

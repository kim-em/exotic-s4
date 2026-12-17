import ExoticS4.Paper.Manifold.KnotBarSphereComplement
import ExoticS4.Paper.Manifold.KnotBarModelReferencePaths

/-!
# C7 sphere paths compared with the chosen solid

The actual sphere graph complement and the chosen compact solid both have
proved free bases specified by their actual paths. Their basis-preserving
isomorphism completes the based-group comparison at X 1493–1496, including
face zero. It does not supply a boundary diffeomorphism or identify an
actual oriented boundary cuff with a two-path loop.
-/

open TauCeti Set Topology
open scoped OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.Pants

/-- The actual graph-complement basis with the existing C7 labels
(X 1493–1496). -/
def graphComplementFreeBasis (n : ℕ) : FreeGroup (BasisLabel n) ≃*
    PathGroup (SphereGraphComplement n) (graphComplementNorth n) :=
  (FreeGroup.freeGroupCongr (basisVertexEquiv n)).trans
    (Classical.choose (exists_graphComplementFreeBasis n))

/-- Each free generator is its specified actual face crossing returned
along the actual face-zero reference (X 1493–1496). -/
@[simp] theorem graphComplementFreeBasis_of {n : ℕ} (j : BasisLabel n) :
    graphComplementFreeBasis n (FreeGroup.of j) =
      graphComplementVertexLoop (basisVertex j) := by
  change (Classical.choose (exists_graphComplementFreeBasis n))
    (FreeGroup.map (basisVertexEquiv n) (FreeGroup.of j)) = _
  simpa only [FreeGroup.map.of, basisVertex] using
    Classical.choose_spec (exists_graphComplementFreeBasis n) ((basisVertexEquiv n) j)

/-- Every actual relative face loop, including the reference face, has
its specified free word (X 1493–1496). -/
theorem graphComplementVertexLoop_eq_basis {n : ℕ} (v : Vertex n) :
    graphComplementVertexLoop v = graphComplementFreeBasis n (vertexWord v) := by
  by_cases hv : v = .inl 0
  · simp [hv]
  · have he : basisVertex ((basisVertexEquiv n).symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val ((basisVertexEquiv n).apply_symm_apply ⟨v, hv⟩)
    rw [← he, vertexWord_basisVertex, graphComplementFreeBasis_of]

/-- The based-group comparison from the actual sphere graph complement
to the chosen compact solid, defined by their proved geometric bases
(X 1493–1496). This is not a boundary diffeomorphism. -/
def sphereSolidGroupEquiv (n : ℕ) :
    PathGroup (SphereGraphComplement n) (graphComplementNorth n) ≃*
      PathGroup (ModelHandlebody n) (modelCutBasepoint n) :=
  (graphComplementFreeBasis n).symm.trans (modelCutFreeBasis n)

/-- All actual face crossings have exactly the chosen solid's relative
path classes, with their respective north/base and south/end points
(X 1493–1496). -/
theorem sphereSolidGroupEquiv_vertexLoop {n : ℕ} (v : Vertex n) :
    sphereSolidGroupEquiv n (graphComplementVertexLoop v) = modelVertexLoop v := by
  rw [graphComplementVertexLoop_eq_basis, modelVertexLoop_eq_basis]
  exact congrArg (modelCutFreeBasis n) ((graphComplementFreeBasis n).symm_apply_apply _)

/-- The face-zero crossing compares with the solid's actual reference,
not with an outer boundary curve (X 1494–1495). -/
theorem sphereSolidGroupEquiv_zero (n : ℕ) :
    sphereSolidGroupEquiv n (graphComplementVertexLoop (n := n) (.inl 0)) =
      modelVertexLoop (n := n) (.inl 0) :=
  sphereSolidGroupEquiv_vertexLoop (.inl 0)

/-- Every nonreference actual sphere crossing gives its original disk-dual
class on the chosen solid (X 1493–1496). -/
@[simp] theorem sphereSolidGroupEquiv_diskDual {n : ℕ} (j : BasisLabel n) :
    sphereSolidGroupEquiv n (graphComplementVertexLoop (basisVertex j)) =
      modelCutDualLoop j :=
  (sphereSolidGroupEquiv_vertexLoop (basisVertex j)).trans (modelVertexLoop_basisVertex j)

/-- The ordered two-path loop formed from actual sphere crossings
(X 1493–1496). Identifying this loop with a boundary cuff is a further
geometric step. -/
def graphComplementDifferencePath {n : ℕ} (v w : Vertex n) :
    Path (graphComplementNorth n) (graphComplementNorth n) :=
  (graphComplementFacePath v).trans (graphComplementFacePath w).symm

/-- The actual ordered two-path loop in the graph complement has the
specified difference word (X 1493–1496). -/
theorem graphComplementDifferencePath_word {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk (graphComplementDifferencePath v w)) =
      graphComplementFreeBasis n (vertexWord v * (vertexWord w)⁻¹) := by
  have h := referencePath_difference
    (Path.Homotopic.Quotient.mk (graphComplementFacePath v))
    (Path.Homotopic.Quotient.mk (graphComplementFacePath w))
    (Path.Homotopic.Quotient.mk (graphComplementFacePath (n := n) (.inl 0)))
  change toLoop (Path.Homotopic.Quotient.mk (graphComplementFacePath v) ▷
    (Path.Homotopic.Quotient.mk (graphComplementFacePath w)).symm) =
      graphComplementVertexLoop v * (graphComplementVertexLoop w)⁻¹ at h
  simpa only [graphComplementDifferencePath, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, graphComplementVertexLoop_eq_basis, map_mul, map_inv] using h

/-- The comparison preserves the whole ordered two-path class on the
chosen solid (X 1493–1496). -/
theorem sphereSolidGroupEquiv_differencePath {n : ℕ} (v w : Vertex n) :
    sphereSolidGroupEquiv n
      (toLoop (Path.Homotopic.Quotient.mk (graphComplementDifferencePath v w))) =
        toLoop (Path.Homotopic.Quotient.mk (modelVertexDifferencePath v w)) := by
  rw [graphComplementDifferencePath_word, modelVertexDifferencePath_word]
  exact congrArg (modelCutFreeBasis n) ((graphComplementFreeBasis n).symm_apply_apply _)

/-- The endpoint order at an oriented triangulation edge agrees with the
existing cuff word under the actual based-group comparison (X 1493–1496).
This does not yet identify the oriented embedded boundary cuff. -/
theorem sphereSolidGroupEquiv_edge_word {n : ℕ} (e : Edge n) :
    sphereSolidGroupEquiv n
      (toLoop (Path.Homotopic.Quotient.mk
        (graphComplementDifferencePath (edge e).1 (edge e).2))) =
          modelCutFreeBasis n (cuffWord e) :=
  (sphereSolidGroupEquiv_differencePath (edge e).1 (edge e).2).trans
    (modelVertexDifferencePath_edge_word e)

/-- The relative path-class comparison also matches the two distinct
endpoint pairs: the poles in the graph complement and the actual base and
reference endpoint in the solid (X 1493–1496). -/
def sphereSolidPathEquiv (n : ℕ) :
    Path.Homotopic.Quotient (graphComplementNorth n) (graphComplementSouth n) ≃
      Path.Homotopic.Quotient (modelCutBasepoint n) (modelReferenceEnd n) :=
  (ExoticS4.SuspensionComplement.referenceArrowEquiv
    (Path.Homotopic.Quotient.mk (graphComplementFacePath (n := n) (.inl 0)))).trans
      ((sphereSolidGroupEquiv n).toEquiv.trans
        (ExoticS4.SuspensionComplement.referenceArrowEquiv
          (Path.Homotopic.Quotient.mk (modelReferencePath n))).symm)

/-- Every actual sphere crossing, including the whole face-zero reference,
compares with the chosen solid's actual path with matching endpoints
(X 1493–1496). -/
theorem sphereSolidPathEquiv_facePath {n : ℕ} (v : Vertex n) :
    sphereSolidPathEquiv n (Path.Homotopic.Quotient.mk (graphComplementFacePath v)) =
      Path.Homotopic.Quotient.mk (modelVertexPath v) := by
  change toPathClass (sphereSolidGroupEquiv n (graphComplementVertexLoop v)) ▷
    Path.Homotopic.Quotient.mk (modelReferencePath n) = _
  rw [sphereSolidGroupEquiv_vertexLoop]
  simp [modelVertexLoop]

/-- Face zero compares with the entire nonconstant reference path on the
chosen solid (X 1494–1495). -/
@[simp] theorem sphereSolidPathEquiv_reference (n : ℕ) :
    sphereSolidPathEquiv n
      (Path.Homotopic.Quotient.mk (graphComplementFacePath (n := n) (.inl 0))) =
        Path.Homotopic.Quotient.mk (modelReferencePath n) :=
  (sphereSolidPathEquiv_facePath (.inl 0)).trans
    (congrArg Path.Homotopic.Quotient.mk (modelVertexPath_zero n))

end ExoticS4.KnotBar.Pants

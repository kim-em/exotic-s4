import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryPaths
import ExoticS4.Paper.Manifold.KnotBarSolidSphereComparison

/-! # Actual C7 boundary paths with the prescribed difference words

For X 1493–1496, the original basepoint and reference endpoint lie on the
outer circular wall. Lift the original vertex paths to the actual boundary,
retaining both endpoints. Their ordered differences have exactly the old
disk-dual words after inclusion. No embeddedness, disjointness or pants
coordinates are asserted for these paths.
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.Pants

open PlanarHandlebody

private theorem coreSection_zero (g : ℕ) (t : CoreInterval g) :
    planar g ((coreSection g t).val : ℂ) = 0 :=
  (planar_zero_iff g _).mpr (Or.inl (coreBottom_norm g t))

/-- The original solid basepoint is on the outer planar boundary circle
(X 1493–1496). -/
theorem modelCutBasepoint_planar_zero (n : ℕ) :
    planar (genus n)
      (((productHomeomorph (genus n)).symm (modelCutBasepoint n)).1 : ℂ) = 0 := by
  simpa [modelCutBasepoint, cutBasepoint, cutCorePoint, solidCoreHomeomorph] using
    coreSection_zero (genus n) ⟨0, by
      constructor <;> dsimp only [outerRadius] <;> linarith [Nat.cast_nonneg (α := ℝ) (genus n)]⟩

/-- The original second endpoint is on that same outer circle
(X 1493–1496). -/
theorem modelReferenceEnd_planar_zero (n : ℕ) :
    planar (genus n)
      (((productHomeomorph (genus n)).symm (modelReferenceEnd n)).1 : ℂ) = 0 := by
  simpa [modelReferenceEnd, cutReferenceEnd, cutReferenceCoreEnd, cutCorePoint,
    solidCoreHomeomorph, modelCutBasepoint, cutBasepoint] using modelCutBasepoint_planar_zero n

/-- The original basepoint as a point of the actual smooth boundary
(X 1493–1496), with no change of basepoint. -/
def modelBoundaryBasepoint (n : ℕ) : ModelBoundary n :=
  ⟨modelCutBasepoint n, mem_boundary_of_planar_zero _ (modelCutBasepoint_planar_zero n)⟩

/-- The original reference endpoint in the actual boundary (X 1493–1496). -/
def modelBoundaryReferenceEnd (n : ℕ) : ModelBoundary n :=
  ⟨modelReferenceEnd n, mem_boundary_of_planar_zero _ (modelReferenceEnd_planar_zero n)⟩

/-- The original endpoints remain distinct in the actual boundary
(X 1493–1496). -/
theorem modelBoundaryReferenceEnd_ne_basepoint (n : ℕ) :
    modelBoundaryReferenceEnd n ≠ modelBoundaryBasepoint n :=
  fun h => modelReferenceEnd_ne_basepoint n (congrArg Subtype.val h)

/-- A path on the actual boundary for every original vertex, with the
original basepoint and reference endpoint (X 1493–1496). -/
def modelBoundaryVertexPath {n : ℕ} (v : Vertex n) :
    Path (modelBoundaryBasepoint n) (modelBoundaryReferenceEnd n) :=
  boundaryPath (modelCutBasepoint_planar_zero n) (modelReferenceEnd_planar_zero n)
    (modelVertexPath v)

/-- Every new boundary path is homotopic to the original actual solid
path relative to its two original endpoints (X 1493–1496). -/
theorem modelBoundaryVertexPath_homotopic {n : ℕ} (v : Vertex n) :
    ((modelBoundaryVertexPath v).map (boundaryInclusion (genus n)).continuous).Homotopic
      (modelVertexPath v) :=
  boundaryPath_homotopic _ _ _

/-- The whole lifted face-zero reference on the actual boundary
(X 1494–1495). Its endpoints are still distinct. -/
def modelBoundaryReferencePath (n : ℕ) :
    Path (modelBoundaryBasepoint n) (modelBoundaryReferenceEnd n) :=
  modelBoundaryVertexPath (.inl 0)

/-- The boundary reference retains the old relative path class, rather
than replacing the reference by a constant path (X 1494–1495). -/
theorem modelBoundaryReferencePath_homotopic (n : ℕ) :
    ((modelBoundaryReferencePath n).map (boundaryInclusion (genus n)).continuous).Homotopic
      (modelReferencePath n) := by
  simpa only [modelBoundaryReferencePath, modelVertexPath_zero] using
    modelBoundaryVertexPath_homotopic (n := n) (.inl 0)

/-- The ordered difference of two actual boundary paths (X 1493–1496).
It is not asserted to be an embedded cuff. -/
def modelBoundaryDifferencePath {n : ℕ} (v w : Vertex n) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  (modelBoundaryVertexPath v).trans (modelBoundaryVertexPath w).symm

/-- Inclusion of the actual boundary difference is homotopic, with
basepoint fixed, to the original solid difference (X 1493–1496). -/
theorem modelBoundaryDifferencePath_homotopic {n : ℕ} (v w : Vertex n) :
    ((modelBoundaryDifferencePath v w).map (boundaryInclusion (genus n)).continuous).Homotopic
      (modelVertexDifferencePath v w) := by
  simpa only [modelBoundaryDifferencePath, modelVertexDifferencePath, Path.map_trans,
    ← Path.map_symm] using
    (modelBoundaryVertexPath_homotopic v).hcomp (modelBoundaryVertexPath_homotopic w).symm₂

/-- Every ordered boundary difference gives its exact disk-dual word
(X 1493–1496). This is an equation after actual boundary inclusion. -/
theorem modelBoundaryDifferencePath_word {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelBoundaryDifferencePath v w).map (boundaryInclusion (genus n)).continuous)) =
        modelCutFreeBasis n (vertexWord v * (vertexWord w)⁻¹) :=
  (congrArg toLoop (Path.Homotopic.Quotient.eq.mpr
    (modelBoundaryDifferencePath_homotopic v w))).trans (modelVertexDifferencePath_word v w)

/-- All edge words now have representatives on the actual boundary,
with the prescribed endpoint order (X 1493–1496). Embedded edge circles
and homotopies from those circles remain to be constructed. -/
theorem modelBoundaryDifferencePath_edge_word {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelBoundaryDifferencePath (edge e).1 (edge e).2).map
        (boundaryInclusion (genus n)).continuous)) = modelCutFreeBasis n (cuffWord e) :=
  modelBoundaryDifferencePath_word (edge e).1 (edge e).2

/-- The actual sphere face-path difference and the actual boundary
representative agree under the existing based-group comparison
(X 1493–1496). No point map from the sphere is claimed. -/
theorem sphereSolidGroupEquiv_boundaryDifferencePath {n : ℕ} (v w : Vertex n) :
    sphereSolidGroupEquiv n
      (toLoop (Path.Homotopic.Quotient.mk (graphComplementDifferencePath v w))) =
        toLoop (Path.Homotopic.Quotient.mk
          ((modelBoundaryDifferencePath v w).map (boundaryInclusion (genus n)).continuous)) :=
  (sphereSolidGroupEquiv_differencePath v w).trans
    (congrArg toLoop (Path.Homotopic.Quotient.eq.mpr
      (modelBoundaryDifferencePath_homotopic v w))).symm

/-- The actual inclusion homomorphism at the unchanged basepoint
(X 1493–1496). -/
def modelBoundaryInclusion (n : ℕ) :
    PathGroup (ModelBoundary n) (modelBoundaryBasepoint n) →*
      PathGroup (ModelHandlebody n) (modelCutBasepoint n) :=
  mapLoops (boundaryInclusion (genus n)) (modelBoundaryBasepoint n)

/-- Inclusion of an actual based boundary path retains its parametrization
(X 1493–1496). -/
theorem modelBoundaryInclusion_path {n : ℕ}
    (p : Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n)) :
    modelBoundaryInclusion n (toLoop (Path.Homotopic.Quotient.mk p)) =
      toLoop (Path.Homotopic.Quotient.mk
        (p.map (boundaryInclusion (genus n)).continuous)) :=
  congrArg (@toLoop (ModelHandlebody n) _ (modelCutBasepoint n))
    (toPathClass_mapLoops (x := modelBoundaryBasepoint n) (boundaryInclusion (genus n))
      (toLoop (Path.Homotopic.Quotient.mk p)))

/-- The boundary vertex class relative to the whole boundary reference
(X 1493–1496). -/
def modelBoundaryVertexLoop {n : ℕ} (v : Vertex n) :
    PathGroup (ModelBoundary n) (modelBoundaryBasepoint n) :=
  toLoop (Path.Homotopic.Quotient.mk (modelBoundaryDifferencePath v (.inl 0)))

/-- These actual boundary loops have the exact original vertex images
under inclusion (X 1493–1496). -/
theorem modelBoundaryVertexLoop_inclusion {n : ℕ} (v : Vertex n) :
    modelBoundaryInclusion n (modelBoundaryVertexLoop v) =
      modelCutFreeBasis n (vertexWord v) := by
  simpa only [modelBoundaryVertexLoop, modelBoundaryInclusion_path,
    vertexWord_zero, inv_one, mul_one] using modelBoundaryDifferencePath_word v (.inl 0)

/-- A homomorphism of the free group into the actual boundary group,
constructed from the boundary paths, not from a surface diffeomorphism
(X 1493–1496). -/
def modelBoundaryWordHom (n : ℕ) :
    FreeGroup (BasisLabel n) →* PathGroup (ModelBoundary n) (modelBoundaryBasepoint n) :=
  FreeGroup.lift (fun j => modelBoundaryVertexLoop (basisVertex j))

/-- Face zero still gives the trivial relative class by cancellation of
the entire boundary reference path (X 1494–1495). -/
theorem modelBoundaryVertexLoop_zero (n : ℕ) :
    modelBoundaryVertexLoop (n := n) (.inl 0) = 1 := by
  simp [modelBoundaryVertexLoop, modelBoundaryDifferencePath]

/-- The boundary word homomorphism retains the actual vertex classes,
including the reference vertex (X 1493–1496). -/
theorem modelBoundaryWordHom_vertexWord {n : ℕ} (v : Vertex n) :
    modelBoundaryWordHom n (vertexWord v) = modelBoundaryVertexLoop v := by
  by_cases hv : v = .inl 0
  · simp [hv, modelBoundaryVertexLoop_zero]
  · simpa only [vertexWord, dite_eq_right hv, modelBoundaryWordHom,
      FreeGroup.lift_apply_of, basisVertex] using
      congrArg modelBoundaryVertexLoop (congrArg Subtype.val
        ((basisVertexEquiv n).apply_symm_apply ⟨v, hv⟩))

/-- Already in the boundary group, ordered path differences are exactly
the images of the corresponding free words (X 1493–1496). This does not
identify them with embedded circles. -/
theorem modelBoundaryDifferencePath_class {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk (modelBoundaryDifferencePath v w)) =
      modelBoundaryWordHom n (vertexWord v * (vertexWord w)⁻¹) := by
  have h := referencePath_difference
    (Path.Homotopic.Quotient.mk (modelBoundaryVertexPath v))
    (Path.Homotopic.Quotient.mk (modelBoundaryVertexPath w))
    (Path.Homotopic.Quotient.mk (modelBoundaryReferencePath n))
  simpa only [map_mul, map_inv, modelBoundaryWordHom_vertexWord,
    modelBoundaryVertexLoop, modelBoundaryDifferencePath, modelBoundaryReferencePath,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] using h

/-- The entire edge word is represented by the actual ordered boundary
path difference, already before inclusion in the solid (X 1493–1496). -/
theorem modelBoundaryWordHom_cuff {n : ℕ} (e : Edge n) :
    modelBoundaryWordHom n (cuffWord e) =
      toLoop (Path.Homotopic.Quotient.mk
        (modelBoundaryDifferencePath (edge e).1 (edge e).2)) :=
  (modelBoundaryDifferencePath_class (edge e).1 (edge e).2).symm

/-- The boundary word homomorphism lifts the entire original disk-dual
free basis, for every word (X 1493–1496). -/
theorem modelBoundaryWordHom_inclusion {n : ℕ} (w : FreeGroup (BasisLabel n)) :
    modelBoundaryInclusion n (modelBoundaryWordHom n w) = modelCutFreeBasis n w := by
  have h (j : BasisLabel n) :
      ((modelBoundaryInclusion n).comp (modelBoundaryWordHom n)) (FreeGroup.of j) =
        modelCutFreeBasis n (FreeGroup.of j) := by
    simpa only [MonoidHom.comp_apply, modelBoundaryWordHom, FreeGroup.lift_apply_of,
      vertexWord_basisVertex] using modelBoundaryVertexLoop_inclusion (basisVertex j)
  exact (FreeGroup.lift_unique ((modelBoundaryInclusion n).comp (modelBoundaryWordHom n)) h).trans
    (FreeGroup.lift_unique (modelCutFreeBasis n).toMonoidHom (fun _ => rfl)).symm

/-- An explicit section of the actual boundary inclusion on fundamental
groups (X 1493–1496). It is not induced by a surface or handlebody
identification. -/
def modelBoundaryGroupSection (n : ℕ) :
    PathGroup (ModelHandlebody n) (modelCutBasepoint n) →*
      PathGroup (ModelBoundary n) (modelBoundaryBasepoint n) :=
  (modelBoundaryWordHom n).comp (modelCutFreeBasis n).symm.toMonoidHom

/-- The section followed by actual boundary inclusion is the identity
on the entire solid group (X 1493–1496). -/
theorem modelBoundaryGroupSection_rightInverse (n : ℕ) :
    Function.RightInverse (modelBoundaryGroupSection n) (modelBoundaryInclusion n) :=
  fun w => (modelBoundaryWordHom_inclusion ((modelCutFreeBasis n).symm w)).trans
    ((modelCutFreeBasis n).apply_symm_apply w)

/-- The actual boundary inclusion is surjective on fundamental groups,
at the original basepoint (X 1493–1496). -/
theorem modelBoundaryInclusion_surjective (n : ℕ) :
    Function.Surjective (modelBoundaryInclusion n) :=
  (modelBoundaryGroupSection_rightInverse n).surjective

/-- The specified free group embeds in the actual boundary group through
these boundary paths (X 1493–1496). No embedded curves are inferred from
injectivity of this homomorphism. -/
theorem modelBoundaryWordHom_injective (n : ℕ) : Function.Injective (modelBoundaryWordHom n) :=
  fun _ _ h => (modelCutFreeBasis n).injective
    ((modelBoundaryWordHom_inclusion _).symm.trans
      ((congrArg (modelBoundaryInclusion n) h).trans (modelBoundaryWordHom_inclusion _)))

end ExoticS4.KnotBar.Pants

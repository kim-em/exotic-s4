import ExoticS4.Paper.Manifold.KnotBarAngularLoops
import ExoticS4.Paper.Manifold.KnotBarModelCuffOrientation

/-! # Uniform C7 edge loops and corrected peripheral words

The complete wall loops give one based-loop construction indexed by all
edges (X 1493–1496), including the corrected inversions at every pants leg.
The class comparisons retain the entire loops and their original basepoint.
No embedding, disjointness or complementary pants parametrization is inferred.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- The free-word homomorphism using the actual complete angular vertex
loops on the boundary (X 1493–1496). -/
def modelAngularWordHom (n : ℕ) :
    FreeGroup (BasisLabel n) →* PathGroup (ModelBoundary n) (modelBoundaryBasepoint n) :=
  FreeGroup.lift (fun j => toLoop
    (Path.Homotopic.Quotient.mk (modelAngularVertexLoop (basisVertex j))))

/-- The actual angular vertex loops are the images of their vertex words,
already in the boundary group (X 1493–1496). -/
theorem modelAngularWordHom_vertexWord {n : ℕ} (v : Vertex n) :
    modelAngularWordHom n (vertexWord v) =
      toLoop (Path.Homotopic.Quotient.mk (modelAngularVertexLoop v)) := by
  by_cases hv : v = .inl 0
  · simp [hv, modelAngularVertexLoop]
  · simpa only [vertexWord, dite_eq_right hv, modelAngularWordHom,
      FreeGroup.lift_apply_of, basisVertex] using
      congrArg (fun v => toLoop (Path.Homotopic.Quotient.mk (modelAngularVertexLoop v)))
        (congrArg Subtype.val ((basisVertexEquiv n).apply_symm_apply ⟨v, hv⟩))

/-- One ordered product construction for every pair of endpoints. Each
factor retains its full angular wall loop (X 1493–1496). -/
def modelAngularDifferenceLoop {n : ℕ} (v w : Vertex n) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  (modelAngularVertexLoop v).trans (modelAngularVertexLoop w).symm

/-- The ordered product class is the exact difference word in the actual
boundary group (X 1493–1496). -/
theorem modelAngularDifferenceLoop_class {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk (modelAngularDifferenceLoop v w)) =
      modelAngularWordHom n (vertexWord v * (vertexWord w)⁻¹) := by
  simp only [modelAngularDifferenceLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, toLoop_trans, toLoop_symm,
    map_mul, map_inv, modelAngularWordHom_vertexWord]

/-- Whole angular products have their prescribed difference words after
inclusion into the original solid (X 1493–1496). -/
theorem modelAngularDifferenceLoop_word {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelAngularDifferenceLoop v w).map (boundaryInclusion (genus n)).continuous)) =
        modelCutFreeBasis n (vertexWord v * (vertexWord w)⁻¹) := by
  simp only [modelAngularDifferenceLoop, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    toLoop_trans, toLoop_symm, modelAngularVertexLoop_word, map_mul, map_inv]

/-- The uniform edge-indexed based loop in the actual boundary
(X 1493–1496). It is not asserted to be an embedded cuff. -/
def modelAngularEdgeLoop {n : ℕ} (e : Edge n) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  modelAngularDifferenceLoop (edge e).1 (edge e).2

/-- The product returns to the original basepoint between its two complete
angular factors (X 1493–1496). A smooth embedded cuff cannot be obtained
by treating this literal based product as its circular parametrization. -/
theorem modelAngularEdgeLoop_midpoint {n : ℕ} (e : Edge n) :
    modelAngularEdgeLoop e ⟨1 / 2, by norm_num⟩ = modelBoundaryBasepoint n := by
  norm_num [modelAngularEdgeLoop, modelAngularDifferenceLoop, Path.trans_apply]

/-- All edge classes, uniformly before inclusion into the solid
(X 1493–1496). -/
theorem modelAngularEdgeLoop_class {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk (modelAngularEdgeLoop e)) =
      modelAngularWordHom n (cuffWord e) :=
  modelAngularDifferenceLoop_class (edge e).1 (edge e).2

/-- All edge words, uniformly after inclusion into the original solid
(X 1493–1496). -/
theorem modelAngularEdgeLoop_word {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelAngularEdgeLoop e).map (boundaryInclusion (genus n)).continuous)) =
        modelCutFreeBasis n (cuffWord e) :=
  modelAngularDifferenceLoop_word (edge e).1 (edge e).2

/-- The complete angular product for every edge is homotopic in the solid,
relative to the original basepoint, to its original ordered boundary
difference (X 1493–1496). -/
theorem modelAngularEdgeLoop_difference_homotopic {n : ℕ} (e : Edge n) :
    ((modelAngularEdgeLoop e).map (boundaryInclusion (genus n)).continuous).Homotopic
      ((modelBoundaryDifferencePath (edge e).1 (edge e).2).map
        (boundaryInclusion (genus n)).continuous) := by
  exact Path.Homotopic.Quotient.eq.mp (congrArg toPathClass
    ((modelAngularEdgeLoop_word e).trans (modelBoundaryDifferencePath_edge_word e).symm))

/-- On the three previously placed reference cuffs, the uniform edge
products agree with their whole-circle loops up to based solid homotopy
(X 1493–1496). No boundary homotopy is inferred. -/
theorem modelAngularEdgeLoop_reference_homotopic {n : ℕ} (r : Fin 3) :
    ((modelAngularEdgeLoop (referenceEdge r)).map
      (boundaryInclusion (genus n)).continuous).Homotopic
        ((referenceCuffBasedLoop r).map (boundaryInclusion (genus n)).continuous) := by
  exact Path.Homotopic.Quotient.eq.mp (congrArg toPathClass
    ((modelAngularEdgeLoop_word (referenceEdge r)).trans (referenceCuffBasedLoop_word r).symm))

/-- The corrected oriented leg loop at every incidence, using precisely
the inversion specified by `cuffSide` (X 1493–1496). These are based loops,
not images of complementary pants parametrizations. -/
def modelAngularLegLoop {n : ℕ} (P : Face n) (r : Fin 3) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  if cuffSide P r then (modelAngularEdgeLoop (pants P r)).symm else
    modelAngularEdgeLoop (pants P r)

/-- All corrected leg words are realized by the entire angular products
already in the actual boundary group (X 1493–1496). -/
theorem modelAngularLegLoop_class {n : ℕ} (P : Face n) (r : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk (modelAngularLegLoop P r)) =
      modelAngularWordHom n (legWord P r) := by
  cases h : cuffSide P r <;>
    simp [modelAngularLegLoop, legWord, h, Path.Homotopic.Quotient.mk_symm,
      toLoop_symm, modelAngularEdgeLoop_class]

/-- Every complete corrected leg loop has the corresponding original
ordered boundary difference as its based solid homotopy class, with exactly
the prescribed inversion (X 1493–1496). -/
theorem modelAngularLegLoop_difference_homotopic {n : ℕ} (P : Face n) (r : Fin 3) :
    ((modelAngularLegLoop P r).map (boundaryInclusion (genus n)).continuous).Homotopic
      ((if cuffSide P r then
        (modelBoundaryDifferencePath (edge (pants P r)).1 (edge (pants P r)).2).symm
      else modelBoundaryDifferencePath (edge (pants P r)).1 (edge (pants P r)).2).map
        (boundaryInclusion (genus n)).continuous) := by
  cases h : cuffSide P r
  · simpa [modelAngularLegLoop, h] using modelAngularEdgeLoop_difference_homotopic (pants P r)
  · simpa [modelAngularLegLoop, h, -Path.map_symm, ← Path.map_symm] using
      (modelAngularEdgeLoop_difference_homotopic (pants P r)).symm₂

/-- The actual angular conjugating loop for the corrected peripheral
relation, retaining the prescribed displayed triangle order (X 1493–1496). -/
def modelAngularLegTail {n : ℕ} (P : Face n) (r : Fin 3) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  if faceReversed P then Path.refl _ else
    if r = 1 then modelAngularDifferenceLoop (face P 0) (face P 1) else Path.refl _

/-- The full conjugating loop has exactly the prescribed tail word in the
actual boundary group (X 1493–1496). -/
theorem modelAngularLegTail_class {n : ℕ} (P : Face n) (r : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk (modelAngularLegTail P r)) =
      modelAngularWordHom n (legTail P r) := by
  by_cases hr : r = 1 <;> cases h : faceReversed P <;>
    simp [modelAngularLegTail, legTail, h, hr, modelAngularDifferenceLoop_class]

/-- The actual corrected peripheral loop, with both copies of its complete
conjugating path (X 1493–1496). -/
def modelAngularBasedLegLoop {n : ℕ} (P : Face n) (r : Fin 3) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  ((modelAngularLegTail P r).trans (modelAngularLegLoop P r)).trans
    (modelAngularLegTail P r).symm

/-- The prescribed based peripheral words hold for these actual boundary
loops, including the corrected orientations (X 1493–1496). -/
theorem modelAngularBasedLegLoop_class {n : ℕ} (P : Face n) (r : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk (modelAngularBasedLegLoop P r)) =
      modelAngularWordHom n (basedLegWord P r) := by
  simp only [modelAngularBasedLegLoop, basedLegWord, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, toLoop_trans, toLoop_symm,
    modelAngularLegTail_class, modelAngularLegLoop_class, map_mul, map_inv]

/-- Every corrected triple of complete angular peripheral loops is
nullhomotopic already in the actual boundary, relative to the original
basepoint (X 1493–1496). This is not an embedded pants parametrization. -/
theorem modelAngularBasedLegLoop_nullhomotopic {n : ℕ} (P : Face n) :
    (((modelAngularBasedLegLoop P 0).trans (modelAngularBasedLegLoop P 1)).trans
      (modelAngularBasedLegLoop P 2)).Homotopic (Path.refl (modelBoundaryBasepoint n)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [map_mul, map_one, ← modelAngularBasedLegLoop_class, toPathClass_mul,
    toPathClass_toLoop, toPathClass_one, ← Path.Homotopic.Quotient.mk_refl,
    ← Path.Homotopic.Quotient.mk_trans] using
      congrArg (fun w => toPathClass (modelAngularWordHom n w)) (basedLegWord_relation P)

end ExoticS4.KnotBar.Pants

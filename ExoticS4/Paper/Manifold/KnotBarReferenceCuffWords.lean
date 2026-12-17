import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLoopWords
import ExoticS4.Paper.Manifold.KnotBarReferenceCrossings
import ExoticS4.Paper.Manifold.KnotBarModelBoundaryWords

/-! # Whole-circle words of the three C7 reference cuffs

For X 1493–1496, the three candidate reference cuffs have precisely their
ordered difference words after inclusion into the actual model solid.
Their complete angular loops, return arcs and basing paths are retained.
This does not construct the other cuffs or the complementary pants.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- The candidate reference cuff is the original inner wall with its
complete angular parameter (X 1493–1496). -/
theorem referenceCuff_eq_wallCore {n : ℕ} (r : Fin 3) :
    referenceCuff (n := n) r =
      wallCoreCircle (some (basisHoleEquiv n (referenceBasisLabel r))) := by
  simp only [referenceCuff, modelVertexCircle, vertexWallEquiv_referenceNeighbor]

/-- The based angular point lies over its actual planar circle
(X 1493–1496). -/
theorem referenceCuff_planar_zero {n : ℕ} (r : Fin 3) :
    planar (genus n)
      (((productHomeomorph (genus n)).symm (referenceCuff r 1).val).1 : ℂ) = 0 := by
  have h : (((productHomeomorph (genus n)).symm (referenceCuff r 1).val).1 : ℂ) =
      (referenceCuff r 1).val.val.1 :=
    congrArg (fun x : ModelHandlebody n => x.val.1)
      ((productHomeomorph (genus n)).apply_symm_apply _)
  rw [h]
  exact wallPoint_zero _ _

/-- The complete solid basing path, ending at angular parameter `1`
(X 1493–1496). -/
def referenceCuffSolidTail {n : ℕ} (r : Fin 3) :
    Path (modelCutBasepoint n) (referenceCuff r 1).val :=
  (wallTail (basisHoleEquiv n (referenceBasisLabel r))).cast rfl
    (congrArg (fun f : C(Circle, ModelBoundary n) => (f 1).val) (referenceCuff_eq_wallCore r))

/-- A basing path entirely in the actual boundary, retaining its exact
endpoints (X 1493–1496). -/
def referenceCuffTail {n : ℕ} (r : Fin 3) :
    Path (modelBoundaryBasepoint n) (referenceCuff r 1) :=
  boundaryPath (modelCutBasepoint_planar_zero n) (referenceCuff_planar_zero r)
    (referenceCuffSolidTail r)

/-- Inclusion preserves the entire chosen basing path up to a homotopy
relative to its original endpoints (X 1493–1496). -/
theorem referenceCuffTail_homotopic {n : ℕ} (r : Fin 3) :
    ((referenceCuffTail r).map (boundaryInclusion (genus n)).continuous).Homotopic
      (referenceCuffSolidTail r) :=
  boundaryPath_homotopic _ _ _

/-- The actual positively parametrized reference cuff and both copies of
its boundary basing path (X 1493–1496). -/
def referenceCuffBasedLoop {n : ℕ} (r : Fin 3) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  ((referenceCuffTail r).trans (Circle.expLoop.map (referenceCuff r).continuous)).trans
    (referenceCuffTail r).symm

/-- The same complete angular loop with its original solid basing path
(X 1493–1496). -/
def referenceCuffSolidLoop {n : ℕ} (r : Fin 3) :
    Path (modelCutBasepoint n) (modelCutBasepoint n) :=
  ((referenceCuffSolidTail r).trans
    ((Circle.expLoop.map (referenceCuff r).continuous).map continuous_subtypeVal)).trans
      (referenceCuffSolidTail r).symm

/-- Replacing the basing path by its boundary representative retains the
whole based angular loop up to homotopy in the actual solid (X 1493–1496). -/
theorem referenceCuffBasedLoop_homotopic {n : ℕ} (r : Fin 3) :
    ((referenceCuffBasedLoop r).map (boundaryInclusion (genus n)).continuous).Homotopic
      (referenceCuffSolidLoop r) := by
  simpa only [referenceCuffBasedLoop, referenceCuffSolidLoop, Path.map_trans, ← Path.map_symm] using
    ((referenceCuffTail_homotopic r).hcomp (Path.Homotopic.refl _)).hcomp
      (referenceCuffTail_homotopic r).symm₂

private theorem wallBasedLoop_of_eq {g : ℕ} (i : Fin g)
    (f : C(Circle, Boundary g)) (hf : f = wallCoreCircle (some i)) :
    toLoop (Path.Homotopic.Quotient.mk
      ((((wallTail i).cast rfl (congrArg (fun f : C(Circle, Boundary g) => (f 1).val) hf)).trans
        ((Circle.expLoop.map f.continuous).map continuous_subtypeVal)).trans
          ((wallTail i).cast rfl
            (congrArg (fun f : C(Circle, Boundary g) => (f 1).val) hf)).symm)) =
      (cutDualLoop i)⁻¹ := by
  subst f
  exact wallBasedLoop_class i

/-- The full oriented reference cuff has exactly its prescribed ordered
edge word in the original disk-dual free basis (X 1493–1496). -/
theorem referenceCuffBasedLoop_word {n : ℕ} (r : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk
      ((referenceCuffBasedLoop r).map (boundaryInclusion (genus n)).continuous)) =
        modelCutFreeBasis n (cuffWord (referenceEdge r)) := by
  rw [congrArg toLoop (Path.Homotopic.Quotient.eq.mpr (referenceCuffBasedLoop_homotopic r)),
    cuffWord_referenceEdge, ← basisVertex_referenceBasisLabel, vertexWord_basisVertex,
    map_inv, modelCutFreeBasis_of]
  exact wallBasedLoop_of_eq (basisHoleEquiv n (referenceBasisLabel r))
    (referenceCuff r) (referenceCuff_eq_wallCore r)

/-- The complete based reference cuff is homotopic, in the solid and
relative to the unchanged basepoint, to the prescribed ordered boundary
difference from the two original endpoints (X 1493–1496). -/
theorem referenceCuffBasedLoop_difference_homotopic {n : ℕ} (r : Fin 3) :
    ((referenceCuffBasedLoop r).map (boundaryInclusion (genus n)).continuous).Homotopic
      ((modelBoundaryDifferencePath (edge (referenceEdge r)).1 (edge (referenceEdge r)).2).map
        (boundaryInclusion (genus n)).continuous) := by
  apply Path.Homotopic.Quotient.eq.mp
  exact congrArg toPathClass ((referenceCuffBasedLoop_word r).trans
    (modelBoundaryDifferencePath_edge_word (referenceEdge r)).symm)

end ExoticS4.KnotBar.Pants

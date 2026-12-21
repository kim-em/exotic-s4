import ExoticS4.Paper.Manifold.KnotBarReferenceCuffWords

/-! # Uniform complete angular loops in the C7 model boundary

For X 1493–1496, retain the entire angular loop of every nonreference
wall, with basing paths on the actual boundary. Ordered products give one
construction for all edge words. These products are based loops, not
embedded cuffs; simultaneous smooth pants placement remains required.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- Angular point `1` of every inner wall lies on the planar boundary
(X 1493–1496). -/
theorem modelWallPoint_planar_zero {n : ℕ} (j : BasisLabel n) :
    planar (genus n)
      (((productHomeomorph (genus n)).symm
        (wallCoreCircle (some (basisHoleEquiv n j)) 1).val).1 : ℂ) = 0 := by
  have h := congrArg (fun x : ModelHandlebody n => x.val.1)
    ((productHomeomorph (genus n)).apply_symm_apply
      (wallCoreCircle (some (basisHoleEquiv n j)) 1).val)
  change (((productHomeomorph (genus n)).symm
    (wallCoreCircle (some (basisHoleEquiv n j)) 1).val).1 : ℂ) =
      wallPoint (some (basisHoleEquiv n j)) 1 at h
  rw [h]
  exact wallPoint_zero _ _

/-- A boundary basing path to the full angular loop of every inner wall,
retaining the original basepoint (X 1493–1496). -/
def modelWallTail {n : ℕ} (j : BasisLabel n) :
    Path (modelBoundaryBasepoint n) (wallCoreCircle (some (basisHoleEquiv n j)) 1) :=
  boundaryPath (modelCutBasepoint_planar_zero n) (modelWallPoint_planar_zero j)
    (wallTail (basisHoleEquiv n j))

/-- The entire boundary tail has the prescribed solid path class, relative
to both unchanged endpoints (X 1493–1496). -/
theorem modelWallTail_homotopic {n : ℕ} (j : BasisLabel n) :
    ((modelWallTail j).map (boundaryInclusion (genus n)).continuous).Homotopic
      (wallTail (basisHoleEquiv n j)) :=
  boundaryPath_homotopic _ _ _

/-- The complete positively oriented angular wall loop and its two basing
paths, uniformly over all nonreference vertices (X 1493–1496). -/
def modelWallBasedLoop {n : ℕ} (j : BasisLabel n) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  ((modelWallTail j).trans
    (Circle.expLoop.map (wallCoreCircle (some (basisHoleEquiv n j))).continuous)).trans
      (modelWallTail j).symm

/-- Boundary basing retains the complete wall loop, including both
semicircles, up to based homotopy in the solid (X 1493–1496). -/
theorem modelWallBasedLoop_homotopic {n : ℕ} (j : BasisLabel n) :
    ((modelWallBasedLoop j).map (boundaryInclusion (genus n)).continuous).Homotopic
      (wallBasedLoop (basisHoleEquiv n j)) := by
  simpa only [modelWallBasedLoop, wallBasedLoop, Path.map_trans, ← Path.map_symm] using
    ((modelWallTail_homotopic j).hcomp (Path.Homotopic.refl _)).hcomp
      (modelWallTail_homotopic j).symm₂

/-- Every complete positive wall loop has the inverse of its original
disk-dual generator as its solid word (X 1493–1496). -/
theorem modelWallBasedLoop_word {n : ℕ} (j : BasisLabel n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelWallBasedLoop j).map (boundaryInclusion (genus n)).continuous)) =
        modelCutFreeBasis n ((FreeGroup.of j)⁻¹) := by
  rw [congrArg toLoop (Path.Homotopic.Quotient.eq.mpr (modelWallBasedLoop_homotopic j)),
    wallBasedLoop_class, map_inv, modelCutFreeBasis_of]
  rfl

/-- A positive disk-dual vertex loop, obtained by reversing the full wall
loop; the reference vertex contributes a constant loop (X 1493–1495). -/
def modelAngularVertexLoop {n : ℕ} (v : Vertex n) :
    Path (modelBoundaryBasepoint n) (modelBoundaryBasepoint n) :=
  if hv : v = .inl 0 then Path.refl _ else
    (modelWallBasedLoop ((basisVertexEquiv n).symm ⟨v, hv⟩)).symm

/-- The angular construction realizes every vertex word after boundary
inclusion, with its original orientation (X 1493–1496). -/
theorem modelAngularVertexLoop_word {n : ℕ} (v : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelAngularVertexLoop v).map (boundaryInclusion (genus n)).continuous)) =
        modelCutFreeBasis n (vertexWord v) := by
  by_cases hv : v = .inl 0
  · simp [modelAngularVertexLoop, vertexWord, hv]
  · simpa [modelAngularVertexLoop, vertexWord, hv, -Path.map_symm,
      ← Path.map_symm, Path.Homotopic.Quotient.mk_symm, toLoop_symm] using
      congrArg Inv.inv (modelWallBasedLoop_word ((basisVertexEquiv n).symm ⟨v, hv⟩))

end ExoticS4.KnotBar.Pants

import ExoticS4.Paper.Manifold.KnotBarAngularEdgeLoops

/-! # Why individual inner walls cannot supply the remaining C7 cuffs

For X 1493–1496, an edge not incident to the reference vertex has total
exponent zero. Every single inner wall has exponent `±1`. Thus no choice
of a basing path or orientation can turn an inner wall into any of these
remaining cuffs. A simultaneous construction using connecting bands or
the actual dual-graph exterior is still necessary.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- Every edge outside the three reference edges has both endpoints
nonreference, uniformly in the number of subdivisions (X 1493–1504). -/
theorem edge_endpoints_ne_zero {n : ℕ} (e : Edge n)
    (he : ∀ r, e ≠ referenceEdge r) :
    (edge e).1 ≠ .inl 0 ∧ (edge e).2 ≠ .inl 0 := by
  exact not_or.mp (mt (referenceEdge_iff e).mp (not_exists.mpr he))

/-- The nonreference edge words have total exponent zero (X 1493–1496).
This distinguishes them from every single inner wall. -/
theorem totalExponent_cuffWord_nonreference {n : ℕ} (e : Edge n)
    (he : ∀ r, e ≠ referenceEdge r) :
    (totalExponent n (cuffWord e)).toAdd = 0 := by
  simp [cuffWord, totalExponent_vertexWord,
    (edge_endpoints_ne_zero e he).1, (edge_endpoints_ne_zero e he).2]

/-- No nonreference edge word is conjugate to a single inner-wall word
in either orientation (X 1493–1496). -/
theorem cuffWord_not_isConj_innerWall {n : ℕ} (e : Edge n)
    (he : ∀ r, e ≠ referenceEdge r) (j : BasisLabel n) (b : Bool) :
    ¬ IsConj (cuffWord e) (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) := by
  intro h
  have hh := congrArg Multiplicative.toAdd
    (isConj_iff_eq.mp ((totalExponent n).map_isConj h))
  rw [totalExponent_cuffWord_nonreference e he] at hh
  cases b <;> simp [totalExponent] at hh

/-- No remaining edge class is conjugate in the solid group to an inner
wall in either orientation. Conjugation allows arbitrary changes of
basing path (X 1493–1496). -/
theorem modelAngularEdgeLoop_not_isConj_wall {n : ℕ} (e : Edge n)
    (he : ∀ r, e ≠ referenceEdge r) (j : BasisLabel n) (b : Bool) :
    ¬ IsConj
      (toLoop (Path.Homotopic.Quotient.mk
        ((modelAngularEdgeLoop e).map (boundaryInclusion (genus n)).continuous)))
      (if b then
        (toLoop (Path.Homotopic.Quotient.mk
          ((modelWallBasedLoop j).map (boundaryInclusion (genus n)).continuous)))⁻¹
      else toLoop (Path.Homotopic.Quotient.mk
        ((modelWallBasedLoop j).map (boundaryInclusion (genus n)).continuous))) := by
  intro h
  rw [modelAngularEdgeLoop_word, modelWallBasedLoop_word] at h
  change IsConj (modelCutFreeBasis n (cuffWord e))
    (if b then (modelCutFreeBasis n ((FreeGroup.of j)⁻¹))⁻¹ else
      modelCutFreeBasis n ((FreeGroup.of j)⁻¹)) at h
  have hi : (modelCutFreeBasis n ((FreeGroup.of j)⁻¹))⁻¹ =
      modelCutFreeBasis n (FreeGroup.of j) := by simp
  rw [hi] at h
  exact cuffWord_not_isConj_innerWall e he j b
    (by simpa only [MulEquiv.coe_toMonoidHom, apply_ite, MulEquiv.symm_apply_apply] using
      (modelCutFreeBasis n).symm.toMonoidHom.map_isConj h)

end ExoticS4.KnotBar.Pants

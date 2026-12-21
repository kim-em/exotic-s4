import ExoticS4.Paper.Manifold.KnotBarAngularEdgeLoops

/-! # Nontriviality of every C7 exterior meridian

At X 1489–1496 the cuff words are differences of distinct free vertex
generators, with the reference vertex assigned the identity. Consequently
no cuff can bound a disk in the positive handlebody. This distinction is
essential when comparing its cutting disks with the graph's edge meridians.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.Pants

/-- Only the reference vertex has trivial free word (X 1493–1495). -/
@[simp] theorem vertexWord_eq_one_iff {n : ℕ} (v : Vertex n) :
    vertexWord v = 1 ↔ v = .inl 0 := by
  simp [vertexWord, FreeGroup.of_ne_one]

/-- Distinct vertices have distinct free words (X 1493–1495). -/
theorem vertexWord_injective (n : ℕ) : Function.Injective (vertexWord (n := n)) := by
  intro v w h
  by_cases hv : v = .inl 0 <;> by_cases hw : w = .inl 0 <;>
    simp_all [vertexWord, FreeGroup.of_injective.eq_iff,
      FreeGroup.of_ne_one, FreeGroup.one_ne_of]

/-- Each triangulation edge has distinct endpoints (X 1489–1496). -/
theorem edge_endpoints_ne {n : ℕ} (e : Edge n) : (edge e).1 ≠ (edge e).2 := by
  obtain ⟨r, hr⟩ := (mem_incident (incident e).1 e).mpr (Or.inl rfl)
  have hc : (edgeVertices e).card = 2 := hr ▸ card_edgeVertices_pants (incident e).1 r
  aesop (add simp [edgeVertices])

/-- No edge meridian word is trivial, including edges disjoint from the
reference vertex, whose total exponent is zero (X 1493–1496). -/
theorem cuffWord_ne_one {n : ℕ} (e : Edge n) : cuffWord e ≠ 1 := by
  exact fun h => edge_endpoints_ne e
    (vertexWord_injective n (mul_inv_eq_one.mp h))

/-- The actual complete angular representative has nontrivial class in
the solid, for every edge (X 1493–1496). -/
theorem modelAngularEdgeLoop_class_ne_one {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk
      ((modelAngularEdgeLoop e).map (PlanarHandlebody.boundaryInclusion (genus n)).continuous))
        ≠ 1 := by
  exact fun h => cuffWord_ne_one e ((modelCutFreeBasis n).injective
    ((modelAngularEdgeLoop_word e).symm.trans (h.trans (map_one _).symm)))

/-- No complete angular edge loop contracts in the solid (X 1493–1496).
In particular an embedded cuff with this based class cannot bound a disk
on the solid side. -/
theorem modelAngularEdgeLoop_not_nullhomotopic {n : ℕ} (e : Edge n) :
    ¬ ((modelAngularEdgeLoop e).map
      (PlanarHandlebody.boundaryInclusion (genus n)).continuous).Homotopic
        (Path.refl (modelCutBasepoint n)) := by
  exact fun h => modelAngularEdgeLoop_class_ne_one e
    ((congrArg toLoop (Path.Homotopic.Quotient.eq.mpr h)).trans rfl)

end ExoticS4.KnotBar.Pants

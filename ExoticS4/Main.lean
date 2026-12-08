/-
The final theorem: the smooth Poincaré conjecture fails in dimension four.
-/
module

public import ExoticS4.Paper.Detection

/-!
# The smooth four-dimensional Poincaré conjecture is false

The statement is Mathlib's `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`
(`Mathlib/Geometry/Manifold/PoincareConjecture.lean`) at `n = 4`, negated. The target is a
homotopy equivalence with `S⁴`, so Freedman's theorem is not used.

The proof composes:

* `exists_detectionSetup`: the derived gluing theory of paper F over `ℂ` together with the
  constructions of paper X on that theory (construct nodes C3, C6-C8, C10, C11);
* `KnotBarSphere.homotopyEquiv_sphere`: Proposition 2.3 and homotopy-sphere recognition;
* `DetectionSetup.isEmpty_diffeo`: Theorems 1.2 and 1.1 and the lasagna module of `S⁴`.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff

/-- **Theorem 1.1** of "Exotic four-spheres detected by Khovanov homology" (X l.75-90), in the
form needed: there is a closed smooth four-manifold homotopy equivalent to `S⁴` and not
diffeomorphic to it. -/
theorem exists_exotic_sphere :
    ∃ X : ClosedSmooth4, Nonempty (ContinuousMap.HomotopyEquiv X S4) ∧
      IsEmpty (X.Diffeo standardS4) := by
  obtain ⟨G, ⟨D⟩⟩ := exists_detectionSetup
  exact ⟨D.sphere.X, D.sphere.homotopyEquiv_sphere, D.isEmpty_diffeo⟩

/-- **The smooth Poincaré conjecture fails in dimension four**, in Mathlib's formulation. -/
theorem smooth_poincare_dimension_four_false :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  intro H
  obtain ⟨X, ⟨e⟩, hne⟩ := exists_exotic_sphere
  exact hne.false (H X.carrier X.charted X.smooth e).some

end ExoticS4

/-
The final theorem: the smooth Poincaré conjecture fails in dimension four.
-/
module

public import ExoticS4.Paper.Detection

/-!
# Conditional detection of an exotic smooth four-sphere

The statement is Mathlib's `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`
(`Mathlib/Geometry/Manifold/PoincareConjecture.lean`) at `n = 4`, negated. The target is a
homotopy equivalence with `S⁴`, so Freedman's theorem is not used.

Both theorems below take the remaining C6–C11 constructions as hypotheses.
Their existence is not asserted. The proof composes:

* `exists_detectionSetup`: conditional assembly of the named C6–C11 inputs on C3;
* `KnotBarSphere.homotopyEquiv_sphere`: Proposition 2.3 and homotopy-sphere recognition;
* `DetectionSetup.isEmpty_diffeo`: Theorems 1.2 and 1.1 and the lasagna module of `S⁴`.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff

variable (G : DerivedGluingTheory ℂ)
    (C6 : DetectionManifold) (C7 : DetectionPin (k := ℂ) C6)
    (C8 : DetectionVacuum G C6 C7)
    (C9 : AnnularTheory ℂ) (C9_comparison : AnnularComparison G.gl2 C9)
    (C10_sector : PolygonSectorData C8.sewing)
    (C10_annular : C10_sector.annular = C9)
    (C10_comparison : (C10_annular ▸ C10_sector.annularTie) = C9_comparison)
    (C10_markings : SeamVolume.GeometricModules C10_sector)
    (C10_trace : PolygonTraceLocalization C10_markings.polygon)
    (C11_estimates : PageEstimateData C10_markings.polygon)
    (C11_tests : FinalSewingTests (C10_markings.page C11_estimates) C10_markings.caps)

include G C6 C7 C8 C9 C9_comparison C10_sector C10_annular C10_comparison
  C10_markings C10_trace C11_estimates C11_tests

/-- **Conditional Theorem 1.1** of "Exotic four-spheres detected by Khovanov homology"
(X l.75–90), in the form needed: there is a closed smooth four-manifold homotopy
equivalent to `S⁴` and not diffeomorphic to it. -/
theorem exists_exotic_sphere :
    ∃ X : ClosedSmooth4, Nonempty (ContinuousMap.HomotopyEquiv X S4) ∧
      IsEmpty (X.Diffeo standardS4) := by
  obtain ⟨G, ⟨D⟩⟩ := exists_detectionSetup G C6 C7 C8 C9 C9_comparison C10_sector C10_annular
    C10_comparison C10_markings C10_trace C11_estimates C11_tests
  exact ⟨D.sphere.X, D.sphere.homotopyEquiv_sphere, D.isEmpty_diffeo⟩

/-- Given the named C6–C11 inputs, the smooth Poincaré conjecture fails in dimension
four, in Mathlib's formulation. The inputs remain construction obligations. -/
theorem smooth_poincare_dimension_four_false :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  intro H
  obtain ⟨X, ⟨e⟩, hne⟩ := exists_exotic_sphere G C6 C7 C8 C9 C9_comparison C10_sector C10_annular
    C10_comparison C10_markings C10_trace C11_estimates C11_tests
  exact hne.false (H X.carrier X.charted X.smooth e).some

end ExoticS4

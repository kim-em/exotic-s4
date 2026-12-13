import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryEuler
import ExoticS4.Paper.Manifold.KnotBarModelWalls
import ExoticS4.Paper.Manifold.KnotBarModelPantsConnected

/-!
# Topology of the actual C7 model boundary

The model surface is now this very intrinsic boundary (X 1489–1496).
Compactness, connectedness and Euler characteristic are properties of that
boundary, without a second surface or a classification step.
-/

open OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.Pants

/-- The chosen solid boundary has exactly the singular Euler characteristic
computed for its two planar faces and walls (X 1489–1496). -/
theorem euler_modelBoundary (n : ℕ) :
    HasEulerCharacteristic ℚ (ModelBoundary n) (2 - 2 * (genus n : ℤ)) :=
  PlanarHandlebody.euler_boundary (genus n)

/-- Compactness of the actual boundary, using the intrinsic boundary atlas
of the compact smooth solid (X 1489–1496). -/
theorem compactSpace_modelBoundary (n : ℕ) : CompactSpace (ModelBoundary n) := inferInstance

/-- Connectedness here concerns the whole intrinsic boundary, including its
two planar faces and all circular walls (X 1489–1496). -/
theorem pathConnectedSpace_modelBoundary (n : ℕ) : PathConnectedSpace (ModelBoundary n) :=
  inferInstance

end ExoticS4.KnotBar.Pants

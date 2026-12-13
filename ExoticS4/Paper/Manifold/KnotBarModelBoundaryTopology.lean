import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryEuler
import ExoticS4.Paper.Manifold.KnotBarModelWalls
import ExoticS4.Paper.Manifold.KnotBarModelPantsConnected

/-!
# Topology of the boundary to be compared with the C7 pants

Both the actual intrinsic boundary and the model pants surface are compact
connected oriented smooth surfaces with the same singular Euler
characteristic (X 1489–1496). No surface diffeomorphism follows in Lean
without a classification theorem or a direct geometric construction.
-/

open OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.Pants

/-- The chosen solid boundary has exactly the singular Euler characteristic
already computed for the glued C7 pants (X 1489–1496). -/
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

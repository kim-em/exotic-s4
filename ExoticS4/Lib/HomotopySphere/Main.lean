/-
The proofs assembled here follow `OAI.GeometricTopology.SphereRecognition.homotopy_of_H2` and
`H2_of_euler` from the OpenAI mathematics library (https://github.com/openai/math, Apache 2.0),
files `lean/OAI/GeometricTopology/SphereRecognition/{SmoothSphere,EulerCharacteristic}.lean`.
-/
module

public import ExoticS4.Lib.HomotopySphere.HomotopySphere.Recognition
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.FourManifold
public import ExoticS4.Lib.HomotopySphere.LocalHomology.Orientation
public import ExoticS4.Lib.HomotopySphere.SingularChains.LowDegrees

/-!
# Closed simply connected four-manifolds with `χ = 2` are homotopy four-spheres

This is the generic algebraic-topology step of the exotic four-sphere argument (paper X,
"Exotic four-spheres detected by Khovanov homology", Proposition 2.3 supplies `π₁ = 1` and
`χ = 2`; the text then invokes Poincaré duality, Hurewicz and Whitehead).

The statements are for topological manifolds: no smooth structure is used.
They are restricted to `X : Type` (universe `0`), as in the library they are ported from.

## Main results

* `ExoticS4.HomotopySphere.homotopyEquiv_sphere_of_H2`: a compact Hausdorff simply connected space
  locally homeomorphic to `ℝ⁴` with `H₂(X; ℤ) = 0` is homotopy equivalent to
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`, the model `𝕊⁴` of
  `Mathlib/Geometry/Manifold/PoincareConjecture.lean`.
* `ExoticS4.HomotopySphere.homotopyEquiv_sphere_of_euler`: the same from rational Euler
  characteristic two.
-/

@[expose] public section

open scoped Manifold
open OAI OAI.AlgebraicTopology

namespace ExoticS4.HomotopySphere

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]

/-- A space with charts in `EuclideanSpace ℝ (Fin 4)` has an atlas of open embeddings of `ℝ⁴`
in the sense of the augmented singular homology library. -/
theorem euclideanAtlas : AugmentedSingular.LocalHomology.EuclideanAtlas X 4 :=
  AugmentedSingular.LocalHomology.atlas_of_chartedSpace (𝓡 4) (by simp)

/-- A space with charts in `EuclideanSpace ℝ (Fin 4)` has an atlas of open embeddings of `ℝ⁴`
in the sense of the local homology library. -/
theorem hasEuclideanAtlas : LocalHomology.HasEuclideanAtlas X 4 := by
  intro x
  obtain ⟨f, hf, hx⟩ := euclideanAtlas x
  exact ⟨⟨f, hf⟩, hx⟩

variable [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]

/-- A closed simply connected topological four-manifold with `H₂(X; ℤ) = 0` is homotopy
equivalent to the four-sphere. -/
theorem homotopyEquiv_sphere_of_H2 (h₂ : Subsingleton (SingularChains.Homology ℤ X 2)) :
    Nonempty (ContinuousMap.HomotopyEquiv X
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)) := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) X
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  have atlas : LocalHomology.HasEuclideanAtlas X (3 + 1) := hasEuclideanAtlas
  apply HomotopySphere.BallChart.homotopy_sphere_of_homology atlas
  intro i hi
  rcases i with _ | _ | _ | _ | i
  · exact SingularChains.Paths.vanishes_first ℤ
  · exact h₂
  · exact LocalHomology.Orientation.vanishes_below_top ℤ atlas
  · exact (hi rfl).elim
  · exact LocalHomology.Orientation.vanishes_above_dimension ℤ atlas _ (by omega)

/-- A closed simply connected topological four-manifold with rational Euler characteristic two
has vanishing second integral homology. -/
theorem H2_of_euler (e : AugmentedSingular.HasEulerCharacteristic ℚ X 2) :
    Subsingleton (SingularChains.Homology ℤ X 2) :=
  (AugmentedSingular.FourManifold.homology_sphere_of_euler_two euclideanAtlas e).vanishes 2
    (by decide) (by decide)

/-- A closed simply connected topological four-manifold with rational Euler characteristic two
is homotopy equivalent to the four-sphere. -/
theorem homotopyEquiv_sphere_of_euler (e : AugmentedSingular.HasEulerCharacteristic ℚ X 2) :
    Nonempty (ContinuousMap.HomotopyEquiv X
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)) :=
  homotopyEquiv_sphere_of_H2 (H2_of_euler e)

end ExoticS4.HomotopySphere

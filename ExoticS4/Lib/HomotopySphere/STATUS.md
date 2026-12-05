# Status: homotopy-sphere recognition (`ExoticS4/Lib/HomotopySphere/`)

## Done (builds, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only)

`Main.lean`, namespace `ExoticS4.HomotopySphere`, for `X : Type` with
`[TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X] [T2Space X]
[SimplyConnectedSpace X]` (no smooth structure needed):

* `homotopyEquiv_sphere_of_H2`: `Subsingleton (SingularChains.Homology ℤ X 2)` implies
  `Nonempty (ContinuousMap.HomotopyEquiv X (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1))`.
* `H2_of_euler`: `AugmentedSingular.HasEulerCharacteristic ℚ X 2` implies `H₂(X; ℤ) = 0`.
* `homotopyEquiv_sphere_of_euler`: the composite; this is the "π₁ = 1 and χ = 2 implies homotopy
  sphere" step after Proposition 2.3 of the paper.

The target is the model `𝕊⁴` of `Mathlib/Geometry/Manifold/PoincareConjecture.lean`.

## Route

Neither Mathlib nor TauCeti has the Poincaré duality / Whitehead chain for manifolds, so the
files here are a port of the import closure of
`OAI.AlgebraicTopology.HomotopySphere.Recognition` and
`OAI.AlgebraicTopology.AugmentedSingular.FourManifold` from the OpenAI mathematics library
(https://github.com/openai/math, Apache 2.0, Lean v4.34.1), with an attribution header in each
file. Declarations keep their original names under the namespace `OAI`. That library proves the
result from scratch (its own singular chains, local homology and orientation, van Kampen, and a
chart-ball collapse argument in place of Hurewicz and Whitehead).

Porting changes: `Compat.lean` restores (scoped to `OAI`) the removed coercion to `C(X, Y)`;
`FundamentalGroup` is now a structure (`VanKampen/Paths.lean`, `PathDescent/Transport.lean`);
a few renamed lemmas. The Mathlib style linters are switched off in the ported files.

## Mathlib's singular homology

`MathlibComparison.lean`: `homologyEquiv R X n`, a linear equivalence between Mathlib's
`((singularChains R).obj (TopCat.of X)).homology n` and `OAI...SingularChains.Homology R X n`
(any commutative ring `R`, `X : Type`).

`MathlibRecognition.lean`, with `singularHomology R X i` an abbreviation for Mathlib's
`((singularHomologyFunctor (ModuleCat R) i).obj (ModuleCat.of R R)).obj (TopCat.of X)`:

* `isZero_singularHomology_one`: `H₁ = 0` for simply connected spaces.
* For closed simply connected topological four-manifolds: `finrank_singularHomology_zero`,
  `isZero_singularHomology_three`, `finrank_singularHomology_four`,
  `isZero_singularHomology_of_gt`, `homotopyEquiv_sphere_of_isZero_singularHomology_two`, and
  `isZero_singularHomology_two_of_euler` (from `Module.Finite ℚ (singularHomology ℚ X 2)` and
  `Σ_{i<5} (-1)^i finrank H_i(X; ℚ) = 2`).

`ExoticS4/Lib/Interfaces/HomotopySphere.lean` is proved from these and `Finiteness.lean`.

## Conventions the caller must match

* In `Main.lean` the Euler characteristic is
  `OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ X 2`
  (`AugmentedSingular/EulerOpenCover.lean`): finite-dimensional rational singular homology,
  eventually zero, alternating sum of Betti numbers equal to `2`. It is invariant under homotopy
  equivalence (`HasEulerCharacteristic.homotopyEquiv`) and has a Mayer-Vietoris rule for open
  covers (`HasEulerCharacteristic.open_cover`).
* Universe: `X : Type` only.

## Finiteness

`Finiteness.lean`: `finiteDimensional_homology_of_manifold`, the rational homology of a compact
smooth boundaryless manifold is finite-dimensional. The manifold is a retract of a finite union
of open balls in a Euclidean space (`OAI.DifferentialTopology.exists_retract_of_manifold`, ported
with its 15-file closure into `DifferentialTopology/` and `GeometricTopology/`), and finite
unions of convex open sets have finite homology by Mayer-Vietoris
(`exists_euler_biUnion_convex`). This is the one place where smoothness is used.

## Remaining

Nothing on the recognition path: `ExoticS4/Lib/Interfaces/HomotopySphere.lean` and
`ExoticS4/Lib/Topology/Manifold4.lean` have no `sorry`. Possible follow-up: universe-polymorphic
statements, if a caller needs `M : Type u`.

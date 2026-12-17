module

public import ExoticS4.Paper.Manifold.RelativeHeegaardStabilization

/-! # Standard relative Heegaard existence and elementary stabilization

This module contains ONLY the two standard three-manifold topology statements
approved in Decision 09 (13 Dec) and restated in standard compression-body form
by Decision 16 = A (15 Dec, K2), used at X l.1445–1451, 1502–1504 and
3421–3425.

1. `exists_relativeHeegaardSplitting` replaces the earlier whole-bar and
   topological-product existence statements (#2043, #2130): for a compact
   connected oriented smooth three-manifold `M` with nonempty connected
   boundary `F`, it supplies a relative Heegaard splitting whose negative side
   is `F × [0, 1]` with `g - b` disjoint smooth one-handles attached to
   `F × {1}` (corners rounded), with the untouched product smooth through both
   ends.
2. `exists_relativeElementaryStabilization` is kept separate from existence:
   one local stabilization in a small interior ball away from a chosen basepoint
   preserves the smooth compression-body form. Triviality of the new positive
   loop in `π₁(M)` is NOT assumed here; it is proved locally in the stabilizing
   ball in `RelativeHeegaardStabilization.lean`.
-/

public section

namespace ExoticS4.External.DiffTop

open KnotBar TauCeti
open scoped Manifold ContDiff unitInterval

/-- Relative Heegaard existence in standard smooth compression-body form for a
compact connected oriented smooth three-manifold `M` with nonempty connected
boundary `F` of genus `b`.

Source: T. Kobayashi, *Structures of full Haken manifolds*, Osaka J. Math.
24 (1987), 173–215, Theorem 2.1, p.175:
<https://ir.library.osaka-u.ac.jp/repo/ouka/all/10175/ojm24_01_12.pdf#page=4>,
applied in the smooth category via B. Martelli, *An Introduction to Geometric
Topology*, Theorem 1.7.14, p.42:
<https://people.dm.unipi.it/martelli/Geometric_topology.pdf#page=50>,
and M. Scharlemann, *Heegaard splittings of compact 3-manifolds*,
arXiv:math/0007144 (2000), §§2.2–2.4:
<https://arxiv.org/pdf/math/0007144>.

The negative side is built from `F × [0, 1]` by attaching `g - b` disjoint
smooth one-handles to `F × {1}` inside a closed attachment locus
`handleFootRegion ⊆ F` (corners rounded), keeping the lower collar
`F × [0, 1/2]` and the untouched vertical product `handleFootRegionᶜ × [0, 1]`
smooth through both end faces and compatible with the complete negative
compression. Used at X l.1445–1451 and 3421–3425 (Decisions 09 and 16 = A).
Replaces the earlier existence statements in #2043 and #2130.
Status: standard, to be discharged. -/
theorem exists_relativeHeegaardSplitting
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [ConnectedSpace ↥((𝓡∂ 3).boundary M)]
    (orientation : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3))
    (b : ℕ)
    (boundaryEuler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic
      ℚ ↥((𝓡∂ 3).boundary M) (2 - 2 * (b : ℤ))) :
    ∃ g : ℕ, b ≤ g ∧ Nonempty (RelativeHeegaardSplitting M b g) := by
  sorry

/-- Elementary local stabilization of a relative Heegaard splitting in standard
smooth compression-body form, supported in a small interior ball avoiding a
prescribed basepoint `v ∈ S.positive`.

Source: M. Scharlemann, *Heegaard splittings of compact 3-manifolds*,
arXiv:math/0007144 (2000), §3.1, p.8 and Lemma 3.1, pp.8–9, with the handle
and smooth Morse descriptions in §§2.3–2.4, pp.4–7:
<https://arxiv.org/pdf/math/0007144#page=8>.

Stabilizing in a small interior ball over a small closed disk inside
`S.handleFootRegionᶜ` (strictly above `t = 1/2` and away from `v`) adds one
closed one-handle to `S.positive` inside the ball and preserves the smooth
negative product on the lower collar and on the remaining nonempty untouched
region. Triviality of the new positive loop in `π₁(M)` and surjectivity of the
positive inclusion are NOT assumed here; they are proved in Lean from the
local ball and compression-body data. Used at X l.1445–1451, 1502–1504 and
3421–3425 (Decisions 09 and 16 = A).
Status: standard, to be discharged. -/
theorem exists_relativeElementaryStabilization
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [ConnectedSpace ↥((𝓡∂ 3).boundary M)]
    {b g : ℕ} (S : RelativeHeegaardSplitting M b g)
    (v : M) (hv : v ∈ S.positive) :
    ∃ T : RelativeHeegaardSplitting M b (g + 1),
      ∃ E : RelativeElementaryStabilization S T,
        v ∉ E.ball '' Metric.closedBall 0 1 := by
  sorry

end ExoticS4.External.DiffTop

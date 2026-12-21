module

public import ExoticS4.Paper.Manifold.RelativeHeegaard

/-! # Standard relative Heegaard existence for a compact three-manifold

This module contains only standard three-manifold topology used at
X l.1445–1451 and 3421–3425, applied to the knot exterior before the
boundary handle is attached. It does not prescribe a genus, any pants,
any based group words or any framed surgery curves.
-/

@[expose] public section

namespace ExoticS4.External.DiffTop

open KnotBar TauCeti
open scoped Manifold ContDiff unitInterval

/-- Relative Heegaard existence for a compact connected oriented smooth
three-manifold with nonempty connected boundary of genus `b`, including
complete co-core disk systems. All boundary lies on the negative side.

Source: T. Kobayashi, *Structures of full Haken manifolds*, Osaka J. Math.
24 (1987), 173–215, Theorem 2.1, p.175:
<https://ir.library.osaka-u.ac.jp/repo/ouka/all/10175/ojm24_01_12.pdf#page=4>.
The theorem applies to compact three-manifolds, without the Haken hypothesis
of that paper's later results. Its connected-boundary specialization has a
handlebody and a compression body with all of the boundary on the negative
side. Apply the triangulation construction in the smooth category using
B. Martelli, *An Introduction to Geometric Topology*, Theorem 1.7.14, p.42
(smooth triangulation of a compact manifold with boundary):
<https://people.dm.unipi.it/martelli/Geometric_topology.pdf#page=50>.

The negative complete compression is the entire intrinsic boundary times
an interval; the positive complete compression is a ball. The complete disk
systems have `g` and `g - b` disks, with individually nonseparating boundaries.
The source is specialized to nonempty connected boundary, as required for
`E(K)` (where `b = 1`), and gives no upper bound on `g`.

This replaces the genus-two whole-bar statement: X l.1445–1451 first applies
existence to `E(K)`. The subsequent boundary-handle attachment and disjointness
in X l.3421–3425, 3532–3541 are not part of this standard existence statement.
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

end ExoticS4.External.DiffTop

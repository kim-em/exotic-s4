module

public import ExoticS4.Paper.Manifold.BarHeegaard

/-! # Standard relative Heegaard existence for a genus-two collared end

This module contains only standard three-manifold topology used at
X l.1445–1461 and 1477–1480. It does not prescribe a genus, any pants,
any based group words or any framed surgery curves.
-/

@[expose] public section

namespace ExoticS4.External.DiffTop

open KnotBar

/-- Relative Heegaard existence for the compact side of a marked genus-two
collared end, including complete co-core disk systems.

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

Here the collar and compact-core hypotheses make `H.closedPiece` a compact
smooth oriented three-manifold with connected genus-two boundary. Co-cores
of a handle decomposition from a ball, respectively from the connected
negative boundary times an interval, give the complete systems recorded in
`BarHeegaardSplitting`. Their simultaneous compressions are connected, so
each individual disk boundary is nonseparating. Their cardinalities are
`g` and `g - 2`; in particular `2 ≤ g`.

This is the standard existence input at X l.1445–1461 and 1477–1480.
There is no upper genus bound and no prescribed pants or surgery placement.
Status: standard, to be discharged. -/
theorem exists_barHeegaardSplitting (H : CollaredGenusTwoEnd) :
    ∃ g : ℕ, 2 ≤ g ∧ Nonempty (BarHeegaardSplitting H g) := by
  sorry

end ExoticS4.External.DiffTop

module

public import ExoticS4.Paper.Manifold.BarRelativeStabilization

/-! # Standard relative Heegaard existence for a genus-two collared end

This module contains standard relative Heegaard existence and smooth relative
stabilization used at X l.1445–1461, 1477–1480 and 1502–1522. It prescribes
no pants or satellite words and only preserves already supplied ribbons.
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

/-- Smooth relative stabilization preserving a given positive free basis in the
ambient fundamental group and already placed framed ribbons.

Source: M. Scharlemann, *Heegaard splittings of compact 3-manifolds*,
arXiv:math/0007144 (2000), §3.1, p.8 and Lemma 3.1, pp.8–9:
<https://arxiv.org/pdf/math/0007144#page=8>.
The handle description is §2.3, pp.4–5; its smooth Morse description is
§2.4, pp.6–7. This is their smooth relative specialization, not a numbered
theorem containing all the clauses verbatim.

Insert cancelling one/two-handle pairs in small interior balls away from
the basepoint and the finite closed ribbons. The local cancellation disks
meet transversely once. Co-cores extend complete systems on both sides.
The old loops remain; each new core loop bounds in the ambient ball.
Attaching only two/three-handles to the positive side makes its inclusion
surjective on fundamental groups. Equality of the parametrized ribbons
near their cores retains their surface framings. Iterate this local
operation `n` times. No surgery ribbon is placed by this statement.

Used at X l.976–978, 1445–1455, 1502–1504 and 1513–1522.
Status: standard, to be discharged. -/
theorem exists_barRelativeStabilization {H : CollaredGenusTwoEnd} {g r : ℕ}
    (S : BarHeegaardSplitting H g) (v : H.carrier) (hv : v ∈ S.positive)
    (basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩)
    (R : BarSurfaceRibbons S.surface r) (n : ℕ) :
    Nonempty (BarRelativeStabilization S v hv basis R n) := by
  sorry

end ExoticS4.External.DiffTop

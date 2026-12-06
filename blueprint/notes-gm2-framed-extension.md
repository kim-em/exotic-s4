# GM.2: framed tubes and exact-time extension

This continues [the GM.2 spike](spikes/GM2-exact-spatial-transport.md),
[PR #333](https://github.com/kim-em/exotic-s4/pull/333), using the prescribed
thickening-first proof. It proves analytic construction lemmas, but does not yet
instantiate `RegularSlabProduct` for an actual `RegularSlabFlow`.

## Proved constructions

- [`FramedTube.lean`](../ExoticS4/Lib/Movie/FramedTube.lean): the fibrewise inverse
  function theorem assembles on an open neighbourhood of the whole zero section.
  More directly, a smooth embedded regular zero sheet `q` and its original smooth
  defining map `N` construct a framed tubular chart: first obtain a tubular
  retraction `r`, then invert `(r,N)`. Its derivative is injective because
  `ker dN = range dq` and `dr ∘ dq = id`. Correct dimensions give local
  invertibility, and TauCeti's section assembly gives one inverse near the whole
  sheet. No tubular embedding or equality of normal germs is assumed by this
  theorem. Smoothness only near the sheet can be handled by restricting the
  ambient manifold to that open neighbourhood before application.
- `exists_spatialFramedTube` applies this argument to a real-time embedded track
  `(s,x) ↦ (s,q(s,x))`. Before inversion it replaces the retraction's time
  coordinate by actual time. Thus the inverse has exact height `s`, agrees with
  `(s,q(s,x))` at zero, and satisfies the original equation `N(s,E(s,x,v)) = v`
  everywhere in its open domain. The level source is nonempty in this theorem.
- `exists_uniformNormalDisc` supplies a single positive closed disc radius over
  any compact part of that zero section, by the tube lemma. In particular this
  applies to a compact time interval times a compact level. No compactness of a
  larger saturated height band is asserted.
- [`ExactSpatialExtension.lean`](../ExoticS4/Lib/Movie/ExactSpatialExtension.lean):
  `exists_exactSpatialTransport` applies the **real-time**
  `TauCeti.exists_ambientVelocityField` to a supplied jointly smooth thickened
  embedding family, stationary outside an ordered finite interval on its compact
  source subset. A cutoff is one on its compact spatial trace and zero on the
  prescribed disjoint closed protected set. The resulting field has a complete
  suspension. Its two-time flow constructs `SpatialTransport`, a jointly smooth
  inverse, a single compact spatial support, exact base identity and fixed
  protected set. Flow uniqueness gives `P(s)(G(a,x)) = G(s,x)` on the compact
  thickening. There is no `smoothTransition` and no supplied `SpatialTransport`.
- `exists_exactFramedSpatialTransport` retains that construction and proves
  `N(s,P(s)y) = N(a,y)` on a neighbourhood of the **closed** product band,
  including both ends, when the thickening satisfies the normal-coordinate
  equation on an open time neighbourhood. The open neighbourhood is
  `J × G(a, interior A)`: its second factor is open because the thickening has
  codimension zero. It contains the chosen zero core because that core lies
  in `interior A`. No trajectory-neighbourhood estimate or normal velocity
  equation is additionally assumed.
- `SlabClock.exists_near_band` constructs the suspension clock equal to height
  on an open neighbourhood of `[a,b]`. It keeps the existing `SlabClock`
  interface unchanged and also works for zero-length or empty intervals.

All statements have complete Lean proofs. No data definitions, axioms, sorries,
`native_decide`, dependency patches or weakened normal-germ fields are added.

## Remaining application gate

The tube theorem and flow theorem are not yet assembled for the actual slab.
The following are still unconstructed, rather than new hypotheses on the reader:

1. From the stored `RegularSlabFlow`, construct an exact-height embedded level
   family on a padded **open** height neighbourhood of the original compact
   closed band, preserving its original paths on `[a,b]`. The current flow
   interface gives unit speed through the closed band only; evaluating its
   spatial coordinate outside the band does not certify the normal zero equation
   at that new height. One can instead construct compatible flow data, but must
   use it consistently in the slab partition and reader. Compactness of a larger
   saturated band must not be inferred from compactness of the original band.
2. Apply the constructed spatial tube, choose the fixed normal disc and compact
   subdisc, prove that the inverse tube's spatial slices are embeddings on this
   common source, and extend the family stationarily outside a larger time
   interval by a clock equal to height near `[a,b]`. Retain avoidance of the
   protected closed set. The existing neighbourhood clock is for suspension;
   it does not by itself certify a range inside a selected tube time window.
3. Feed this family to the proved relative extension theorem, suspend it with the
   proved near-band clock, and convert the source pullback equality into
   `RegularSlabProduct.normal_germ` at the transported carrier. Discharge the
   empty-level case; the tubular chart theorems explicitly assume nonemptiness.

Accordingly no `RegularSlabProduct` existence theorem, framed Morse-template
instance or compatible geometric pasting is claimed. The adapted reader in
[PR #311](https://github.com/kim-em/exotic-s4/pull/311) remains conditional.
The template and pasting stages have not been started ahead of this gate.

## Coordination and paper check

The shared `gm1-stability-events-mailbox.md` records the new interfaces and
complementary ownership. gm1's planar continuation supplies no frozen Morse
surface template yet. Exact decorated endpoints, tangent-first normals, full
normal germs and closed protected collars remain mandatory. gm3 retains
projection strata and exceptional-germ classification. No peer endorsement or
received reply is asserted, and no GitHub comment was posted.

No contradiction in the paper was found. F lines 587–598 compress the local
straightening, regular product levels and frame alignment that these lemmas
support; lines 698–713 still need relative cuts and compatible pasting. The
stationary-cylinder negative control in #333 continues to refute only the
inference from carrier paths or framing differentials to full defining-germ
equality; the thickening-first construction explicitly retains that equality.

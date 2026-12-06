# GM.2: framed spatial extension and regular products

[PR #343](https://github.com/kim-em/exotic-s4/pull/343) and its continuation
[PR #377](https://github.com/kim-em/exotic-s4/pull/377) implement the
thickening-first proof requested after [the spike](spikes/GM2-exact-spatial-transport.md),
[PR #333](https://github.com/kim-em/exotic-s4/pull/333). The central analytic
construction now returns actual spatial transport and `RegularSlabProduct` data.
No transport, tubular family or full-germ preservation field is an input.

## Constructed proof

1. `PaddedSlabs.lean` retains the open unit-speed region in TauCeti's compact-set
   deformation primitive when constructing compatible `RegularSlabFlow` data.
   Uniform short-time control of the ORIGINAL compact saturated band pads its
   lower/upper endpoint orbits inside that region. Its actual stored ascending
   paths have exact height on `[a-δ,b+δ]`, for some `δ>0`. No compactness of a
   larger saturated band is asserted. The real-time spatial slices and their
   track on an open exact-height window are smooth embeddings in the actual
   regular-level atlas. This constructs suitable flow data; it does not assert
   padding for arbitrary previously chosen data. The closed-band argument is
   adapted from stock TauCeti `Morse/Deformation.lean`, with attribution.
2. `FramedTube.lean` constructs original-normal coordinates from a smooth
   embedded regular zero sheet. A stock tubular retraction `r` is combined with
   the ORIGINAL defining map `N`; `ker dN = range dq` and `dr dq = id` prove
   invertibility of `(r,N)`. The inverse exists jointly near the whole zero
   section. Correcting the retraction's time coordinate to actual time before
   inversion retains that time even off the sheet.
3. `ParameterizedFramedTube.lean` adds the needed open-window interface: the
   parameter may be an open height interval, normal smoothness is only required
   on a prescribed open ambient region, and the tube stays inside that region.
   The previous theorem and all existing fields are unchanged. This permits
   fixing a closed protected set disjoint from the traced band.
4. `TubeClock.lean` constructs a clock equal to actual height on a neighbourhood
   of the CLOSED band. Its support and its whole range stay in a selected
   compact subwindow. It is stationary outside a larger ordered interval.
5. `FramedSpatialTransport.lean` assembles the tube and clock. The tube lemma
   gives one positive normal-disc radius over the compact clock window times
   the compact level. The inverse tube, evaluated at the clock, is jointly
   smooth and its spatial slices are embeddings on the whole common OPEN disc.
   A smaller closed subdisc is compact and its interior contains the zero
   section. Its original normal equation is exact, including off that section.
6. `ExactSpatialExtension.lean` applies the REAL-TIME
   `TauCeti.exists_ambientVelocityField` to the thickening, followed by the
   complete time-dependent flow. A cutoff retains its prescribed velocity and
   fixes the disjoint closed protected set. Flow uniqueness gives exact
   transport of every point of the compact thickening. Codimension zero makes
   its interior image open, giving `N(s,P(s)y)=N(a,y)` on a neighbourhood of the
   CLOSED band, ends included. There is no `smoothTransition`.
7. `SlabProductConstruction.lean` converts the source pullback equality through
   the actual suspended diffeomorphism into the EXISTING target normal-germ
   field. Carrier equality follows from the stored flow paths and intrinsic
   band homeomorphism. The empty lower-level case uses identity transport and
   a vacuous germ; the intrinsic product certifies the band is empty. No
   contract or reader field is weakened.
8. `RegularSlabExistence.exists_regularSlabProduct` constructs compatible `D`
   AND `Nonempty (RegularSlabProduct e N D C)` directly. It first shrinks the
   unit-speed region away from `C`, pads there, and restricts the ORIGINAL
   normal submersion through the open-height inclusion. It works for `a=b` too.

## Exact scope and remaining geometric work

The outer theorem assumes an embedded boundaryless continued sheet, a compact
saturated regular band, the actual height, and its original regular normal
DEFINING map: `N(e x)=0` and regularity along the continued sheet, with smoothness
on an open neighbourhood of that sheet. The ambient/normal dimensions agree.
The protected spatial set is closed and disjoint from the ORIGINAL band; no
separation from the entire continued sheet is required. These are explicit
geometric hypotheses, not supplied product or germ-preservation conclusions.

This is stronger continuation data than `AdaptedSurfaceMovie`'s facts restricted
only to its closed band. Those restricted facts do not by themselves say that
an independently chosen continuation is the zero sheet of the same `N` just
outside the cuts. A filling adapter must retain the actual compatible normal
continuation. GM.0's merged [PR #412](https://github.com/kim-em/exotic-s4/pull/412)
supplies regular-continuation normal coordinates; it is not imported or asserted
as a completed filling-to-reader adapter here. Protected regions meeting the
sheet require compatible stationary germs and are not covered by the disjoint
version of extension.

The next requested steps are frozen framed Morse instances and compatible
geometric pasting. `LocalTemplates.morse` and `MovieTrace.trace` are still
independent abstract inputs. Their arbitrary types/traces cannot be populated
or pasted merely from Morse index or shared decorated endpoints. A concrete
geometric instance must identify the actual gl₂ `Morse` endpoint diagrams,
tangent-first orientation and ordered normal germs, protected collars, exterior
insertion, and the independent event interpretation. gm1's chart/path results
and flag-cover comparisons do not yet supply that birth/death/saddle dictionary.
Its merged [PR #394](https://github.com/kim-em/exotic-s4/pull/394) does construct
common-chart full-germ transport and collared pasting from compatible leaves.
Producing the leaf interior supports and full source-trace seam agreement for
actual frozen clips remains an input obligation; the regular product suspension
does not by itself supply those seam conditions.
The local mailbox records the handoff; no response or endorsement is assumed.
Accordingly #311's adapted movie reader remains conditional, and no
`Syntax.Presents`, Morse-template instance or `SlabTracePasting` instance is
claimed by this PR.

All added Lean statements have complete proofs. No axioms, sorries,
`native_decide`, dependency patches, or weakened germ interfaces are added.
Full build, aggregate lint, and theorem axiom audits are recorded in the PR body.

## Paper check

No contradiction in the paper was found. F lines 587–598 compress regular product
straightening, local event/label straightening and frame alignment. The regular
product construction above is now proved in its stated geometric scope; frozen
event matching is still open. F lines 698–713 still need relative cut adapters,
overlap cylinders/bands/corners and compatible geometric pasting. The stationary
cylinder negative control in #333 refuted an inference from paths/framing
DIFFERENTIALS to full defining-germ equality, not a quoted claim of the paper.

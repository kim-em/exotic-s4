# Status of `ExoticS4/Lib/Gl2/Tangle/`

Goal: layer 2 of the gl₂ foundation (Route S nodes K.1 and the complexes that K.4 needs, see
`blueprint/blueprint-F.md`): a Bar-Natan-style category of flat tangles and cobordisms with
planar composition, the crossing complexes in the grading and framing conventions of
F l.1272-1283, their composition, and Reidemeister invariance.

The shared movie infrastructure is implemented without `sorry` in `Movie/Basic.lean` and
`Movie/Certificate.lean` (K.4.cert.core): recursive movie evaluation, extension to exteriors,
local Hom spanning/coefficient contracts, and the implication from two coefficient-one checks
to honest homotopy. `Movie/Reidemeister.lean` supplies concrete R1 events and both strand-side
round trips. Both R2 alignments have explicit events. The parallel case has an exact
matching-side round trip and a bigon-side homotopy, both extended through exteriors.
All six compatible signed braid R3s now have shared events.
Complete Carter–Saito certificates remain open.

## Both time directions of the displayed signed MM7 comparison (c3h)

`Movie/MM7Certificate.lean` assembles the existing elementary maps and finite
recut cylinders into `MM7.rawEquiv`. Its expanded inverse retains the last
cylinder, the actual antiparallel R2 inclusion, the nested-curl cylinder,
the inner R1 projection, the returning-arc cylinder and the outer R1
projection, in that order. The two unnormalized maps both equal minus the
identity on the actual shifted strand complex.

The computed red completion of `Spikes/MM7CompletedCup.lean` gives the
opposite inner cup. `MM7.signedEquiv` agrees with that full forward map;
both its forward and reverse maps equal positive identity. The existing
integral strand Hom line gives coordinates −1 in both unnormalized directions
and +1 in both completed directions. Every presented exterior and common
quantum shift preserves the completed comparisons.

This is the specified red completion and its reversed elementary maps.
Identifying other oriented templates, the general signed evaluator, the
MM6/MM8/MM10 cut comparisons, sweep-around, and the remaining ClosedDiskMovies
constructions are still open. No new admission or paper discrepancy is
introduced (F l.1272–1283; Bar-Natan Figure 12, l.1698–1725, 1860–1871).

## Undeformed integral matching bend (c3g)

`ClosedCup.lean` constructs the simultaneous cup on every finite set of arcs,
with row `P.lam 1` and degree minus the number of arcs. Closing any generated
matching foam and composing with this cup gives its normalized diagonal.
Closed-state preservation proves the inverse belongs to the original integral
homogeneous lattice. `bendFoamEquiv` therefore supplies both directions before
specialization, without a field or transcendence assumption.

`ReducedBend.lean` proves exact preservation and reflection of the homogeneous
T relation, including its degree-four source. `reducedBendHomEquiv` identifies
the actual reduced matching Hom with the actual reduced vacuum-to-rounded Hom,
with quantum shift `−|E|`. `MatchingBendHomology.lean` assembles all quantum degrees, proves the exact
inclusion labels, and constructs a bijective bigraded chain map. Its inverse
identifies every homogeneous homology part. Composing with `homInv` gives the
existing arc Hom, rather than introducing another disk model.

`ArcBend.lean` supplies `Gl2DiskTheory.arcBendToDiagram` and its exact grading
formula on the constructed `Gl2DiskTheory.arc`. `FunctorialGl2Theory.ofArcBend`
and `ofArcBend_grade` apply them to the signed movie extension; the constructed
rounding shift is `−m` on `Matching m`. Their remaining premise identifies the
chosen rounded-link diagram with the flat relative matching. No geometric
realization or signed movie comparison is asserted by this adapter.
No new admission or paper discrepancy is introduced; the reference is F
lines 1198–1200, 1201–1211 and 1229–1231.

## Normalized nullary and one-input disk movies (c3g)

`Lib/Gluing/SmallDiskMovies.lean` converts the actual ordered substitution of
`NullaryShell.exists_nullary_shell` into the `ClosedDiskMovies.presents` relation.
For a nullary filling already in the unit ball, `nullaryExterior` and
`nullaryExterior_presents` construct the exterior and recover the original
input-tagged filling by a compactly supported ambient isotopy. The inverse
motion retains the ball charts and the full ordered normal germ.

`nullaryInputs`, `nullaryInner`, `nullaryOrder`, `nullaryStates`,
`nullary_empty_states` and `nullaryStates_grade` supply the nullary split data
and vacuum normalization. `oneInputInner`, its unit-ball, label and link laws,
`oneInputOrder`, `oneInputStates` and `oneInputStates_grade` supply the one-input
split data, preserving the sole label with coefficient +1.

The nullary exterior requires unit-ball normalization; the vacuum state
requires the chosen empty diagram to be the foam vacuum. General filling
normalization and the one-input exterior/collar insertion remain unconstructed.
No complete `ClosedDiskMovies` instance or C3 witness is asserted. No new
admission or discrepancy is introduced (MWW l.1045–1076; F l.1294–1302).

## Matching category and dg comparison completed (k1d, #357)

Import `MatchingDG.lean`. `MatchingModel.homEquiv` identifies all quantum
summands of the **actual** `FoamCat.Reduced.homComplex` between single matching
complexes with the existing total `Arc₀` Hom. Its inclusion formula is the
original normalized decoder. `homEquiv_comp` and `homEquiv_id` prove agreement
with actual composition and identities. `homMap` and `homInv` are inverse
bigraded chain maps; `toArcDG` and `fromArcDG` are dg functors between the
existing reduced foam adapter on these generators and `Arc₀.dgCat`.
`toArcDG_quasiFullyFaithful` and `toArcDG_obj_bijective` give the comparison
properties, with strict inverse formulas on the Hom complexes.

`TotalMatching` uses those actual reduced foam Hom modules and composition
while forgetting the grading. Its functor to the existing `Arc₀` is linear,
full, faithful and essentially surjective; `reducedMatchingEquivalence` is the
resulting category equivalence. `matchingFamilyEquivalence`, `toArcDGOn` and
`fromArcDGOn` restrict these comparisons to any chosen matching family.
The disk consumers can use `noncrossingEquivalence`, `noncrossingDGComparison`
and its proved quasi-full-faithfulness with `Matching.toArc P k r`.

The proof chain is #234 (Morse generation and local integral spanning), #323
(the local original-ring/integral Hom lines needed by movie tools), #338
(all-degree matching spanning), #348 (exact homogeneous T-kernel and existing
Arc₀ graded piece), and #357 (quantum sums and category/dg compatibility).
All spanning statements are proved without an external foam/MOY rank input.
The Arc₀ basis comparison retains its existing hypothesis
`Transcendental k P.teeVal`. No new sorry or axiom is introduced.

This completes K.1c/K.1d on matching generators. It does not assert an
equivalence between arbitrary foam complexes and the uncompleted arc category,
a perfect-closure/Morita theorem, or a general-web normal form. Geometric
realization and missing movie certificates are separate obligations. No
discrepancy was found in F lines 1191–1200, 1201–1232 or 1272–1283.

## MM1–MM5 Type I cancellations (worker mmA)

The numbering is Bar-Natan Section 8.3, [Figure 11](https://arxiv.org/pdf/math/0410495#page=34):
MM1 creates/removes R1, MM2 removes/creates R1, MM3 creates/removes R2, MM4 removes/creates
R2, and MM5 performs R3 and its inverse. These clips have no Morse events. Conventions
are the frozen endpoints in `blueprint/blueprint-movies.md`, F l.1272–1283.

| File | Proved in the presented shaded model | Still open |
|---|---|---|
| `Movie/MM1.lean` | Both signed actual clips equal their stationary clips exactly; identity local reductions; constant-false coefficient `+1`; locality in every exterior. | Signed geometric oriented variants. |
| `Movie/MM2.lean` | Both signed actual curl-side clips are homotopic to positive identity using #177's explicit contractions; actual cancellation reductions and reduced coefficient `+1`; locality. | Signed geometric oriented variants. |
| `Movie/MM3.lean` | Both antiparallel and parallel matching-side clips equal identity exactly; local reduction, coefficient `+1`/nonzero, and locality. | ETW dictionary and geometric variants. |
| `Movie/MM4.lean` | Antiparallel #190 maps are identified with #194's equivalence; parallel #207 maps use #216's contraction. Both actual bigon-side homotopies, reductions, reduced coefficient `+1`/nonzero and locality are proved. | ETW dictionary and geometric variants. |
| `Movie/MM5.lean` | Both uniform-sign braid words have explicit R3/inverse clips and stationary clips as formal movies. | No evaluator is constructed. #184 deloops each individual cube but does not supply R3 maps between words. Await k4r3/rmaps; mixed signs, geometric variants and the full certificate remain open. |

Parallel MM3/MM4 now use the actual shared `ReidemeisterEvent` constructors and
named maps merged in #207. The former unevaluated parallel-event family is removed.
MM5 still has no supplied evaluator: #243 proves the second positive Gaussian pivot,
but actual R3 maps between braid words remain unconstructed. No map is chosen from
the admitted R3 existence theorem.

`Movie/Cancellation.lean` reuses the shared `SingleHom.lean` equality lemma and checks
the actual `R`-valued diagonal entry. For the cancelled MM2/MM4 clips it uses the explicit
homotopy equivalences, not an existence witness. Both the round-trip and stationary
MM2/MM4 clips test to coefficient `1` after the same cancellation. The round-trip
coefficient is proved
nonzero when `R` is nontrivial. Each MM1–MM4 `CertificateTarget` asks for a
`SimpleLocalHom` with identity generator on the reduced complex. The integral
versions now follow from the generated-lattice bounds of #323.

There are no new sorries, axioms, or assumptions in the proved comparisons. The ETW
simple-resolution normalization dictionary, geometric blue-orientation/framing templates,
and all required placements remain separate. Bar-Natan's general Section 8.3 result is
up to sign; these particular named shaded round trips are checked against **positive**
identity. No discrepancy with F l.1272–1283 or Bar-Natan's Type I argument was found.

### Type I quantum offsets and integral Hom certificates

`Movie/Framing.lean` proves `shiftHomEquiv` on the actual generated foam lattice,
transports the entire `SimpleLocalHom` in both directions, and proves that an
identity-generator certificate is equivalent before and after any simultaneous
quantum shift. The coefficient ring stays `k`; no generic-fibre rank bound is
substituted for the integral bound. Every selected foam matrix entry is retained.

`Movie/TypeICertificates.lean` collects the eight existing MM1–MM4 clips with their
exact endpoints and explicit cancellation maps. It proves coefficient `+1` at
**every admissible reduced state**, including mixed matching states, on both
clips. All eight homotopies survive any presented exterior (including the already
available closure/bending contexts) and any common quantum offset. F l.1282–1283
is the grading reference. This is algebraic transport of the evaluated complexes;
no new geometric movie or realization of a normal framing twist is asserted.

The four old `CertificateTarget`s reduce to exactly two base obligations:

* MM1 and MM2: `CrossinglessCertificateTarget FoamCat.curlStrand`, without a shift.
* MM3 and MM4, both alignments: `CrossinglessCertificateTarget FoamCat.swapArcs`.

#323 proves both bounds on the generated foam lattice.
`TypeI.mm1_integral_certificate` through `TypeI.mm4_integral_certificate` discharge
the four targets over ℤ. `TypeI.integral_coefficients` descends both previously
computed coefficients to +1 in the integral coordinate for each of the eight
clips.

After #256 merged, `Movie/TypeIBent.lean` directly reuses its `Bent.bigon`,
`homReduction` and `toCommonStrand` APIs for the actual MM4 removal/insertion
clips. Both R2 alignments and both retained-cut exteriors are proved homotopic
to their exact stationary clips; the specified common-strand reductions have
coefficient `+1` at every admissible state and common quantum offset. These
comparisons extend through any further exterior. No new cylinder, endpoint or
foam-Hom proof is duplicated from mmtools. The raw unbent matching Hom bound
does not follow merely by applying a closing functor.

Full blue-oriented, rotated/reflected and mirrored geometric templates remain
open under `blueprint/blueprint-movies.md` §6. A common quantum offset is not a
proof of those variants. Agreement with ETW's individual normalization also
remains unproved; it is not an extra prerequisite if all required shaded variants
are instead proved directly with scalar `+1`. The MM1–MM4 integral certificates
are complete for the presented clips. R3 matrices remain pending in #258, so
MM5 stays blocked. MM6–MM15 are already
claimed by mmB/mmC; no overlapping row was taken. No contradiction with F
l.1272–1283 or Bar-Natan §8.3 was found in this continuation.

## Algebraic symmetry templates (mmA, #274)

`Dual.lean`, `CxDual.lean` and `Movie/Symmetry.lean` provide reusable,
scalar-preserving transport. They contain no new admitted theorem or axiom.
The exact conventions are:

* `FoamCat.dualObj` retains the shaded web and negates the stored quantum
  shift. `dualMap` transposes a foam. `dualHomEquiv` is a `k`-linear
  bijection of the actual generated Hom lattices, not just generic fibres.
  Closing cuts and regluing commute with these maps. Tensor foam matrices
  transpose without a scalar; their object shifts negate additively.
* `Cx.dual F` for an additive `F : Aᵒᵖ ⥤ B` negates homological degree
  and transposes the differential. This is the **unsigned opposite-complex
  convention**. `Cx.dualHom`, `Homotopy.dual`, `Homotopic.dual` and
  `HEquiv.dual` retain the actual maps and homotopies. No sign is added
  to degree-zero chain maps or their scalar coefficients.
* `FoamCat.dualChain_coefficient` exchanges both cube and pigment indices
  and retains the actual entry. `dualChain_smul` preserves every `k` scalar.
  Thus +1 stays +1. This does not identify a geometric mirrored event with
  the chosen dual map; that identification can carry its own normalization.

For mmB/mmC, package two already specified maps with
`Movie.ComparisonData.ofMaps φ ψ`. A `Movie.SymmetryOrbit base d` is a finite
program of dualizations, additive foam functors, specified endpoint chain
isomorphisms, and actual `DiagramContext` placements. Given
`h : Cx.Homotopic φ ψ`, use `o.holds h` to obtain `d.Holds`, an honest
homotopy with scalar +1. Its constructors never assume a new movie comparison.
To use a geometric variant, first prove that its **actual** two evaluated maps
are this transported pair. For just one dualization use
`FoamCat.dualChain_homotopic h`. For a planar presentation change use
`DiagramContext.mapIso` and `mapIso_naturality`: a supplied iso and commuting
square extend through every PR #222 placement. No geometric iso is selected
from an existence theorem.

`Movie/Reversal.lean` constructs `ReversibleClip`, the R1/R2-only fragment
with concatenation and all contexts. `toMovie` retains the actual named
Reidemeister events; `reverse` swaps events and reverses concatenation order.
`reverse_map_eq_inv` identifies the reversed movie's evaluated map with the
computed inverse of `equiv`, and `reverse_comparison` transports any proved
comparison of two such clips. Both inverse identities have scalar +1.
R3 is absent because no concrete R3 event evaluator has landed here. Morse
events are intentionally outside this invertible fragment.

`Movie/MorseDual.lean` proves the exact circle quantum-endpoint equations,
`dual_birth_val` / `dual_death_val`, and the reverse-surgery endpoint and
matrix equations for a saddle. Birth/death are algebraic adjoints under this
duality, not inverses. These endpoint and matrix equations do not supply
geometric oriented bands or an extending normal frame.

`Movie/TypeISymmetry.lean` applies the machinery to **all eight actual
MM1–MM4 presentations**. Use `TypeI.orbit_comparison c o` for an arbitrary
constructed orbit. `dual_comparison` and `framed_placed_dual_comparison`
cover duals, all exteriors, and quantum offsets. `dual_reduced_map` uses the
exact old cancellation maps in their forced opposite order;
`dual_reduced_coefficient` and `framed_dual_reduced_coefficient` prove +1
at every admissible reduced state. `reversible_toMovie` checks that the
invertible fragment is the original clip; every displayed Type I cancellation
is syntactically fixed by time reversal, and `reversed_comparison` proves
its comparison. No new Hom spanning bound is asserted.

**Geometric symmetry closure remains blocked.** The blueprint §6 requires
both R1 signs and creation/removal directions with every compatible blue
orientation and chart placement; both R2 directions/alignments with actual
sheets and signs; every R3 orientation, height order, time direction and
mixed-sign/rotated/reflected/bent chart; both oriented Morse directions;
and actual boundary-fixed planar paths with their collars and framing
transport. The current `Diagram` does not encode blue tangent orientations,
planar embeddings, or those paths. There is no constructed geometric mirror
or strand-reversal action, no general mirror-diagram/dual-complex iso, and
no event-equivariance theorem identifying geometric reflected clips with the
transported maps above. The frozen `LocalTemplates` still has no constructed
geometric instance. The algebraic orbit theorem cannot replace that data.
Consequently MM1–MM4's **geometric orientation/mirror templates remain open**.

There is also a variance issue to retain in future implementations: duality
sends `D → E` to `E* → D*`. Spatially mirroring a clip without reversing
time has endpoints `mirror D → mirror E`. An identification with a dual map
therefore needs time reversal as well, or an explicit pairing/adjoint
formulation; the two maps cannot simply be equated. This is a restriction on
the proposed API, not a contradiction in F l.1272–1283, which invokes the
signed functor on mirrored movies without asserting that naive equality.
No discrepancy with those paper lines was found. The integral strand/matching
Hom bounds, geometric realization, and ETW event normalization remain open.

## Finite recuts of the common MM6 source (c3h)

`Movie/MM6SourceRecut.lean` compares the two parenthesizations of the actual
four-crossing source `1+ 2- 1- 2-`. Kernel-checked finite calculations identify
all sixteen successor tables and all three boundary cuts under the
order-preserving arc relabelling. The proof first identifies the finite
permutation transport with the existing noncomputable cut permutation;
no native decision procedure is used.

`mixed_source_obj` and `uniform_source_obj` identify the actual cube objects,
including their stored quantum shifts. `sourceTerm` constructs each finite
recut from these equalities and the arc relabelling. `sourceIndex` preserves
the four crossing bits and the homological degree. `sourceBlocksIso` assembles
explicit inverse sparse foam matrices, and both matrices preserve homological
degree. `source_shift` retains the actual quantum labels.

`Movie/MM6SourceDifferential.lean` proves that these matrices commute with the
signed differentials (`source_edge`). On an admissible state, the differential of
a stack is `d ⊗ 1 + sgn ⊗ d`, and its identity and sign operator are tensor
products, so both parenthesizations have the same four signed terms. `sourceIso`
is the resulting chain isomorphism. No paper discrepancy was found
(F l.599–601, 1272–1283; ETW Lemma 4.12, l.1900–1924).

## The R3 and R2 cuts of MM6

`Movie/StackAssoc.lean` proves that stacking arbitrary three-strand diagrams is
associative up to an arc relabelling that commutes with the signed differentials.
`Movie/MM6PairRecut.lean` compares the parallel bigon beside a spare strand with
the stack of its two crossings, at either site. The spare strand is subdivided
once, and one relabelling serves all four resolutions. `Movie/MM6Cuts.lean`
combines them in `mixedCut` and `uniformCut`, and composes each R3 step with the
following R2 removal in `mixedSide` and `uniformSide`.

`Movie/StackUnit.lean` proves that parallel strands are a unit for stacking above
and below any three-strand diagram. Each boundary strand is cut once
(`Movie/CutStrand.lean`). `Movie/MM6Target.lean` uses this to remove the strands
left by the R2 moves. Both sides of MM6 are then homotopy equivalences
`mixedEquivalence` and `uniformEquivalence` from the complex of `1+ 2- 1- 2-` to
the complex of `2- 1-`.

`Movie/StackInverse.lean` cancels opposite braid crossings in both orders. The
order `+ -` is the parallel R2 move, and `- +` is its dual. `Movie/StackScalar.lean`
proves that stacking is natural in the upper diagram, and that a diagram with an
inverse under stacking has only multiples of the identity as degree-zero
endomorphisms, up to homotopy. `Movie/MM6Unit.lean` applies this to `2- 1-`: the two
sides of MM6 are homotopic up to a unique unit, when the coefficient ring embeds in
the pigment ring.

`Movie/MM6Coefficient.lean` determines the unit by the matrix entry between the
parallel resolutions, with the third strand coloured differently from the other two.
All saddles vanish there, so the entry is a homotopy invariant. Both R3 maps have
entry one, and the later maps have a single nonzero entry, equal to one, in the
relevant column (`Movie/UnitColumn.lean`, `Movie/PairColumn.lean`,
`Movie/StackColumn.lean`). `Movie/MM6Value.lean` concludes that the unit is one: the
two sides of MM6 are homotopic. The geometric comparison remains.

## The local Hom certificate of MM5

`Movie/MM5Certificate.lean` shows that both R3 words are invertible under stacking, so their
endomorphisms are multiples of the identity up to homotopy. The uniform and mixed signed MM5
clips have coefficient one in both time orders, when the coefficient ring embeds in the pigment
ring. The geometric variants remain.

## Vertical composition and the distant exchanges of MM10

`Movie/VerticalStack.lean` composes diagrams vertically on any set of cuts, given which
outgoing ends lie at the top, and proves associativity. `Movie/CutStrands.lean` inserts an
arc at each cut of a finite set. `Movie/VerticalUnit.lean` uses this to show that parallel
strands are a unit on both sides.

`Movie/VerticalInterchange.lean` compares vertical and horizontal composition. The two middle
diagrams change places, so the recut needs the Koszul sign, which `Movie/SignedRecut.lean`
places on the resolutions. Diagrams on disjoint strands then commute
(`Movie/VerticalDistant.lean`). `Movie/MM10Exchange.lean` applies this to the crossings on the
first two and the last two of four strands.

`Movie/MM10Disk.lean` places a three-strand box beside the fourth strand and splits it into
four-strand crossings. A turned box reverses its layers (`Movie/VerticalTurn.lean`).
`Movie/MM10Word.lean` composes the four R3 steps and the exchanges of each side, between
the same two words, and compares the words with the placed stills. `Movie/MM10Unit.lean`
cancels opposite crossings on four strands. By `Movie/VerticalScalar.lean` the two sides are
homotopic up to a unique unit, when the coefficient ring embeds in the pigment ring.

`Movie/RecutStates.lean` shows that a recut is a bijection of states, and `Movie/StateMap.lean`
follows resolutions through recuts and changes of sign. With `Movie/MM10Matches.lean`, every
step of MM10 has coefficient one at the oriented resolution, so the unit is one
(`Movie/MM10Value.lean`). The geometric comparison remains.

## MM6–MM10 dependency audit (worker mmB)

These rows remain **incomplete**, not certified. The numbering is Bar-Natan's Section 8.3,
[Figure 12](https://www.math.toronto.edu/~drorbn/papers/Cobordism/Cobordism.pdf#page=34)
(printed p.1476), as also used by [ETW Figure 11](https://arxiv.org/pdf/1703.06691). Both sources depict circular
Reidemeister clips compared with the stationary clip; there are no Morse events in this
range. Existing strand-side R1/R2 inverse cancellations are Type I comparisons and do not
supply these Type II clips.

| Row | Events in the displayed circular clip | Missing work before a certificate can be constructed |
|---|---|---|
| K.4.MM6 | R2 creation, R3, R3, R2 removal | Explicit R3 maps and the actual placements in a three-strand exterior. Positive R3 cancellation work is in [#258](https://github.com/kim-em/exotic-s4/pull/258); both R2 alignments are now available. |
| K.4.MM7 | Two R1 creations, then R2 removal on the bent strand | Bent/placed R1 and antiparallel R2 instances with a common exact diagram presentation. The two curls are removed together by R2; this is not `positiveRoundTrip` or `negativeRoundTrip`. |
| K.4.MM8 | R1 creation, R2 creation, R3, R2 removal, R1 removal | Explicit R3 maps and the placed curl maps. Both R2 alignments and their movie events are merged in [#207](https://github.com/kim-em/exotic-s4/pull/207). |
| K.4.MM9 | R2 creation followed by R2 removal at a different pair | The common three-crossing overlap diagram and both distinct placements, including the bent antiparallel and parallel variants. `antiparallelRoundTrip` cancels at the same placement and proves a different comparison. |
| K.4.MM10 | Eight R3 events around the six-crossing four-strand clip | Explicit R3 maps, their placements, and the required variants. Its 64-vertex complexes cannot be replaced by the existing three-crossing braid equivalence statements. |

The concrete `ReidemeisterEvent` has four R1 and four R2 constructors, including both
parallel R2 directions. `DiagramContext.map` extends a supplied map but does not identify different
expression trees by planar isotopy. A reassociation, subdivision, bending, or relocation
used between successive events needs an actual chain comparison matching the selected
endpoints; a picture or `LocalTemplates` parameter does not supply it. Parallel R2/R3
maps alone will therefore not finish the rows above.

Each row additionally needs a proved `Cx.SimpleLocalHom.spans` for its reduced local
model, a homotopy-invariant coefficient functional, and its two coefficient-one checks.
The current matching normal-form work in
[#191](https://github.com/kim-em/exotic-s4/pull/191) explicitly leaves the generated
foam lattice normal form open. No degree-zero rank-one result for these local foam
models was located in the merged implementation. The matching normal form is a possible
route to that bound, rather than an asserted necessary dependency or a proved bound.

There are two routes to sign coherence. We may prove every oriented/framed movie move
**directly with scalar +1 in the shaded model**, with its actual clips and all variants;
then agreement with ETW's particular normalized maps is **optional**, not an additional
functoriality obligation. Alternatively, importing ETW's sign-coherent theorem requires
comparison with ETW Lemma 3.18 (R1/R2), Lemmas 3.19–3.21 (R3), and Lemmas 4.12–4.16.
Bar-Natan Section 8.3 alone gives comparisons up to sign. ETW Remark 4.21 removes the
scalar for its normalized maps, so using that result on our matrices requires the
orientation/evaluation dictionary. Neither inverse cancellation nor a rank bound fixes
an event's sign. The direct route still needs geometric oriented/framed realization,
the full move list, locality and the scalar +1 computations.

`Movie/MM9.lean` now proves direct surviving coefficients +1 for the actual R2
insertion/removal maps in both alignments, for every boundary colouring. For distinct
pigments, the incoming differential column and outgoing row vanish on that state,
so all four selected coefficients are homotopy-invariant. These computations use
the event matrices and their subdivision cylinders, without inverse-pair tests.
They are local ingredients: no full MM6–MM10 clip, homotopy, Hom bound, or full-clip
coefficient computation is claimed here. There are no new assumptions or admitted
theorem declarations. The next implementation should begin with MM7/MM9 once their endpoint presentations and placed maps are
constructed, then use the R3 delivery for MM6/MM8/MM10. All frozen blue-orientation,
framing-correction and exterior conventions of `blueprint/blueprint-movies.md` still
apply. No discrepancy with F lines 1272–1283 or ETW's stated normalization was found;
the gap recorded here is in the formal implementation.

## Finite recuts and MM1–MM15 presentation audit (mmB, #312)

`Movie/Recut.lean` now constructs finite web cylinders and their signed-cube
chain isomorphisms. There is no arbitrary chain-iso constructor. The finite
resolution permutation, arc labels, subdivisions and quantum offsets are stored;
identity/composition and every PR #222 placement/context law are proved.
`RecutSaddle.lean` proves the successor-table, forward/reverse and signed matrix
squares. `RecutCrossing.lean` constructs recuts through either signed crossing
from those squares, without asking the caller for an edge-commutation proof.

`RecutGeometry.lean` retains a separate GM `AdditionalKind.planarIsotopy`
template in the movie event. This is a bridge, **not** an implementation of the
geometric templates. Actual paths, planar embeddings, rel-end collars, blue
orientations and full framing remain unconstructed here. A web permutation
contains no planar embedding and cannot certify such a path by itself.

The audit concerns the actual current clips, not inferred geometric completeness:

| Row | Recut use or avoidance in the current implementation |
| --- | --- |
| MM1 | Same-site R1 insertion/removal uses one exact strand endpoint; no recut needed for this presented pair. Geometric variants still require witnessed transport. |
| MM2 | Same-site R1 removal/insertion uses one exact curl cube; no endpoint recut. Cancellation/delooping is a homotopy reduction, not a recut. |
| MM3 | Same-site R2 insertion/removal uses one exact matching endpoint; no recut. |
| MM4 | Same-site R2 removal/insertion uses one exact bigon. Retained-cut bending and contraction are explicitly specified; they do not identify a different event placement. |
| MM5 | Fixed braid words avoid recuts for the named R3/inverse formal clips. No evaluator/comparison or general planar-variant proof is supplied by these clips. |
| MM6 | No full clip: overlapping R2/R3 placements and common intermediate scenes still need construction; net R2 count zero does not eliminate this obligation. |
| MM7 | #339 proves e1/e2 signed chain assembly and the complete two-entry test for the #312 candidate: the actual raw composite is exactly minus identity. Geometric orientation/normalization and actual framed paths remain; no positive certificate. |
| MM8 | No full clip: the curl/R2/R3 placements require common presentations and witnesses; the event word's balanced R2 count proves no sufficiency. |
| MM9 | Only local R2 coefficients/bent tests are proved. The overlapping one-/three-crossing presentations and their recuts remain; a same-site round trip is not this move. |
| MM10 | No full eight-R3 clip. Six-crossing/four-strand intermediate scenes and all placement cylinders remain; a braid-only equivalence is insufficient. |
| MM11 | Already uses explicit stationary subdivision and equal-successor-table events, in both directions. Presentation change was handled by a move-specific event family, not by a literal identity between different endpoints. The generic recut API does not silently replace those proofs or add geometric paths. |
| MM12 | Already uses explicit two-circle exchange and closed-core subdivision/relabel cylinders in `MM12Transport`; decorated clips retain a raw minus sign. This is real algebraic presentation transport, not proof of all oriented path witnesses or ETW normalization. |
| MM13 | Full placed curl/saddle clips remain open; closed R1/saddle tools and the separate sign audit do not supply every common scene. |
| MM14 | Merged #308 gives eight circle-bearing R2 birth/death placements and reduced cup/cap maps. Its endpoint comparison still needs identification with the actual geometric planar cylinder; this is a concrete remaining recut obligation. |
| MM15 | Full placed R2/saddle clips and R3 cone comparison remain open, including endpoint presentations. |

For the concrete MM7 candidate, `secondPerm` fixes the three remaining cut
connections and `secondEnd` retains the positive crossing's true arc. Two
subdivisions on the first curl's true returning arc, followed by
`returningArcLabels`, give the actual second R1 source vertices with common
quantum offset +1 (`returningRecut`, `first_vertex`, `second_vertex`). The second
R1 target has exactly the retained-left-cut antiparallel bigon vertices
(`e2_vertex`). The final shifted matching equals the initial strand
(`final_complex`, constructed `e3`). #339 now assembles e1/e2 against the actual
signed differentials and evaluates the raw composite. Both entries are −1; the
complete #269 strand test proves exact minus identity. This candidate is not a
positive MM7 certificate. Actual oriented normalization and framed paths remain;
MM9's three-crossing overlap is still unconstructed. See `MM7-phase.md`.

No new admission or axiom is introduced. The generic `CubeRecut.edge` and GM
geometric witness are explicit input obligations; the crossing subdivision
instances discharge their edges using proved matrix formulas. No paper
contradiction found: Bar-Natan text 1279–1290 requires the actual clip maps,
Figure 12 at 1298–1319 requires common initial/final scenes, and 1418–1427 gives
Type II invariance up to sign. F 1272–1283 and 1295–1302 still require the signed
geometric functor and bending compatibility, not just these finite tables.

Validation for #312: full build after integrating main passed (24369 jobs), aggregate
lint passed, and 18 core declarations were axiom-audited: only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.

## Design

Layer 1 (`ExoticS4/Lib/Gl2/{Colour,Arc,Basis}.lean`) builds the arc algebra in the colouring
model: morphisms are functions on colourings, composition is pointwise. That model has no
closed circles and no planar composition. Here the same generic-fibre evaluation is used with
matrices instead of functions.

* A **web** (`Web C E`) is an oriented 1-manifold with boundary, presented as a permutation
  `next` of its arcs `E` that is cut after the arcs `out c`, `c : C`. The orientation is the one
  induced by a checkerboard shading (BHPW, arXiv:1903.12194, Prop. 3.4, cited at F l.1213-1215),
  not a tangle orientation. A surgery is `next ↦ swap a a' * next`, so every saddle is
  orientable by construction.
* A **state** is a colouring `E → Bool` constant along uncut junctions. A cobordism is a matrix
  on colourings supported on pairs of states with equal boundary colours.
* `IsFoam P k W W' d M`: `M` is a `k`-combination of composites of dots (`X_p`, degree 2),
  saddles (`r_s`, degree 1), births and deaths (`r_s⁻¹`, degree -1) and renamings, with
  `P : Pigments R` from layer 1. This is the image of the cobordism category in the generic
  fibre, which is faithful because the morphism spaces are free over `k[T]` (F Lemma 2.2).
* `FoamCat P k C`: webs with a quantum shift; a `k`-linear category. A cobordism of degree `d`
  raises the shift by `d`.

## Done (builds, no `sorry`)

| File | Content |
|---|---|
| `Web.lean` | `Web`, `Web.Adm`, surgery, `addCircle`, `relabel`, and the planar operations `tensor` (disjoint union), `reindex` (glue ends), `reglue` (permute incoming ends); matrices on colourings, `Web.Supported`, `Web.proj`, `Web.tmul` with the interchange law `tmul_mul_tmul`. |
| `Foam.lean` | generator matrices, `IsFoam` (closed under the planar operations by construction), `IsFoam.supported`, the `k`-linear category `FoamCat P k C`. |
| `Cx.lean` | `Cx A`: finite complexes over the additive envelope `Mat_ A` with a degree function; chain maps, `Cx.Homotopic`, `Cx.HEquiv` (refl, symm, trans); additive functors act (`Cx.map`, `HEquiv.map`). `Pairing`: biadditive functors of two variables. |
| `Planar.lean` | the functors `FoamCat.reindex f` (glue ends), `FoamCat.reglue θ` (permute incoming ends) and the pairing `FoamCat.tensor` (disjoint union; functoriality is the interchange law). |
| `CxTensor.lean` | `Pairing.tensor`: tensor product of complexes with `d(x ⊗ y) = dx ⊗ y + (-1)^{deg x} x ⊗ dy` (F l.1283); `tensorMap`, functoriality, invariance under homotopy in each variable, `Pairing.tensorHEquiv`. |
| `Crossing.lean` | `Cx.twoTerm`; `FoamCat.saddle`; `FoamCat.posCrossing` (other smoothing with shift `-1` at `h = -1`, oriented at `h = 0`) and `negCrossing` (oriented at `h = 0`, other with shift `1` at `h = 1`); `FoamCat.compose` (planar composition of two complexes) and `composeHEquiv` (it preserves homotopy equivalences). |
| `Relations.lean` | Bar-Natan's sphere relations in the model: `Web.birthMat_mul_deathMat` (sphere is zero), `Web.birthMat_mul_dotMat_mul_deathMat` (dotted sphere is the identity). |
| `Parameter.lean` | `Web.dotMat_mul_dotMat`, `birthMat_threeDots_deathMat`; `IsFoam.parameter`, `IsFoam.tee_mul`: T is a degree-four local foam, including on the empty web. |
| `Fibre.lean` | `FoamCat₀`, the degree-aware quotient by T; `reduce` (additive, k-linear, surjective on Homs), `map_eq_zero_iff`; `reduceCx`, `reduceHEquiv`. |
| `Diagram.lean` | `Diagram`: flat web and signed-crossing leaves; tensor, reglue and close constructors; `Diagram.complex` evaluates recursively using the signed tensor. `DiagramContext.map` extends any local chain map; `map_homotopic` proves locality of homotopies. These are cut-permutation expressions; planarity and geometric realization are not certified. |
| `Morse.lean` | Explicit birth, death and saddle matrices as chain maps between shifted flat diagrams; `Morse` event syntax and its map evaluator. |
| `DiagramChecks.lean` | Two-crossing cube cardinality/degrees and the Koszul minus sign at the bottom vertex; Morse map entries are definitionally the generator matrices. |
| `Local.lean` | `Web.deathMat_mul_birthMat_apply` and `Web.neck_cutting`: the identity of a web with an extra circle is the sum of the two complementary dotted cap-cup composites, over the equivariant lattice. `Cx.twoTermProjection`, `twoTermInclusion`, and `twoTermRetraction` construct explicit cancellation of a split first term, including the contracting homotopy. `FoamCat.delooping` splits a bare circle into shifts `1` and `-1` using four explicit cup/cap maps. General Gaussian cancellation is `Cx.SplitPivot.homotopyEquiv`, with explicit Schur complement and both corrected maps. |
| `Subdivision.lean` | `FoamCat.subdivisionIso` and `relabelIso`: explicit degree-zero cylinder maps and their inverses. No `sorry`. |
| `Reidemeister/Resolution.lean` | Exact permutation, admissible states, and subdivision presentations of all four bigon resolutions; `antiparallel_resolution_obj`, `parallel_resolution_obj` identify the vertices of the actual crossing complexes. No `sorry`. |
| `Reidemeister/One.lean` | Both framed R1 homotopy equivalences, with the four named chain maps from #155. Saddle decomposition, cap/cup contractions, and both homotopies are proved over the equivariant lattice; no sorry. `CurlMaps.lean` preserves the movie import path. |
| `Reidemeister/ThreeResolution.lean` | Nine-arc successor table and vertex formulas for both R3 words and uniform signs; exact `101` turnback-plus-circle presentation; five explicit subdivision cylinders and `circleVertexDelooping` at positive `010` / negative `101`. No R3 chain maps or homotopies. |
| `Reidemeister/Two.lean` | Both RII orientations: explicit `antiparallelEquiv` and `parallelEquiv`, projection, inclusion, and contracting homotopy; all cap/cup, sphere, and signed middle identities proved in `TwoFoams`, `TwoRelations`, and `TwoParallel`. `Contraction`, `FourTerm`, and `FourTermSwap` connect the actual cubes to the diamond contraction. No `sorry` or assumed RII maps (F l.1272-1283). |
| `CxExpand.lean`, `Reidemeister/ThreeDelooping.lean` | Whole-complex expansion by explicit vertex isomorphisms, with entry formula and support preservation; `deloopIso` identifies each actual R3 cube with a nine-summand complex, for both words and uniform signs. Exact chain-map round trips, cardinality and degree checks; no Gaussian pivots or R3 comparison yet. |
| `Reflection.lean`, `Reidemeister/ThreePivots.lean` | Reflection preserves the generated foam lattice. The first positive R3 pivot `000 → 010[true]` is an explicit isomorphism on both words, with coefficient minus the state cylinder and inverse equations in both directions. The second positive pivot is proved in `ThreeSecondPivot.lean`; both positive pivots are explicitly cancelled in `ThreeCancellation.lean`. Negative pivots are proved in `ThreeNegativePivots.lean`. No new `sorry`. |
| `Reidemeister/ThreeSecondPivot.lean` | The second positive R3 pivot `010[false] → 011` is an explicit isomorphism on both words. Its last-factor sign is negative, and its matrix is minus the target-state cylinder. The undotted cup and both inverse equations are proved; no R3 equivalence is asserted; `ThreeCancellation.lean` applies the two positive pivots. |
| `CxCancel.lean`, `Reidemeister/ThreeCancellation.lean` | `Cx.entryPivot` supplies the finite index complement to `SplitPivot` and proves the entrywise Schur formula. `positiveReductionEquiv` explicitly contracts each positive R3 cube to a five-term complex, with both maps and homotopies. The second pivot survives the first correction by grading; 9→7→5 term counts are proved. No new `sorry`, assumed maps or R3 inter-word comparison. |
| `Reidemeister/ThreeNormal.lean` | `normalCylinder` and `normalVertexComparison`: actual birth-saddle/reverse cylinders and relabellings identify the five ordinary positive survivors and complementary negative vertices on both words with common three-arc matchings. Sixfold subdivision tables, boundary labels, distinctness, excluded vertices and original cube-object shifts are checked. This is a termwise isomorphism, not a chain comparison of the reduced differentials. |
| `Reidemeister/ThreeNormalCoefficients.lean`, `ThreeSchurCoefficients.lean` | Exact coefficient-one forward/inverse common cylinder matrices, explicit state colour tables, matrix transport and reduction of common-matching foam equality to eight diagonal coefficients. The left positive zigzag's two actual tensor edges and its Schur-corner coefficient are proved. No full reduced chain comparison or R3 map is asserted. |
| `Reidemeister/Basic.lean` | `Cx.single`, `FoamCat.swapArcs`, the curl (`posCurl`, `negCurl`, `curlStrand`) and the bigon (`bigon`). |

Detailed R3 pivot, cancellation, common-coordinate and coefficient progress is
recorded in [Reidemeister/STATUS.md](Reidemeister/STATUS.md).

## General Gaussian elimination (k4r1)

`Local.lean` now provides `Cx.SplitPivot`: a raw splitting of a finite graded complex into
surviving terms and two blocks in adjacent homological degrees, together with an isomorphism
equal to the differential between those blocks. Its fields are only the graded raw
inclusions/projections, their elementary split identities, and the pivot equation.

`SplitPivot.homotopyEquiv` constructs the reduced complex and both chain maps. The old
complex contracts to it by the negative embedded inverse pivot. `complex_d`, `hom_f` and
`inv_f` give the Schur-complement differential and the two correction formulas. Square-zero,
chain-map equations, exact survivor cancellation and the original-side homotopy are all
proved, rather than supplied as hypotheses. This works over any preadditive category and
passes through additive functors using `Cx.HEquiv.map`.

`CxCancel.lean` supplies the indexed splitting used in both signed R3 cancellations.
The [detailed R3 ledger](Reidemeister/STATUS.md) records its applications and remaining
coefficient comparisons.

## Skeleton (statements with `sorry`)

| File | Statement |
|---|---|
| `Reidemeister/Three.lean` | `reidemeisterThree`: the comparison between braid words remains scaffolded; vertex delooping is proved. |

Both curl statements and their resolutions are proved. The four
bigon resolutions and both RII complexes are now checked in `Reidemeister/Resolution.lean`:
`00`, `11` are subdivided `twoArcs`; `10` is `twoArcs` with a bare circle; `01` is subdivided
`swapArcs`. No correction to the RII statements was needed. Both orientations now have
explicit chain maps and contracting homotopies in `Two.lean`, with no `sorry` in either
equivalence.

The complete 15-move certificate family and general cobordism functoriality remain open;
the MM1–MM5 section above records the proved Type I fragments and their remaining targets.
The algebraic sweep-around target and its remaining geometric inputs are recorded below.
The diagram evaluator, Morse maps and four R1 chain maps now exist. **R2 forward and inverse
maps are available** as `antiparallelEquiv.hom` / `.inv` and `parallelEquiv.hom` / `.inv`.
R3 maps and the remaining event-map packaging are still open (K.4.D.Rmaps); never choose
explicit maps from an admitted `Nonempty` statement.
Each MM1–MM15 has its own claimable PLAN row. Each needs its two *actual* clips, not a pair of
arbitrary chain maps given the name of a movie move. After constructing those clips, use
Bar-Natan Section 8.3 / Astra 3.E: bending and cancellation, simple local Hom space, then a
nonzero coefficient computation fixing the scalar to **+1**. The generic locality step is
already proved by `DiagramContext.map_homotopic`. No projectivization is permitted.

## Conventions checked against F

* Degrees: F l.1279-1280 gives `-χ + (|P| + |Q|)/2` plus 2 per dot. Saddle between two-strand
  tangles: `-1 + 2 = 1`; birth and death: `-1`; identity: `0`. These are the degrees in `IsFoam`.
* Shift convention. In `FoamCat` a cobordism of degree `d` goes from shift `n` to shift `n + d`.
  F l.1200 has `qʲ` raising the degrees of Hom spaces by `j`, so shift `n` here is F's `q⁻ⁿ`.
* F l.1281-1282 (positive crossing: oriented smoothing at `h = 0`, other at `h = -1`; positive
  curl shifts by `q⁻¹` with no shift in `h`) determine the quantum shifts: the positive crossing
  is `q (other) ⟶ (oriented)` in F's notation, shifts `-1, 0` here. See the module docstring of
  `Crossing.lean` for the curl computation. F does not state the shifts of the crossing complex
  itself, only the curl normalization; the two sentences are consistent with each other and with
  the degree formula. No convention problem found so far, but both curl normalizations are now proved in `Reidemeister/One.lean`.
* Which smoothing is "oriented" needs the orientation of the tangle. A web here is oriented by
  its shading, so `posCrossing` and `negCrossing` take the smoothing as an argument.

The braid-form R3 endpoints are defined in `Reidemeister/Three.lean`: three-strand
checkerboard stacking and both uniform-sign braid words. `decide` checks the local oriented
smoothings and eight-vertex cube sizes; `rfl` checks oriented degrees. The single theorem
`ReidemeisterThree.reidemeisterThree` is admitted scaffolding. No normalized forward/inverse
R3 matrices are selected from it. `Reidemeister/ThreeResolution.lean` now proves the full
nine-arc successor table and connects every signed cube vertex to it. Its `circleCylinder`
and `circleVertexDelooping` construct actual foam matrices for the circle at positive `010` /
negative `101`, on both sides, by five subdivision cylinders and local delooping.
`ThreeDelooping.lean` now lifts that vertex isomorphism to the whole cube by explicit
forward and inverse chain maps, with exact identity round trips. Its `deloopedComplex`
has nine summands, retains each original homological degree, and has entries
`vertex inverse ≫ original differential ≫ vertex forward`; it introduces no new edges between
originally disconnected vertices. These are basis changes for individual cubes, not the
normalized R3 forward and inverse maps between the two words. Gaussian pivot identities,
elimination of the cube and comparison of the resulting complexes are still open. Mixed-sign
variants and geometric realization remain open.

## Matching lattice comparison (K.1c/K.1d, k1d; completed by #338/#348/#357)

`MatchingLattice.lean` presents a permutation a by the fully cut web with next
permutation a⁻¹. Boundary-supported matrices are diagonal, with diagonal support
invariant under b⁻¹a. Multiplication by Θ turns arc functions into matrices,
preserves composition, and is reversible on supported matrices. Identities,
dots and transposition/saddle generators agree exactly. `foamEquivDecoded`
identifies the generated homogeneous foam module with its normalized image,
and `decoded_teeSub` identifies the actual homogeneous T relation with T times
the normalized degree-(d-4) lattice.

`MatchingGenerators.lean` proves the constructive inclusion
`arcDegree_le_decodedFoamSub`, before reduction modulo T. Its undotted generator
is a composite of merging saddles, with degree |O| - c(b⁻¹a). The induction
removes a moved point from a permutation; reversing this step is a merging
saddle, whose composition weight is one. Lists of dots and local three-dotted
spheres realize all homogeneous arc monomials, including the empty-strand case.
The concrete map `arcToFoam` is linear, has matrix formula `encode`, and is
injective. This does not assert injectivity after reduction modulo T.

`CircleFactor.lean` uses the existing Bar-Natan delooping to give explicit
linear equivalences for Hom into and out of a bare-circle object: each is a
pair of Hom modules for the underlying web with shifts +1 and -1.
`comp_through_circle` removes an intermediate bare circle from a composite.
These constructions survive any additive linear functor, in particular
`FoamCat₀.reduce`. `comp_through_circle_mem` reduces a lattice-membership
obligation for such a composite to the two composites through the shifted
underlying web. These results concern the actual foam lattice, not an assumed
TQFT model.

**Completed:** `MatchingModel.normalForm` and `matchingNormalForm` are proved
in `MatchingSpanning.lean` (#338). The normalized decoder belongs to the actual
homogeneous arc lattice for every generated matching foam. Ordinary Morse
generation handles relabelling, subdivision and changes of cuts; closed-state
preservation supplies the upper inclusion. The external foam/MOY rank result
at F l.1214–1216 is not imported. `MatchingFibre.lean` (#348) handles the exact
homogeneous T relation, and `MatchingDG.lean` (#357) supplies the linear
category equivalence and dg comparison above. No arbitrary-web normal form is
required or assumed. These modules contain no new sorries or axioms.

## The fibre `T = 0`

Per decision S5 (`blueprint/blueprint-F.md` 5.7) only `T = 0` over a field is needed. `FoamCat`
is the lattice over `k[T]` in the generic fibre, like `Arc` in layer 1. All complexes, chain maps
and homotopies are built in `FoamCat`; `Cx.map` and `HEquiv.map` carry them through any additive
functor, in particular through reduction modulo `T`. `Fibre.lean` now constructs `FoamCat₀`:
its degree-d relation module is T times the degree-(d-4) foam module. `Parameter.lean`
proves that this is a submodule of the degree-d foams, using a three-dotted sphere in
an arbitrary exterior. No transcendence assumption is needed for the quotient.

Still missing: the graded linear comparison on matching objects with `Arc₀`. Support
of the generic matrix is insufficient: one must prove that generated foams lie in
exactly the graded arc lattice, and that all dotted arc generators are generated
foams. `CxDG.lean` and `Shift.lean` now supply the actual commutator Hom complexes,
including all homological and quantum degrees and the reduction map. Composition
across quantum degrees is bundled in `Quantum.lean` and `QuantumFibre.lean` (K.1d, worker k1d). The matching
comparison remains an obligation; it is not an assumption of this reduction.

## Full dg composition before and after specialization (K.1d, k1d)

`Quantum.lean` proves quantum-homogeneous matrix composition is bilinear, adds
both degrees, and satisfies the commutator Leibniz rule. It extends composition
to the full direct sums and proves the identity and associativity laws.
`FoamCat.dgCatOn F` is a `DGCat` on any small family of actual foam complexes;
`FoamCat.finDGCat` supplies canonical finite web and complex codes.

`QuantumFibre.lean` descends homogeneous composition through the degree-aware
T relation and proves reduction preserves full composition. Reduction is
surjective on full Homs and on each bidegree. `FoamCat.Reduced.dgCatOn F` and
`Reduced.finDGCat` have the actual reduced Hom complexes, in all degrees, with
proved dg laws. Their object codes retain generic differentials; every tangle
complex built in this layer specializes canonically. This construction does not
assert that an arbitrary reduced differential has a generic square-zero lift.

All definitions and proofs in these modules are free of sorry. The matching
normal-form comparison is not assumed and remains open (K.1c/K.1d, F Lemma 2.2,
l.1201-1247). `ForgetDegree.lean` is only a faithful equality-checking target for
generic matrices; its supported matrices do not replace the foam lattices.

## Not done

1. Geometric planarity, oriented blue boundaries and realization of the presented diagram
   expressions. `Diagram.complex` now evaluates expressions with arbitrarily many crossings.
2. Parallel Reidemeister II and Reidemeister III as `Cx.HEquiv`. Both R1
   equivalences are proved in `Reidemeister/One.lean`, with the named maps from #155.
   Neck cutting, delooping and elementary split two-term cancellation are proved in
   `Local.lean`.
   R II and R III then follow Bar-Natan's
   arXiv:math/0410495 Section 4; `composeHEquiv` already makes them local.
3. The gl₂ signs of Ehrig-Tubbenhauer-Wedrich. In the shaded model every saddle is orientable
   and its matrix is `r_s` with no sign choice; the claim to be checked is that this is the
   sign-coherent choice, i.e. that the Reidemeister and movie maps built from these saddles
   satisfy the movie moves on the nose.
4. Composition of `reindex` functors and associativity of `tensor` up to relabelling (operad
   axioms of the planar algebra).

## Remaining steps requested by the coordinator

See `PLAN.md` rows K.1c, K.1d, K.4.D, K.4.cert, C1.movie.

1. Completed: the generic/reduced adapter (#165), matching integrality (#338),
   existing Arc₀ graded comparison (#348), and actual matching category/dg
   comparison (#357). The perfect-closure/Morita extension remains separate.
2. Movie moves as local certificates (rank one Hom space after bending, plus one coefficient).
   Needs the Reidemeister and Morse chain maps as definitions (K.4.D).
3. Movie-functor fields for `FunctorialGl2Theory`.

## Commutator adapter (K.1d, k1d)

`CxDG.lean` constructs `Cx.homComplex₀ K L` from all matrices, with differential
`f ≫ d - d ≫ sgn f` and parity given by the difference of target and source
degrees. It proves square-zero, the Leibniz rule, the internal grading, and that
existing chain maps are cocycles and existing homotopies are precisely boundaries.
`Cx.homComplexMap₀` makes the construction compatible with any linear functor,
including specialization once the reduction of PR #119 is available.

The subscript zero means that the input category's arrows preserve quantum degree;
all homological degrees are present. `Cx.FinModel`, `finModel` and `dgCat₀` give a
small object model using `Fin n` indices, as required by the current `DGCat` universe.
`Shift.lean` assembles every quantum degree as a `GComplex`; `Quantum.lean` and
`QuantumFibre.lean` bundle its full dg composition, before and after reduction. The adapter also does not prove
the normal-form comparison of generated foam lattices with `Arc₀`; K.1d remains
incomplete. No claim about the geometric realization of the annular complex in
PR #111 follows from this adapter.

## All quantum degrees and small foam objects (K.1d, k1d)

`Shift.lean` constructs the linear quantum shift functors on `FoamCat` and
`FoamCat₀`. In the grading of F l.1200, an arrow of quantum degree q has underlying
foam degree `target.shift + q - source.shift`. `FoamCat₀.homComplex` is the direct
sum over these q-labelled commutator Hom complexes; `reduceHomComplex` is an
actual bigraded chain map from the generic foam complex model to its reduction.
`homIncl_deg` and `homIncl_closed` check homogeneous chain maps have bidegree
(0,q) and are closed after inclusion in the full complex. The corresponding
generic-fibre constructions are provided too.

`Small.lean` supplies finite web codes, their full reduced linear category,
realization into existing foam complexes, and a small `finDGCat₀` of finite
complexes with quantum-preserving arrows. The full graded Hom complexes can be
used independently of that small-object restriction. Composition
between all quantum summands is bundled in `Quantum.lean` and `QuantumFibre.lean`.
Coherent shift equivalences on that model and the graded matching/arc normal-form
comparison remain. All supplied definitions and proofs
are free of sorry; none of those remaining obligations is assumed as a field.



## Sweep-around (K.7, k7)

`SweepAround/Basic.lean` records the closed right/left diagram endpoints of MWW
arXiv:1907.12194 §3.2 (3.1). Both front and back transfers go right-to-left; the spherical
loop is front followed by inverse back. `TransferPair.IdentityLaw` demands homotopy to
**+identity**. The Corollary 3.4 implication and the algebraic conjugacy argument of
Proposition 3.2 are proved, with all comparisons and inverse homotopies explicit hypotheses.
The supplied movies are not certified as geometric sweeps by this interface.

`SweepAround/Signs.lean` proves the paired `(-1)^κ` cancellation used in MWW §3.6,
including off-diagonal middle entries preserving the half-state count `κ`. Preserving that
count on the support is essential; neither a Hom dimension bound nor arbitrary choices
of RIII representatives establish it. `SweepAround/ZeroCrossing.lean` checks MWW §3.3's
`X+Y` gl₂ decorated cup/cap components in the actual foam lattice: the old-strand-dot
term vanishes and the circle-dot term is +identity. Both shifted component composites
are +identity before specialization. `scripts/check-sweep-around.py` independently computes
both pigment coefficients over Q(i) at T=1/4, and detects negating either component.
This sphere coefficient cannot distinguish X+Y from Y-X.

`SweepAround/DotTransport.lean` supplies the missing sign-sensitive check. The shaded
`Y-X` decorated cup and cap kill the curl saddle, and both cup/cap normalization composites
are +identity. The shaded `X+Y` decorated cup fails the saddle kernel equation: its
constant-colour coefficient is `r_s²`, a unit and therefore nonzero over any nontrivial
coefficient ring. The corresponding undecorated-boundary saddle entry is `r_s³`.
`scripts/check-sweep-around.py` checks both decorated cup and cap kernel equations over
Q(i), distinguishing the two relative signs that the sphere test cannot distinguish.
The module also proves dot transport through every supported matrix when the marked
pigment is preserved; outgoing and incoming boundary transport consequently hold for every
actual generated foam, without an extra support assumption. These are matrix component
checks, not newly defined normalized Reidemeister maps. They are compatible with the curl
components of #164 and intended for reuse by the normalized-map work in #155.
The geometric identification of MWW's oriented `X+Y` dots with shaded dots remains open;
no contradiction in MWW Section 3.3, lines 505–509 of `k7-mww.txt`, is asserted.
All four sweep modules are free of sorry.

`SweepAround/DotDictionary.lean` proves the algebraic part of the oriented-to-shaded
comparison: at `h=0`, BHPW's dual dot (`h-X`, equation (2.12), lines 532–536 of
`k7-bhpw.txt`) is pigment complementation and negates the shaded dot. A dual strand dot
and ordinary circle dot turn MWW's `X+Y` (lines 505–509 of `k7-mww.txt`) into `Y-X`.
For arbitrary coefficients `uX+vY`, the sphere composite is `v` times the identity,
whereas the retained constant-pigment saddle coefficient is `(u+v)/2 * r_s²`.
The two tests therefore force `u=-1`, `v=1`, even over rings with zero divisors.
The translated decoration passes both tests and agrees exactly with the existing
rmaps dotted cap/cup minus core-dot corrections before their presentation cylinders.
No new R1 maps are defined. These signs are relative to the fixed unsigned birth,
death and saddle matrices; simultaneous sign changes of geometric event maps still
require the ETW comparison. The assignment of dual/ordinary dots to MWW's geometric
clip, including the undotted cup/cap signs, remains unproved. This is an algebraic
dictionary with explicit comparison data, not a geometric orientation certificate.
There is no sorry in the new module and no discrepancy with either paper is asserted.

`SweepAround/Support.lean` proves `DiagramContext.map_preserves_spectator`: every
actual contextual chain map preserves all exterior cube indices on nonzero entries,
including after reglue and closure. `Preserves.comp` propagates the property through
composites, and `Preserves.postcomp` gives any function of the spectator state, such as
the half-state count. Identifying MWW §3.6's spatially separated first-half crossings
with those exterior factors still requires the geometric sweep clips.

`SweepAround/Filtration.lean` proves the matrix algebra of MWW Corollary 3.14 and
§3.6, lines 674–701 and 713–726 of `k7-mww.txt`. `Filtered.middle_degree` forces
every nonzero two-step contribution between equal-degree endpoints to have that
middle degree. `gradePart_comp` proves multiplicativity of the grade-preserving
part. `FilteredComparison.comp` then composes local front/back agreements over
any finite sequence; each side has its own external grading, allowing the opposite
front/back conventions. These statements apply to actual foam-valued matrices in
any preadditive category. The grade-preserving part need not be a chain map.
The local RIII filtration and agreement properties are explicit hypotheses, with
no extraction from homotopy equivalences. Both new modules are free of sorry.

`SweepAround/BoundaryDots.lean` upgrades boundary transport to actual quantum-degree-two
chain maps on every finite foam complex. Incoming and outgoing marked dots, and every
homogeneous linear decoration of two such dots, are natural for all chain maps. Thus
MWW Lemma 3.9's timewise slide holds for every presented movie retaining the boundary
marks, independent of the chosen normalized RII/RIII formulas. Applying any additive
functor preserves the equation; explicit corollaries cover closure of an open movie
(the marks may then become interior) and homogeneous reduction modulo T. This does not
assert that arbitrary interior dots slide through arbitrary closed movies. The generic
construction `Cx.mapNatTrans` in `CxNatural.lean` acts diagonally and proves naturality
with all matrices, including the differential. Both modules have no sorry. The geometric
identification of the sweep clips with closures of movies retaining those marks remains.

`SweepAround/ContextGrading.lean` splits the degree of a context resolution into
its spectator (internal) degree and the degree of the hole (external). Both are
preserved independently by every placed local chain map, including through closure
and regluing. Local support conditions also lift through contexts, separately from
the existing spectator-state support theorem.

`SweepAround/R1Clips.lean` proves MWW Lemma 3.8 (`k7-mww.txt`, lines 511–517)
for all four actual rmaps R1 event movies in every presented context: internal degree
is preserved and both external endpoint degrees are zero on support. Forbidden
external-degree entries vanish exactly. The existing quantum shifts `1` and `-1`
are retained; no new R1 maps or framing identifications are introduced.
`SweepAround/ZeroSupport.lean` proves the endpoint matrix reduction of MWW §3.6
(lines 713–722), and `r1_sandwich_gradePart` applies it to actual placed R1 maps:
the intervening matrix can be replaced by its grade-preserving part. This reduction
needs no filtration assumption; multiplicativity of grade-preserving parts still
requires the separate local filtration inputs in `Filtration.lean`. The restricted
middle matrix is not asserted to be a chain map. All three modules have no sorry.
These are presented R1 clips, not a geometric realization of the full sweep (3.1).
No discrepancy with the cited paper statements was found.

`SweepAround/R1Dots.lean` proves the local endpoint comparison of MWW Lemma 3.9
(`k7-mww.txt`, lines 505–533) for the actual named R1 maps, through their
subdivision and relabelling cylinders. `r1DotComparison` is a chain map from
the positive curl to the negative curl shifted by `2`: its only component is
the circle dot minus the strand dot in external degree zero. The insertion and
removal factorizations are exact, and the existing undotted cap and cup give
an explicit homotopy inverse. The transported decoration is proved to have
exactly this dot-difference matrix, with no extra cylinder sign. A check on
the actual negative curl differential rejects the shaded dot sum over every
nontrivial coefficient ring, so it distinguishes the signs that a sphere
coefficient cannot detect. All declarations are free of sorry. The two-unit
shift balances the existing framed strands (`1` and `-1`); these are not
unshifted R1 maps of a common framed tangle. Identifying the oriented MWW
foams with these shaded dots and realizing the geometric sweep clips remain
open. No discrepancy with MWW lines 505–533 was found.

K.7 uses MWW external homological degree, the negative of Lean's external
cohomological degree, throughout. `positiveInv_sweep_filtered` in
`SweepAround/R3Support.lean` verifies MWW Lemma 3.12 (lines 672–683) for the
existing all-positive Gaussian map (#463). In the front `212 → 121` clip, the
external crossings are the first two at the source and the last two at the target.

The apparent obstruction in #400 and #432 came from the inequality direction.
The `010 → 100` entry of the Gaussian map increases MWW external degree from
`1` to `2`. The invertible `110 → 101` entry survives every homotopy and
increases MWW external degree from `0` to `1`. In MWW (3.3) the latter is
green because it decreases internal homological degree. Both entries decrease
Lean's external cohomological degree. The exact agreement of the equal-grade
components with the paired back clip remains open (MWW Proposition 3.13,
lines 686–694).

`R3NegativePivot.lean` computes the all-negative `001 → 101` saddle followed
by the cap summand projection. Its coefficient is the boundary-colour
indicator, so the transpose is an inverse. Inserting that pivot's projection
and inclusion before the original `negativeInv` gives
`negativeSweepInv` in the same homotopy class. The proof of
`negativeSweepInv_filtered` tracks how this changes the support and gives
MWW filtration for the all-negative `212 → 121` clip in (3.4).

`R3SignedSupport.lean` shows that, for any signed `212 → 121` chain map with
reversed crossing signs, the MWW filtration is equivalent to the vanishing
of `001 → 001`, `001 → 010`, `011 → 011`, and `101 → 011` in actual
cube bits. `R3MixedSupport.lean` constructs filtered representatives for
`--+ → +--` and `++- → -++` in the homotopy class of any map over the
matching lattice's coefficient types. Both Gaussian pivots preserve the
internal cohomological grade on each word. After cancellation, the only
possible offending entry goes between the distinct cut matchings
`normalWeb 0` and `normalWeb 4` at the same quantum shift. Their
degree-zero foam Hom vanishes in both directions. This rules out all four
forbidden entries in the reconstructed representatives. Signed cross-word
normalization and the equal-grade component comparison are separate steps.

For MWW Proposition 3.13 (lines 686–694), `R3EqualGrade.lean` gives a common
indexing of front and back by physical smoothing labels. Reversing the two
external signs negates the external grade in these labels. Twelve source and
target pairs can contribute to the equal-grade part of a degree-zero map.
They have the same internal smoothing and the same external turnback count.
The remaining check compares the coefficients of the actual normalized maps
in these coordinates.

MWW §3.6, line 713, cites Proposition 3.13 for the monotonicity proved by
Lemma 3.12. Lines 724 and 735 use `t(W)` for the state denoted `s(W)` in
Definition 3.6 (lines 466–473).

**K.7 is still open.** Missing: a marked oriented framed 1–1-tangle and its two realized
closures; actual R1/R2/R3 clips and reversed clips of MWW (3.1) with framing corrections;
equality of the front/back equal-grade components of the RIII clips;
identification of the half-state with the proved exterior-state support; geometric identification of marked
dots with boundary labels and retained-boundary presentations of the clips (boundary
transport for movies, their closure images and reduction is proved); and relative
almost-braid reduction/conjugacy. Mixed-sign RIII maps are needed, beyond the uniform-sign
braid endpoints currently available. MWW Theorem 1.1 is not asserted for arbitrary supplied
movies. F lines 1294–1302's ball-presentation independence needs this spherical input in
addition to planar functoriality. No contradiction in F lines 1190–1300 was found.

## Explicit R1 chain maps (rmaps)

`Reidemeister/One.lean` defines the four component foams, the named chain maps introduced
in #155, and both homotopy equivalences together. `CurlMaps.lean` preserves the public
import path for movie events; no map is chosen from an existence statement. The
dotted-cap correction annihilates the saddle image, and reflection proves the negative
chain condition. Insertion followed by removal is exactly the identity on the shifted
strand, for both signs. `Movie/Reidemeister.lean` supplies four concrete R1 events,
their evaluator and both strand-side and curl-side round-trip clips, with locality in every
exterior. The strand-side identities are exact; the curl-side identities use explicit
negative cap/cup homotopies.
All of these new declarations are free of `sorry` and `sorryAx` dependencies.

These formulas have not yet been compared with ETW's simple-resolution normalization.
R3 maps, placed R2 comparisons and the full MM1–MM15 certificates remain open. The four R1 round-trip
identities do not by themselves establish complete Carter–Saito invariance. The geometric blue-boundary
and writhe dictionary remains separate from the presented diagram syntax.

## Explicit antiparallel R2 chain maps (rmaps)

`Reidemeister/TwoMaps.lean` constructs projection and inclusion on the actual signed
antiparallel bigon cube. The projection's circle component is minus cap-then-edge,
and the inclusion has the signed edge-then-cup correction. The two split saddle
identities prove the chain conditions without the unfinished middle-vertex contraction.
The cup-cap sphere identity proves insertion followed by removal is exactly the
identity on the surviving matching. `Movie/Reidemeister.lean` supplies both actual
events, the round-trip clip and its extension through every exterior. Cube size and
forbidden degree patterns are checked with `decide`; survivor degrees use `rfl`.
These maps and comparisons have no `sorryAx` dependencies. Their identification with
the antiparallel full contraction maps, the ETW comparison and MM certificates remain
open. The parallel case is delivered below.

## Explicit parallel R2 maps and both round trips (rmaps, #207)

`Reidemeister/ParallelMaps.lean` reuses the generated-lattice cap, cup and actual
signed tensor edges from k4r2's `TwoParallel.lean` (#216). The surviving vertex is
`(true, false)`, and the circle correction lies at `(false, true)`. Projection and
inclusion are given component by component, with no extraction from an admitted
existence theorem. Their matching-side composite is exactly the identity.

`projection_eq_contraction` and `inclusion_eq_contraction` identify those matrices
with the forward and backward maps of the proved full contraction. Consequently
`projection_inclusion` supplies the bigon-side homotopy, and `equiv` bundles the
named maps with both round trips. `Movie/Reidemeister.lean` supplies the two actual
parallel R2 events, both movie round trips and their comparisons through every
`DiagramContext`. This closes K.4.D.Rmaps.RIIp algebraically.

This is not a complete oriented MM3/MM4 certificate or an ETW normalization
comparison. ETW Lemma 3.18 (local text lines 1400–1441) specifies rescalings on
favourite idempotent-coloured simple resolutions; identifying those foams with
these shaded matrices still needs the oriented/simple-resolution dictionary. The
[normalization audit](../../../../blueprint/notes-mmtools-normalization.md) records
the precise missing comparisons; inverse identities alone do not determine the signs.
No discrepancy was found in F lines 1272–1283. The remaining R3 maps and
cancellations stay with k4r3 (#220); #184 only deloops the individual cubes.

## MM11–MM15 (mmC)

`Movie/MM11.lean` presents the birth–saddle and saddle–death cancellation clips of
Bar-Natan Section 8.3, Figure 13. The short clips are stationary subdivision cylinders:
a formal diagram retains its extra uncut arc, so calling the short clip an identity
between different presentations would give the wrong endpoints. The upward long clip
includes an explicit stationary identification of the successor table after two surgeries.
All event matrices are defined from the existing foams; none is supplied as an arbitrary map.
The comparison is by exact matrix equality, which is stronger than homotopy. The two
constant-pigment coefficients are +1 before specialization, and homotopies extend through
all `DiagramContext`s. Both directions supply explicit `LocalHomReduction`s, and all
four reduced maps are exactly +identity.

Both MM11 coefficient tests now descend through homotopy. With faithful coefficient
scalars, each clip has a unique scalar relative to its stationary cylinder, and that
scalar is directly +1. Both long clips are non-nullhomotopic over nontrivial `R`.
These statements concern the actual clips; they do not assert spanning for every map.
`Movie/HomScope.lean` exhibits the actual degree-zero circle projector
`circleCap ≫ circleDotCup` and proves it is not any scalar identity in the generated
`k`-foam lattice, without assuming faithful scalars. Consequently the
identity-generator `CrossinglessCertificateTarget` is false for `X.circleObject`
whenever `X` has an admissible state and `R` is nontrivial. The Hom request for MM11
must concern the interval in the support disc, not its unrestricted exterior `X`.
This agrees with Bar-Natan Lemma 8.6 (shared text lines 1765–1767), which explicitly
excludes closed components. `Movie/MM11Certificate.lean` uses #323 to construct a
`SimpleLocalHom` on that interval at every common quantum shift. Both clips in both
time directions have integral coordinate +1. Its `framed_comparison` takes the two
signed transport equations from the red-completion evaluator described in R10c as
explicit hypotheses on the actual framed clips, with shared endpoint comparisons.

`Movie/MM12Certificate.lean` recuts both signed closed crossings to the actual MM12
diagrams. The computed cylinders use the same arc relabelling at both resolutions
and commute with the saddle edge. The existing closed R1 contractions now reduce
both undotted comparisons and the decorated negative comparison to integral cup
or cap Hom lines. `Movie/CircleHom.lean` derives these lines from the matching
normal form and circle splitting. The reduced coordinates agree for the undotted
clips and for the explicitly corrected decorated clips. The algebraic dual
preserves that correction; the signed geometric event comparison is still open.

`Movie/MM12.lean` now constructs the two downward positive and two upward negative
undotted closed clips, with both crossing resolutions retained. Both pairs agree
exactly as chain maps and hence up to homotopy, and extend through every
`DiagramContext`. The two births start at empty quantum shift +2; the two deaths
end at empty shift -2. An explicit two-circle exchange cylinder compares the placements.
The normalized entry is +1 for every pigment state and is nonzero before normalization
over a nontrivial ring. For the upward clips the mixed-pigment saddle row vanishes,
so the test descends through homotopy; with faithful coefficient scalars it forces
the scalar to +1. The displayed upward map is not nullhomotopic.
`Movie/MM12Transport.lean` now conjugates both decorated standard R1 foam components
through the actual closed subdivision and relabelling cylinders of #270. The resulting
maps are exactly the closed dotted cup/cap minus the core-dot correction, and the
closed dotted maps equal the actual dotted foams of the closed core.
`Movie/MM12Decorated.lean` constructs the two decorated negative insertion/birth
movies at the existing bare-circle endpoints, retaining both terms and proving each
outgoing saddle equation. Their raw maps differ by minus one exactly; the mixed-pigment
unit-normalized coefficients are +1 and -1. Applying the displayed minus-one correction
gives exact equality, also in every exterior. This reproduces the raw sign in Bar-Natan
lines 1897–1908 rather than claiming that ETW has selected that correction.
The positive decorated reverse clips, the final identification of all bare-coordinate
events with these transported standard maps, geometric blue-oriented templates,
ETW normalization and the local Hom reduction/spanning package remain open.
None is assumed by the proved equalities.
`Movie/MM11MM12Symmetry.lean` instantiates #274's `SymmetryOrbit` for both
MM11 directions, both undotted MM12 directions and the corrected decorated negative
comparison. The scalar +1 survives any finite constructed combination of duality,
additive functors, endpoint cylinders and exteriors. The raw decorated minus sign
also survives duality. Geometric orientation/mirror/rotation templates are still not
constructed by #274, so these orbit theorems do not close the oriented-template rows.
K.4.MM12 therefore remains partial; this does not establish the full movie move.

`Movie/MM14.lean` now constructs eight actual circle-bearing placed clips: both
R2 alignments, both retained cuts, and birth/insertion versus removal/death. The
boundary is reglued before closure, so the R2 survivor is an interval **plus a
circle**, with explicit cylinders from `curlCore.circleObject`. The four-term
bigons contract using the original R2 maps. `reduced_down` and `reduced_up` prove
exact cup/cap formulas, and the placed clips are exactly compatible across their
computed R2-induced `endpointComparison`. `Movie/CircleHom.lean` identifies the
reduced Hom modules with the integral cup and cap lines on the core interval.
`down_integral_one` and `up_integral_one` prove coordinate +1 on all eight clips.
The identification of the computed equivalence with MM14's actual geometric
planar cylinder and agreement with the signed oriented evaluator remain open.

The remaining assigned Figure 13 comparisons have these actual clip shapes:

| Row | Clips and remaining work |
| --- | --- |
| K.4.MM12 | The undotted downward positive and upward negative closed comparisons are proved above. Both closed-core decorated standard R1 formulas and the negative decorated birth clips are proved; the latter have raw coefficients +1/-1 and agree after an explicit minus-one correction. Positive decorated reverse clips, the final bare-coordinate standard-event identification, local Hom reduction/spanning and the oriented ETW comparison remain. |
| K.4.MM13 | Curl insertion on either of the two arcs followed by the corresponding saddle, with their upward versions. Requires explicit bent/placed R1 events and the corresponding normalized coefficient checks; no MM13 clips/certificate have been constructed. |
| K.4.MM14 | Eight actual birth/R2 and R2/death placements, the circle-bearing survivor cylinders, exact reduced cup/cap formulas, and compatibility across the computed R2 endpoint equivalence are proved. The integral cup and cap coordinates are +1. The geometric planar cylinder and oriented ETW comparison remain open. |
| K.4.MM15 | R2 insertion followed by a saddle versus a saddle followed by R2 insertion, with bent placements and upward versions. Bar-Natan identifies their evaluated maps with the R3 cone comparison maps in Figure 7. Requires the placed R2 maps and this cone comparison; merely importing an R3 equivalence does not instantiate these clips. Merged #184 changes basis within cubes and does not supply that comparison. |

Bar-Natan's MM12/MM13 calculation establishes equality **up to sign**, and does not
supply the +1 check requested by F. In `~/spc4-work/mmC-bn.txt`, lines 1897–1922
(p.1480) explicitly use `F_L + F_R = 0`. This is a limitation of importing that proof
unchanged, not a contradiction of F lines 1272–1283, which invoke the signed ETW functor.
The frozen oriented-template and framing conventions of `blueprint-movies.md` still apply.
No full Carter–Saito invariance follows from these MM11/MM12 calculations.

## Shared certificate tools (mmtools)

[Placement #222](https://github.com/kim-em/exotic-s4/pull/222) and
[single-term reduction #227](https://github.com/kim-em/exotic-s4/pull/227) are merged.
`Movie/Placement.lean` proves the context functor laws, closure-exterior map formula,
transport of homotopy equivalences, endpoint transport for successive placements,
disjoint naturality and a placed antiparallel R2 inverse-cancellation example.
Concrete common bent/overlapping MM7/MM9 endpoint presentations remain open.
`Movie/SingleHom.lean` constructs certificates from proved base-Hom linear equivalences,
proves scalar uniqueness and comparison after explicit cancellation, and gives a free
rank-one module example with finrank one. This is not the actual foam Hom bound.

[Coefficient #230](https://github.com/kim-em/exotic-s4/pull/230) supplies a raw matrix-entry
scalar test with explicit homotopy-boundary vanishing and faithful coefficient-ring
hypotheses, plus positive/negative R1 and antiparallel R2 cancellation coefficients +1.
The actual movie clips and their spanning results are still required.
[Parallel examples #245](https://github.com/kim-em/exotic-s4/pull/245) apply the same
placement/coefficient tools to the explicit equivalence from #216. The coefficient check
uses the homotopy-invariance theorem, with both differential conditions discharged by rfl,
and does not assume an exact matching-side round trip. Both R2 alignments are covered.

[Normalization audit #235](https://github.com/kim-em/exotic-s4/pull/235) proves that
simultaneously negating both maps of a homotopy equivalence preserves its inverse tests,
while individual coefficients change sign (rfl/decide integer example).
No ETW agreement or Carter–Saito certificate is asserted. The missing oriented/mirrored
foam evaluation comparison and exact source lines are documented in
[the normalization audit](../../../../blueprint/notes-mmtools-normalization.md).
No mathematical contradiction in F or ETW was found; the unverified invocation is
F lines 1272–1275, with individual normalization factors in ETW lines 1400–1473.

## R1 simple-resolution coefficient arithmetic (rmaps)

`Reidemeister/OneCoefficients.lean` transports the four **actual named R1 maps** to
the core-strand/bare-circle coordinates using the proved subdivision and relabeling
cylinders. For strand pigment `s` and complementary circle pigment `t = !s`:

| Actual transported component | Coefficient |
|---|---|
| Positive insertion (cup) | `r_t⁻¹` |
| Positive removal (decorated cap) | `r_t` |
| Negative insertion (decorated cup) | `r_t` |
| Negative removal (cap) | `r_t⁻¹` |

Both decorated coefficients vanish when the circle and strand pigments agree.
The singleton two-root factor `λ_t - λ_(!t)` is proved to be `r_t²`, and
`positiveRemoval_factor` identifies the decorated-cap coefficient with this factor
times the undotted-cap coefficient. This is the arithmetic in ETW Lemmas 2.30–2.31
(shared text lines 910–931) and Lemma 3.18 (lines 1400–1410).

This does **not** identify the shaded circle pigment with ETW's geometric color `A`,
construct an oriented foam comparison, or settle which geometric move increases writhe
in the mirrored conventions of F lines 1272–1283. Those remain explicit obligations;
R3 cross-word maps and movie events remain with k4r3/rmaps respectively.
No new `sorry`, axiom or paper discrepancy is introduced.

## Bent endpoints and computed Hom reductions (mmtools)

`Movie/Bent.lean` fixes both `Unit ↪ Bool` turnback embeddings. Its four-arc
resolution endpoints have checked retained arcs and colour equations. For each
R2 alignment and either retained cut, `toCommonStrand` computes a homotopy
equivalence to the same exact single-term `curlStrand` complex, using the merged
cap/cup contraction and an explicit relabelling cylinder. `homReduction` therefore
compares maps between any of these four endpoints without caller-supplied endpoint
isomorphisms. These are concrete bent R2 endpoints; the different overlapping
placements inside the actual MM7/MM9 clips and their geometric identifications
remain open. `BentMorse` now supplies the closed R1 and turned saddle endpoints
described below; composing the full MM13 clips remains with the move owner. In particular, replacing a
missing stationary overlap identification by `toCommonStrand` would not certify MM9.

`Movie/Reduction.lean` supplies finite `ReductionToSingle` programs. Gaussian steps
take raw `SplitPivot` data and compute their corrected maps and contraction via
PR #201; expansion steps take explicit vertex isomorphisms such as `FoamCat.delooping`.
`equiv`, `homReduction`, and `compare_one` compose those steps automatically. The
program does not search for pivots or assert that every foam complex reduces to one term.

`Movie/EmptyHom.lean` computes an actual generated foam base-Hom equivalence for
the empty web over **the full matrix coefficient ring**, `FoamCat P R`. Every arrow
is its unique entry times the identity; no spanning assumption is used. Combined
with a reduction program ending at this empty web, this supplies both the computed
cancellation and the base-Hom coordinate. It does **not** prove the general degree-zero
matching Hom bound for the integral lattice `FoamCat P k` inside a larger `R`.
That still requires coefficient descent/integrality (and a faithful coefficient map),
or a direct generated-lattice spanning proof. Delooping and Gaussian cancellation
alone do not supply that theorem. The matching spanning work remains with K.1d.

No new sorry, axiom or `native_decide` is introduced. No discrepancy was found in
F lines 1201–1247 or 1272–1283; F's invocation of a signed functor is still an
implementation target, not a theorem obtained from the present helpers.

## Complete tests on the computed bent endpoints (mmB continuation)

`Movie/BentCoefficient.lean` proves that the two constant-pigment entries
completely determine an actual generated degree-zero `curlStrand` endomorphism.
The proof uses admissibility and boundary support, and applies over every
coefficient algebra `k → R`; it assumes neither an integral spanning theorem nor
faithfulness of that algebra map. Combined with the four explicit contractions
in `Movie/Bent.lean`, `Bent.homotopic_iff` is a complete two-entry homotopy test
for maps between any two of those four actual bent-bigon complexes.
`compare_identity_one` compares a loop to the identity when **both** reduced
entries are +1; `compare_inContext` extends comparisons through exteriors.

This is not a one-coefficient rank-one theorem. It supplies a concrete alternative
test on these endpoints while the integral Hom spanning problem remains open.
It also does not construct the MM7 R1/R1/R2 intermediates, the MM9 one-crossing /
three-crossing intermediates, or their distinct event placements. The #256
contractions cannot stand in for the geometric stationary comparison, and closing
cuts by itself is not proved to reflect homotopy on a one-crossing endpoint.
Consequently neither MM7 nor MM9 has a completed movie theorem.

`Movie/R3Inputs.lean` fixes the precise primitive R3 handoff: `leftSigned p q r`
is `121` with signs `(p,q,r)` and `rightSigned p q r` is `212` with signs
`(r,q,p)`. `Compatible` enumerates the six transitive height orders, excluding
the two cyclic alternating triples. Uniform signs are definitionally the existing
k4r3 endpoints. Both all-oriented vertices have the proved same nine-arc web and
zero quantum shift. `forwardCoefficient` and `backwardCoefficient` transport the
actual matrix blocks to that object and evaluate the explicitly extended boundary
colouring. The identity entry is proved +1. `OrientedNormalization` and `Target`
are **delivery targets with no constructed inhabitant**, with no asserted proof or evaluator. No map
is extracted from the admitted R3 existence theorem, and these entries are not
asserted invariant under arbitrary homotopies.

For MM6/MM8/MM10, primitive maps and those direct normalization audits are still
needed, followed by each move's actual bent/rotated/spectator placements and the
full-clip coefficient calculation. Merged #258 supplies `positiveReductionEquiv leftWord` to each five-term
`positiveReducedComplex leftWord`; the two five-term complexes still require an
explicit comparison. Merged #267 supplies negative Gaussian pivots. Open #273 supplies negative cancellation. Merged #277 supplies termwise
survivor cylinders; the signed differential comparison and cross-word maps are
still open.
No discrepancy was found in F lines 1272–1283 or Bar-Natan Section 8.3 (local
`mmA-bn.txt` lines 1760–1873). Bar-Natan's argument is up to sign; the direct +1
checks remain formalization obligations.

## Using the closed R1 and saddle tools

Import `Movie/BentMorse.lean` and use namespace `MovieTool.BentMorse`.
`closedCurl positive` closes the actual standard R1 complex; `closedCurlToBare positive`
computes its inclusion, projection and both homotopies to `single (bareCircle
(curlShift positive)) 0`. The positive and negative raw shifts are +1 and -1.
`bareCircleIso` and `barePairIso` provide actual subdivision/relabeling cylinders
to the newborn-circle and two-circle arc presentations used by MM12. The exact
`positiveInclusion_cup` and `negativeProjection_cap` equalities identify the
closed standard R1 components with the undotted cup and cap in core coordinates.
`reindex_circleCup` and `reindex_circleCap` work for every closure embedding.

For a Morse merge/split with either retained cut, use `saddleSource split b`,
`saddleTarget split b` and `saddle split b`. The source and target cylinders
are `saddleSourceIso` and `saddleTargetIso`; `commonSaddle` has their exact common
endpoints. The target has raw shift +1. `saddleMap` lifts the actual foam to a
chain map, and `closedSaddle` closes the remaining cut. These are presented shaded
maps; their geometric variants and the full MM13–MM15 clips remain unproved.
MM7/MM9 overlapping placements belong to mmB.

Import `Movie/ZeroHom.lean` for `ReductionToSingle.homotopic_of_ne` and
`nullhomotopic_of_ne`: two Gaussian/delooping programs ending in different
homological degrees give the rank-zero Hom conclusion without a base-Hom input,
over the integers as well as other coefficient rings. For equal surviving degrees,
`ReductionToSingle.compare_one` still needs the integral base-Hom equivalence.
The general integral rank-one bound is **open**, including mmA's `curlStrand` and
`swapArcs` targets. Matching generated-lattice spanning/integrality is owned by
#234. No assumption of that spanning theorem, or of faithful scalar descent,
is hidden in these tools. No discrepancy with F lines 1201–1247 or 1272–1283
was found in this addition.


## MM7 structural stop (mmB, #299)

`Movie/RecutObstruction.lean` proves a syntax invariant for every formal movie:
`reglues target = reglues source + weight movie`, where `weight` counts R2
insertions minus removals. Every literal loop therefore has weight zero. The
MM7 word (two R1 insertions, one R2 removal) has weight minus one, so cannot be
such a loop, even after arbitrary context insertions. A recutting cylinder/event
is required. This is a limitation of the free syntax, not a counterexample to MM7.

See `blueprint/spikes/MM7-blocker.md` for the exact finite geometric recutting
statement, including the returning-arc identification and signed differential
compatibility. Existing `mapBetween` accepts endpoint isomorphisms but does not
construct them or justify their geometric meaning. No positive MM7 comparison
or certificate is asserted; no admissions were added. The stop condition defers
MM9, whose event word has weight zero and is not ruled out by this invariant.
MM6/MM8/MM10 were not started. No paper discrepancy was found (Bar-Natan text
1279–1290, 1418–1427; F 1272–1283, 1295–1302).

## R10 normal comparison and Morse phases (mmA, PR #317)

`SweepAround/OrientationDictionary.lean` proves a determinant-based normal
comparison for actual planar tangent/white-side vectors, its transformation
under positive/negative determinant coordinate changes and blue reversal, and
marked-dot naturality for the actual relabel/subdivision/inverse-subdivision
cylinders. `normal_r1_tests` passes both k7 tests conditional on negative strand
and positive circle resolved-facet comparisons. This condition has not been
proved for the actual MWW oriented web. `phase_sphere` and `dual_sphere_ne`
show that dualizing a circle dot requires an accompanying cup/cap phase;
`dual_sphere_two_gauges` shows the local ambiguity. `R10.testPhase_same_ne`
requires opposite phases for exchanged placements, without defining an evaluator.

The shared usage note is `blueprint/orientation-dictionary.md`. mmC retains MM13;
mmB retains finite recuts and their independent geometric path witnesses. The
red-completion comparison foams and their detecting evaluations (BHPW §4.2,
local text lines 1136–1196), full event normalization, and spherical transport
remain unconstructed. R10 remains REPAIR, TRL 5 unchanged. No ETW functor is
assumed, no geometric instance or sign choice is asserted, and no new admission
is introduced by this module.

## Equal-degree integral local Hom lines (k1d, #323)

Import `Movie/IntegralHom.lean`. `FoamCat.matchingHomEquiv`,
`curlStrandHomEquiv` and `swapArcsHomEquiv` identify the actual degree-zero
endomorphism modules with the original coefficient ring `k`, for any common
quantum shift. Their hypotheses are the existing pigment setup and injectivity
of `algebraMap k R`; the integral versions require only characteristic zero
of `R`. The spanning theorem is supplied by merged #234, rather than requested
as a new assumption. `curlStrand_scalar` uses the actual `curlStrandIso`
subdivision cylinder to transport the one-arc interval bound.

`matchingSimple`, `curlStrandSimple`, `swapArcsSimple` and the two named
`*_certificate` theorems supply the single-term simplicity targets with positive
identity generators. `scalar_existsUnique` proves scalar uniqueness.
`identityHomEquiv_entry` and `identityHomEquiv_eq_one_iff` convert an admissible
raw matrix coefficient into the integral coordinate and its coefficient-one test.
The three `compare_*_programs` theorems attach these proved Hom lines to the
existing computed Gaussian/delooping programs; no base-Hom equivalence parameter
remains in these concrete wrappers. `localHomEquivOfIso` also handles two
presentations related by a displayed actual cylinder.

These are local interval/matching results, including their subdivision cylinders.
The circle obstruction in `Movie/HomScope.lean` still applies to an unrestricted
exterior. This does not construct missing geometric clips, ETW identifications,
or cancellation programs for the open movie cases. General matching-to-matching
integrality and the reduced category/dg comparisons are now proved by #338/#348/#357.
No new sorry or rank assumption is used. No discrepancy was found in F lines
1201–1232 or 1272–1283.


## Existing Arc₀ graded pieces and actual reduced matching Hom (k1d, #348)

`MatchingFibre.lean` proves the exact homogeneous kernel and image of the
existing `Arc₀.reduceHom` restricted to `MatchingModel.arcDegree`. The kernel is
`arcTeeRelation`, with the preimage in degree `q - 4`; the image is precisely
the existing `Arc₀.homDeg hT a b q`. This uses the original arc basis under its
existing hypothesis `hT : Transcendental k P.teeVal`, without a new rank or
foam-spanning assumption. The proof checks the degree of every monomial
`T^j b_S` and proves that a homogeneous T multiple has a homogeneous preimage.

`reducedArcDegreeEquiv` identifies the exact homogeneous quotient with that
existing graded piece. Composing with #338 gives `reducedHomEquiv`: the Hom
module of the actual `FoamCat₀` category between matching objects shifted by
`n` and `m` is linearly equivalent to `Arc₀.homDeg hT a b (m - n)`.
`reducedHomEquiv_reduce` states its original representative formula. The
quantum direct sums and category/dg composition compatibility are completed in #357.
No new sorry or axiom is introduced, and no discrepancy was found in F
lines 1196–1200, 1206–1211 or 1229–1231.


## All-degree matching normal form and homogeneous reduction (k1d, #338)

`MatchingSpanning.lean` proves `MatchingModel.normalForm` and its noncrossing
corollary `matchingNormalForm`: every actual generated foam between fully cut
matching webs decodes into the homogeneous arc lattice in the same degree.
Together with #191's constructive lower inclusion this proves surjectivity of
`arcToFoam` and the original-ring linear equivalence `arcFoamEquiv` in every
quantum degree. `arcFoamEquiv_symm_val` is the actual normalized diagonal decoder.
The result is proved for all fully cut permutation webs; the noncrossing family
of F Lemma 2.2 is an immediate specialization. No arbitrary-web normal form is assumed.

The proof closes the source against itself, so it becomes a union of one-arc
circles and the target has the relative-permutation cycles. Applying #234's
integral closed-state preservation to the lowest source state gives exactly the
arc lattice, including the bending shift. It uses the generated Morse lattice,
homogeneous dot reduction, Frobenius trace and graded saddle product; no foam/MOY
rank or freeness input is imported.

The comparison preserves the exact degree-four relation:
`arcFoamEquiv_map_teeRelation` and `reducedArcFoamEquiv` identify the homogeneous
module quotients. `reducedMatchingHomEquiv` then identifies that arc quotient
with the Hom module of the **actual** `FoamCat₀` quotient category, at arbitrary
source/target quantum shifts. Its representative formula is
`reducedMatchingHomEquiv_mk`. This is not merely an ambient matrix quotient.

The identification with the existing total `Arc₀` category and its bigraded
dg category is completed by the homogeneous quotient/graded-basis result #348
and the quantum direct sums and category/dg compatibility in #357.
No new sorry, rank assumption, coefficient extension or transcendence assumption
is needed for the results in this increment. No discrepancy was found in F
lines 1196–1200 or 1201–1232.


## Integral degree-zero matching spanning (K.1c, k1d)

`ClosedStates.lean` proves `MatchingModel.degree_zero_matching_span`: for any
fully cut matching `MatchingModel.web a`, every matrix in the actual generated
homogeneous degree-zero foam lattice is `c • (web a).proj` for some `c : k`.
This works over any original coefficient ring `k` inside the pigment ring `R`;
it does not replace `k` by `R`, specialize T, or assume the foam/MOY rank formula.
In particular, the spanning statement is integral when `k = ℤ`.

`MorseGeneration.lean` first proves `isFoam_iff_isMorseFoam`, eliminating the
three planar constructors by ordinary Morse composites. Closed Morse foams
preserve `Pigments.closedDegree` (`IsFoam.closedStates`). Squarefree dot reduction
and an explicit two-pigment Frobenius trace prove the cap case, with its actual
quantum degree. Closing a matching against itself gives a union of circles;
its lowest state degree is exactly the undotted integral line. Boundary support
then recovers the entire original matrix from this state calculation.

This is the spanning half required for the local movie Hom bound. Scalar
uniqueness under a faithful coefficient map, subdivision transport to the named
`curlStrand`, the resulting base-Hom linear equivalences and movie certificate
adapters are the next increment. General matching-to-matching integrality in
all quantum degrees, the reduced matching category equivalence and the dg
comparison remain open in this increment. No new sorry or rank assumption is
introduced. No discrepancy was found in F lines 1201–1232.


## Uniform-sign R3 assembled; negative primitive normalization (rmaps, #404/#381)

`Reidemeister/Three.lean` now proves `reidemeisterThree` without a sorry by selecting the
actual positive (#370) and negative (#365) Gaussian equivalences. Its foundational diagram
definitions moved to `ThreeBasic.lean`, preserving the public names. Both signs have actual
forward/backward `ReidemeisterEvent` maps, contextual inverse homotopies and time reversal.
`Movie/MM5Uniform.lean` proves both fixed uniform-sign MM5 inverse comparisons in every
presented exterior. These results supersede earlier pending-R3 notices above.

`ThreeNegativeOrientedEntries.lean` derives the actual all-oriented entries of both negative
maps using uniqueness of the intermediate degree-zero term and the proved Gaussian map
entries. `ThreeNegativeNormalization.lean` proves both exact `R3Input` primitive entries are
the identity foam, hence both tested coefficients are +1 for every boundary colouring.
`negative_orientedNormalization` supplies the negative uniform input requested in #269;
it does not assume arbitrary matrix-entry homotopy invariance or ETW agreement.

The other five signed primitive normalization inputs, mixed-sign maps, geometric
blackboard/bent/rotated/reflected identifications, and complete MM6/MM8/MM10 clips remain
separate obligations. No discrepancy was found in F lines 1272–1283.


## Shared normalized signed R3 events (c3g)

`Movie/Reidemeister.lean` exposes the four mixed-sign Gaussian pairs in the
common event language. Reversal and its computed inverse maps include these
events. The recut syntax obstruction still holds for the extended language.
`Movie/SignedR3Events.lean` selects the actual forward/backward events for all
six compatible sign triples at the exact `R3Input` endpoints. Both primitive
coefficients are +1, using the existing mixed and uniform normalization proofs.
The left and right braid MM5 retracings are homotopic to positive identity,
including every presented exterior. The redundant dependency of `R3Inputs`
on the movie evaluator was removed so the matrices can underlie shared events.

This supersedes the pending mixed-event notices above. It does not supply the
bent/rotated event dictionaries, recut cylinders for the complete MM6/MM8/MM10
clips, the remaining full signed Carter–Saito certificates, sweep-around or
geometric Carter–Saito completeness. No new sorry or hypothesis is introduced,
and no discrepancy was found in F lines 1272–1283.

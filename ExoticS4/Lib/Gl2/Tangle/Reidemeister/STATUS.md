# Reidemeister III proof status

This file contains the detailed R3 progress moved from the parent
[Tangle status](../STATUS.md) to keep both ledgers short. The final
`reidemeisterThree` equivalence remains scaffolded.

## Indexed Gaussian cancellation

`CxCancel.lean` now supplies the finite splitting automatically for two distinct selected
indices and an actual invertible differential entry. `Cx.entryPivot_d` gives the scalar
Schur formula and `MatIndex.complement_card` counts the surviving terms. The adapter has
no assumed chain equations or homotopies.

`ThreeCancellation.lean` applies that adapter twice on each positive R3 braid word using
#220/#243's signed pivot matrices. `positiveReductionEquiv leftWord` gives explicit maps
and both homotopies from the original positive cube to `positiveReducedComplex leftWord`.
The intermediate and final complexes have seven and five terms. The second entry remains
the proved pivot after the first cancellation because its Schur correction contains a
forbidden degree-two differential entry. Both reduced differentials retain the explicit
Schur corrections; they are not replaced by assumed normal forms.

The negative cancellation is supplied by rmaps #273. Both signs now have common
retained coordinates and six-entry differential support from rmaps #298. The next
R3 obligation is to prove the cross-word coefficient comparisons, then assemble the
chain maps and normalized movie-map packaging.
No R3 inter-word maps are chosen from `reidemeisterThree`'s admitted existence statement.
The rmaps deliveries #190/#207 define R2 maps; no competing R3 definitions were present
when #258 was opened. Those future definitions should use the explicit Gaussian maps and
the eventual proved reduced comparison. No discrepancy with F lines 1272–1283 was found.

## First R3 Gaussian pivot (K.4.R3.pivots)

`ReidemeisterThree.positiveFirstPivotIso` is the actual `000 → 010[true]`
component of the circle-vertex delooping, for both positive braid words.
`positive_first_edge_val` proves its negative Koszul sign, and
`positiveFirstMatrix_apply` proves that saddle and cap coefficients cancel to
minus the state cylinder. `positiveFirstMatrix_mul_transpose` and
`positiveFirstMatrix_transpose_mul` prove both inverse equations.
`IsFoam.transpose` and `FoamCat.reverseCylinder` construct the reverse arrow
in the generated lattice; no isomorphism is selected from an existence theorem.

Both positive pivots now have concrete inverse identities and are cancelled in
`ThreeCancellation.lean` (#258), using the merged chosen-pivot API #201. Negative
pivot identities and cancellations are delivered by rmaps #267/#273. Comparison of the surviving
five-term complexes, normalized R3 chain maps, their inter-word homotopies and
`reidemeisterThree` remain open.
The prior coordination with rmaps reserves its movie-event adapter while k4r3
owns the R3 matrix/cancellation implementation. No competing normalized R3
map is introduced here. No discrepancy was found in F l.1272–1283.

## Second positive R3 Gaussian pivot (K.4.R3.pivots.second)

`ReidemeisterThree.positiveSecondPivotIso` proves the actual
`010[false] → 011` component on either positive braid word. Its forward map is
the `false` (undotted-cup) component of `circleVertexDelooping.inv` followed by
the actual outgoing last-factor differential. The sign is negative because the
upper two factors have total homological degree -1. `positiveSecondMatrix_apply`
identifies it with minus the target-state cylinder, and the two transposed
matrix products prove both inverse equations. Its inverse reuses
`FoamCat.reverseCylinder` from the first-pivot increment.

This completes the two concrete positive pivot identities. `ThreeCancellation.lean`
(#258) now applies Gaussian elimination twice and constructs explicit maps and both
homotopies to the five-term reductions. Negative pivot identities and reductions
are supplied by #267/#273. The
surviving-complex comparison, normalized cross-word R3 maps and
`reidemeisterThree` remain open. No new sorry, axiom or native_decide is used,
and no discrepancy was found in F l.1272–1283.

## Negative R3 Gaussian pivots (K.4.R3.pivots.negative)

`Reidemeister/ThreeNegativePivots.lean` proves the two actual negative-cube
entries, on each of the `121` and `212` words. The incoming last-factor pivot
is `100 → 101[true]` (undotted cap), and the outgoing middle-factor pivot is
`101[false] → 111` (undotted cup). The tensor signs are negative in both cases.
Their actual matrices are transposes of the previously proved positive second
and first pivots, respectively. The proof computes the signed edges and composes
the existing circle cylinders; it does not posit a duality on chain complexes.

`negativeFirstMatrix_apply` and `negativeSecondMatrix_apply` give every entry:
minus the admissible-state indicator with matching boundary colours. The
encoded components are exactly `-1`, nonzero over any nontrivial coefficient
ring. Both matrix inverse equations and both `negative*PivotIso` definitions
are proved over the full foam lattice, without specialization or `sorry`.

This supplies pivots, not their Gaussian cancellation or the surviving-complex
comparison. Positive cancellation stays with k4r3 in #258; negative cancellation
needs that finite-complement API. Actual cross-word R3 maps, both-direction movie
events, their surviving coefficients, mixed signs and reflected/bent/oriented
variants remain open. The existing `reidemeisterThree` scaffold is untouched.
No ETW normalization comparison was attempted. No discrepancy was found in F
lines 1272–1283.

## Negative R3 Gaussian cancellation (K.4.R3.cancel.negative)

`Reidemeister/ThreeNegativeCancellation.lean` applies the named negative
pivots from #267 using #258's indexed Gaussian API. It cancels `100 →
101[true]` and then `101[false] → 111` on each negative braid word.
The second entry is unchanged by the first Schur correction because the first
source and second target differ by two homological degrees.

`negativeReductionEquiv leftWord` contains both explicit chain maps and both
inverse homotopies from the original negative cube to `negativeReducedComplex
leftWord`. The reductions have seven and five summands, respectively, and
`negativeOnceReduced_d` / `negativeReducedComplex_d` retain both actual signed
Schur formulas. Five index/object transport lemmas in `ThreeCancellation.lean`
are now public for this reuse; their statements and proofs are unchanged.

The negative five-term complexes are not yet identified across braid words.
That comparison, the positive comparison, actual R3 forward/inverse movie
events, surviving movie coefficients, mixed-sign/rotated/reflected/bent variants
and the full geometric orientation templates remain open. The existing R3
existence scaffold in `Three.lean` remains admitted and is not used here. No
ETW normalization comparison is attempted. No discrepancy was found in F
lines 1272–1283.

## Common coordinates for actual reduced R3 differentials (K.4.R3.chain)

`Reidemeister/ThreeChainComparison.lean` identifies the five actual surviving
indices on each word and each uniform sign with the common order of #277.
`normalReducedIndex` and `negativeNormalReducedIndex` are proved bijections;
their object and homological-degree formulas and the actual subdivision
cylinders are explicit. The common positive degrees are `[-2,-2,-1,-1,0]`,
and the negative degrees are their opposites.

`normalReducedDifferential` and `negativeNormalReducedDifferential` conjugate
the actual Gaussian differentials by those cylinders. Exactly six positions
can be nonzero: `(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)` for the positive sign,
and the reversed pairs for the negative sign. All nineteen other entries are
proved zero for either word. The positive first Schur correction vanishes on
retained sources; the negative second correction vanishes on retained targets.
`normalReduced_d_schur` and `negativeNormalReduced_d_schur` express the single
remaining correction using the original nine-term delooping.

The six cross-word coefficient equations are still open. The two differential
extensionality lemmas only reduce the comparison to those equations; they do
not assert them. k4r3 #284 owns the cylinder/entry coefficient formulas, while
rmaps retains chain assembly and the actual movie adapter. No cross-word chain
map, movie coefficient, mixed-sign or geometric variant is selected from the
admitted `reidemeisterThree`. No new sorry, axiom or native_decide occurs here,
and no discrepancy was found in F lines 1272–1283. No ETW comparison is attempted.

## Common presentations of the positive R3 survivors (K.4.R3.compare, #277)

`ThreeNormal.lean` orders the five ordinary positive survivors as `001`, `100`,
`101`, `110`, `111` on the left word. The right word uses `100`, `001`, `110`,
`101`, `111`. `normalBits_injective` and `normalBits_avoids` check that the five
labels are distinct and exclude `000`, the circle vertex `010`, and `011`.

`normalWeb` gives the common three-arc matchings. Each nine-arc resolution is
proved equal to a relabelled sixfold subdivision of that matching, with every
successor and labelled cut checked. The insertion sites differ between the words;
therefore the identification cannot be supplied by a term-index permutation alone.
`normalCylinder` composes actual subdivision foam isomorphisms and their inverses,
and `normalVertexCylinder` identifies the exact original cube object, including its
quantum shift. `normalVertexComparison` gives the five resulting termwise
isomorphisms between the words. `negativeNormalVertexCylinder` and
`negativeNormalVertexComparison` use the same verified webs at the complementary
negative cube vertices, with the shifts proved opposite. All maps belong to the
generated foam lattice.

`ThreeNormalCoefficients.lean` (#284) computes the actual cylinders: the forward
and inverse matrices have coefficient one on `normalExpand` and zero elsewhere.
The nine-arc colour labels are explicit and boundary-preserving. Multiplication
by either cylinder evaluates the corresponding matrix index at that encoding.
`normalCylinder_transport_apply` proves this for an arbitrary actual foam.
`normalHom_ext` reduces equality between common three-arc matchings to their
eight diagonal boundary-colour coefficients; this is not a rank-one Hom bound.

`ThreeSchurCoefficients.lean` proves the actual left positive `001 → 011` signed
middle edge and `010 → 110` first edge. `positiveLeftSchurCorner_coefficient`
computes the zigzag through the explicit second-pivot inverse, undotted cup and
common cylinders. Its coefficient is `chi (σ 1 = σ 2) * r (σ 1)`, the expected
`1,2` saddle coefficient before the Schur minus sign. No numerical specialization
or assumed differential identity is used. The full reduced entry, its right-word
counterpart and the other differential entries are not asserted here.

`ThreeChainComparison.lean` from rmaps #298 now puts these cylinders on the actual
surviving index families for both signs and proves six-entry support and the
simplified Schur formulas. The remaining obligation is the cross-word coefficient
comparison and commutation with those actual differentials. No chain-map equation, normalized inter-word R3 map or full R3
equivalence is assumed or asserted. Negative pivot identities are in rmaps #267;
negative cancellation is supplied by rmaps #273; the negative chain comparison
remains separate. No new sorry, axioms or
native_decide are used. No discrepancy with F lines 1272–1283 was found.


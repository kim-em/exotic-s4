# C3 induced sewings after the orientation correction

This continuation depends on the incoming/outgoing correction in #2078.
For disjoint closed common webs in the middle prefoam, the remaining common
web is constructed as an oriented subweb of each actual intermediate
output. Disjointness records only the vertex and vertex-free circle ranges;
disjoint regular edge ranges follow from full trivalent incidence. Both
induced embeddings retain the original directed flags (BHPW l.601–603).

The ordered blue edge at each retained original vertex is proved to be its
actual image in the output web. The proof uses the constructed continued
binding endpoints and external corner bijections, including their ordering.
Consequently both induced sewings satisfy ordered blue-side compatibility,
derived from the two original sewings. `leftAssociated` and `rightAssociated`
construct the two actual iterated output prefoams. No intermediate
compatibility, candidate output or associator is assumed.

`ClosedCompositionBoundary` constructs the canonical external-web
isomorphism, preserving all original flags, orientations and colors.
`InducedClosedFacets` identifies the actual intermediate facet incidence
maps with the original selected facets and constructs the equivalence of
the two actual iterated connected-facet quotients. Its three original-facet
formulas are proved. `FacetSumAssociativity` then proves componentwise
preservation of blue dots on those actual outputs, by summing over the
successive fibers. None of these comparisons assumes a prefoam associator.

The complete isomorphism between these two closed-web composites remains
to be constructed: open and circular binding components, their ordered
sides and cut-boundary attachments, Euler characteristics and genera must
still be compared under the constructed boundary and facet maps. The open-web case additionally needs an oriented reindexing of
all residual original regular pieces through the first maximal regular
paths and cycles. One must then construct the intermediate marked sewings,
retain common trivalent flags and regular ports, and prove the full
prefoam isomorphism, including all binding components, attachments, genera
and dots. The rounded-Hom adapter, units, coherence and planar interchange
remain as recorded in the orientation note and #2033.

No discrepancy in BHPW l.601–603 or F l.1213–1219 is established. This is
explicit formalization work. The held obstruction in #2076 is not used.
No evaluation or BHPW (2.10) work is included. Main.lean and PLAN.md remain
unchanged; no sorry, axiom, native_decide or unused obligation is added.

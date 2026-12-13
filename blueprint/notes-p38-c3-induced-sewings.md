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

The isomorphism between these two closed-web composites remains to be
constructed. The open-web case additionally needs an oriented reindexing of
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

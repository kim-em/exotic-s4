# C3 output prefoam and boundary normalization

Worker p16-c3-output-webprefoam continues the merged PR #2050 on general partial-boundary composition. The requested order is output prefoam, boundary-point adapter, then associativity up to prefoam isomorphism; closed evaluation is excluded.

The current obstruction is an incidence-preserving equivalence, not equality of a chosen cyclic normal form. `FacetCorners.Circle` is the quotient by the same-cycle relation of a finite permutation. `PartialComposition.next` retains selected regular-edge symbols as subdivisions, whereas the output `FacetCorners` must have one segment per continued interval side and one per external regular edge. Cycles closing into a binding circle must instead become the two ordered blue or single red circular-binding boundaries. Equality of their numbers does not identify their attached facets. The existing `Compatible` condition supplies the local blue-side matching at common vertices and must be used in the comparison.

Implementation and verification are in progress. No output prefoam, boundary normalization equivalence or associativity assertion is assumed.

# C3 external corner contraction

Worker p20-c3-corner-contraction continues merged #2054.

The first obligation is to construct, from the existing input compatibility,
`C red : FacetCorners (externalWeb ι κ) (externalIntervals F G ι κ) red`
and an equivalence
`(C red).Circle ≃ ExternalBoundaryCycle F G ι κ red`.
Its map must follow the actual external regular edges and preserve their
facet attachments. Closed continued bindings are excluded by #2054's proved
classification. Old binding circles and external regular circles then extend
this to the full boundary equivalence needed for an output `WebPrefoam`.

The subsequent obligations are the boundary-point adapter and associativity
up to isomorphism of prefoams. None is assumed by this claim. Evaluation
compatibility belongs to p19 and is excluded.

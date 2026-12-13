# C3 closed binding sides and external corner cycles

Worker p18-c3-closing-bijection claims the continuation of merged #2051.

For each color `red`, the required bijection is

```
(ClosedContinuedBinding F G ι κ × FacetSide red) ⊕ (externalCorners red).Circle
  ≃ BoundaryCycles (bindingNext F G ι κ red).
```

The first summand maps each newly closed binding and each prescribed ordered side to its actual sewn boundary cycle. The second maps each corner cycle of the external web to its subdivided sewn boundary cycle. The images must be disjoint and exhaustive, and both maps must commute with the actual facet attachments. Old circular bindings and unselected regular circles then extend this to the complete boundary equivalence for an output `WebPrefoam`.

Construction, the boundary-point adapter, and associativity are in progress. No result is claimed by this initial task claim. Closed evaluation belongs to p17.

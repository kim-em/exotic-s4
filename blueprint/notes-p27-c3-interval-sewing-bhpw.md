# General interval sewing for C3

Worker `p27-c3-interval-sewing-bhpw` continues
[#2063](https://github.com/kim-em/exotic-s4/pull/2063) in
[#2067](https://github.com/kim-em/exotic-s4/pull/2067). Open-web
composition and associativity belong to p26 and are excluded here.

## Proved

`IntervalSewingComponents.lean` identifies the components obtained by
attaching the original surfaces to a circular collar of the elementary
disk sewing with the actual original interval-sewing components. It
includes original facets disjoint from the sewn web.

`IntervalSewingCollar.lean` constructs that collar by removing one
interior disk from each original elementary disk after sewing the chosen
regular intervals and circles. All boundary attachments are compared.
On every elementary sewn facet, its punctured Euler characteristic is
minus the number of sewn regular intervals. Summing over an actual
original sewn component gives exactly its original interval correction.
Circle sewing of the original surfaces to this collar therefore has the
same componentwise Euler characteristic, boundary count and genus as
the original interval sewing, without genus or evaluation hypotheses.

`CircleSurfaceStates.lean` rewrites #2058's disconnected blue graph
contraction as the blue state of the actual circularly sewn surface.
The external fibers, original genera and dots are all retained.

`IntervalSewingStates.lean` proves both Frobenius surface comparisons.
The blue state of arbitrary interval sewing is the bilinear collar
pairing of the original independent blue states. Tensor-basis expansion
then proves replacement by elementary decorated disk sewings *inside
the actual sewn surface*, rather than only equality of the original
states. The red state factors into the two original red states and the
elementary red sewing coefficient. These results apply to arbitrary
partial interval and circle sewings, including disconnected surfaces,
isolated facets and empty sewing families.

`WholeWebSewingStates.lean` transports these results through the actual
boundary equivalences of `closedWebComposite`, preserving every ordered
old and new binding. It constructs a bilinear collar contraction on the
independent cut states, proves that actual evaluation equals it, and
identifies its matrix with #2063's actual elementary sewing matrix.
Consequently the following general comparison is proved:

```lean
(R : Type*) [CommRing R] {W : BicoloredWeb}
(F G : WebPrefoam W) (h : F.BlueCornersCompatible G) :
  (F.closedWebComposite G h).eval R =
    WebCutBoundary.pairing R
      (B := WebCutBoundary.ofPrefoam F)
      (C := WebCutBoundary.ofPrefoam G) h (cutState R F) (cutState R G)
```

This is the raw cut-state comparison explicitly left open by #2063.
It uses no evaluation compatibility assumption. The circle contraction
formula used in its proof was established by induction on elementary
separating circle sewings in #2058, with self-sewings contributing handles.

## Remaining comparison

The *boundary-state* comparison requested in #2063 remains distinct:

```lean
(F.closedWebComposite G h).eval R =
  boundaryStatePairing R F G h (boundaryState R F) (boundaryState R G)
```

To deduce it, one must show that the elementary sewing matrix factors
through the ordered contraction of all original internal circular
bindings. In an elementary pair, the old binding-side disks are isolated
from the regular interval sewing. Their closed theta factors must be
separated from the elementary sewing on the external cut boundaries.
The resulting matrix entry must be proved to be the product of the two
`bindingWeight` factors and the elementary matrix entry for
`WebCutBoundary.external`. The present raw comparison does not assume
or prove that additional matrix factorization.

BHPW (2.10), l.514–520, and its preservation exercise at l.774 are not
proved. The separate cut-boundary summands do not themselves identify
states for different interval matchings or corner permutations, and do
not present `Foam(W)` or its embedded local relations.
`exists_derivedGluingTheory` retains its existing `sorry`.

## Paper check

No discrepancy was established in BHPW l.458–487, 514–520, 597–627,
710–714, 728–774 or F l.1213–1220, 1272–1283. Preservation at BHPW l.774
is explicitly an exercise. The remaining comparisons are formalization
gaps, recorded in PI-013, rather than new errors in the paper.

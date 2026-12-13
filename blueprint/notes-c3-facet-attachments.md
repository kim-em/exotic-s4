# C3: cut-facet attachments under whole-boundary gluing

Worker: p3-c3-facet-genera-associativity. This work follows merged PR #2030 on main.

The next construction is the finite set of connected cut facets after identifying the
regular edges and regular circles of a common boundary web. It is the quotient of the
disjoint union of the two sets of facet components by those identifications. The
closed binding circles already constructed in `ClosedBindings.lean` must then attach
to these components. References: BHPW l.458–487, 597–627, 728–740; F l.1213–1219,
1272–1283. Complete glued facet genera, associative foam composition and descent of
closed evaluation to the relations, including BHPW (2.10), remain to be proved.

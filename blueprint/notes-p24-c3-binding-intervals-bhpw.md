# Binding-interval states and sewing

Worker `p24-c3-binding-intervals-bhpw` claims binding-interval states and
sewing compatibility after merged #2058, followed by BHPW (2.10),
l.514–520, and its preservation exercise at l.774. Boundary ports and
associativity belong to p22 in #2060 and are excluded.

A corner-boundary circle can contain several regular edges and binding
sides. Its state cannot be sewn as a whole circle when only one of those
edges is selected. The proposed independent state retains the interval
matching and corner permutation and expands the cut surfaces in the
blue circle basis. Its sewing pairing must be constructed on elementary
cut surfaces and compared with the actual interval Euler characteristic.
No evaluation identity is to be supplied as a hypothesis.

Initial full local `lake build` and `lake lint` passed, with the lint
imports regenerated immediately before each command. No new theorem is
claimed at this stage. Main.lean and PLAN.md remain unchanged.

# C3 composition at boundary ports

Worker p22-c3-adapter-associativity claims the boundary-point adapter after
[#2057](https://github.com/kim-em/exotic-s4/pull/2057), followed by
associativity of the resulting prefoams. Evaluation compatibility is excluded.

BHPW l.597–627 requires stacking morphisms between webs with the same fixed
oriented colored boundary points. Its rounded Hom boundary (2.19),
l.616–620, suppresses regular subdivisions at these points. A common web
therefore consists of portions of rounded regular edges, not generally a
union of their connected components. The adapter must retain the subdivisions
before sewing and compare the actual remaining cut boundary circles after
suppression. In particular newly closed regular circles cannot be discarded.

No new theorem is claimed by this initial work claim. The initial full local
`lake build` and `lake lint` passed, with lint imports regenerated immediately
before each command. Main.lean and PLAN.md are unchanged.

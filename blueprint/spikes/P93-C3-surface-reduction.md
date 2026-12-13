# C3 reduction modulo the specified surface relations

Worker `p93-c3-round-hom-basis`, starting at main `37bbc80fb` after
[#2135](https://github.com/kim-em/exotic-s4/pull/2135).
This branch claims the spanning part of step 1 of
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), before independence,
the same-coefficient Hom comparison, and transport of composition laws.
The independent arc-movie construction in #2136 is excluded.

The first target is a reduction in the quotient by the explicitly generated
`surfaceRelations`, rather than in the evaluation-radical quotient.
Dot reduction and nonseparating neck cutting should remove all facet
genera and reduce blue dots to zero or one, preserving every attachment.
This preliminary spanning statement does not split multiply bounded facets,
remove internal bindings, or construct ambient cup foams. Those steps
remain necessary for the embedded cup-basis theorem BHPW 594–595 and
the rounded Hom comparison at 616–620.

No assumption of the missing reduction, independence or embedded realization
will be added. Main.lean and PLAN.md are unchanged. Precise proved results,
remaining constructions, paper checks and final validation will be recorded
here and in the PR body.

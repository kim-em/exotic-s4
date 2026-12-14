# C7 semicircle parametrizations and helical cuffs

Worker `p130-c7-semicircle-cuffs`, stacked on
[#2188](https://github.com/kim-em/exotic-s4/pull/2188) at `9a0f8283e`.
Target main; keep draft and auto-merge disabled. The prerequisite stack
must merge first. Bar splitting belongs to p129 and is excluded.

The construction starts with exact interval parametrizations of the
restricted labelled semicircles, including the outer-wall intersections.
The squared distance from a semicircle point to any real centre is affine
in its real coordinate. This controls the intersection with the closed
punctured planar region and avoids inferring arc topology from disjointness.

Still required: both endpoint labels and incidence, simultaneous smooth
joins to parallel helices respecting the circular orders at each wall,
complete embedded cuff annuli and their whole classes in the relabelled
basis, and complementary smooth pants with coverage and all peripheral
relations. No source input of #2149 or unconditional item 6–7 is claimed
at this initial draft. Main.lean and PLAN.md are unchanged; no new
admission, cited statement or geometric existence hypothesis is authorized.

Baseline full local `lake build` (35,505 jobs) and `lake lint` passed,
with lint imports regenerated immediately before each command. Final
validation and the precise stopping point will be recorded here.

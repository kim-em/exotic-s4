# C7 local rounding and positive pants coordinates

Worker `p98-c7-positive-pants-rounding`. Prerequisite
[#2141](https://github.com/kim-em/exotic-s4/pull/2141) at `0517c4351`.
The pull request targets main, remains draft, and has auto-merge disabled.
The C7 stack is landed by hand. No GitHub comments.

The task is audit steps 2 and 5, followed by items 6–7 of
[P75](P75-C7-design-audit.md). The boundary-handle construction of
[#2140](https://github.com/kim-em/exotic-s4/pull/2140) is excluded.

The first construction is an explicit local rounding of the fixed doubled
hexagon from #2141. With barycentric coordinates `a,b,c=1-a-b`, the three
face-disk sides have equations `a,b,c=3/4`, while the three peripheral
components have equations `a,b,c=1/16`. A product of the three upper-side
factors, coupled to a flat smooth function of height, can round the upper
and lower faces into the face-disk sides while retaining the peripheral
labels. Its regularity and compatibility with the original closed local
model must be proved before any global smooth comparison is claimed.

No smoothness of the inherited sphere homeomorphism is assumed. A global
rounded exterior, its smooth comparison with `PlanarHandlebody.Solid`,
standard positive pants parameters, the source data consumed by #2134,
and unconditional assembly to `ReducedDetectionPin` remain open at claim
stage. The decision-12 theorem and all of `External/DiffTopKnotBar.lean`
are retained verbatim. Main.lean and PLAN.md are unchanged. No new cited
statement, sorry, axiom, or mathematical hypothesis is introduced.

Paper check: X 1489–1496 gives the exterior, face-zero basis and peripheral
words. X 1512–1522 gives the positive inclusion surjection and the Nielsen
moves on stabilization generators. The smooth source construction is the
existing formalization gap under PI-040; no new paper error is asserted.

# C3 physical crossing coordinates and mirrored signs

Worker `p112-c3-framed-diagram` continues merged
[#2150](https://github.com/kim-em/exotic-s4/pull/2150), following literal C3
in [the route audit](https://github.com/kim-em/exotic-s4/blob/codex-p80-c3-route-audit-consumers/blueprint/spikes/P80-C3-route-audit.md).
The PR is [#2161](https://github.com/kim-em/exotic-s4/pull/2161).
The independent foam relations and rounded Hom comparison are excluded.
Main through `5c5cca5e40`, including p109's merged
[#2155](https://github.com/kim-em/exotic-s4/pull/2155), is integrated unchanged.

**Partial literal C3 step 1.** This constructs the actual local crossing
models and their geometric mirrored signs. It does not construct the global
`FramedDiagram`, a framing correction or a spherical movie instance.
`exists_derivedGluingTheory` is unchanged.

## Proved

[`SmoothCrossingSigns.lean`](../../ExoticS4/Lib/Movie/SmoothCrossingSigns.lean)
uses the same actual positively parametrized smooth link chosen in #2150.
`blueVelocity` is its projected derivative at the canonical angular lift;
it is nonzero on every original component. The full derivative of the
transverse double equation is expressed in the two blue velocities.
Surjectivity forces their oriented area to be nonzero at every enumerated
physical crossing. The determinant order is over tangent, then under tangent,
in the first two pole coordinates.

The actual continuous linear reflection `mirror` fixes those planar
coordinates and negates height. Consequently it exchanges the over and
under sheets without reversing either circle parameter. `mirroredSign`
uses the exchanged tangent order, and `mirroredSign_eq_mirror` proves that
its sign is the opposite of the physical sign. Reversing both blue arrows
preserves the determinant. This does **not** yet identify any global
algebraic crossing leaf with these physical crossings or compare
`Diagram.crossingSign` with `mirroredSign`.

[`SmoothCrossingBranches.lean`](../../ExoticS4/Lib/Movie/SmoothCrossingBranches.lean)
uses compactness of the entire finite union of original circles. For any
open neighborhoods of the two crossing preimages, a sufficiently small
planar ball has its entire link preimage inside their union. This excludes
all other strands, including distant portions of the same component.
The neighborhoods can be chosen disjoint and injective under projection.
Finiteness and uniqueness of the physical crossing centers then give
pairwise disjoint closed crossing neighborhoods. The projection is
injective on the complement of these neighborhoods. No separation or
local-branch-existence assumption is supplied.

[`SmoothCrossingCoordinates.lean`](../../ExoticS4/Lib/Movie/SmoothCrossingCoordinates.lean)
adds the two actual angularly parametrized branches and subtracts their
common crossing point. This jointly smooth planar map takes the horizontal
and vertical coordinate lines through `crossingParameter` to the over and
under branches respectively, with the original positive parameters.
Its derivative columns are exactly the two blue velocities. Their nonzero
determinant gives a proved smooth local diffeomorphism and its inverse
`crossingCoordinates`; the two inverse branch equations are exact.

`exists_ball_crossing_axes` characterizes the **whole actual projected
link** near a crossing: membership in its range is equivalent to lying on
one of the two coordinate lines through the crossing parameter. One
direction uses the inverse equations; compactness excludes all other
source points for the other. `exists_disjoint_crossing_models` makes these
models simultaneous on pairwise disjoint closed neighborhoods. Empty
crossing families and self-crossings are included.

The metric balls used here are in the product norm on `ℝ × ℝ`. Their
boundaries are rectangular; no smooth round boundary, transverse boundary
intersection or four-cut endpoint order is asserted.

## Exact remaining construction

The first unfinished construction is global: cut the actual component
circles into crossing arcs and complementary arcs with their endpoint
orders, construct the planar checkerboard smoothing and cut permutation
in `Gl2.Tangle.Diagram`, and identify every signed crossing leaf with the
physical enumeration and local models above. Components without crossings
also need their flat circle expressions. Local straightening and the
injective complement are not that global planar-expression theorem.

The integral correction must compare the transported original normal
framing with blackboard framing through the actual normal push-off.
No integer decoration or framing-classification hypothesis is substituted.
No `SphericalLinkRealization` or `LocalTemplates` instance is constructed.
Consequently movie coverage/completeness, `SignedSphericalMovies` and all
four `ArcSphericalPresentationLaws` fields remain. Steps 2–4 (matching
rounding, coherent multisplit and derived-theory assembly) are not reached.
C3, C9 and Detection's joint-existence admissions, and inherited standard
topology admissions, remain. No new assumption, structure field, sorry,
axiom, native decision or cited theorem is introduced.

## Paper check

F 1189–1195 invokes framed web movie functoriality and perfect closures.
F 1272–1275 uses mirrored signed diagrams; the geometric reflection and
sign reversal above are checked, but their global signed leaf comparison
is not. F 1276–1282 requires the normal push-off/writhe identity and framing
shift, and 1283 requires Koszul interchange. F 1294–1302 needs compatible
bends, snake identities, actual ball evaluation and substitution;
1303–1306 transports the entire labelled filling, including input balls.
These remain the existing PI-013/PI-015 obligations. PI-013 records this
precise local progress. No new false paper assertion or gap is established.

## Validation

The final full local `nice -n 10 lake build` and `nice -n 10 lake lint`
passed, regenerating `ExoticS4/CILint.lean` immediately before each.
All three new modules are included. All 47 new public declarations were
individually checked with `#print axioms`: only `propext`, `Classical.choice`
and `Quot.sound`, with no `sorryAx`. Files have fewer than 1,000 lines.
Filename checks against main, paper-issue ID uniqueness after merging main,
protected-file comparisons and `git diff --check` passed. Shared packages
only, one Lake process at a time, within disk/memory/load limits. No GitHub
comments. Worktree build output is removed after the final push.

# C3 exterior web and physical crossing leaves

Worker `p143-c3-global-diagram`, PR
[#2241](https://github.com/kim-em/exotic-s4/pull/2241), continuing merged
[#2228](https://github.com/kim-em/exotic-s4/pull/2228) from `b7782e52f3`.
The task follows the literal C3 route of
[#2122](https://github.com/kim-em/exotic-s4/pull/2122).
Main through `80ce50b677` is integrated, including #2230. The independent
rounded saddle and disk-foam quotient work is excluded.

## Proved

[SmoothExteriorWeb.lean](../../ExoticS4/Lib/Movie/SmoothExteriorWeb.lean)
constructs the flat exterior `Web`, its object with quantum shift zero and
its `Diagram.flat` leaf in the existing coefficient category. Every interval
is cut at both ends; the identity successor does not identify its two ends.
The entire finite disjoint union of closed intervals is closed embedded in
the original plane. Its image is exactly the original link outside the open
vertex-square interiors. The actual checkerboard port bijection identifies
all its incoming and outgoing ends, including crossingless components.

[SquareSmoothing.lean](../../ExoticS4/Lib/Movie/SquareSmoothing.lean)
constructs both planar crossing smoothings by explicit quadratic curves.
They join coordinate ports 0–1 and 2–3 for the oriented smoothing, or
0–3 and 2–1 for the other smoothing. Each continuation is smooth with
nonzero derivative and radial endpoint tangents. Each whole interval is
injective; the two closed images are disjoint. Together they form a closed
embedding, contained in the coordinate square with every interior parameter
strictly inside. A four-element endpoint equivalence retains each original
port separately. The oriented pairing joins opposite original blue arrows.

[SmoothCrossingSmoothing.lean](../../ExoticS4/Lib/Movie/SmoothCrossingSmoothing.lean)
transports these whole intervals through the actual crossing coordinates.
The entire physical smoothing is closed embedded in its original square;
each physical continuation is smooth and regular, including at its ports.
The marked clockwise boundary, its determinant reversal and its original
blue arrows are retained. The coefficient web successor has exactly the
physical marked pairing. The two successors differ by the existing saddle
transposition. The signed `Diagram` leaf uses the original mirrored sign:
positive takes the other smoothing, negative the oriented smoothing. It has
exactly one crossing leaf and its sign equals `mirroredSign c`, including
crossings between distinct components. Every endpoint is exactly its
original physical marked port.

[SmoothCrossingExterior.lean](../../ExoticS4/Lib/Movie/SmoothCrossingExterior.lean)
uses the inverse of the original blue endpoint bijection to select the
actual exterior arc at each marked physical port. The proved attachment
colour comparison identifies the incoming exterior end at every outgoing
crossing slot and the outgoing exterior end at every incoming slot.
Each of these two assignments is injective. For both actual smoothings,
the corresponding endpoints and selected exterior ends are the same
physical points. No arbitrary port permutation is asserted planar.

## Exact remaining work

The global `Diagram` is not yet assembled. The quadratic curves have radial
endpoint tangents but are not stationary radial segments on endpoint
neighborhoods: at the 0–1 arc, the second coordinate changes quadratically
immediately after its initial port. Matching first derivatives does not
supply the fixed smooth radial collars needed to join the original exterior
without further modification. Construct compatible smooth collar
straightenings, retaining the original physical ports and their proved
checkerboard incidence. Then construct the regular two-port flat pieces,
including their checkerboard endpoint incidence, and assemble the finite
family in the existing `tensor`/`reglue`/`close` syntax. Prove its actual
physical crossing-leaf bijection, original mirrored over/under component
assignments and normal framing correction. The local one-leaf sign theorem
is not a global crossing-leaf bijection or a full framing comparison.

No `SphericalLinkRealization`, geometric `LocalTemplates`,
`SphericalMovieGeometry`, `SignedSphericalMovies` or
`ArcSphericalPresentationLaws` instance is supplied. Movie completeness,
empty diagram, radial identity, composition up to chain homotopy and actual
filling-isotopy comparison remain. Matching rounding, coherent multisplit
at arity at least two and assembly through
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs` remain.
`exists_derivedGluingTheory` is still sorry, unchanged.

These are constructed substeps of step 1, not completion of the requested
three-step route. No new existence assumption, structure field, sorry,
axiom, native evaluation, cited statement, external admission, dependency
change or upstream Lean/Lake patch is introduced. All geometric hypotheses
are the original square/source/attachment identifications and are consumed.
Main.lean, PLAN.md and ExoticS4.lean are unchanged.

## Paper check

No new discrepancy is established at F 1189–1195 or 1272–1283. The need to
construct fixed collars for these particular quadratic curves is an
implementation obligation, not a paper error. Existing PI-013 and PI-015
remain. The global framed quantum shift at F 1276–1279 needs total writhe,
including mixed-component crossings; a local mirrored sign does not supply
that calculation.

F 1297–1298 is not reached and no bend comparison is assumed or stated in
Lean. If continuation reaches it, the needed statement is equality up to
chain homotopy of the two independently calibrated bend chain maps on the
same matching Hom complex, after identical endpoint and grading
identifications. For opposite closures this must include the signed
sweep-around comparison and the graded Koszul signs. Simultaneously
negating unit and counit preserves both snake equations and negates the
bend. Thus snake equations alone cannot prove this statement. The signed
Lee comparison at F 1302–1306 also remains. No new paper-issue row or cited
input is introduced to bypass these known gaps.

## Validation

The inherited baseline passed full local `lake build` and `lake lint`,
with `python3 scripts/generate-lint-imports.py` immediately before each.
After the final Lean edits and integration of main through `80ce50b677`,
`python3 scripts/generate-lint-imports.py` immediately preceded full local
`nice -n 10 lake build` (36,093 jobs), which passed without warnings. It ran
again immediately before full local `nice -n 10 lake lint`, which passed.
All four new modules occur in the generated imports. All 68 new named
definitions and theorems were checked individually with `#print axioms`:
only `propext`, `Classical.choice` and `Quot.sound` occur; none uses
`sorryAx`. The four files have 116, 211, 251 and 150 lines. Protected-file
comparisons, filename checks against main and available open PR heads
(including the fork #2065 head), unique paper-issue IDs and
`git diff --check` passed.
Shared packages only; one Lake process at a time within the disk, available
memory and load limits. No GitHub comments. Only this worktree's build
output is removed after the final push.

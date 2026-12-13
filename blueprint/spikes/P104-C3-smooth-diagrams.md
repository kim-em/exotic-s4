# Regular smooth projections for literal C3

Worker p104-c3-arc-diagrams continues
[#2146](https://github.com/kim-em/exotic-s4/pull/2146), branching from it
while it was open. That prerequisite is now merged. Main through
`7d3b8c402`, including the independent red tube detachment in #2147,
is integrated without changing that work. The PR is
[#2150](https://github.com/kim-em/exotic-s4/pull/2150).
The independent p105 foam quotient and `roundHomEquiv` work is excluded.

## Proved

[`SmoothCurveProjection.lean`](../../ExoticS4/Lib/Movie/SmoothCurveProjection.lean)
constructs the projected-velocity equation in the same quadratic coefficient
space used by #2146 for double and triple incidence. Linear polynomials in
that space prescribe an arbitrary velocity correction at every nonzero
original tangent. Operator-valued evaluation and the velocity are smooth;
the velocity is proved to be the derivative of the actual perturbed planar
curve. Parametric Sard is applied simultaneously to all component velocity
equations and all double and triple component tuples. The countable
intersection has full measure and is dense. The source dimension is one
and the planar target dimension two, so regular velocities cannot vanish.
Triple zeros are excluded by the previously proved dimension argument.
The same coefficient gives transverse double incidence. No immersion,
genericity or finite-crossing hypothesis is supplied to the construction.

[`SmoothLinkDoublePoints.lean`](../../ExoticS4/Lib/Movie/SmoothLinkDoublePoints.lean)
proves the needed finiteness. The source is the entire disjoint union of the
original component circles, including the empty family. Nonzero exponential
velocities give local injectivity; exponential coordinates are open on each
labelled circle. Consequently distinct-source double pairs cannot accumulate
on the source diagonal. The planar crossing equation has equal source and
target dimensions, so its surjective derivative is injective. Local
injectivity isolates each remaining double pair. The double locus is thus
closed and discrete in the compact pair source, hence finite. There is no
assumed positive lower bound on source-point separation.

[`SmoothSphericalProjection.lean`](../../ExoticS4/Lib/Movie/SmoothSphericalProjection.lean)
specializes this result to the actual embedded original circles.
`IsRegularCircleProjection` is the conjunction of immersion, transverse
double incidence, triple avoidance and finite ordered crossing pairs;
`dense_regular_circleProjection` proves these properties together.
`exists_regular_ambient_perturbation` chooses one coefficient inside the
positive normal-graph parameter neighborhood and any prescribed positive
coefficient bound. That same perturbation has one compactly supported
ambient diffeotopy and positive circle reparametrizations. Its endpoint is
the actual perturbed link, and the transported original normal equation
vanishes along its component circles. These conclusions use #2146's proved
normal-graph construction, not an additional isotopy or framing assumption.

[`SmoothLinkCrossings.lean`](../../ExoticS4/Lib/Movie/SmoothLinkCrossings.lean)
fixes the first two pole coordinates as the plane and the third as height.
The right inverse and recovery of a spatial point from plane and height
are proved. It selects one regular coefficient and constructs an actual
`SmoothLinkEmbedding` with all the original component labels and the same
positive ambient comparison. Its physical `Crossing` consists of two
original labelled circle points with equal planar image and strict height
order, the over sheet first. This type is finite. `crossingEnumeration`
enumerates exactly these crossings. `exists_crossing` covers every distinct
projected double pair. `no_third_sheet` and
`crossing_projection_injective` prove that each physical projected crossing
has precisely its two sheets and exactly one crossing index. Self-crossings
and mixed-component crossings are both included.

## Exact remaining construction

The requested projection step is complete. Physical crossing-sheet and
component incidence are constructed. The next unproved part is the actual
oriented framed diagram: choose disjoint crossing discs, cut the actual
immersed circles into the oriented crossing arcs and complementary arcs,
construct the checkerboard smoothing and its cut permutation in the existing
`Gl2.Tangle.Diagram` syntax, and identify every crossing leaf with the finite
physical enumeration above. The positive original parameters and their
positive ambient comparison are available, but the independent blue arrows
and mirrored signs have not been assigned to those algebraic leaves.

The integer normal-framing correction also remains. It must compare the
transported original ordered normal framing with the blackboard framing,
using the actual normal push-off; an arbitrary integer decoration is not
that proof. The existing bookkeeping in `FramedDiagram.lean` does not
supply this geometric comparison. No `FramedDiagram`, concrete
`SphericalLinkRealization`, `LocalTemplates` or realization predicate
replacing geometry by `True` is introduced here.

Consequently `SphericalMovieGeometry` coverage/completeness,
`SignedSphericalMovies`, and all four `ArcSphericalPresentationLaws` remain
unconstructed. Matching rounding, the coherent multi-input split-ball
construction and assembly through
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs` have not been
reached. The literal `exists_derivedGluingTheory` admission remains, as do
C9, Detection's joint existence and the inherited external standard-topology
admissions. No missing geometric result is added as an assumption or field.
Main.lean, PLAN.md, dependency pins and the root module are unchanged.

## Paper check

F 1189–1195 uses framed web movie functoriality and perfect closures.
F 1272–1275 applies the signed equivariant functor to mirrored diagrams;
1276–1282 compares writhe with the original normal push-off and fixes the
framing shift; 1283 requires the Koszul interchange sign. F 1294–1302 needs
compatible bends, snake identities, actual ball evaluation and substitution;
1303–1306 transports the entire labelled filling, including input balls.
The geometric projection and physical crossing results above do not prove
these signed functoriality comparisons. No false paper assertion or new gap
was found. The existing PI-013/PI-015 obligations remain; PI-013 records the
precise new scope.

## Validation

After the last Lean change and integration of main, the full local
`nice -n 10 lake build` passed (35,715 jobs). Full local `nice -n 10 lake lint` also passed for `ExoticS4.CILint`.
The import generator ran immediately before each command and includes all
four new modules. All 57 new named declarations were checked individually
with `#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`,
with no `sorryAx`. `git diff --check` passes and paper-issue IDs are unique
after integrating main.
The files are 197, 163, 161 and 223 lines. Shared packages only, one Lake
process at a time, within disk, memory and load limits. No GitHub comments.

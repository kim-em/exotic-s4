# C3 checkerboard jumps and regular-arc neighborhoods

Worker `p121-c3-checkerboard-realization`; PR
[#2177](https://github.com/kim-em/exotic-s4/pull/2177), continuing merged
[#2172](https://github.com/kim-em/exotic-s4/pull/2172).
The task is literal C3, ordered as in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), with the consumer scope
of [#2146](https://github.com/kim-em/exotic-s4/pull/2146).
Worker p117 owns embedded fillings; this PR contains no embedded-filling
construction. No other worker's files are edited.

## Proved

[`SmoothLinkWinding.lean`](../../ExoticS4/Lib/Movie/SmoothLinkWinding.lean)
identifies the analytic winding number of every original projected component
on any full positive angular period with the degree already used by
`regionIndex`. It derives smoothness and absolute continuity from the actual
component maps. Around a point missing one whole component, a positive disk
misses that component and its winding number is constant.

[`SmoothLinkCheckerboard.lean`](../../ExoticS4/Lib/Movie/SmoothLinkCheckerboard.lean)
proves the exact checkerboard change at every regular arc point of that same
projection. Regularity here means the projected point has exactly one
preimage in the entire original finite circle family, not injectivity of the
whole component. The original positive angular derivative is nonzero.
A full period centered at its principal argument visits this point exactly
once, including when that argument is on the cut. The cached Tau Ceti
regular-point winding theorem therefore gives a jump of exactly `+1` from
right to left, allowing self-crossings elsewhere. Every other component
has zero jump. Summing gives `eventually_regionIndex_jump`.
`exists_checkerboard_jump` supplies one positive distance bound for which
both normal points miss the whole projected link, their integral indices
differ by one, and their `ZMod 2` colors differ by one and are unequal.
Every source point is regular or an actual crossing sheet; the exceptional
source set is finite and the regular locus is open. The exterior color
remains the zero parity constructed in #2172.

[`SmoothArcCoordinates.lean`](../../ExoticS4/Lib/Movie/SmoothArcCoordinates.lean)
uses the positive angular tangent and its left normal to construct smooth
local coordinates by the inverse function theorem. The determinant is
strictly positive. The actual arc is the horizontal axis with its original
parameter, and the vertical line at the basepoint is exactly the complex
normal line in the checkerboard calculation. Compactness of the entire
original source excludes all other strands and components from a small
ball. Within that ball the whole projected link is exactly the horizontal
coordinate axis. Combined with #2161's actual two-axis crossing models,
this gives `exists_finite_projection_cover`: finitely many selected
neighborhoods cover the whole projection, and every selected neighborhood
retains its actual arc or physical crossing and full projected trace.
`IsProjectionNeighborhood` describes these proved local models; its
existence is proved rather than supplied as a hypothesis.

## Autonomous decisions and exact stopping point

Use the cached winding-jump theorem rather than add any topology admission
or assume a checkerboard coloring. Keep the original component maps and
positive parameters throughout. No upstream Lean/Lake patch or dependency
change is needed. Work is confined to three new `Lib/Movie` modules and
supporting notes.

This completes the local checkerboard jump left open in #2172, but does
not complete literal C3 step 1. A finite coordinate cover is not a planar
decomposition with ordered boundary ports. The next construction must
choose compatible finite cuts of the actual projection, prove the cyclic
checkerboard endpoint orders and produce an expression in the existing
`Gl2.Tangle.Diagram`. Each crossing leaf must be identified with its actual
physical crossing and its mirrored sign. Closed components without
crossings must also be retained. Arbitrary permutation gluings or a
numerically decorated expression do not establish geometric realization.
There is no suitable global decomposition theorem currently applied by
this PR; the cover does not justify filling `SphericalLinkRealization`.

There is therefore no global `FramedDiagram` realization or geometric
`LocalTemplates` instance, no movie coverage/completeness or
`SphericalMovieGeometry`, no `SignedSphericalMovies`, and none of the four
`ArcSphericalPresentationLaws`. Matching rounding, coherent multisplit and
the final Laurent arc-input assembly remain steps 2–4.
`exists_derivedGluingTheory` is still sorry. Main.lean and PLAN.md are
unchanged; no new sorry, axiom, native_decide, cited statement, admission or
substitute geometric hypothesis is added.

## Paper check

F 1189–1195's checkerboard orientation is verified locally on the actual
regular projection, with zero exterior color and the exact regular-arc
change. No new error or missing paper step is established. PI-013 records
the new partial construction.

F 1276–1282's vector/covector framing sign and the comparison with the
actual blackboard normal remain #2172's proved results. The identification
with absolute self-writhe, the normal-push-off intersection formula for a
framed cobordism and the positive-curl quantum shift have not been proved
here. F 1294–1306's signed cup/cap snake and rounded-ball comparison,
substitution and transport of every labelled input ball also remain
unproved. The checkerboard calculation makes no assertion about them;
PI-013 and PI-015 remain open. No new paper discrepancy is asserted.

## Validation

After integrating main through `c0540f1be`, generated
`ExoticS4/CILint.lean` immediately before full local `nice -n 10 lake build`
(35,905 jobs), which passed without warnings, and again immediately before
full local `nice -n 10 lake lint`, which passed. All three new modules occur
in the generated lint imports. Baseline full build and lint also passed.
All 42 public declarations were checked individually with `#print axioms`;
the only axioms are `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx`. The three Lean files have 132, 232, and 246 lines. Candidate
filenames were checked against main and the open-PR file list. Protected-file
comparisons, unique paper-issue IDs after merging main, and
`git diff --check` passed. Shared packages only, one Lake process at a time
within the disk, memory and load limits. No GitHub comments. This worktree's
own build output is removed after the final push.

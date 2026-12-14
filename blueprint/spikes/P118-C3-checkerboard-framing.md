# C3 region indices and integral blackboard framing comparison

Worker `p118-c3-checkerboard-framing`; PR
[#2172](https://github.com/kim-em/exotic-s4/pull/2172), following literal C3
step 1 of [#2122](https://github.com/kim-em/exotic-s4/pull/2122).
The branch started from [#2161](https://github.com/kim-em/exotic-s4/pull/2161),
now merged, and integrates main through `1529c09909`.
Worker p117 owns embedded fillings; no embedded-filling construction is duplicated.

**Partial step 1.** This constructs actual region indices and a componentwise
integral comparison between the original normal framing and the in-plane
blackboard normal. It does not construct the global algebraic checkerboard
diagram, its geometric realization, or spherical movie instances.
`exists_derivedGluingTheory` remains unchanged.

## Proved

[`SmoothLinkRegions.lean`](../../ExoticS4/Lib/Movie/SmoothLinkRegions.lean)
uses the same actual regular projection as #2161. For every point in its
full complement, normalize the displacement to each original component
circle and take its integral degree. Their sum is continuous with values
in the discrete integers, hence constant on each connected region.
Its reduction in `ZMod 2` gives a locally constant parity function.
The component index vanishes whenever the point has norm larger than
the norm of every point of that component. Compactness of the entire
original finite circle family gives one positive exterior radius, beyond
which the index and parity are both zero. Empty links are included.
These statements are proved from the actual circle maps, without assuming
a region decomposition, planar graph, or checkerboard coloring.

[`SmoothLinkFraming.lean`](../../ExoticS4/Lib/Movie/SmoothLinkFraming.lean)
selects the same positive reparametrizations and ambient motion already used
to construct the regular projection. It retains the full original normal
equation through that motion. The equation vanishes on the actual link,
is locally smooth there, and has surjective normal differential.
The spatial tangent lies in its one-dimensional kernel and projects to
the nonzero positive blue velocity. Hence the vertical vector has nonzero
normal coordinate everywhere. This coordinate is continuous around every
original component; its normalized phase defines an integer degree.
The correction is the negative of that degree, since the coordinate of
the reference vector in the original frame uses the inverse rotation
from the original vector frame relative to the reference.

The actual blackboard vector is the positive quarter-turn of the projected
tangent, lifted with height zero. The proof removes the discontinuity of
the principal argument from the blue velocity: angular derivatives agree
at any two lifts of a circle point, and the exponential quotient gives
continuity. The normal coordinate stays nonzero along the straight
interpolation from the vertical vector to the in-plane blackboard vector.
The two phase maps are therefore homotopic and have equal degree.
`framingCorrection_eq_blackboardDegree` gives the correction using the
actual in-plane blackboard normal. The vertical phase is also homotopic
to the monomial with its computed integer exponent and its original
initial direction. Multiplication by the inverse degree-n rotation
increases the computed vector-framing correction by n. This is a
classification of the indicated normal-coordinate loop, not an ambient
isotopy theorem for arbitrary full defining germs.

## Exact remaining construction

The parity function still needs its local jump of one across every regular
arc, including the comparison at the fixed angular basepoints. One must
then cut the actual projection into finitely many planar pieces, identify
their cyclic checkerboard endpoint orders, construct the global expression
in the existing `Gl2.Tangle.Diagram`, and match every crossing leaf with
its actual physical crossing and #2161's mirrored sign. Merely decorating
an arbitrary expression with these numbers would not prove realization.

The correction above is relative to the actual blackboard normal. Its
comparison with self-writhe as an absolute framing number, and F's
normal-push-off intersection calculation for a framed cobordism, remain.
No quantum grading equality is deduced from an unproved linking-number
formula. In particular there is no `SphericalLinkRealization` or
`LocalTemplates` instance, no movie coverage or completeness, no
`SignedSphericalMovies`, and none of the four
`ArcSphericalPresentationLaws`. Matching rounding, coherent multisplit
and the final Laurent arc-input assembly therefore remain steps 2–4.

## Paper check

F 1276–1282 uses the mirrored signed movie convention and the quantum
normalization by minus writhe. The opposite signs between the degree of
the reference vector in normal coordinates and the vector-framing
correction are checked above. The self-writhe identification, push-off
intersection calculation, and positive-curl quantum shift have not been
proved here. F 1294–1306 further requires the actual cup/cap snake and
rounded-ball comparison in the same signed convention, followed by
substitution and transport of every labelled input ball. No statement in
this PR substitutes for these laws. PI-013 records the new partial framing
comparison; PI-013 and PI-015 remain open. No new discrepancy or admission
is asserted.

## Validation

Both new modules pass individual Lean checks. The full local
`nice -n 10 lake build` passed (35,821 jobs), and
`nice -n 10 lake lint` passed, regenerating `ExoticS4/CILint.lean` immediately
before each. All 44 new declarations were individually checked with
`#print axioms`: only `propext`, `Classical.choice`, and `Quot.sound`, with
no `sorryAx`. The Lean files have 141 and 369 lines. Filename checks
against main, paper-issue ID uniqueness after merging main, protected-file
comparisons and `git diff --check` passed. No new `sorry`, `axiom`, or
`native_decide`; no change to `Main.lean` or `PLAN.md`.
No GitHub comments. Shared package tree only, one Lake process at a time.

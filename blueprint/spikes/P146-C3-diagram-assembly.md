# C3 fixed radial collars and regular-square pieces

Worker `p146-c3-diagram-assembly`, PR
[#2248](https://github.com/kim-em/exotic-s4/pull/2248), continuing merged
[#2241](https://github.com/kim-em/exotic-s4/pull/2241).
The independent saddle-prefoam construction in #2240 is excluded.
The C3 route audit in open #2122 was read directly from its branch;
`blueprint/spikes/P80-C3-route-audit.md` is absent from current main.

## Proved

[SquareCollarCoefficient.lean](../../ExoticS4/Lib/Movie/SquareCollarCoefficient.lean)
defines f(t) = t smoothTransition(4t−1). It vanishes for t ≤ 1/4 and
is exactly t for t ≥ 1/2. The complementary pair f(t), f(1−t)
determines t on the whole closed unit interval and never vanishes
simultaneously. The derivative is at least one for t ≥ 1/2.

[SquareCollaredSmoothing.lean](../../ExoticS4/Lib/Movie/SquareCollaredSmoothing.lean)
uses these coefficients on the two original adjacent port directions.
Both original planar pairings are retained. Each arc is smooth and regular,
and the two entire closed intervals are disjoint and closed embedded
together. They lie in the original square, strictly inside away from the
ports. On t ≤ 1/4 the arc equals a + δ(1−t)v; on t ≥ 3/4 it equals
a + δt w. Thus each endpoint has an entire fixed radial collar, with a
smooth radial continuation beyond the port. This replaces the quadratic
curves of #2241; it does not infer smooth gluing from first derivatives.

[SmoothCollaredCrossing.lean](../../ExoticS4/Lib/Movie/SmoothCollaredCrossing.lean)
transports the whole construction through the original crossing coordinates.
The two whole physical intervals are closed embedded in the same square
and regular at every point, including all four ports. The same marked
endpoint equivalence retains every original physical port separately.
Both whole radial collars coincide with the original physical radial
branches. The incoming and outgoing checkerboard attachments are exactly
the original exterior intervals selected in #2241, for both smoothings.
The original coefficient objects, signed crossing leaves and mirrored
signs are reused without changing their definitions.

[SmoothRegularPiece.lean](../../ExoticS4/Lib/Movie/SmoothRegularPiece.lean)
constructs the whole regular diameter using its original angular
parameter, including its smooth continuation. It is closed embedded and
regular, covers exactly the original link trace in its square, and
retains its two original physical ports. Actual winding parity determines
its checkerboard direction and agrees with the exterior at attachments.
The one-arc object gives a flat Diagram leaf with zero crossings.

[SmoothRegularExterior.lean](../../ExoticS4/Lib/Movie/SmoothRegularExterior.lean)
proves the original blue endpoint incidence: an exterior interval starts
at a regular right port and ends at a regular left port. A small positive
angular increment at the opposite port would enter the square, contradicting
the proved exterior avoidance. The inverse of the existing blue port
bijection selects each actual exterior interval. The checkerboard incidence
is then proved for both ports, as exact equalities in the original port
subtype. The full regular interval has precisely these exterior attachments.

All hypotheses on squares, source points and shared ports are the original
geometric identifications and are consumed. No replacement geometric
existence hypothesis, structure field or external admission is introduced.

## Remaining construction

**Step 1 is not complete.** No global Diagram is supplied. The remaining
finite construction must choose the local pieces from the same disjoint
square family, tensor their actual leaves, identify every outgoing and
incoming local label with the opposite original exterior end, and form the
resulting permutation and closure. Local incidence is proved here, but
the aggregate bijections and their compatibility with the finite tensor
boundary types have not been constructed. An arbitrary permutation would
not prove that this is the actual planar diagram.

The global crossing-leaf bijection must then preserve the original
mirrored over/under component assignments. The component normal-framing
comparison and the total-writhe quantum normalization must be proved for
that same expression. The new fixed collars provide smooth radial local
joins; they do not by themselves provide a parametrization or framed
realization of the entire closed diagram. These are the precise remaining
obligations; no missing global conclusion is added as an assumption.

No SphericalLinkRealization, geometric LocalTemplates,
SphericalMovieGeometry, SignedSphericalMovies or ArcSphericalPresentationLaws
instance is supplied. Thus step 2's actual movies, signed relations, empty
diagram, radial identity, composition and filling-isotopy laws remain.
Step 3's matching rounding and coherent multisplit at arity at least two
remain, followed by the existing constructor
nonempty_derivedGluingTheory_of_exists_laurentArcInputs.
exists_derivedGluingTheory is still sorry, unchanged. Main.lean, PLAN.md,
ExoticS4.lean, dependencies and upstream Lean/Lake are unchanged.

## Paper check

No new discrepancy was established at F 1189–1195 or 1272–1283. Fixed
collars and the finite global realization are construction obligations.
Existing PI-013/PI-015 remain, including the total-writhe convention at
F 1276–1279. Nothing here supplies the normal push-off intersection formula.

F 1297–1298 was not reached. No bend comparison is assumed or stated in
Lean. Continuation at that passage would require equality up to chain
homotopy of the independently calibrated bend maps on the same matching
Hom complex, with identical endpoint and grading identifications. Opposite
closures require the signed sweep-around comparison and Koszul signs.
The snake identities alone do not compare those maps: simultaneous
negation of unit and counit preserves both snakes and negates the bend.
The signed Lee comparison at F 1302–1306 remains too. These are already
recorded paper issues; this PR adds no new cited statement or admission.

## Validation

The inherited baseline passed full local lake build (36,093 jobs) and
lake lint, with ExoticS4/CILint.lean regenerated immediately before each.
After the final Lean edit and integration of main through 76dba0bbe9,
ExoticS4/CILint.lean was regenerated immediately before the final full
nice -n 10 lake build (36,121 jobs), which passed without warnings, and
again immediately before the final full nice -n 10 lake lint, which passed.
All five new modules occur in the generated imports. All 74 new named
definitions and theorems were checked with #print axioms: only propext,
Classical.choice and Quot.sound occur; none uses sorryAx. Protected-file
comparisons, unique paper-issue identifiers and git diff --check pass.
Only shared prepared packages are used, within the prescribed disk,
available-memory and load limits. Builds ran sequentially. The final
axiom audit briefly overlapped the end of lint because its monitor had
not yet reported completion; both commands exited successfully. New filenames were checked against main and all 83 other open
PR heads. No GitHub comments. Only this worktree's build output is removed
after the final push.

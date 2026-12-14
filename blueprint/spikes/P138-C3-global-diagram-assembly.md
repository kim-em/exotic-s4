# C3 attachment colours and global diagram assembly

Worker `p138-c3-global-diagram-assembly`, PR
[#2228](https://github.com/kim-em/exotic-s4/pull/2228), continuing now-merged
[#2218](https://github.com/kim-em/exotic-s4/pull/2218) from `2153419e7`.
The ordered route is the literal C3 route of
[#2122](https://github.com/kim-em/exotic-s4/pull/2122).
Worker p139 owns disk-foam movies; the new modules here are in `Lib/Movie`.

## Proved attachment comparisons

[SmoothExteriorNormalExtension.lean](../../ExoticS4/Lib/Movie/SmoothExteriorNormalExtension.lean)
extends the actual planar normal neighbourhood across both attachments of each
closed exterior arc. The neighbourhood is open; compactness gives one uniform
rectangle with a positive extension of the original angular interval at both
ends. Every nonzero normal displacement in that rectangle avoids the entire
projected link. Both winding colours remain constant throughout the extension
and equal the original whole-exterior colours, even though their radii were
chosen independently. A common point compares those radii.

[SmoothNormalCoordinates.lean](../../ExoticS4/Lib/Movie/SmoothNormalCoordinates.lean)
constructs the inverse of the actual normal displacement near a regular source
point. Its normal-coordinate differential satisfies
`det(v, w) = normalCoordinateDerivative(w) * det(v, Jv)` for the original
positive blue velocity `v`. The second determinant is strictly positive.
Consequently a positively transverse curve has positive normal coordinate at
all sufficiently small positive times. The source-motion comparison retains
the original component and works for any angular lift.

[SmoothExteriorAttachment.lean](../../ExoticS4/Lib/Movie/SmoothExteriorAttachment.lean)
uses those inverse coordinates and the extended normal colours to prove that
every positively transverse smooth curve through an actual exterior point,
including either attachment, enters the region with the original exterior
left colour. The comparison constructs the same actual complement point;
there is no equality inferred merely from two uses of the name winding parity.

[SquareSectorCurves.lean](../../ExoticS4/Lib/Movie/SquareSectorCurves.lean)
constructs explicit curves from each square port into the blue-left sector.
An incoming blue arrow selects the following clockwise sector, and an outgoing
blue arrow selects the preceding sector. Their transverse determinant is one.

[SmoothCrossingAttachment.lean](../../ExoticS4/Lib/Movie/SmoothCrossingAttachment.lean)
transports those curves through the actual positive-Jacobian crossing
parametrization. The original source motion supplies exactly the same positive
blue velocity. Both whole-exterior side colours equal the appropriate actual
clockwise sector colours at every selected crossing attachment. Existing
alternation comes from the same disjoint selected vertex squares.

The marked `DiagramBoundary (Fin 2)` outgoing and incoming slots give the
corresponding equations for `checkerboardForward`. Positive motion cannot enter
a vertex-square interior at the initial exterior end; negative motion cannot
enter it at the final exterior end. Thus the original blue incoming indicator
is exactly the final-end indicator. The final two theorems identify the actual
`checkerboardExteriorPortEquiv`: marked crossing outgoing slots attach to
exterior incoming ends, and marked crossing incoming slots attach to exterior
outgoing ends, preserving the same physical port as an equality of the original
port subtype.

[SmoothArcSectorColors.lean](../../ExoticS4/Lib/Movie/SmoothArcSectorColors.lean)
and [SmoothRegularAttachment.lean](../../ExoticS4/Lib/Movie/SmoothRegularAttachment.lean)
prove the two-port regular-square comparison. The full regular square has
positive Jacobian. Its upper and lower rectangles map into the full-link
complement with constant actual winding colours. Their difference is the
original blue winding jump. At either regular port, upper equals the exterior
left colour and lower equals its right colour. This includes the regular
vertices used on crossingless components.

## Remaining construction

Attachment-colour compatibility is proved. The next required construction is
the global planar exterior `Web` with its exact marked boundary incidence, the
actual oriented crossing smoothings and the existing global `Diagram`. Its
crossing leaves must be bijective with the original physical crossings, with
the mirrored sign and original over/under sheets. The local colour and port
comparisons above do not by themselves provide this planar assembly. No
arbitrary permutation is asserted to be its geometric realization.

No `SphericalLinkRealization`, geometric `LocalTemplates`,
`SphericalMovieGeometry`, `SignedSphericalMovies` or
`ArcSphericalPresentationLaws` instance is constructed. The empty diagram,
radial identity, composition up to chain homotopy and actual filling-isotopy
comparison, including inner-collar twists, remain. Matching rounding,
coherent multisplit at arity at least two and assembly through
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs` remain.
`exists_derivedGluingTheory` is still sorry, unchanged.

The auxiliary hypotheses are the original geometric square/source/attachment
identifications, not additional existence assumptions. Every new hypothesis is
consumed. No new structure field, sorry, axiom, native evaluation, cited
statement, differential-topology admission or dependency change is introduced.
`Main.lean`, `PLAN.md` and `ExoticS4.lean` remain unchanged.

## Paper check

No new discrepancy was found at F 1189–1195 or 1272–1275. The independent
`/home/kim/spc4-work/decisions/ref-f-framing-check.md` was read. Existing PI-013
and PI-015 remain: F 1276–1279 needs total writhe, including mixed-component
crossings. F 1297–1298 needs equality of the two independently normalized bend
chain maps on the same matching Hom complex, up to chain homotopy, after the
same endpoint/quantum/homological identifications. A left/right closure change
requires the calibrated signed sweep-around comparison and the graded Koszul
signs. Simultaneous negation of unit and counit preserves both snake equations
and changes the bend sign; therefore the snake equations alone do not prove
this comparison. The present work does not reach it or assume it. The signed
Lee specialization comparison at F 1302–1306 remains as well. No new paper
issue is established and no cited input is used to bypass these existing gaps.

## Validation

After the final Lean edits and integration of main through `783054c575`,
`python3 scripts/generate-lint-imports.py` ran immediately before full local
`nice -n 10 lake build` (36,067 jobs), which passed without warnings, and again
immediately before full local `nice -n 10 lake lint`, which passed. All seven
modules occur in the generated lint imports. The inherited branch also passed
full build and lint before the claim was opened.

All 66 named new declarations were audited individually with `#print axioms`:
only `propext`, `Classical.choice` and `Quot.sound` occur; none uses `sorryAx`.
The new Lean files have 183, 109, 85, 94, 438, 160 and 176 lines. Protected-file
comparisons against main, paper-issue ID uniqueness, generated import inclusion
and `git diff --check` passed. Filenames were checked against main, available
origin branch histories, current open PR files and the complete fork #2065
head. No source filename collision was found.

Shared packages only; sequential Lake processes within the disk, available-memory
and load limits. No dependency was compiled from source. No GitHub comments.
Only this worktree's build output is removed after the final push.

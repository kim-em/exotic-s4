# C3 physical cyclic orders and exterior checkerboard orientation

Worker `p134-c3-cyclic-orders-diagram`, PR
[#2218](https://github.com/kim-em/exotic-s4/pull/2218), continuing now-merged
[#2196](https://github.com/kim-em/exotic-s4/pull/2196). This is partial progress
on literal C3 step 1 in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), within
[#2146](https://github.com/kim-em/exotic-s4/pull/2146)'s consumer scope.
Worker p135 owns the independent disk-foam continuation. Main through
`92672b6da`, including p132's elementary foam presentations, is integrated
unchanged.

## Proved

[PlanarJacobian.lean](../../ExoticS4/Lib/Movie/PlanarJacobian.lean) proves the
oriented-area formula for planar differentials. The Jacobian is nonzero
for a smooth local diffeomorphism. On a closed square in its coordinate
domain, its sign is constant, including the boundary.

[SmoothCrossingOrientation.lean](../../ExoticS4/Lib/Movie/SmoothCrossingOrientation.lean)
identifies the Jacobian at the actual crossing with the determinant of its
positive over and under tangents. This determines the orientation throughout
the existing selected square. Reflecting the second coordinate exactly
when that determinant is negative gives a smooth parametrization with
strictly positive Jacobian. It preserves the physical square and its
entire boundary as sets; no shrinking or further geometric hypothesis
is supplied.

[SquareBoundaryOrientation.lean](../../ExoticS4/Lib/Movie/SquareBoundaryOrientation.lean)
parametrizes all four square sides through their ports. They cover the
whole boundary and join cyclically at their corners. The outward vector
followed by the clockwise tangent has determinant minus one.

[SmoothCrossingBoundary.lean](../../ExoticS4/Lib/Movie/SmoothCrossingBoundary.lean)
transports these sides to the actual plane. Their derivative is the actual
side derivative, and its area with the transported outward vector is
strictly negative. This is the clockwise convention of `DiagramBoundary`,
not induced manifold boundary orientation. The sides cover the original
physical frontier and join at their original physical corners. Their four
midpoints are distinct and are precisely the intersections of the full
projected link with that frontier. The physical slot-to-port permutation
is identity for positive crossing determinant and `[0,3,2,1]` for negative
determinant. Following-sector indices are identity or `[3,2,1,0]`,
respectively. The corrected sector maps lie in the actual whole-link
complement, use the same physical parametrization and have the actual
winding colors. These colors alternate in physical clockwise order.

[SmoothCrossingMarkedBoundary.lean](../../ExoticS4/Lib/Movie/SmoothCrossingMarkedBoundary.lean)
chooses the marked start using these actual colors. Shaded means parity
one, and checkerboard orientation keeps the shaded region on its left.
The marked following sectors have parity zero at even slots and one at
odd slots. `actualCrossingBoundary` is the existing
`DiagramBoundary (Fin 2)`: even outgoing slots have shaded preceding
sectors, and odd incoming slots have shaded following sectors. The blue
arrows are separate. Their explicit original source parameters have
positive-time motion entering the square exactly at the bottom under
and left over ports. This proves the geometric meaning of the record's
`blueIn` field, as well as balance and distinct physical attachments.
The finite four-slot calculations use kernel `decide`, not an evaluator
outside the kernel.

[SmoothExteriorCheckerboard.lean](../../ExoticS4/Lib/Movie/SmoothExteriorCheckerboard.lean)
constructs the actual planar normal displacement using each original
angular tangent and its left normal. It is a local diffeomorphism along
the zero section. Compactness and the proved embedding of the closed
exterior arc give one injective neighborhood of the whole zero section.
The full source is compact: exclude the projection of the complement
of the associated open source neighborhood, then take a uniform positive
normal radius. This proves that every nonzero sufficiently small normal
displacement of the whole closed exterior interval avoids every component
of the actual link. No tubular-neighborhood assumption is added.

Each entire side is connected, so its actual winding parity is constant,
including over both attachments. At the initial attachment the existing
regular-arc jump identifies these same normal vectors and proves
`leftParity = rightParity + 1`. The two colors are independent of the
proved radius used to compute them. They orient each actual exterior
arc with shaded region on its left. `checkerboardExteriorPortEquiv`
reorients the original exterior-end bijection accordingly, retaining
every physical port exactly once. Crossingless components and empty
links remain in the original finite exterior construction.

## Exact continuation and limits

The first missing comparison identifies the exterior whole-arc normal
side colors at each attachment with the appropriate marked square-sector
colors. Both color systems are now actual winding parity, but equality
has not been asserted merely from that description. A proof must compare
normal points through a neighborhood of the same regular physical port,
including the inward branch of its square. The current uniform normal
radius is proved over the closed exterior interval; an extension across
its endpoints and the corresponding local sector comparison remain.
The same comparison is needed for the regular two-port vertex squares.
This is an implementation gap, not a new hypothesis of the paper.

Then construct the flat exterior `Web`, the oriented smoothing at each
actual crossing and the global existing `Gl2.Tangle.Diagram`, with its
physical crossing-leaf bijection and mirrored sheet/sign identification.
A permutation expression without those comparisons is not a global
realization. No such expression, `SphericalLinkRealization`, geometric
`LocalTemplates`, `SphericalMovieGeometry`, `SignedSphericalMovies` or
four-field `ArcSphericalPresentationLaws` is constructed here.

Movie coverage/completeness, signed presentation laws, matching rounding,
coherent multi-input split-ball presentations and assembly through
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs` remain.
`exists_derivedGluingTheory` is still sorry. No new sorry, axiom,
`native_decide`, cited statement, admission, structure field or substitute
geometric hypothesis is added. Main.lean, PLAN.md, ExoticS4.lean and
dependency pins are unchanged. No other worker's Lean file is edited.

## Paper check

No new discrepancy is found at F 1189–1195 or 1272–1275. The signs used
here concern the physical crossing coordinate orientation, before the
already constructed mirrored crossing sign; they do not supply a
mirrored algebraic crossing leaf.

The independent report
`/home/kim/spc4-work/decisions/ref-f-framing-check.md` was read. Existing
PI-013 and PI-015 remain unchanged: F 1276–1279 requires total writhe,
including mixed-component crossings. F 1297–1298's snake identities
alone do not compare independently normalized bends. Simultaneously
negating unit and counit preserves both snake identities and negates the
bend. The needed left/right closure comparison is a calibrated signed
sweep-around comparison, with the appropriate graded Koszul signs;
the same-side comparisons need calibrated movie functoriality. This
work does not reach that comparison or assume it. The signed Lee
comparison at F 1302–1306 also remains. No new paper-issue row or cited
input is introduced to bypass these existing qualifications/gaps.

## Validation

After the final Lean edits and integration, `python3 scripts/generate-lint-imports.py`
ran immediately before full local `nice -n 10 lake build` (36,019 jobs),
which passed without warnings, and again immediately before full local
`nice -n 10 lake lint`, which passed. All six new modules occur in the
generated lint imports. The baseline full build also passed.

All 105 named new definitions and theorems were checked individually with
`#print axioms`: only `propext`, `Classical.choice` and `Quot.sound` occur;
none depends on `sorryAx`. All six new Lean files have fewer than 1,000
lines (the largest has 398). Protected-file byte comparisons, generated
import inclusion, local note links, unique paper-issue IDs and
`git diff --check` passed.

Candidate filenames were checked against main, 1,473 then 1,481 available
origin branch snapshots, and every open PR's file list, including fork
PRs. No collision with another PR was found. Shared packages only;
sequential Lake processes within disk, memory and load limits. No
dependency was compiled from source. No GitHub comments. Only this
worktree's build output is removed after the final push.

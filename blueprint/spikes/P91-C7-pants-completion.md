# C7 exterior pants, cuff classes and rounding

Worker `p91-c7-pants-complete`, continuing
[#2126](https://github.com/kim-em/exotic-s4/pull/2126) at `b2de3c7a4`.
The explicitly requested base is `codex-p83-c7-meridian-pants-construction`.
[#2137](https://github.com/kim-em/exotic-s4/pull/2137) stays **draft**,
with auto-merge disabled. #2126 must merge first. No GitHub comments.

This is partial completion of audit step 2: the exact boundary covering,
intersection equations and actual cuff/leg words are proved. The standard
pants parametrizations with positive boundary orientations and compatible
smooth rounding remain unconstructed. All inherited names remain stable.
The independent handlebody realization in
[#2134](https://github.com/kim-em/exotic-s4/pull/2134) is excluded.

## Boundary covering and intersections

[RectangularCircle.lean](../../ExoticS4/Lib/Topology/RectangularCircle.lean)
now proves that its affine coordinates exhaust the square perimeter,
including all corners, and specifies the corner used for based loops.
[KnotBarAnnulusInverse.lean](../../ExoticS4/Paper/Manifold/KnotBarAnnulusInverse.lean)
inverts every strip on either incident original triangle. If the third
coordinate is `ρ ≤ 1/16`, the inverse longitudinal parameter is
`(3/4 − x_i)/(1/2 + ρ)` and the normal parameter is `(1 ± 16ρ)/2`.
The proof uses the actual three barycentric coordinates summing to one.

[KnotBarExteriorDecomposition.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorDecomposition.lean)
proves that the smaller central double-hexagon regions and closed meridian
annuli cover the entire actual frontier. It retains all cap sides, vertical
face-disk sectors and corners. This is the smaller covering left open by
P83, rather than just the earlier covering by larger triangle pieces.

[KnotBarExteriorIntersections.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorIntersections.lean)
proves that an annulus point is in a given central region exactly when its
edge is incident and its normal parameter is that triangle's specified
annulus endpoint. Consequently each incident intersection is exactly its
whole original leg circle, and every nonincident intersection is empty.
Together with P83's pairwise disjointness, these are all closed-piece
covering and intersection equations.

## Actual based cuffs and legs

[KnotBarExteriorMeridianPaths.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorMeridianPaths.lean)
constructs the four-sided meridian as actual paths on the frontier. Its
image is precisely the whole previously embedded meridian circle. The
first half follows the first face-disk side and lower cap edge; the second
follows the upper cap edge and second face-disk side. Both run from the
upper first corner to the lower second corner.

[KnotBarExteriorCuffWords.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorCuffWords.lean)
gives explicit north- and south-cap tails. Each completed half-meridian
lies in its corresponding actual one-face core, whose contractibility was
proved in #2120. It is therefore based-homotopic to the original face
crossing. Cancelling the common south-cap tail proves
`basedExteriorMeridian_eq_difference` in the compact exterior itself.
`basedExteriorMeridian_word` then gives exactly
`exteriorPrismFreeBasis n (cuffWord e)`, namely `x_i x_j⁻¹`.
`c7_exterior_cuff_word` supplies conjugacy for any other tail to the same
actual corner, with the conjugating loop explicitly comparing the tails.
The reference face is trivial by the inherited whole-path cancellation
`exteriorPrismVertexLoop_zero`; no face-zero wall circle is declared trivial.

[KnotBarMeridianAnnulusHomotopy.lean](../../ExoticS4/Paper/Manifold/KnotBarMeridianAnnulusHomotopy.lean)
lifts this exact four-sided loop to the original rectangular parameter
circle, proves surjectivity there, and constructs the actual level
homotopy across each annulus. Naturality retains the moving basepoint.
[KnotBarExteriorLegWords.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorLegWords.lean)
constructs the resulting cap-and-trace tails and proves the exact word on
every annulus level, hence on both whole leg circles. The leg loops stay
in the correct central region and exhaust its already embedded leg circle.

Reversing these actual loops by `cuffSide` gives `legWord`; actual
face-difference paths realize the existing `legTail` conjugators. The
resulting actual loops have `basedLegWord` and satisfy
`basedExteriorTriangleLeg_relation` in the compact exterior. This proves
the signed based equations. It does **not** prove that these parametrizations
are the positive boundary parametrizations of standard pants charts, nor
that the peripheral product is nullhomotopic inside the central region.

## Remaining constructions and paper check

The closed-piece equations do not identify each central region with the
chosen `StandardMarking.compactPants`. The required next construction is
an explicit homeomorphism from its double hexagon and three vertical
sectors to that standard planar compact surface, matching all three leg
maps and the signs of the positive boundary directions. The labels
`edgeLinkSide` and `cuffSide` have distinct definitions; their orientation
comparison is not supplied merely by either incidence bijection.

The inherited `originalSphereHomeomorph` and `closedFaceDiskHomeomorph`
are topological maps. No compatible smooth atlas for the actual exterior,
regular-level rounding of the seams, ambient smoothness of its cuff
annuli, or smooth standard pants coordinates is proved here. A transported
smooth structure or an abstract free-group isomorphism would not discharge
those requirements. No unproved smoothing theorem is added. Thus neither
the rounded `exists_c7_face_prism_exterior` nor a `BarPantsDecomposition`
is claimed, and Detection's assembly is unchanged.

X 1489–1496 checks out for the exterior convention, edge incidence and
ordered difference words up to conjugation and inversion. X 1512–1522 is
the separate marking prescription; no new claim about its smooth
realization is made. PI-040 is updated with the proved geometric homotopies
and remains IMPLICIT for the positive pants charts and marked smooth
identification. No new paper error was found. Framed surgery ribbons and
PI-042 remain outside this task.

No new sorry, axiom, native_decide, cited statement, structure field or
unused mathematical hypothesis. Main.lean, PLAN.md, Detection.lean,
ExoticS4.lean and dependency files are unchanged. The inherited standard
relative-Heegaard and stabilization admissions and Detection's joint
existence admission remain unchanged. The new named declarations are
checked individually for absence of sorryAx.

## Validation

Baseline full local `nice -n 10 lake build` passed (35,439 jobs), and
baseline full local `nice -n 10 lake lint` passed. CILint was regenerated
immediately before each. Final full local `nice -n 10 lake build` passed (35,453 jobs), without
warnings, and final full local `nice -n 10 lake lint` passed for
ExoticS4.CILint. CILint was regenerated immediately before each final
command and imports all seven new modules. The individual kernel-axiom
audit checks all 57 new public named declarations: only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`. All new Lean
modules have fewer than 1,000 lines, note links resolve, paper-issue IDs
are unique, and `git diff --check` passes. Worktree build output is removed
after the final push. Prepared shared packages only; one Lake process at
a time within the prescribed disk, memory and load limits. The lean skill
named in the shared brief is not installed; the pinned toolchain and
repository checks are used. All new filenames were checked against main
and the open C7 drafts before creating them.

# P108: two-wall orientations and the unfinished nonreference cuffs

Worker `p108-c7-planar-cuffs`; draft
[#2156](https://github.com/kim-em/exotic-s4/pull/2156), based on
[#2152](https://github.com/kim-em/exotic-s4/pull/2152) at `968f0d174`.
Keep draft and auto-merge disabled. The prerequisite drafts must land first.

**Incomplete.** No simultaneous nonreference embedded cuff system or
complementary smooth pants is constructed. #2149's source-pants and
solid cuff-class hypotheses remain; audit items 6–7 are conditional.
There is no final unconditional landing set to certify.

## Proved obstruction

[PlanarHandlebodyWallPairOrientations.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallPairOrientations.lean)
proves the following statements on the actual `PlanarHandlebody.Solid g`,
without any Heegaard or decision-12 admission:

- `exists_cutTotalExponent` constructs an integral homomorphism of its
  based fundamental group taking every original disk-dual generator to one.
- `wallPair_no_relation` rules out the pants peripheral relation for two
  equally oriented disk-dual wall classes and any two-generator difference
  class. Every factor may be conjugated independently, and the difference
  class may be inverted. Both common wall orientations are treated.
- `wallPair_no_peripheral_images` applies this to every homomorphism from
  the fundamental group of the thrice-punctured sphere. Thus no actual
  pants map can induce those three peripheral conjugacy classes.
- `wallLevelPair_no_relation` applies the same obstruction at arbitrary
  transverse wall levels, with the actual moving basing paths from #2152.

The homomorphism sends the first two peripheral classes to the same integer
`1` or `-1`, and the difference class to zero. Their sum is therefore `2`
or `-2`, whereas a pants peripheral relation has sum zero. Arbitrary basing
paths cannot change this calculation. All four declarations have kernel
axioms exactly `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.

## Consequence for the proposed upper-face construction

A planar pair of pants surrounding two holes has its two inner peripheries
in the same angular orientation. A candidate with these peripheries
identified with the corresponding equally oriented wall loops cannot have a
two-generator difference class as its remaining periphery. The new theorem
proves this precise obstruction to any such peripheral assignment. It does
not prove a Jordan-curve or winding-number theorem for arbitrary curves in
the upper face, and it does not rule out curves using several boundary
regions. Inverting the whole outer curve or changing its basing path does
not resolve the displayed obstruction.

An admissible construction must change the geometric placement of the
connecting arcs so the relevant wall contributions have opposite signs.
The existing angular product loops do have the difference class, but return
to their common basepoint between factors. They are not the required
embedded circles. The checked decision-12 theorem transfers a supplied
source pants system; it does not supply this missing source geometry.

The exact stopping point remains the first nonreference smooth cuff annulus
in a simultaneous compatible system on the original smooth boundary,
followed by disjointness, actual difference classes, complementary smooth
pants, coverage, incidence and the exact leg equations of
`SurfacePantsComplement`. No existence hypothesis, new structure field,
sorry or cited statement has been inserted for these constructions.

The full bar splitting is still a separate explicit input. At checked tip
`811af135e`, [#2154](https://github.com/kim-em/exotic-s4/pull/2154) is an audit:
it adds no constructor to #2148. Surgery ribbons are unnecessary.

## Current selective landing set

[P106](P106-C7-planar-pants.md) contains the updated table: its previous
38-file set plus `PlanarHandlebodyWallPairOrientations.lean`, hence **39
files for the conditional assembly, wall classes and this obstruction**,
relative to main `7d3b8c402e998f73b7de3fb04857212bcb22f305`.
This is an import audit, not an independently built reduced cherry-pick.
The final minimum for an unconditional C7 construction remains unknown.

A recursive import audit from `DetectionPlanarPants` and the new module
visits 1,198 project modules. There are 40 raw byte differences against that
main: the 39 listed source versions and the inherited older
`ExoticS4/Lib/Gl2/Blanchet/WebBoundary.lean`, which lacks main's added
`BicoloredWeb.reverse` abbreviation. That older version is not a required
C7 change and must not be landed over main. Retain main's version. The
previous P106 table likewise excluded this unrelated inherited divergence.
All 24 bypassed exterior modules listed in P106, and the optional
`KnotBarSolidSphereComparison`, remain absent from these recursive imports.
No source from #2148 or #2154 is added to this route.

## Verification and paper check

Main.lean, PLAN.md, Detection.lean, and External/DiffTopKnotBar.lean are
unchanged from #2152; this includes the approved decision-12 statement and
docstring. The three inherited standard differential-topology admissions
and Detection's joint-existence admission remain. No new sorry, axiom,
native_decide, admission, dependency change or upstream Lean/Lake patch.
The new module has 83 lines. Its filename and this note were checked against
main and 50 remote C7 branches before creation.

Paper check: no false assertion or new paper gap established at X
1489–1496 or 1512–1522. The paper specifies difference words up to inversion;
the failed same-orientation upper-face prescription is a proposed
formalization shortcut, not an assertion made there. The existing PI-040
formalization obligation remains open. No surgery-ribbon obligation is added.

After the final Lean edit, `python3 scripts/generate-lint-imports.py` ran
immediately before the final full local `nice -n 10 lake build`
(35,481 jobs), which passed without warnings, and again immediately before
full local `nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. The
new module is in the generated imports. Baseline full build and lint also
passed. Focused elaboration, the four-declaration kernel axiom audit, note
links, unique paper-issue IDs, the exact 39-file table, all 24 exclusions,
protected-file byte comparisons and `git diff --check` passed. Shared
packages only, one Lake process at a time within disk, memory and load
limits. This worktree's build output is removed after the final push.

# C7 continuous cuff classes and embedded helical circles

Worker `p136-c7-cuff-classes-pants`, draft
[#2220](https://github.com/kim-em/exotic-s4/pull/2220), stacked on
[#2204](https://github.com/kim-em/exotic-s4/pull/2204) at `6f11d95a9`.
Target main; keep draft and auto-merge disabled. The prerequisite stack must
merge first. Bar splitting is separate work by p133.

**Incomplete.** All full continuous helical circles are now closed embedded.
The complete original reference-edge cuff words are proved, up to inversion,
in the checked Hamiltonian basis. For nonreference edges the actual access
loop remains in the exact class formula. Smooth annuli and complementary
pants remain unconstructed. No source input of #2149 is discharged and
items 6–7 remain conditional. There is no unconditional `ReducedDetectionPin`.

## Full continuous class calculation

[PlanarHandlebodyJunctionWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyJunctionWords.lean)
separates every actual full junction helix into its clockwise angular turn
and its vertical displacement, relative to both endpoints. The reference
angular path is constant. A simultaneous rotation and vertical homotopy
compares the complete turn at an arbitrary lower junction angle with the
original wall circle. Its explicitly constructed solid tail gives exactly
the positive disk-dual generator. The change-of-tail formula retains the
conjugation by the two actual access paths.

[PlanarHandlebodyHelicalLoopClasses.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyHelicalLoopClasses.lean)
uses the actual cap deformation, including both vertical endpoint paths.
Let `p` be the entire lower cap path and `T_L`, `T_R` the clockwise
angular turns at its two endpoints. The full four-segment continuous loop
has class

```text
[T_L] · [p] · [T_R]⁻¹ · [p]⁻¹
```

in the actual solid fundamental groupoid. No connecting path is discarded.
Choose the cuff tail as the right disk-dual tail followed by `p⁻¹`.
For a nonreference left endpoint `i` and right endpoint `j`, this gives

```text
[cuff] = c x_i c⁻¹ x_j⁻¹,
c = [cuff tail · (left disk-dual tail)⁻¹].
```

Here `c` is the class of an explicitly defined continuous loop in the
actual solid. Its word in the fixed free basis is not computed. The desired
conjugacy with `x_i x_j⁻¹` therefore remains unproved; no nullhomotopy of `c`
is assumed, and no such nullhomotopy is asserted necessary.

At the outer wall `T_L` is constant, so the **whole** based reference cuff
has exactly class `x_j⁻¹`. This includes both cap paths and both tails, not
merely the vanishing of the outer segment's angular displacement.
The circle tail is defined at parameter `1`. Standard angular traversal of
the circle map recovers exactly the original four-segment based loop.
The Hamiltonian wall bijection identifies its ordered endpoint difference
with the original `Pants.cuffWord e`, allowing inversion. Every original
edge incident to face zero is proved to have its left endpoint on the outer
wall. Thus `drawingHelicalCircle_cuffWord_of_reference` proves the complete
reference-edge word in `hamiltonianFreeBasis` for every genus `27+n`.

## Complete continuous embeddings and required smoothness

[PlanarHandlebodySemicircleEmbedding.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleEmbedding.lean)
proves the precise parameter values at every intersection of a cap arc with
one of its own wall segments. The first three pieces form an injective
path; it meets the remaining lower cap arc only at its two endpoints.
The circle quotient therefore gives an injective continuous circle map.
Compactness makes it a closed embedding. Combined with #2204's whole-image
disjointness, this gives all disjoint continuous embedded candidate cuffs,
including every junction.

The consumer audit checks `DetectionPlanarPants.lean`,
`KnotBarStabilizedModelPants.lean` and `SurfacePantsComplement.lean`.
[SurfacePantsCuffRegularity.lean](../../ExoticS4/Paper/Manifold/SurfacePantsCuffRegularity.lean)
proves that its exact cuff maps are smooth embeddings: they are the zero
sections of smooth annular coordinates with smooth inverses. On a Hausdorff
surface they are closed embeddings. Thus continuous embedded cuffs and
smooth complementary pants alone do not give the required input.

No simultaneous rounding of the actual semicircle–helix junctions or smooth
annular coordinates is constructed here. The existing smooth extensions of
vertical wall curves do not identify those extensions with these particular
arcs and helical tangents. Remaining work also includes every complementary
pants region, coverage of the cuff complement, the original triangle
incidence, both annular sides, and every exact peripheral parameter. These
facts are not replaced by new hypotheses, structure fields or admissions.

The approved decision-12 theorem remains available with the Hamiltonian
basis. It transports supplied smooth source pants and their proved cuff
classes; it does not calculate the remaining access-loop conjugations or
construct the missing source geometry. No further smoothness is imposed on
homotopies or on the solid paths used to compute these continuous classes.

## Landing, verification and paper check

The [P106 landing note](P106-C7-planar-pants.md) now lists exactly 62 C7
source versions beyond main `265700e18088a99c58341645b91d0b277cafe262`:
P130's 58 plus these four modules. Nine roots visit 1,221 project modules.
All 24 bypassed exterior modules and optional
`KnotBarSolidSphereComparison` remain excluded. The inherited older
`WebBoundary.lean` is the additional non-C7 byte difference; retain main's
version. This is an import audit, not an independently built selective
cherry-pick or a completed C7 landing set.

After the final Lean edit, `python3 scripts/generate-lint-imports.py` ran
immediately before the full local `nice -n 10 lake build` (35,521 jobs),
which passed without warnings, and again immediately before the full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All four new
modules occur in the generated imports. All 54 new public named definitions
and theorems were checked with `#print axioms`; they depend only on
`propext`, `Classical.choice` and `Quot.sound`, without `sorryAx` or custom
axioms. Focused elaboration, protected-file comparisons, local note links,
unique paper-issue IDs, exact landing-table and excluded-import checks,
and `git diff --check` passed. Baseline full build and lint also passed.

Filenames were checked against main and available references before creation,
then against main `b8627a592a8a1774561fda1d3312eec876226169` and 67 fetched
branches still present from the initial open-PR list. No collisions were
found. Shared packages only; one Lake process at a time within disk,
available-memory and load limits. No dependency was compiled from source.
This worktree's own build output is removed after the final push.

Main.lean, PLAN.md, Detection.lean, DetectionPlanarPants.lean,
KnotBarStabilizedModelPants.lean, PlanarHandlebodyFunction.lean and the entire
External/DiffTopKnotBar.lean are unchanged from #2204. No new sorry, axiom,
native_decide, cited statement, admission, source-existence hypothesis,
dependency change or upstream Lean/Lake patch. The three inherited standard
topology admissions and Detection's joint-existence admission remain.

No false assertion or newly established paper gap was found at X 1489–1496
or 1512–1522. The remaining construction is the existing PI-040 formalization
obligation. That row now records the complete continuous embeddings, the
reference-edge calculation and the exact remaining nonreference conjugation
and smooth-pants work. The explicit semicircle and helix formulas are
implementation choices, not additional claims attributed to X.

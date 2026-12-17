# C7 central regions in common affine coordinates

Worker `p94-c7-pants-charts-step5`. Draft
[#2141](https://github.com/kim-em/exotic-s4/pull/2141) branches from
[#2137](https://github.com/kim-em/exotic-s4/pull/2137) at `656893331`
and merges the branch of
[#2134](https://github.com/kim-em/exotic-s4/pull/2134) at `0e5b632a4`
(the merge commit records the exact prerequisite tip). The target is main;
the prerequisites, including #2126, must merge first. Keep draft with
auto-merge disabled. No GitHub comments. The separate boundary-handle
construction in [#2140](https://github.com/kim-em/exotic-s4/pull/2140)
is excluded.

This is **partial** progress on audit step 2. Steps 3 and 5, and the
unconditional assembly in items 6–7, remain blocked by the standard smooth
pants coordinates and compatible exterior rounding described below.
No missing conclusion is turned into a hypothesis.

## What is proved

[KnotBarHexagonCoordinates.lean](../../ExoticS4/Paper/Manifold/KnotBarHexagonCoordinates.lean)
constructs the same compact planar hexagon for every original triangle:

```
1/16 ≤ a,b,1−a−b ≤ 3/4.
```

`trimmedTriangleHomeomorph` sends a point to its first two displayed
barycentric coordinates. Its explicit inverse puts the weights
`a,b,1−a−b` on the three original vertices and zero on every other vertex.
Both inverse identities, every support condition, all six side bounds,
and continuity in the actual weak realization topology are proved.

`trimmedTriangleBoundaryHomeomorph` extends these coordinates to the whole
closed central region: two copies of the hexagon joined along the three
sides with a barycentric coordinate equal to `3/4`. The height coordinate
is retained pointwise, including the corners. Composing its inverse with
the original closed embedding gives `centralHexagonRegionHomeomorph`
from this fixed model onto the actual central region in the exterior
frontier. No ambient smoothness is inferred from that homeomorphism.

The peripheral identification is exact. For each original leg,
`trimmedTriangleBoundaryParam_mem_leg_iff` proves that membership in its
entire embedded circle is equivalent to the opposite vertex coordinate
being `1/16`. The reverse implication constructs the original annular
strip parameters, proves the transverse parameter is the required annulus
endpoint, and recovers the entire rectangular-circle parameter, including
all four corners. `edgeLinkSide_opposite_vertex` identifies these vertices
with displayed indices `2,0,1`. Consequently
`centralHexagonRegionHomeomorph_mem_leg_iff` identifies every labelled
peripheral circle with the corresponding fixed `centralHexagonPeripheral`.
The remaining standard-pants comparison is thus a single fixed local
problem, rather than a separate problem for every triangle and genus.

[KnotBarBoundaryIncidence.lean](../../ExoticS4/Paper/Manifold/KnotBarBoundaryIncidence.lean)
also proves the exact relation between the actual transverse side and
the existing oriented cuff convention:

```
cuffSide P r = xor (edgeLinkMeridianReversed (pants P r)) (edgeLinkSide P r).
```

The angular reversal is constant for each whole edge annulus. Its two
factors compare the original ordered edge direction and the choice of
transverse triangle with the original incident-face order. This resolves
the finite side-label comparison left separate in P91. It does not prove
that the signed loop is the positive boundary direction of a smooth pants
parametrization.

## Where construction stops

The fixed doubled hexagon has not been identified with
`StandardMarking.compactPants`, with the required three leg parameters
and positive boundary orientations. Nor has it been replaced by a rounded
smooth local model compatible across all edge annuli.

The inherited `sphereHomeomorph` in
[KnotBarPantsSphere.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsSphere.lean)
selects a homeomorphism using `Classical.choice` from
`nonempty_homeomorph_sphere`. Its stated property is a homeomorphism;
there is no retained piecewise smooth or ambient smooth extension clause.
The finite affine coordinates above therefore do not prove smoothness
of the original ambient image at the seams. Nothing here asserts that
this image is nonsmooth; the required compatibility has not been proved.
One needs a controlled realization and local regular-level rounding,
including the three peripheral circles and the overlaps with the annuli.
Merely transporting a smooth atlas along the inherited homeomorphism
would not prove ambient smoothness or supply the desired rounded exterior.

The next global map must compare that rounded exterior with
`PlanarHandlebody.Solid (genus n)`, smoothly up to its boundary, while
retaining all source pants and actual cuff classes. A free-group basis
comparison does not construct this map. The decision-12 theorem in #2134
compares the *already smooth planar solid* with a supplied actual positive
handlebody; its statement supplies neither this exterior-to-planar map
nor the missing source pants. The theorem and its docstring are retained
verbatim. No new cited statement is added.

As a result, #2134's `SurfacePantsComplement` and planar cuff-class inputs
are still not instantiated. Its constructors of `KnotBarPantsRealization`
with the independent words, and `ReducedDetectionPin.nonempty_of_smoothModelPants`,
remain conditional. No unconditional realization, ReducedDetectionPin,
Detection assembly change, or surgery-ribbon construction is claimed.
The three inherited standard topology admissions and Detection's existing
joint-existence admission remain. No new sorry, axiom, data assumption,
structure field, or native_decide is added by this worker. Main.lean and
PLAN.md are unchanged.

## Module restoration

Restoring `module`, `public import` and `@[expose] public section` in
`External/DiffTopKnotBar.lean` was tested with the pinned Lean toolchain.
Lean rejects it with:

```
cannot import non-`module` ExoticS4.Paper.Manifold.BarPositiveIdentification from `module`
```

`BarPositiveIdentification` imports the non-module
`SmoothPlanarHandlebody`, which imports non-module
`PlanarHandlebodyFunction`. Thus changing only the external file is not
valid. Those files and further non-module dependencies would require a
separate module migration. The tested change was reverted; the external
file is byte-for-byte unchanged from #2134, including the decision-12
statement. No standard theorem is relocated or broadened.

## Paper check and validation

X 1489–1496 agrees with the exterior-side convention, the two-face
meridian words, and the three peripheral components. X 1512–1522 uses
surjectivity of the positive inclusion, trivial new stabilization images,
and Nielsen moves realized by handle slides. The existing approved
based-handlebody input and its consumers implement that prescription
conditionally. No false statement or new paper gap was found. The smooth
source construction remains a formalization gap under PI-040. PI-040's
two rows produced by the branch union merge are consolidated, retaining
both drafts' evidence and updating the combined status. PI-042 is unchanged.

After the final Lean edit, the full local `nice -n 10 lake build` passed
(35,469 jobs), without warnings, and the full local `nice -n 10 lake lint`
passed for `ExoticS4.CILint`. `python3 scripts/generate-lint-imports.py`
ran immediately before each command. The kernel axiom audit of all 27
new public declarations reports only `propext`, `Classical.choice` and
`Quot.sound`; none depends on `sorryAx`. The private helpers are consumed
by those declarations. New filenames were checked against main and all
fetched C7 drafts; paper issue IDs are unique, note links resolve and
`git diff --check` passes. The two Lean files have 326 and 193 lines.
The worktree build output is removed after the final push. Shared packages only; one Lake
process at a time within the prescribed disk, memory and load limits.
The Lean skill was read from `/home/kim/.claude/skills/lean/SKILL.md`.

# P115: embedded opposite-face arcs in the solid core

Worker `p115-c7-planar-cuffs-embedded`, draft
[#2167](https://github.com/kim-em/exotic-s4/pull/2167), stacked on
[#2160](https://github.com/kim-em/exotic-s4/pull/2160) at `ceed829643`.
Keep DRAFT and auto-merge disabled. No GitHub comments.

**Incomplete.** Individual embedded topological connections are constructed.
The simultaneous smooth bands, embedded nonreference cuffs, their difference
classes and complementary smooth pants are not constructed. No source input
of #2149 or item 6–7 is discharged. The exterior-compatible splitting remains
p113's separate input under development in
[#2163](https://github.com/kim-em/exotic-s4/pull/2163).

## Construction and proved properties

[PlanarHandlebodyOppositeArcs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyOppositeArcs.lean)
uses explicit coordinates in the existing sharp product boundary and then
its existing homeomorphism to the intrinsic boundary of `Solid g`.
For each inner hole `i`, start at its leftmost point, with abscissa
`a_i = 3*i+2` and imaginary coordinate zero. The existing core deformation
moves vertically to the lower outer semicircle at
`(a_i, -sqrt(R^2-a_i^2))`, where `R = 3*g+3`.
This entire planar arc lies in the original planar core.

For an ordered pair `(i,j)`, lift the first vertical arc to the upper
face, follow the retained outer wall while the abscissa interpolates from
`a_i` to `a_j` and the interval height decreases strictly from one to zero,
and return along the second vertical arc on the lower face. The two face
segments have interval heights one and zero. Therefore they are disjoint,
and each meets the middle segment only at its endpoint. Injectivity of the
vertical planar arc and of the middle height parameter proves injectivity
of the entire concatenation. Compactness gives a closed embedding.

The nine public theorems establish:

- Injectivity of the vertical planar arc and of the full sharp connection.
- Membership of every sharp point in the original planar core.
- A closed embedding of the interval into the actual intrinsic boundary.
- Membership of the whole actual arc in the compact solid core.
- Avoidance of every removed inner wall core at every parameter.
- Exact endpoints at angle `-1` on wall `i` at actual height `1`, and on wall
  `j` at actual height `-1`.
- Uniqueness of the relative homotopy class in that compact solid core,
  by its previously proved contractibility.

Both hole labels may coincide; no inequality between them is needed for
these results. The endpoints are the wall junctions at heights `1` and `-1`,
not the open wall parallels at `1/2` and `-1/2` used in #2160.
The relative homotopy theorem retains both actual endpoints. It does not
compute the class of an unconstructed third cuff.

## Exact stopping point

The homeomorphism from the sharp boundary supplies continuity and
injectivity, but supplies no smoothness of this parametrization at a face
junction. Conversely #2160's smooth curves supply neither injectivity nor
this relative homotopy class. These are different witnesses, so their
properties cannot be combined to claim a smooth embedded arc.

The first remaining construction is a smooth embedded connecting band
whose core has the required relative class and whose ends have compatible
wall coordinates. A band boundary must then be identified with the actual
difference-word cuff. The individual connections here are not pairwise
disjoint as a family: all pairs with the same first hole use the same
upper segment and endpoint. Angularly separated ends and simultaneous
bands for the actual triangulation are still needed. Their annular
neighborhoods, complementary open pants, coverage, both sides and exact
parametrized leg equations of `SurfacePantsComplement` remain unproved.

Consequently neither `DetectionPlanarPants.lean` nor its geometric source
inputs is changed. No source-existence hypothesis, structure field,
standard-topology admission or substitute cuff is introduced. Decision 12
transports supplied smooth pants and cannot construct these missing data.

## Landing set and scope

The updated [P106 landing note](P106-C7-planar-pants.md) lists exactly
40 source versions for the conditional assembly and these results,
relative to main `74b47fbdbc8dc056b8a189d83e9a72417ef03080`.
This is P111's 39-file selective set plus the new opposite-arcs module.
A recursive import audit from `DetectionPlanarPants` and
`PlanarHandlebodyOppositeArcs` visits 1,197 project modules. The sole
additional raw byte difference is the inherited older
`ExoticS4/Lib/Gl2/Blanchet/WebBoundary.lean`; retain main's version.
The selective set has not been independently built as a reduced branch.

All 24 bypassed exterior modules and optional `KnotBarSolidSphereComparison`
remain outside these imports. No files from #2156, #2159 or #2163 are
imported. The complete exterior-compatible splitting remains separate.
The existing three classical topology admissions and Detection's
joint-existence admission remain. This incomplete result is not proposed
for standalone landing; no unconditional final C7 landing set is certified.

## Paper check and validation

No false assertion or newly omitted step was found in X 1489–1496 or
1512–1522. The smooth simultaneous construction is a formalization
obligation. The difference between smooth paths and embedded topological
arcs is not a paper discrepancy. The existing PI-040 row records the
precise remaining work.

The final Lean validation and kernel audit are recorded in the PR body.
Main.lean, PLAN.md, Detection.lean and External/DiffTopKnotBar.lean are
byte-for-byte unchanged from #2160, including the approved decision-12
theorem and its docstring. No new sorry, axiom, native_decide, cited
statement, admission, dependency change or upstream Lean/Lake patch.

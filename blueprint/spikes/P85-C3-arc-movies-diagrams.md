# Simultaneous C3 inscribed polygons and physical crossings

Worker `p85-c3-arc-movies-diagrams`, starting from main `a10d55c10`,
including merged [#2124](https://github.com/kim-em/exotic-s4/pull/2124).
The ordered target is literal C3 in
[the route audit, #2122](https://github.com/kim-em/exotic-s4/pull/2122).
[This PR](https://github.com/kim-em/exotic-s4/pull/2129) proves further
geometric prerequisites of step 1. It does not finish `exists_signed_arc_movies`
or remove `exists_derivedGluingTheory`'s sorry.

## Constructed geometry

[SmoothLinkPolygons.lean](../../ExoticS4/Lib/Movie/SmoothLinkPolygons.lean)
constructs a `PolygonLink` from every finite smooth link in a real normed space.
The component polygons are inscribed in their original parametrized circles,
with the same mesh for all components. Every sufficiently fine mesh gives
simple component polygons and pairwise disjoint **whole boundaries**.
The proof first shows that a fine polygon's entire edges remain in every
open neighbourhood of a continuous periodic curve. Compactness gives disjoint
neighbourhoods for each pair of original component images, and finiteness
makes the bounds simultaneous. `exists_inscribed` allows any lower mesh bound
and independently prescribed open component neighbourhoods. The chosen mesh
has at least three vertices. Its original vertex formula and one globally
regular finite-crossing projection are proved. The empty link is included.

[PolygonLinkCrossings.lean](../../ExoticS4/Lib/Movie/PolygonLinkCrossings.lean)
constructs the partner involution on the actual spatial double points of a
globally regular polygonal link projection. This handles self-crossings and
crossings between distinct components together. Every crossing is indexed by
its unique physical over sheet. The signed displacement is the scalar `a`
in `a • d = overPoint - underPoint`, positive when viewed from the side
towards `d`; exchanging partners negates it. The spatial sheets are distinct
and have equal projections. Their component labels are recovered from actual
membership in the disjoint original polygon boundaries. Finite double points
give a finite crossing type and an explicit finite enumeration. Every double
point occurs as one of the two sheets of a crossing, and different crossing
indices have different projected points. No component vertex is a double
point, and every crossing sheet lies in an open original edge of its recovered
component. The auxiliary walk's joining edges never enter this crossing type.

[SphericalLinkPolygons.lean](../../ExoticS4/Lib/Movie/SphericalLinkPolygons.lean)
applies those constructions to #2124's `poleSmoothLink`, for every original
`FramedLink` and every admissible pole. It retains the actual component count
and sampled positively oriented circle parameters. Each vertex lifts to
precisely its original point in four-space. At the vertices, both ordered
normal covectors are the pullback of the original defining map and remain
independent. The module chooses one nonzero globally regular direction,
constructs and enumerates its finite physical crossings, and specializes
coverage and uniqueness. The empty spherical link has zero polygon components
and zero physical crossings.

The choices are the original component enumeration and oriented circle
parameters from #2124, one common sufficiently fine mesh, one regular direction,
and finite enumerations. No new assumption, structure field, or admission is
introduced. The approximation theorem constructs no ambient isotopy. In
particular, membership of the **vertices** in the original carrier does not
assert membership of the polygon edges, preservation of the entire normal germ,
or equality of link isotopy classes. Compactness and disjointness alone would
not establish those conclusions.

## First remaining construction

Step 1 still needs a simultaneous relative framed comparison between the
original smooth link and a suitable smoothing of these inscribed polygons.
TauCeti's existing inscribed-polygon ambient-isotopy theorem handles one knot
at a time. Its independent componentwise isotopies do not supply one ambient
isotopy preserving all the other components or a smooth normal-framing
comparison. No such inference is used here.

Next construct the checkerboard decomposition and an actual algebraic
`FramedDiagram`, with physical crossing-sheet incidence, the blue orientation,
the sign of each mirrored crossing, and the integral normal-framing correction.
The new over/under displacement convention is a spatial statement; it is not
the sign of an oriented crossing. The vertex coframes do not define a framing
along polygon edges. The necessary simultaneous framed comparison, transverse
edge-direction/sign calculation for all mixed crossings, and expression
realization remain unproved. Consequently no `SphericalLinkRealization`,
`LocalTemplates`, or `SphericalMovieGeometry` is instantiated.

Movie coverage/completeness, signed local maps and homotopies, the empty
**diagram** and radial laws, composition up to chain homotopy, and ambient
filling-isotopy comparison with inner-collar twists remain. The zero geometric
crossing count is not an empty-diagram presentation law. Steps 2–4 (matching
rounding, coherent multisplit, and `ArcDiskGluingInputs` assembly) were not
reached. The original C3 sorry in Theory.lean, C9 and Detection's joint
existence remain. Main.lean and PLAN.md are unchanged.

## Paper check

F 1189–1190 cites framed web movie functoriality; 1191–1195 passes to perfect
closures and extends planar operations. This passage does not itself construct
smooth-link diagram realizations or a relative framed movie-completeness
instance. This is the existing scope qualification of PI-013, with the above
finite polygon and crossing progress added to its evidence.

F 1272–1275 cites ETW Theorem 4.5 and Remark 4.21. Rechecking the local source
at 1830–1835 and 2399–2402 confirms respectively the canopolis functor into
the homotopy category and the integral normalization of its local movie maps.
They do not identify our spatial over/under convention with the mirrored
crossing signs and shifts. F 1276–1282's writhe and normal-push-off comparison
is not established by retaining the original normal coframe only at vertices.
F 1283's Koszul sign is already part of the algebraic complex construction;
no new tensor or movie-sign comparison is claimed here.

F 1294–1302's compatible bending, snake identities, ball evaluation and
substitution, and 1303–1306's unfiltered Lee comparison and transport of whole
labelled fillings, remain the existing PI-015 signed-marking qualification.
No new false paper assertion or new admission was found. The missing Lean
constructions are not counterexamples to F.

## Validation

Final full local `nice -n 10 lake build` passed (35,647 jobs, no warnings),
and final full local `nice -n 10 lake lint` passed. The generated CILint was
regenerated immediately before each final command and includes all three new
modules. All 77 new declarations, including the two unnamed instances, have
only `propext`, `Classical.choice` and `Quot.sound` in their kernel axiom sets;
none depends on `sorryAx`. The new Lean files have 186, 257 and 158 lines.
No new sorry, axiom or native_decide is added.

`git diff --check` passes, documentation links resolve and paper-issue IDs
are unique. Main.lean, PLAN.md, ExoticS4.lean and dependency pins are unchanged.
Shared prepared packages only, one Lake process at a time, within the
prescribed disk, memory and load limits. The early draft claim followed a
passing baseline full build and lint. The completed partial construction is
marked ready and submitted for automatic squash merge; build output is
removed after the final push.

# Simultaneous comparison with C3 inscribed polygons

Worker `p90-c3-arc-movies-framed`, main base `6a1f4e558`, continuing
merged [#2129](https://github.com/kim-em/exotic-s4/pull/2129).
[This PR](https://github.com/kim-em/exotic-s4/pull/2136) proves further
prerequisites of the simultaneous framed comparison in literal C3 step 1
of [the route audit, #2122](https://github.com/kim-em/exotic-s4/pull/2122).
Main through `37bbc80fb`, including p89's merged
[#2135](https://github.com/kim-em/exotic-s4/pull/2135), is merged here.
The foam quotient and rounded-Hom calculations are excluded.

## Proved constructions

[SupportedInscribed.lean](../../ExoticS4/Lib/Movie/SupportedInscribed.lean)
retains the support estimate in TauCeti's proof of inscribed-polygon tameness.
For an embedded regular periodic C¹ curve, every sufficiently fine inscribed
polygon is its image under an ambient isotopy fixing the complement of any
prescribed open neighbourhood at every time. Compactness gives a uniform
neighbourhood radius. Arc straightening moves points only within a ball of
radius seven times the Lipschitz constant times the mesh. Finer meshes make
all these balls lie in the prescribed neighbourhood. The proof retains
TauCeti's separation of other arcs and composes all arc straightenings.
The source separation argument is adapted with its original MIT license.
The smooth-circle specialization retains the original circle image.

[SmoothLinkPolygonIsotopy.lean](../../ExoticS4/Lib/Movie/SmoothLinkPolygonIsotopy.lean)
constructs disjoint open neighbourhoods of the original compact component
images. For a sufficiently fine common mesh, the supported component
isotopies compose to **one** ambient isotopy carrying each original component
to its own polygon. Previously straightened components are fixed by each new
isotopy, and the previous composite fixes the next original component.
This proves a whole-link comparison, including linked components. The relative
version allows arbitrary prescribed component neighbourhoods by constructing
disjoint subneighbourhoods within them. Empty links are included.

[SmoothLinkPolygons.lean](../../ExoticS4/Lib/Movie/SmoothLinkPolygons.lean)
strengthens `exists_inscribed` with this simultaneous relative isotopy.
Its mesh selection therefore chooses polygons with the proved comparison.
`exists_ambientIsotopy_polygonal` retains every component label, and
`exists_ambientIsotopy_support` identifies the full ambient image.
[SphericalLinkPolygons.lean](../../ExoticS4/Lib/Movie/SphericalLinkPolygons.lean)
specializes the full-support equality to the original pole-chart carrier.
These are the same selected polygons used by the existing physical crossings,
vertex formulas and vertex normal covectors. The mesh is a noncanonical choice;
its existence predicate is strengthened without changing those formulas.
The ambient-image equalities are equalities of subsets; an oriented comparison
with the polygon's cyclic parametrization is not asserted.

[SphericalLinkTubes.lean](../../ExoticS4/Lib/Movie/SphericalLinkTubes.lean)
constructs smooth component tubes inside prescribed neighbourhoods from the
actual original defining map. It restricts to an open region on which that map
is smooth, constructs a tubular retraction, and applies the fibrewise inverse
function theorem. Each inverse tube `τ` is smooth and injective on an open
domain containing the entire zero section, has open ambient image, satisfies
`τ(z,0) = projected L p i z`, and satisfies the **full** equation
`p.equation (τ(z,v)) = v` throughout its open domain. No normal coordinate is
replaced by a derivative or by vertex samples.

`exists_disjoint_componentTubes` constructs all tubes with disjoint open
images. `exists_inscribed_in_componentTubes` consumes them: for any lower mesh
bound there are simple inscribed polygons lying in their corresponding tube
images, and a single simultaneous ambient isotopy fixing the complement of the
union of those images at every time. This last construction can use a finer
mesh than the general mesh selection. It does not assert that an arbitrary
previously selected mesh already lies in the subsequently chosen tubes.
No nonemptiness, framing-extension or isotopy hypothesis is added.

## First remaining construction

The constructed isotopies are topological. They cannot be used to pull back a
smooth defining germ as though they were diffeomorphisms. The smooth tubes
belong to the original smooth circles; their existence and polygon containment
do not prove that the polygons are normal graphs, that their corners have
been smoothed, or that a chosen smoothing has the original ordered framing.

The first missing construction is a smoothing of the simultaneous polygons
with a proved oriented smooth framed comparison to the original circles.
One must retain a normal germ throughout that comparison and match the
oriented polygon parameters. No such conclusion is added as an assumption.
No `SphericalLinkRealization`, `LocalTemplates`, `SphericalMovieGeometry`,
`SignedSphericalMovies` or `ArcSphericalPresentationLaws` is instantiated.

The actual diagram still needs physical crossing-sheet incidence, blue
orientation, mirrored crossing signs and integral framing correction.
Movie coverage/completeness, signed local chain maps and homotopies,
empty-diagram and radial presentation laws, composition up to chain homotopy,
and filling-isotopy comparison including inner-collar twists remain.
Steps 2–4, namely matching rounding, coherent multisplit and assembly through
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs`, were not reached.
The literal `exists_derivedGluingTheory` sorry in Theory.lean, C9 and
Detection's joint-existence sorry remain. Main.lean and PLAN.md are unchanged.

## Paper check

F 1189–1190 invokes framed web movie functoriality and 1191–1195 extends
planar operations to perfect closures. Neither passage constructs the smooth
spatial presentations just described. This is the existing PI-013 scope
qualification, now updated with the simultaneous topological comparison and
the tubes retaining the full original normal equation. No new false assertion is established.

F 1272–1275 cites ETW Theorem 4.5 and Remark 4.21. Rechecking their local text
at 1830–1835 and 2399–2402 confirms the canopolis functor into the homotopy
category and the integral normalization of the local maps. Identifying those
maps with the project's mirrored, shifted, framed geometric endpoints remains
necessary. F 1276–1282's writhe and normal-push-off comparison is not proved by
a topological isotopy or by a tube around the original circle. F 1283's Koszul
sign is already encoded algebraically; this PR adds no movie-sign comparison.

F 1294–1302 uses compatible bending, snake identities, the rounded ball
comparison and substitution. F 1303–1306 also needs the unfiltered Lee
comparison and transport of the entire labelled filling including input balls.
Those remain the existing PI-015 qualification. The new constructions neither
verify nor contradict them. No new paper discrepancy or admission is asserted.

## Validation

Final full local `nice -n 10 lake build` passed (35,683 jobs, no warnings),
and final full local `nice -n 10 lake lint` passed. CILint was regenerated
immediately before each command and includes all three new modules. The kernel
axiom audit of the 11 new public results and the strengthened `exists_inscribed`
reports only `propext`, `Classical.choice` and `Quot.sound`. This includes the
private separation and composition helpers through their public consumers.
No audited result depends on `sorryAx`.

`git diff --check` passes, documentation links resolve and paper-issue IDs are
unique. One Lake process at a time, prepared shared packages only, within the
prescribed disk, memory and load limits. No new sorry, axiom or native_decide
is added. The three new modules have 285, 120 and 124 lines; all changed Lean
files remain below 1,000 lines. Main.lean, PLAN.md, ExoticS4.lean and dependency
pins are unchanged. Worktree build output is removed after the final push.

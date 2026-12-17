# C7 oriented cuffs and explicit handle attachments

Current continuation: [P42](P42-C7-thickening-pants.md) selects the smooth
thickening as the sole C7 model and removes the unused quotient construction
and its C7 basis wrapper. References below to that quotient describe the
historical branch, not a remaining comparison required by P42.

Worker: p36-c7-explicit-handlebody. Base: draft
[#2074](https://github.com/kim-em/exotic-s4/pull/2074), commit `25a7bd64c`.
Continuation: [#2077](https://github.com/kim-em/exotic-s4/pull/2077).
The continuation stays draft, targets #2074, and has auto-merge disabled.
Knot bars only.

## The model orientation is repaired

`KnotBarPantsOrientedIncidence.lean` replaces the definition of `Pants.cuffSide`
used by the existing model, rather than introducing a second surface or a
subsequent correction of its coordinates. All ordered edge endpoints, vertices,
triangle labels and pants incidences are unchanged. Original triangles have
consistent cyclic orientations. Among the two triangles added in each stellar
subdivision, the displayed order `(20, tip, new)` is opposite to the induced
orientation; `(16, tip, new)` agrees with it.

For each leg, `cuffSide` compares the initial endpoint of its cyclic side with
the first ordered edge endpoint, taking that triangle orientation into account.
`cuffSide_eq_xor` proves globally that this choice differs from incident-face
order by a single Boolean choice per edge. Consequently both adjacent pants
still use opposite sides of every cuff. The existing `cuffSideEquiv` and
`indexedCuffSideEquiv` use this new definition. The compact smooth oriented
surface, exact annuli and complementary pants, connectedness, Euler
characteristic and coordinate transport are therefore reconstructed with the
corrected convention.

The first pants now has signs `(false,false,true)`. Its actual leg loops
are the positive cuff loops at height `-1` for the first two legs, and the
negative cuff loop at height `1` for the third, pointwise in the loop parameter.
The negative theorems retained from #2074 still concern the three *unmodified*
words as positive peripheral images; they are no longer an obstruction to the
current coordinates.

`legWord_eq` computes the signed cyclic differences for every triangle and
every refinement. Write its vertex words as `a,b,c`. When the displayed order
agrees with the orientation, the words are

```text
b a⁻¹, c b⁻¹, a c⁻¹.
```

Conjugating the second by `a b⁻¹` gives a product-one triple. When the displayed
order is opposite, the words are `a b⁻¹, b c⁻¹, c a⁻¹`, whose product is already
one. `basedLegWord_relation` proves both cases. `peripheralHom_periph` constructs
a homomorphism from the actual path-order fundamental group of the standard
pants realizing all three corrected based peripheral words. This is a local
homomorphism, not the inclusion of a boundary in a handlebody.

## An actual ball with closed handles

`ExplicitHandlebody.lean` constructs a compact Hausdorff topological pushout.
The zero-handle is `I² × I`; each closed one-handle is `I² × I`. Explicit
homeomorphisms identify the zero-handle with the Euclidean three-ball and the
transverse square with the Euclidean two-disk.

For `i < g`, end label `b`, and transverse point `(u,v)`, put `k = 2i+b`.
The attaching map has top-face coordinates

```text
x = (3k + 1 + u) / (6(g+1)),
y = (v+1)/3 at the first end, (2-v)/3 at the second,
z = 1.
```

The reflection at the second foot is the choice for an orientable attachment.
The maps are jointly injective, with disjoint closed rectangular images in
the ball boundary. Both attaching maps are closed embeddings. The two canonical
maps into the pushout are closed embeddings, so the closed handles are actually
embedded and pairwise disjoint. They meet the zero-handle exactly in their two
end disks and, together with it, cover the quotient. These are proved equations,
not supplied decomposition fields.

`decomposition` supplies #2064's `ClosedHandles` theorem with this actual
construction. Its compact core is homeomorphic to the cube and is contractible.
`exists_freeBasis` gives a free fundamental-group basis, with one specified
stable letter per handle. `coCore` is the embedded transverse square at
longitudinal parameter `1/2`. `crossingPath_coCore_iff` proves that the straight
arc through the interior transverse centre meets precisely its own co-core,
only at parameter `1/2`. The stable-letter representatives and their central
tails are provided by #2064's proved theorem.

`KnotBarModelHandles.lean` specializes this construction to every C7 genus
`27+n`, indexes the handles by `Pants.BasisLabel n`, and proves the images of
all labeled basis generators. `modelVertexLoop` assigns the trivial class to
vertex zero and the actual free basis to all other vertices. This indexing
alone does not identify those loops with crossings through the faces of the
planar graph in X 1493–1495.

## The unresolved marked boundary construction

The topological handle attachment and the corrected smooth pants surface have
not been identified. No smooth three-manifold atlas or intrinsic manifold
boundary has been constructed on the quotient. In particular no diffeomorphism
from `Pants.ModelSurface n` to that boundary is supplied, and no theorem equates
its actual cuff classes with the handle basis differences. Step (1) is proved;
step (2) has the explicit topological attachment and co-core basis; the smooth
part of step (2) and the geometric identification in step (3) remain open.

The required comparison is precise: equip the quotient with a compact smooth
oriented three-manifold structure with boundary, construct a boundary
diffeomorphism from the corrected model surface carrying its full annular and
pants coordinates, and prove that the image of every positive model cuff in
the quotient's based fundamental group is conjugate to
`modelHandlebodyBasis n (Pants.cuffWord e)`. The basis must also be compared with
the reference crossing through face zero, not merely assigned the same labels.
An equality of ranks, the Euler characteristic, or the local peripheral
homomorphisms above does not establish this statement.

The available smooth gluing theorem in
`TauCeti.Geometry.Manifold.Gluing.Boundary` glues entire smooth boundaries using
supplied collars and a boundary diffeomorphism. It does not directly provide
charts for partial disk attachments with corners, or the marked boundary map.
The open gluing theorems need the smooth overlaps already constructed.
`Satellite.MarkedSatellite.PantsRounding` explicitly rounds a single planar
pants product. A general multiholed planar product, its co-core identification,
and its comparison with the C7 triangle decomposition have not been constructed
here. Neither route is ruled out. No further standard theorem has been
identified as unavoidable on both explicit routes, and no new external
admission or hypothesis is proposed. The remaining obstruction is this
unconstructed geometric comparison, not the old sign contradiction or a
claim that PL regular-neighborhood theory is necessary.

Decision 11 remains open with the unchanged equation
`Cη ∘ F_* ∘ β_V = β_T ∘ A`. It is neither proved nor admitted. Both actual
framed surgery ribbons and their initial splitting-surface placements remain
unconstructed at X 976–978 and 1445–1455. In particular no two arbitrary model
annuli are substituted for them.

## Paper check and admissions

X 1493–1496 explicitly permits inversion. The sign repair fixes a formal model
convention, not a false paper assertion. PI-040 remains open for the geometric
comparison and actual ribbons at X 976–978, 1445–1455, 1489–1496 and 1512–1522.
PI-042's discharged independence result is unchanged.

No new sorry, axiom, native_decide, external admission, structure field or unused
hypothesis is added. The prerequisite stack's two authorized external admissions
and the existing joint-construction admission in Detection remain unchanged.
Main.lean, PLAN.md, Detection.lean, the realization interface and all dependency
files are unchanged. No GitHub comments were posted.

## Validation

Final full local `nice -n 10 lake build` passed (35,107 jobs), and final full
local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated
immediately before each command and imports all three new modules. The final
build has no new warnings. Kernel audits of the global sign compatibility,
cuff-side bijection, pointwise first-pants loops, cyclic word formula, peripheral
relation and homomorphism, boundary attaching map, closed decomposition,
free basis, co-core crossing, C7 basis generators, reconstructed Euler
characteristic and transported decomposition report only `propext`,
`Classical.choice` and `Quot.sound`. `git diff --check` passed. The paper-issue
IDs have no duplicates. Every changed Lean file has fewer than 1,000 lines.

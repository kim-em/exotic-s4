# P125: relabelling the C7 triangulation for the fixed planar holes

Worker `p125-c7-labelled-drawing`, based on draft
[#2182](https://github.com/kim-em/exotic-s4/pull/2182) at `fa9959a8b`.
Draft [#2188](https://github.com/kim-em/exotic-s4/pull/2188).
Keep draft and auto-merge disabled; target main after the prerequisites.

The first audit chooses an explicit Hamiltonian order together with a
relabelling of the holes. The seed cycle is

```text
0,2,21,19,22,3,5,7,25,12,14,16,26,20,18,27,17,15,13,10,23,8,24,11,9,6,4,1,0.
```

The refined cycle inserts the new vertices in reverse order between `20`
and `18`. Assign vertex zero to the outer wall and the remaining vertices
in this order to the unit holes centred at `3,6,...,3g`. Neither `planar g`
nor the approved decision-12 theorem changes. The theorem permits any
fundamental-group isomorphism, so the changed order can be included in that
isomorphism while keeping the original prescribed vertex words and pants
incidence.

A finite check gives two classes of seed edges with no alternating
endpoints within either class. New edges from `16` use one class; new
edges from `20` and the edges between successive new vertices use the
other. This is a concrete candidate for a drawing by arcs on opposite
sides of the line of hole centres. Here the two sides refer to the planar
upper and lower half-planes, not to the two caps: both caps need their own
copy of the whole arc system. The outer-wall edges require separate arcs.

Compared with retaining the original numerical labels, this choice avoids
arbitrary point-moving diffeomorphisms and avoids routing a nonouterplanar
graph entirely in one half-plane. A spanning-tree traversal alone would
not control the remaining edges or cyclic order. The Hamiltonian cycle
and the two noncrossing classes give that additional information. These
are combinatorial data, not yet a smooth cap drawing, junction theorem,
cuff class calculation or pants parametrization.

## Proved construction

[KnotBarPantsHamiltonian.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsHamiltonian.lean)
certifies the seed permutation and all its consecutive edges, gives the
explicit refined rank function, proves its bijectivity and its strict
order on old vertices, and computes the successive-tip ranks. Old ranks
below 14 stay fixed; old ranks at least 14 increase by `n`; the new vertex
`j` has rank `14 + (n - 1 - j)`.

[KnotBarPantsTwoPage.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsTwoPage.lean)
proves noninterleaving for every pair of edges of the refined family.
The upper seed edges have indices

```text
3,9,10,11,16,17,19,21,22,29,35,36,40,42,43,48,49,50,55,57,58,63,65,66,68.
```

All other seed edges use the lower family. Among new edges, those to `16`
are upper; those to `20` and to the preceding tip are lower. The proof
uses a finite certificate for the seed and the refined triangle, then
uniform inequalities for the two fans and the successive-tip edges. It
covers all `78 + 3n = 3g-3` labels, including the three face-zero edges.
It does not yet identify the physical complementary regions with the
original triangles or prove their cyclic orders.

[PlanarHandlebodyCapDrawing.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapDrawing.lean)
assigns rank zero the real position `-outerRadius g - 3` and each positive
rank `r` the actual hole centre `3r`. These positions are strictly
increasing, with separation at least three. For ordered endpoints `a<b`,
the upper semicircle is the locus

```text
a < Re z < b, 0 < Im z, (Im z)^2 = (Re z-a)(b-Re z).
```

The lower semicircle is its complex conjugate. Restrict each semicircle
to the unchanged `Region g`. Distinct nested diameters give disjoint open
semicircles even when they share a diameter endpoint; the all-genus
noninterleaving theorem then proves pairwise disjointness of the entire
edge-indexed collection of restricted subsets. Placing the reference
vertex outside the outer circle removes its common endpoint before
restriction, just as the inner hole centres are removed. No perturbed
hole positions or new existence theorem is used.

These subsets are proved nonempty, not merely disjoint: for each edge,
put `L=b-a`, let its right hole have index `max(rank i,rank j)-1`, and use

```text
z = (b - 1/L) + i sqrt(1 - 1/L^2),
```

or its conjugate according to the selected family. This point lies
exactly on that unit wall, satisfies the semicircle equation, and avoids
all other holes and the outer wall. Both actual cap graph maps give
nonempty subsets on the intrinsic boundary. They remain pairwise
disjoint on each cap and are disjoint between opposite caps, including
equal edge labels. The exact right angular parameter is constructed, and its cap lift is
proved equal to `wallJunction` at actual height `+1` or `-1` with the
assigned hole index and that angle. These are subsets, not yet
parametrized closed arcs.
In particular nonemptiness is not used to infer interval topology,
endpoint incidence, a smooth junction or a whole cuff class.

[KnotBarHamiltonianBasis.lean](../../ExoticS4/Paper/Manifold/KnotBarHamiltonianBasis.lean)
constructs the actual equivalence from the original nonreference basis
labels to the new hole indices and its compatibility with the wall
labels. The corresponding free-group isomorphism sends each original
basis generator to the actual `cutDualLoop` of that hole, based at the
unchanged solid basepoint. The unchanged decision-12 theorem realizes
`Cη ∘ F_* ∘ β_H = β_T ∘ A` for this concrete relabelled basis. This is an
application of the already approved theorem, not a new cited statement.
The original prescribed vertex words and pants incidence are unchanged.
This verifies that the relabelling is permitted; it does not prove the
semicircle-and-helix cuff equations in that basis. The connecting paths
retain their relative winding and conjugating paths, which must be
computed before asserting the complete difference words. The reference
face convention `x_0=1` also remains part of that calculation: the outer
joining pieces require no full angular turn. Assigning vertex zero to
the outer wall is not a calculation of its wall-circle class.

`KnotBarTriangulationEdges` now imports only its actual combinatorial
prerequisites. This avoids importing the optional solid–sphere comparison
merely to use edge-label injectivity. The older exterior module
`KnotBarEdgeLinks` explicitly imports `KnotBarCuffNontrivial`, whose
endpoint inequality it previously obtained transitively. Its one-line
import repair preserves the full stacked build.

## Remaining source geometry

Still missing are the full closed interval parametrizations of these
subsets; the left endpoint equations, including the outer wall; both
endpoint labels and all cyclic orders; the complementary planar regions;
simultaneous compatible smooth joins to the explicit helices; complete
embedded cuff annuli and their whole based classes in the relabelled
basis; and smooth complementary pants with coverage, sides, incidence and
all exact peripheral parameters. The right-wall point above supplies
only one endpoint equation. Neither the noninterleaving certificate nor
the marked-isomorphism theorem supplies these geometric facts.

No source input of #2149 is discharged and items 6–7 remain conditional.
The bar splitting remains separate work by p120. Main.lean, PLAN.md,
Detection.lean and the entire approved External/DiffTopKnotBar.lean are
unchanged from #2182. There is no new sorry, axiom, native_decide,
admission, cited statement or geometric existence hypothesis.

## Landing and paper check

The [P106 landing note](P106-C7-planar-pants.md) lists the exact 54 C7
source versions needed beyond main `265700e18088a99c58341645b91d0b277cafe262`
for the current conditional assembly and partial wall/cap results. Eight
roots visit 1,211 project modules. All 24 bypassed exterior modules and
optional `KnotBarSolidSphereComparison` remain excluded. The additional
raw byte difference is the inherited older `WebBoundary.lean`; retain
main's version. This is an import audit, not a separately built selective
cherry-pick or a completed C7 landing set.

No new false assertion or missing step in X 1489–1496 or 1512–1522 was
established. The construction still has the existing PI-040 formalization
obligation. The exterior reference position and semicircle endpoints
are choices in this explicit implementation, not qualifications of X.

## Verification

After the final Lean edit, `python3 scripts/generate-lint-imports.py`
ran immediately before full local `nice -n 10 lake build` (35,505 jobs),
which passed without warnings, and again immediately before full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All four new
modules are included. All 75 new public named definitions and theorems
were checked with `#print axioms`: 74 use only `propext`, `Classical.choice`
and `Quot.sound`; the decision-12 consumer additionally inherits the
existing `sorryAx` from that approved theorem. No new admission is added.
Protected-file byte comparisons, exact landing-table and excluded-import
checks, local note links, unique paper-issue identifiers and
`git diff --check` passed. Baseline full build and lint also passed.
Shared packages only, one Lake process at a time within disk,
available-memory and load limits. No dependency was compiled from source.
The worktree's own build output is deleted after the final push.

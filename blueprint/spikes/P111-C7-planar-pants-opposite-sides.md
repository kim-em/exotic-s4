# P111: the planar boundary after cutting its inner wall cores

Worker `p111-c7-planar-pants-opposite-sides`; draft
[#2160](https://github.com/kim-em/exotic-s4/pull/2160), stacked on
[#2152](https://github.com/kim-em/exotic-s4/pull/2152) at `968f0d1747`.
Keep DRAFT and auto-merge disabled. No GitHub comments. No PR was closed.

**Incomplete.** The simultaneous embedded cuffs, their difference classes
and complementary smooth pants are not constructed. The exact stopping
point is an embedded connecting band of the required relative class, followed
by its third cuff and compatible pants maps. #2149's source inputs remain
explicit, and items 6–7 remain conditional. No unconditional C7 landing set
can be certified.

## What the hint checks

The suggested genus-two construction removes only the two inner wall cores
at height zero. The outer wall remains and joins the two faces. By contrast,
P108's earlier cut along every wall core also removes the outer one and has
two components. These are different cuts.

[PlanarHandlebodyWallComplement.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallComplement.lean)
checks this distinction on the actual intrinsic smooth boundary for every
genus. Its seven theorems prove:

- The retained closed outer annulus is disjoint from every removed inner core.
- `innerWallComplement_eq` identifies the complement exactly with the upper
  open region, the full outer annulus, and the lower open region.
- `isPathConnected_innerWallComplement` proves that complement path connected,
  using the outer annulus to join the upper and lower regions.
- `isOpen_innerWallComplement` gives its induced open smooth structure.
- Every nonzero parallel of every wall avoids all removed inner cores.
- Any two points of the complement can be joined by a smooth curve remaining
  in it, constant on both exterior parameter intervals.
- In particular the positive parallel of one wall can be joined to the
  negative parallel of another by such a smooth curve. The existing exact
  wall coordinates put these endpoints at actual heights `1/2` and `-1/2`.

These results verify connectedness and smooth paths between opposite wall
sides. They do not prove the genus-zero classification with `2g` boundary
components of the compact surface obtained by cutting, or its four-holed
sphere specialization. The wall classes and their inverses are already
proved in #2152. The opposite-side sign prescription is consistent with those
classes; no inconsistency in the proposed genus-two picture was found.
The separating third curve, its class, and the general simultaneous planar
pattern have not been verified in Lean.

## Exact remaining geometry

The smooth curves supplied here need not be injective and have no prescribed
relative homotopy class. Their existence therefore supplies neither an
embedded band nor the class of its boundary. It would be incorrect to use
these curves as cuffs or to assert that their arbitrary basing paths give a
specific two-generator difference word.

A further construction must produce disjoint smooth annuli for all `3g-3`
edges of the actual `Pants.indexedPants` incidence, prove the whole based
cuff classes, and parametrize the `2g-2` complementary open pants. It must
also establish coverage, both collar sides, and every exact parametrized
leg equation required by `SurfacePantsComplement`. Neither smooth path
connectivity nor the approved decision-12 identification supplies this.
No source-existence hypothesis, new field, cited statement or admission is
inserted in its place.

The new proof does not use the orientation obstruction of
[#2156](https://github.com/kim-em/exotic-s4/pull/2156). The draft was therefore
restacked on #2152, as requested. #2156 remains open and is not proposed for
landing on its own.

## Splittings and landing set

Worker p110's draft
[#2159, “docs: audit C7 splitting dependence in Section 6.4”](https://github.com/kim-em/exotic-s4/pull/2159)
at `6229f2250a` exists, but adds no splitting constructor. It proves no Lean
statement to combine. Its audit follows C7's actual splitting into C8's
`InitialPageMarking`; the paper's compatible exterior splitting is used at
X 1445–1451, 3421–3425, 3431–3466 and 3534–3541. The supplied-splitting input
therefore remains explicit. #2149 already has a valid conditional C7 theorem
using whole-bar existence; this does not construct C8 for that marking.
No file from #2159 or the parked exterior-first drafts is imported here.
Surgery ribbons remain unnecessary for Main.

[P106](P106-C7-planar-pants.md) is updated with the exact **39-file selective
set for the current conditional assembly, wall classes and this cut-complement
result**: its original 38 files plus this one Lean module, excluding #2156.
The recursive import audit visits 1,198 project modules relative to main
`33fed60fbf51044525c0dc0d25fcc11f167a5fd9`. An inherited older
`ExoticS4/Lib/Gl2/Blanchet/WebBoundary.lean` is the sole additional raw byte
difference; retain main's version, including `BicoloredWeb.reverse`.
All 24 bypassed exterior modules in P106 and the optional
`KnotBarSolidSphereComparison` are absent from the recursive imports.
This is an import audit, not an independently built selective cherry-pick.
No unconditional landing minimum is established, and this partial result is
not proposed for standalone landing.

## Validation and paper check

The new module has 124 lines. All seven new theorems have kernel axioms
exactly `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
No new sorry, axiom, native_decide, citation or dependency change occurs.
The inherited three classical topology admissions and Detection's joint
existence admission remain. `Main.lean`, `PLAN.md`, `Detection.lean` and
`External/DiffTopKnotBar.lean` are unchanged from #2152.

After the final Lean edit and restacking, the lint imports were regenerated
immediately before full local `nice -n 10 lake build` (35,481 jobs), which
passed, and again immediately before full local `nice -n 10 lake lint`,
which passed for `ExoticS4.CILint`. The generated imports include the new
module. Baseline full build and lint passed too. Focused elaboration, kernel
axiom audits, the exact import-set comparison, protected-file comparisons,
local note links, unique paper-issue IDs and `git diff --check` passed.
Candidate filenames were checked against main and 51 fetched C7 references.
Shared packages were used without dependency source builds or upstream
Lean/Lake changes. This worktree's build output is removed after pushing.

Paper check: no false assertion or new omitted step was found at X
1489–1496 or 1512–1522. The hint is a proposed formalization construction;
its unfinished embedded pants are not a discovered paper error. Existing
PI-040 records the remaining construction and this partial check. P110's
compatible-splitting audit likewise concerns the formalization shortcut,
not a contradiction in X.

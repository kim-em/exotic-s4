# C7 full cuff system: uniform angular representatives

Worker: p70-c7-full-cuff-system. [#2112](https://github.com/kim-em/exotic-s4/pull/2112)
continues [#2110](https://github.com/kim-em/exotic-s4/pull/2110) at `9cb294119`.
It remains a draft stacked on #2110, with auto-merge disabled. Nothing
in this continuation has merged.

## Proved

`KnotBarAngularLoops.lean` constructs a boundary basing path to angular
parameter 1 of every inner wall, uniformly in its nonreference-vertex label.
The complete positive angular wall loop, including its two boundary tails,
has exactly the inverse disk-dual generator after boundary inclusion. The
comparison retains both semicircles and every original endpoint. Reversing
this entire loop gives the original positive vertex word; vertex zero gives
the constant loop. This extends the angular construction to every vertex,
without assigning an individual wall to a nonreference edge.

`KnotBarAngularEdgeLoops.lean` constructs one actual based boundary loop for
every edge, using the ordered product of its two angular vertex loops. The
same construction works at every genus 27+n; it makes no edge-by-edge
choices. Its complete based solid homotopy class is the prescribed ordered
word, and its whole-loop homotopy to the original ordered boundary difference
is proved uniformly. On the three reference edges it is homotopic in the
solid to #2110's original complete reference-cuff loop. No equality or
homotopy in the boundary to those original cuffs is inferred.

The same module constructs actual based angular loops for every corrected
leg, with precisely `cuffSide` inversion, and proves their whole-loop solid
homotopies to the correspondingly oriented original boundary differences.
It also constructs the full conjugating loops prescribed by `legTail`.
Every corrected peripheral triple is nullhomotopic, relative to the original
basepoint, already in the actual boundary. These are actual path homotopies;
they are not complementary pants parametrizations.

`KnotBarWallCuffObstruction.lean` proves that every edge outside the three
reference edges has both endpoints nonreference and total exponent zero.
Every individual inner wall has exponent +1 or -1. Therefore none of those
remaining edge classes is conjugate, in the solid group, to an inner-wall
class in either orientation. Conjugation includes changes of basing paths.
The whole angular products also return to the basepoint at time 1/2, as
proved in Lean. Simply using their literal circular parametrizations cannot
give embedded cuffs.

## Explicit construction examined and first remaining fact

The existing inner-wall annuli and the two planar pieces do not extend by
reindexing: the exponent obstruction excludes every inner wall from every
edge outside the reference subsystem. Doubling a planar connecting arc has
trivial solid class, as already diagnosed in P68. Joining entire angular
wall loops gives the correct nontrivial words uniformly, but the products
share their basing paths and return to the basepoint between factors. They
have not been replaced by disjoint embedded band sums with smooth annular
coordinates. The nullhomotopies of their peripheral triples do not supply
embedded complementary pants.

The precise missing construction is the following marked smooth placement
from X 1489–1496. For each n, on this very intrinsic boundary of the chosen
solid, construct all 3g-3 pairwise disjoint smooth edge-indexed circle cores
and annular coordinates, and all 2g-2 complementary smooth pants, g=27+n.
Their incidence must be exactly `indexedPants n`; each of the two sides
of every edge must retain the corrected angular leg map. The three existing
reference annuli must extend to this system. Each core, with a chosen boundary
tail, must be homotopic in the solid to the corresponding complete angular
edge product, hence to its prescribed ordered difference. Another possible route is to
first construct the dual-graph exterior and its meridian pants, then
construct a smooth identification with this chosen solid that preserves
these based classes and reference annuli. The paper's source is the paragraph
“Realizing the cuff words,” X 1489–1496, specifically the regular neighborhood
of the planar dual trivalent graph. No standard existence theorem is claimed
to supply this marked placement automatically. It is stated here, neither
proved nor admitted, with no replacement Lean hypothesis.

Task (1) therefore remains incomplete. Task (2) holds for the three original
embedded reference cuffs, and now uniformly for the angular edge-product
representatives and their corrected leg loops. It remains open for the
missing embedded cuff circles. In the requested order, this prevents moving
to task (3), placing both actual framed braid-axis and small-meridian surgery
ribbons with their full angular and transverse maps (X 976–978, 1445–1455),
and task (4), assembly with the stabilized basis and the independent words
on both actual knot bars (X 1512–1522). The model wall annuli are not
identified with either surgery ribbon.

Decision 11 keeps the exact interface `Cη ∘ F_* ∘ β_V = β_T ∘ A` and is
neither proved nor admitted. No handlebody automorphism realization is used.
The realization interface, Detection.lean, Main.lean, PLAN.md, ExoticS4.lean
and dependency files are unchanged. No new structure field, unused
mathematical hypothesis, sorry, axiom or native_decide is added. The inherited
external relative-splitting and stabilization admissions and Detection's
joint-existence admission remain unchanged. Knot bars only.

## Paper check

No new false assertion of X is established. The obstruction concerns trying
to use the existing auxiliary inner walls as all the edge cuffs; the paper
uses edge meridians of a planar dual graph instead. PI-040 remains IMPLICIT
at X 976–978, 1445–1455, 1489–1496 and 1512–1522. The simultaneous full
marked placement, missing embedded-cuff word homotopies, surgery ribbons
and assembly remain unverified. PI-042 is unchanged.

## Validation

Full local `nice -n 10 lake build` passed (35,341 jobs), without warnings.
Full local `nice -n 10 lake lint` passed. ExoticS4/CILint.lean was regenerated
immediately before each final command and includes all three new modules.
All 31 new public named declarations passed kernel dependency audits with
only `propext`, `Classical.choice` and `Quot.sound`; none uses `sorryAx`.
`git diff --check` passed, active paper-issue IDs are unique and the protected
files are unchanged. The three Lean files have 95, 187 and 71 lines.
Shared prepared packages only, one lake process at a time, within the
prescribed disk, available-memory and load limits. No GitHub comments.
The worktree build output is removed after the final push.

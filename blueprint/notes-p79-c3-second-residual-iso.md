# C3 residual sewing orders and expanded second boundaries

Worker p79-c3-second-residual-iso continues route (b) from merged
[#2119](https://github.com/kim-em/exotic-s4/pull/2119) in
[#2121](https://github.com/kim-em/exotic-s4/pull/2121), targeting main.
The original simultaneous markings remain fixed. Main was merged after
[#2114](https://github.com/kim-em/exotic-s4/pull/2114); that evaluation
worker's complementary-boundary work is unchanged.

## Both actual open bracketings

`MarkedReplacementSelections` replaces disjoint whole-circle families
through their common restriction. It retains each surviving original
interval at its original finite position and proves its endpoint and
adjacency equalities, separation, disjointness of two interval families,
and its original edge or regular-circle occurrence. No transported
interval lies on any restored old whole circle. The existing
`replacementMarks` restores each old whole circle with zero inserted
marks; original circle cuts on every other component are retained.

For `E : ResidualRightOpenWebSewing D H`,
`ResidualOtherFirstSewing.otherFirst` constructs the actual middle/third
sewing in each color. The first family's original middle whole circles
are restored before the second family's whole circles are removed.
`ResidualOtherFirstWebSewing.otherFirst` assembles both colors, the
original common vertices and their cyclic flags, regular endpoints and
ordered blue compatibility. `otherFirstPrefoam` is its actual prefoam.

`ResidualOtherFirstSelections` transports the first-family intervals
into that restored original middle marking. Both interval families
remain disjoint and separated. `otherResidualCircle` identifies the
first-family whole circles with actual untouched circles of the other
first sewing, and its intervals avoid all those circles.

`ResidualOtherSecondWebSewing.otherSecond` constructs the actual second
sewing with source the original first prefoam and target
`otherFirstPrefoam`. Its output selection, whole circles, marking,
separation, all original cyclic flags and regular endpoints are
constructed. `otherSecond_compatible` derives its ordered blue sides
from the two original compatibilities. Thus `otherIteratedPrefoam` and
the earlier `iteratedPrefoam` are now both actual open bracketings
constructed from the same original data; no intermediate sewing is a
hypothesis. This is construction of both prefoams, not an isomorphism
between them.

## Second sewing on the full original expansion

`ResidualExpandedBoundary.SourceRemaining` removes exactly the original
middle-input pieces on the second family's specified whole circles
from the first remaining boundary. All binding occurrences remain;
`sourceRemaining_binding` proves this directly. `sourceSelection` puts
the actual original second-family intervals in that remaining source.
`sourceExpansion` restricts #2119's full `boundaryExpansion` to this
source; `sourceExpansion_next` proves the first-return conjugacy after
whole-circle removal.

`originalSecondNext` sews those actual original source intervals to
the original third-input marked intervals. `expandedSecondNext` sews
the same labelled occurrences in the complete expansion.
`secondExpansion_next` transports every second exchange and boundary
step. `secondExpansion_remaining` identifies precisely the symbols
suppressed by the second sewing. `secondRemainingCircleEquiv` is the
resulting bijection of the second remaining cut-boundary circles,
with the original occurrence formula. This comparison retains interior
binding occurrences; it does not assert that they have already been
contracted in the actual second output.

`ResidualBindingCircles` proves a separate comparison directly on both
actual iterated prefoams. Every binding circle newly closed by either
first sewing embeds as a separate circular binding after its actual
second sewing. Every ordered side has its actual sewn facet attachment.
`firstClosedBinding_originalFacet` and
`otherFirstClosedBinding_originalFacet` compare each original occurrence
on those closed chains with that actual final attachment. Distinct
newly closed first bindings cannot be identified by the second sewing.

## Exact remaining comparison

The full open `WebPrefoam.Iso` is still unproved. In particular,
`secondRemainingCircleEquiv` compares expanded-original second sewings;
its codomain is not the boundary of `iteratedPrefoam`. The missing
identification must not be replaced by equality of facet labels.

1. Identify the expanded-original second remaining boundary with the
   actual second marked sewing's boundary. In the latter, each open
   continued binding side has a single segment, while the former retains
   its entire original finite interval. Regular positions already agree
   by `retainedSubdivision`; only binding intervals need the additional
   subdivision. A newly closed first binding side occurs in the
   expanded permutation but is a separate circular-binding boundary of
   the actual marked source. The actual embeddings and attachment
   comparisons for these separate circles are now proved above. The
   circle bijection still has to include them and prove all corner
   transitions. Whole-circle removal must continue to use the original
   selected subfamilies.
2. Instantiate the successive first-return/retained-exchange theorem
   from `BoundarySuppressionComposition` to identify that original
   second sewing with simultaneous original sewing and suppression.
   Construct the corresponding comparison for `otherSecond`, using
   `otherFirst`'s restored marking and its transported first-family
   selections; do not choose independent circle cuts.
3. Assemble the actual output interval/circle bijections, external
   vertices and cyclic flags, ordered corners and full binding
   quotients with #2116's mixed-sewn facet, boundary-count, genus and
   dot comparison into the full `WebPrefoam.Iso`.
4. Only then construct the rounded-Hom adapter, units and coherence
   consumed by #2033, followed by planar interchange. None is completed
   or replaced by an assumption here.

The obstacle is this actual contracted-output boundary comparison,
not existence of the other sewing order. No new structure field,
unconsumed mathematical condition, sorry, axiom, native_decide or
external admission is added. The inherited derived gluing existence
admission remains unchanged. Evaluation, saddle relations and radicals
remain outside this work. Main.lean, PLAN.md, ExoticS4.lean, dependencies
and upstream Lean/Lake are unchanged. No GitHub comments were posted.

Paper check: no new discrepancy is established in BHPW Figure 1,
l.478–487, stacking and rounded Hom at l.597–620, ordered closed
bindings at l.728–740, or F l.245–250 and 1272–1283. These remaining
Lean comparisons are formalization obligations. PI-013 preserves its
previous evidence, qualifications and open status, with this precise
scope appended.

## Validation

The final full local `nice -n 10 lake build` passed all 35,615 jobs,
without warnings. Full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each final command and includes all seven
new modules. Kernel dependency audits of all 70 new named declarations
report no `sorryAx`; the only reported axioms are `propext`,
`Classical.choice` and `Quot.sound`. `git diff --check` passed. Active
paper-issue IDs are unique after merging main. The seven new Lean modules
have 48–245 lines. The initial lint found two unnecessary simp attributes;
they were removed before the final full build, lint and kernel audit.
Prepared shared packages only and one lake process at a time were used
within the prescribed resource limits. Worktree build output is removed
after the final push. Nothing in #2121 has merged at the time this note
is written; it will be marked ready and squash auto-merge requested.

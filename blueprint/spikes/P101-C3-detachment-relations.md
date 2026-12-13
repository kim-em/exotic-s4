# C3 tube detachment relations

Worker `p101-c3-detachment-relations`; continuation of audit #2122 steps 1–3
for #2033. [PR #2147](https://github.com/kim-em/exotic-s4/pull/2147).
The branch was created from #2143 at `0d9fd44e7`, retaining its commits.
GitHub subsequently reported #2143 merged externally at 22:26 UTC on
13 December 2026 (`0ef5d7c02`); this worker did not merge it or change its
auto-merge setting. The independent arc-movie work of p100 is excluded.

## Proved

[`WebTubeDetachment.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebTubeDetachment.lean)
constructs the two local tube prefoams of BHPW (2.9), l.504–513, on the
common boundary of one blue circle and one red circle. Before detachment,
the cut surfaces are a blue disk, a blue annulus and a red annulus, with
one actual ordered circular binding. Afterwards they are separate blue
and red disks. The binding's positive blue side is the inner disk exactly
in the positive version of (2.9). The red annulus coefficient is computed
to be `-1`; the finite binding contraction gives the signed detached state.
Neither the sign nor a relation is assumed in assigning these states.

`boundaryState_attached`, `attached_eval` and `attached_eval_right` prove
the state equality and both actual whole-boundary closure equations.
The closing prefoam is arbitrary: no bound on its genus, dots, number of
facets, or internal bindings is imposed. `tubeRelation_mem_radicals` and
`webClosurePairing_tubeRelation` prove that each signed difference belongs
to both evaluation radicals against every original linear closing test.
The result holds over the full equivariant coefficient ring `Coeff R`,
for every commutative ring `R`, without division or characteristic assumptions.

`tubeSurfaceRelations` adds the two literal local tube differences to the
old sphere, dot and separating/nonseparating neck relations on this local
boundary. `tubeSurfaceRelations_le_radicals` proves the forward inclusion
for that generated submodule in both radicals. `tubeSurfaceClass_attached`
proves both tube equations inside this explicitly generated quotient;
`tubeSurfaceClosurePairing` descends the actual closure pairing through it.
`exists_reducedFacets_tubeRelation` retains the previous genus/dot reduction
in this enlarged quotient; it still permits multiply bounded facets and
other circular bindings.

The literal tube difference replaces the unused closed theta example as
the regression for the missing relations. The generic binding-count
projection and obstruction from #2143 are retained and consumed by
`tubeRelation_not_mem_surfaceRelations`:
for every nonzero commutative base ring, neither tube difference is in
the old relation submodule. Thus `surfaceRelations_lt_tubeSurfaceRelations`
proves strict enlargement by actual instances of (2.9). The nontriviality
assumption is confined to these nonvanishing/strictness assertions.

[`WebTubeInsertion.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebTubeInsertion.lean)
proves `partial_eval_signed`: either tube diagram may be partially sewn
to an arbitrary exterior along a full-incidence closed common web, and
the signed equation survives closure of the entire remaining boundary
against any compatible test. The proof uses the constructed complementary
prefoam and the already proved local closure equation. The complementary
test is independent of the varied tube's surfaces by definitional equality.
This insertion theorem concerns the first evaluation argument. The local
whole-boundary equations above concern both arguments.

## Remaining construction

This is a partial result, not a completion of requested audit steps 1–3.
The full embedded relation set has **not** been constructed: the new
submodule imposes the tube relations on their local circle boundary, not
all their embedded insertions on all web Homs. The existing signed saddle
closure equations for (2.10), l.514–523, remain separate. There is no new
proof here of all saddle insertions in both radicals or of the dot-moving
relation (2.8). Insertions along marked proper intervals remain separate
from the closed common-web insertion theorem.

The underlying `WebPrefoam` type records cut-surface incidence, genera,
dots and ordered bindings. It has no ambient embedding, relative isotopy
class or embedded compressing disks. The module `tubeSurfaceRelations`
must therefore not be called the full embedded local-relation kernel.
Its forward inclusion in both radicals does not prove the converse.

Still required are actual embedded cup and reflected-cap foams, the signed
duality and identity resolution (3.3)–(3.4) at BHPW l.1007–1038, and the
spanning reduction at l.1040–1067. Neither freeness/independence of the cup
basis nor full local kernel = radical is proved. No `HomQ` presentation,
identification with the same `FoamCat₀` coefficient Homs, grading shift
`#Σb/2`, `roundHomEquiv`, `round_comp`, `round_place`, `round_reflect`,
quotient associativity, units or interchange is constructed. None of these
outputs is inserted as a hypothesis or structure field.

## Paper check

The signs computed for the actual tube cut surfaces agree with BHPW
(2.9), l.504–513, and Remark 2.7, l.518–523. The red annulus has the
coefficient prescribed by §2.5, l.710–714. The paper's basis theorem at
l.594–595 uses the full embedded quotient, including (2.8)–(2.10), and its
spanning proof at l.1007–1067 uses the signed identity resolution. It is
not a statement about the smaller abstract quotient constructed here.
No false paper assertion or new paper gap was found; no paper-issue row
is added. Existing PI-013/PI-015 retain their scope.

## Validation

Final full local `nice -n 10 lake build` passed (35,703 jobs), and final
full local `nice -n 10 lake lint` passed for `ExoticS4.CILint`.
`python3 scripts/generate-lint-imports.py` ran immediately before each,
after the last Lean edit. Both new modules are in CILint. The kernel audit
of all 36 new named declarations reports only `propext`, `Classical.choice`
and `Quot.sound`, with no `sorryAx`. The Lean files have 357 and 63 lines.
`git diff --check` passes; filenames were checked against main, and
paper-issue IDs are unique after merging main. Shared packages only, one
Lake process at a time within the disk, memory and load limits. Build output
is removed after the final push.

Main.lean, PLAN.md, dependency pins, C3/C9/Detection sorries and inherited
standard topology admissions are unchanged. No new sorry, axiom,
native_decide, admission or unused hypothesis is introduced.

# C3 sphere and separating neck relations

Worker `p89-c3-round-hom-equiv`, continuing merged
[PR #2128](https://github.com/kim-em/exotic-s4/pull/2128) on main `d4abe9571`;
[PR #2135](https://github.com/kim-em/exotic-s4/pull/2135).
The ordered target is the embedded local-relation presentation and kernel
equality in [the C3 route audit](https://github.com/kim-em/exotic-s4/pull/2122),
before the rounded Hom comparison and quotient category laws.
The independent arc-movie construction in
[PR #2129](https://github.com/kim-em/exotic-s4/pull/2129) is excluded.

## Proved

[`SeparatingNeck.lean`](../../ExoticS4/Lib/Gl2/Blanchet/SeparatingNeck.lean)
constructs the cut and joined abstract facet surfaces. The two distinct cut
components are `none` and `some v` in `Option C`; joining their interiors
produces component `v` in `C`. Every other component is retained. Boundary
attachments are composed with this component map, genera and dots add on
the joined component, and all original boundary circles remain. There is
no restriction on their distribution between the two cut facets, including
empty boundary fibers. `joined_eulerChar` proves that joining subtracts
two from the sum of their Euler characteristics.

`blueState_neck` proves the separating blue neck formula, with one dot on
either cut facet and the correction `-h` times the undotted cut surface.
`redState_neck` proves the negative red neck formula. The proof regroups
the actual boundary factors over the joined component, isolates its trace
in the product of all facet traces, and proves the rank-two Frobenius
identity by its independent quadratic coordinates. It retains arbitrary
original genera and dots, over the full equivariant coefficient ring.
No localization, field assumption or restriction on characteristic is used.

[`WebSeparatingNeck.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebSeparatingNeck.lean)
places these replacements in an arbitrary original cut-boundary incidence.
The other color's facets, dots where applicable, ordered interval bindings,
internal circular bindings and corner permutations remain unchanged.
The relations are actual finite prefoam combinations, defined before
using evaluation. Their explicit disk expansions vanish. Consequently
each lies in both whole-boundary evaluation radicals, without assuming
symmetry of the reflected pairing. Their linear span and its sum with
#2128's dot and nonseparating neck relations vanish in both arguments
against every compatible original linear combination.

[`WebSphereRelations.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebSphereRelations.lean)
adjoins an actual new abstract closed component while retaining every
original facet and boundary attachment. The new blue component's arbitrary
genus and dots contribute its independent closed Frobenius trace; a red
component contributes its independent counit. In genus zero these give
sphere coefficients `0` for an undotted blue sphere, `1` for a once-dotted
blue sphere and `-1` for a red sphere. The three sphere combinations are
defined using those explicit constants, independently of evaluation.
Their disk expansions vanish, so their span lies in both radicals.

`surfaceRelations` combines sphere removal, dot reduction and both types
of neck cutting. `surfaceRelations_le_radicals` proves the forward inclusion
for this specified submodule. `webClosurePairing_surfaceRelations` states
vanishing against every original compatible linear combination in either
argument. All closing genera, dots, interval matchings and internal
circular bindings remain unrestricted.

## Remaining construction

These are abstract cut-surface calculations for the first kernel inclusion.
`WebPrefoam` still has no ambient embedding, relative isotopy or embedded
compressing disk. The new component replacement does not prove that an
arbitrary embedded facet admits the indicated neck cut in a ball, and
adjoining an abstract sphere does not construct its ambient placement.
No new field or hypothesis assumes those geometric assertions.

Still required are an embedded local-relation presentation, realization of
the local insertions, dot movement and red detachment in that presentation,
the red-over-blue cup foams and reflected caps with their dual pairing and
identity resolution, and reduction of every embedded foam modulo the local
relations. In particular the reverse kernel inclusion is unproved.
`surfaceRelations` is a specified submodule of abstract combinations; it is
not defined to be the evaluation radical or identified with the embedded
local-relation kernel.

`roundHomEquiv` with the same `FoamCat₀` coefficient Homs and the `#Σb/2`
shift therefore remains unconstructed. `round_comp`, `round_place`,
`round_reflect`, quotient associativity, both units and interchange remain
open in the geometric quotient. No raw open-prefoam associator is added.
The existing signed saddle calculations are retained: their abstract
whole-boundary closure identities prove both signs of (2.10), but do not
construct ambient representatives or the embedded quotient comparison.
C3, C9, Detection's joint existence and inherited topology admissions
are unchanged. No new sorry, axiom, native_decide or admission is added.
Main.lean, PLAN.md and dependency pins are unchanged.

## Paper check

BHPW (2.6) at lines 489–494 and (2.7) at 496–498 have exactly the sphere
coefficients, separating-neck signs and equivariant correction proved
here. Theorem 2.10 at 594–595 concerns the embedded quotient. The rounding
isomorphism (2.19), lines 616–620, includes its grading shift and does not
supply composition compatibility by itself. Theorem 2.13 at 757–779
requires preservation of all local relations and an embedded reduction for
the converse. Line 774 expressly leaves (2.10) as an exercise; its signed
scalar calculation is already available in
[`SignedSaddleEquations.lean`](../../ExoticS4/Lib/Gl2/Blanchet/SignedSaddleEquations.lean).
It is not assumed as a new hypothesis here.

No false assertion or new unjustified step in these paper passages was
found. The missing embedded constructions are limitations of the current
formalization, not new paper issues. The existing PI-013 and PI-015 scope
is unchanged; no new paper-issue row is warranted.

## Validation

Final full local `nice -n 10 lake build` passed (35,677 jobs), without
warnings, after merging main `6a1f4e558` including #2129. Final full local
`nice -n 10 lake lint` passed. CILint was regenerated immediately before
each command and imports all three new modules. The kernel axiom audit
of all 67 new named declarations reports only `propext`, `Classical.choice`
and `Quot.sound`, with no `sorryAx`. The Lean files have 240, 262 and 246
lines. `git diff --check`, relative documentation links and uniqueness of
main-table paper-issue IDs pass. Baseline full build and lint also passed
before the early draft claim. Prepared shared packages only; one Lake
process at a time within the prescribed resource limits. The worktree's
build output is removed after the final push.

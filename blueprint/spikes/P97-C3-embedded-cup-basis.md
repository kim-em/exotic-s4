# C3 surface relations and the embedded cup basis

Historical note for #2143. The successor work in
[P101-C3-detachment-relations.md](P101-C3-detachment-relations.md) replaces
the unused concrete theta example with the literal tube-detachment relation
as the regression proving strict enlargement of the old relation submodule.
The theta declarations and the assertions about them below describe #2143
before that replacement. The generic binding-count obstruction is retained
and used by the successor.

Worker `p97-c3-embedded-cup-basis`, based on main `dd3cd8e82` after
[#2139](https://github.com/kim-em/exotic-s4/pull/2139).
[PR #2143](https://github.com/kim-em/exotic-s4/pull/2143).
This is an obstruction in the available abstract quotient, found while
attempting steps 1–3 for #2033 in the
[#2122 audit](https://github.com/kim-em/exotic-s4/pull/2122).
Those steps remain unproved. The independent arc-movie work in #2142 is excluded.

## Proved

[`WebBindingCount.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebBindingCount.lean)
defines `bindingCountProjection`: on the original free prefoam module it
retains precisely generators with a chosen number of internal circular
bindings. Each of the seven specified relation families is homogeneous for
this count: dot reduction, blue and red nonseparating neck cutting, blue and
red separating neck cutting, and blue and red sphere removal. Hence each
projection preserves the whole generated `surfaceRelations` submodule.
The same submodule lies in the kernel of the existing formal disk expansion.
These assertions retain arbitrary external web incidence and facet genera.

Every disk expansion has no internal circular bindings, so every positive
binding-count projection kills it. Consequently, if a prefoam has a positive
binding count and nonzero disk expansion, its difference from that expansion
cannot belong to `surfaceRelations`. The same difference belongs to both
evaluation radicals by the existing whole-boundary pairing identities.
These are conclusions about explicitly constructed maps and submodules;
no spanning or nondegeneracy conclusion is introduced as a hypothesis.

The concrete example uses the existing `WebCutBoundary.elementary` constructor
on the empty web, with one internal binding circle, three disk facets, one dot
on the positive blue disk and none on the negative disk. Its ordered binding
contraction is `+1`. `BindingCountExample.theta_expansion` proves directly that
its formal disk expansion is the empty filling with coefficient one.
For every nontrivial commutative base ring, its difference from that expansion
is in both evaluation radicals but outside `surfaceRelations`.
Thus `surfaceRelations_lt_radicals` and `surfaceRelations_lt_webRadical` prove
strict inclusions already for the empty web. The nontriviality assumption is
necessary: over the zero ring every combination vanishes.

`surfaceToWebState` is the natural map from the specified surface-relation
quotient to the existing evaluation-radical quotient, defined from the proved
forward inclusion. `BindingCountExample.surfaceToWebState_not_injective`
proves that this map is not injective. It cannot be used as `roundHomEquiv`.
The example is an abstract incidence construction; no embedded realization or
new ambient isotopy theorem is claimed.

## Remaining construction

This does not contradict #2139: that PR proved only genus/dot reduction and
explicitly left internal bindings, detachments and embedded foams unresolved.
The instruction to apply that reduction to embedded foams needs an additional
comparison with the embedded local insertions. The current `WebPrefoam`
records abstract cut-surface incidence, not an embedding in the thickened
disk, a relative isotopy class, or embedded compressing disks. Its
`surfaceRelations` explicitly omits red detachment and dot movement across
bindings. Merely equating its kernel with the evaluation radical would be
false, as the example proves.

A completion needs an actual embedded local-relation quotient (or a proved
presentation of it), embedded detachment and dot-moving insertions, and the
red-over-blue cup and reflected-cap foams with their signed identity
resolution. That resolution is BHPW (3.4), not just the facet-genus induction.
Then prove the duality (3.3), the spanning identity and the full local-kernel
equality, retaining the shift `#Σb/2`. The comparison must land in the same
`FoamCat₀` coefficient Homs and respect composition on matching generators.
Only after that comparison is constructed can composition, planar placement,
reflection, associativity, both units and interchange be transported.
None of those missing constructions is postulated here. There is no
`roundHomEquiv`, `round_comp`, `round_place`, `round_reflect`,
`quotient_assoc`, `quotient_unit` or `quotient_interchange` in this PR.

Main.lean, PLAN.md, the C3/C9/Detection sorries, inherited topology admissions,
and dependency pins are unchanged. No new sorry, axiom, native_decide,
admission, structure field or unused mathematical hypothesis is added.

## Paper check

BHPW Theorem 2.10 at 594–595 concerns the full embedded quotient by
(2.6)–(2.10), including detachments at 504–523. Proposition 2.9 at 584–585
compares foams with isotopic underlying surfaces up to a sign and dualizing
dots. Lemma 3.8 at 1007–1021 gives cup/cap duality (3.3) and the identity
resolution (3.4). Its proof at 1024–1038 uses the comparison foams and neck
cutting. The spanning proof at 1040–1067 uses that identity resolution.
The rounded-Hom identification and grading shift occur at 616–620;
reflection at 621–627. Nothing in those passages identifies the current,
smaller abstract `surfaceRelations` with the full embedded relation kernel.
The theta sign agrees with Example 2.12 at 749–761.

No false paper assertion or new paper gap was found. The strictness is a
formalization obstruction in an intentionally incomplete relation submodule,
so no new row is added to `blueprint/paper-issues.md`. PI-013/PI-015 retain
their existing scope.

## Validation

Final full local `nice -n 10 lake build` passed (35,687 jobs), and final
full local `nice -n 10 lake lint` passed for ExoticS4.CILint.
`python3 scripts/generate-lint-imports.py` ran immediately before each,
after the final source edit; CILint includes the new module. One line-length
warning and one unnecessary simp attribute were fixed before the final
successful checks. The final kernel audit of all 27 new named declarations
reports only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
Baseline full build (35,685 jobs) and full lint also passed before the draft
claim. `git diff --check`, unchanged Main.lean/PLAN.md, valid note links and
unique main-table paper-issue IDs are checked. Shared packages only, one
Lake process at a time within disk, memory and load limits. The new module
has 337 lines. Worktree build output is removed after the final push.

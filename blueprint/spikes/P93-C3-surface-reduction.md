# C3 reduction modulo the specified surface relations

Worker `p93-c3-round-hom-basis`, starting at main `37bbc80fb` after
[#2135](https://github.com/kim-em/exotic-s4/pull/2135), and updated to
main `6eddd4002`, including #2136.
[PR #2139](https://github.com/kim-em/exotic-s4/pull/2139).
This is partial progress on the spanning part of step 1 of
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), for #2033.
The independent arc-movie construction in #2136 is unchanged.

## Proved

[`WebSurfaceReduction.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebSurfaceReduction.lean)
uses the quotient of compatible abstract prefoam combinations by the existing,
explicitly generated `surfaceRelations`. It is not the evaluation-radical
quotient and is not identified with the embedded local-relation quotient.

`surfaceClass_dotAt`, `surfaceClass_blueHandle`, and
`surfaceClass_redHandle` give the dot reduction and nonseparating neck
identities in this quotient. The blue handle has the two terms with
coefficients `2` and `-h`; the red handle changes the sign. These equations
use membership of the actual prefoam differences in the generated relation
submodule, independently of evaluation.

`surfaceClass_mem_of_reduced` proves termination of the reduction for an
arbitrary compatible abstract prefoam. The natural-number weight is twice
the sum of blue facet genera, plus the sum of blue dots, plus the sum of red
facet genera. Every term on the right of a dot or handle reduction has
strictly smaller weight; in particular a blue handle replacement may add
one dot and still decreases the weight. No component is omitted, including
closed facets. Each elementary replacement retains the original component
sets, boundary attachments, circular bindings, interval matchings and
ordered corners.

`span_reducedFacets` proves that classes with genus-zero blue and red
facets and at most one dot per blue facet span the whole specified quotient.
`exists_reducedFacets_expansion` extracts finite coefficients over the
original equivariant coefficient ring. No field, localization, division by
two or characteristic restriction is used.

`exists_reducedFacets_relation` is the corresponding statement in the
original free module: for every combination `x`, there is a finite reduced
combination `y` such that `x - y` belongs to `surfaceRelations`.
`exists_reducedFacets_closure_expansion` additionally proves, for the same
`y`, equality against every original compatible closing combination in
both arguments. The closing combination still has arbitrary genera, dots
and bindings. `surfaceClosurePairing` descends the actual pairing through
the specified surface relations in both arguments, using #2135's forward
inclusion; it is not asserted to be nondegenerate.

## Remaining construction

This completes the genus and higher-dot part of the spanning argument,
not the requested cup-basis spanning theorem (a). Genus zero does not imply
that a facet is a disk. Multiply bounded facets, isolated spheres, internal
bindings and interval matchings remain in the spanning family. The proof
uses only the dot and nonseparating neck generators within
`surfaceRelations`; it does not assume an embedded separating cut.

The inherited `WebPrefoam` type records abstract cut-surface incidence,
without ambient embeddings, relative isotopy or embedded compressing disks.
The inherited `surfaceRelations` does not impose dot movement across
bindings, red detachment or relative isotopy. Thus neither this reduction
nor #2125's disk expansion in the radical quotient supplies an embedded
cup/reflected-cap representative or the local cup-basis reduction.
Those are the next constructions; no missing output is inserted as a
hypothesis, and the radical is not defined to be the local-relation kernel.

The actual red-over-blue cups, reflected caps and their dual evaluation,
independence, the equality of the full local-relation kernel and radical,
and identification with the same `FoamCat₀` coefficient Homs all remain.
Consequently `roundHomEquiv`, its `#Σb/2` grading shift,
`round_comp`, `round_place`, `round_reflect`, and quotient associativity,
both units and interchange are unproved. No raw open-prefoam associator
is added. Main.lean, PLAN.md, dependency pins, C3, C9, Detection's joint
existence and inherited topology admissions are unchanged. No new sorry,
axiom, native_decide, admission or unused mathematical hypothesis is added.

## Paper check

BHPW (2.7)–(2.8), lines 496–502, has the nonseparating neck signs and
equivariant dot correction used here. Lines 775–779 use positive-genus
reduction followed by the sphere and dot formulas in the closed case.
Theorem 2.10 at 594–595 is the stronger embedded cup-basis statement;
(2.19) at 616–620 includes the grading shift. Proposition 2.9 at 584–585
and the cup/cap proof at 1007–1067 are still needed for the proposed
comparison. No false paper assertion or newly unjustified paper step is
found. The outstanding embedded constructions are formalization gaps,
so no new paper-issue row is added; PI-013 and PI-015 retain their scope.

## Validation

Final full local `nice -n 10 lake build` passed (35,685 jobs), and final
full local `nice -n 10 lake lint` passed. CILint was regenerated immediately
before each check, after the final Lean edit, and imports the new module.
The first full lint found one unnecessary simp attribute; it was removed
before the final successful build and lint. All 22 new named declarations
have only `propext`, `Classical.choice` and `Quot.sound` as kernel axioms,
with no `sorryAx`. `git diff --check`, unchanged Main.lean/PLAN.md and
unique main-table paper-issue IDs are checked. The new module has 299 lines. Baseline full local build
(35,677 jobs) and full local lint passed before the early draft claim.
Prepared shared packages only, one Lake process at a time, prescribed
resource limits. Worktree build output is removed after the final push.

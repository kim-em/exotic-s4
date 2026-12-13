# C3 facet relations and the embedded quotient

Worker `p86-c3-local-relation-kernel`, continuing
[PR #2125](https://github.com/kim-em/exotic-s4/pull/2125) on main `a10d55c10`;
[PR #2128](https://github.com/kim-em/exotic-s4/pull/2128).
The target is step 1 of [#2122](https://github.com/kim-em/exotic-s4/pull/2122)
for [#2033](https://github.com/kim-em/exotic-s4/pull/2033).
This PR proves cut-surface calculations for part of the forward kernel
inclusion. It does not complete the embedded kernel equality.

## Proved

[`WebFacetRelations.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebFacetRelations.lean)
constructs three explicit families of finite prefoam combinations:

- Dot reduction on a chosen blue facet: `x^(d+2) = h*x^(d+1) + t*x^d`.
  In the existing coefficient convention `h = e₁`, `t = -e₂`.
- Blue nonseparating neck cutting: a chosen facet of genus `g+1` and
  `d` dots equals twice the genus-`g` facet with `d+1` dots minus `h`
  times the genus-`g` facet with `d` dots.
- Red nonseparating neck cutting: a chosen red facet of genus `g+1`
  equals minus the genus-`g` facet.

Each replacement retains the original connected components and every
boundary attachment. All other facet genera and dots, internal circular
bindings, oriented interval bindings and ordered blue corners remain.
There is no genus bound, field assumption or characteristic restriction.
The proof checks the connected Frobenius coefficients, isolates the chosen
facet in the original product, contracts the original circular bindings,
and applies the explicit disk expansion from #2125.

`dotRelation`, `blueHandleRelation` and `redHandleRelation` are defined by
these actual abstract facet replacements, independently of evaluation.
`facetRelations` is their linear span. `facetRelations_le_radicals` proves
that this span lies in **both** the left and right evaluation radicals.
`webClosurePairing_facetRelations` states the resulting vanishing against
any original compatible finite combination in either argument. The closing
prefoams may have arbitrary genera, dots and internal bindings; symmetry
of the reflected pairing is not assumed. The new `flip_comp_diskExpansion`
is the right-argument counterpart of #2125's expansion identity.

## Remaining construction

The embedded local-relation kernel equality remains the first unmet target.
`WebPrefoam` records abstract cut-surface incidence, not an ambient embedding
or relative isotopy. Its universal quotient is not renamed the embedded
local-relation quotient. Likewise, `facetRelations` is only the explicitly
specified subset of abstract facet relations above, not all embedded local
relations, not the evaluation radical by definition, and not a proposed
replacement for the missing embedded presentation.

The new formulas are cut-surface calculations for local necks when those
necks are geometrically supplied. Changing an abstract facet genus does
not prove that an arbitrary embedded facet admits a neck cut in a ball.
Sphere removal, separating neck cutting, dot movement across a binding,
red detachments, relative isotopy and embedded local insertions still need
to be included in the geometric presentation. The existing signed saddle
calculations remain available; they do not construct that presentation.

In particular, the actual red-over-blue cup foams, reflected dual caps,
their pairing and resolution of the identity, and reduction of every
embedded foam modulo the local relations remain unconstructed. The reverse
kernel inclusion is not proved. One must construct this embedded reduction
before identifying rounded Homs with the same `FoamCat₀` coefficient Homs,
including the `#Σb/2` grading shift. No `roundHomEquiv`, `round_comp`,
`round_place`, `round_reflect`, `quotient_assoc`, `quotient_unit` or
`quotient_interchange` is declared. Signed open marking, motion and pasting,
spatial recovery and full-bar self-gluing remain later requirements.

## Paper check

BHPW (2.7)–(2.8), lines 496–502, gives the signs and equivariant correction
used here. Theorem 2.10 at 594–595 is a basis theorem for the **embedded**
quotient. Rounding at 616–620 is an isomorphism of graded modules and does
not itself prove composition compatibility. Theorem 2.13 at 757–779 first
checks preservation of the local relations and then uses Proposition 2.9
and blue neck cutting for the converse. At 774 the paper expressly leaves
the signed saddle calculation as an exercise. The present three relation
families address only some cut-surface calculations for the first direction.

No false paper assertion or new unjustified paper step was found in these
passages. Missing Lean constructions are not a new paper issue; PI-013
and PI-015 retain their existing scope. No admission, axiom, native_decide,
structure obligation or unused mathematical hypothesis is added. Existing
C3, C9 and Detection sorries and external topology admissions remain.
Main.lean, PLAN.md and the dependency files are unchanged.

## Validation

Final full local `nice -n 10 lake build` passed (35,621 jobs), without
warnings; final full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each command and imports the new module.
All 46 new named declarations have only `propext`, `Classical.choice` and
`Quot.sound` as kernel axioms, with no `sorryAx`. `git diff --check` and
relative note links passed. The Lean module has 489 lines. Baseline full
build and lint also passed before opening the claim draft. Prepared shared
packages only, one Lake process at a time, within the prescribed disk,
available-memory and load limits. Worktree build output is removed after
the final push.

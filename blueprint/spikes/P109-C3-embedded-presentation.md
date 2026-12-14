# C3 geometric quotient and interval dot movement

Worker `p109-c3-embedded-presentation`, based on #2151 (now merged), following the
ordered route in #2122 for #2033. This work does not duplicate #2150's
arc movie construction.

The abstract Blanchet evaluation uses only ordered bindings, facet genera,
boundary attachments and dots. It therefore needs no ambient embedding.
However `HomQ` in #2122 denotes the quotient of embedded foams with corners
by relative ambient isotopy and BHPW (2.6)–(2.10), not the evaluation-radical
quotient of all abstract prefoams. These quotients have not been identified.

The first missing geometric theorem is cup-basis **spanning** in that
local-relation quotient: BHPW Proposition 2.9, lines 584–591, and Lemma 3.8,
lines 1007–1042, compare embedded blue and red surfaces by bicolored isotopy
and prove the cylinder expansion (3.4). The proof of Theorem 2.10, lines
1043–1067, then inserts that expansion around an arbitrary foam. Abstract
facet genus reduction alone does not give this identity. Independence uses
closed evaluations of cups and reflected caps; after spanning, their
nondegenerate pairing proves that the local-relation kernel is the radical.
The combinatorial scalar calculation supplies the evaluation part of this
argument, not the embedded spanning assertion.

Rounding (2.19), lines 616–620, uses the identification of the thickened
disk with a ball relative to its prescribed product boundary. To identify
its target with the *same* `FoamCat₀` Homs, one must identify geometric cups
and their stacking coefficients with those in `MatchingModel.homEquiv_comp`.
For `round_comp` one must compare actual stacking along proper intervals;
whole closed-web insertion alone cannot do this, even for one blue arc.
For `round_place` one must retain the ambient planar placement and product
collars and show that forgetting them commutes with substitution. Reflection
has the same relative boundary requirement. Once these equalities and the
faithful comparison hold, quotient associativity, units and interchange
can be transported algebraically without a raw-prefoam associator.

The smallest adequate geometric addition fixes actual embedded disk webs
and their product collars, and supplies an embedded (or complete relative
movie) presentation of their fillings. It needs its forgetful
map to abstract prefoams, actual relative isotopy and local-relation
submodule, together with the cylinder expansion and placement comparison
proved for that presentation. An `Embedding` field alone would not prove
these statements. Defining `HomQ` to be the radical quotient would assume
the missing identification. No such identification is claimed here.

This is an implementation gap, not a counterexample to the paper. Existing
paper-issue qualifications for the signed open comparison remain applicable.


## Proved in #2155

[`BoundaryDotAction.lean`](../../ExoticS4/Lib/Gl2/Blanchet/BoundaryDotAction.lean)
proves that adding a dot to any blue facet acts by the dot matrix on any
chosen boundary circle of that facet. Every other boundary factor,
original genus and dot is retained.

[`BindingDotContraction.lean`](../../ExoticS4/Lib/Gl2/Blanchet/BindingDotContraction.lean)
separates the two coordinates of any binding in the full finite state sum
and proves dot movement with every other state arbitrary. Consequently
`ClosedPrefoam.eval_addDot_binding` holds for every closed prefoam over
every commutative base ring, including when its two incident blue facets
coincide.

[`WebBindingDotMovement.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebBindingDotMovement.lean)
tracks the added dot to its actual sewn facet and identifies the closed
binding through original representatives. `closedWebComposite_dot_move`
proves BHPW (2.8) at every original interval or circular binding against
every compatible whole-boundary closing prefoam. The literal three-term
combination belongs to both evaluation radicals, and
`webState_interval_dot_move` gives the interval-binding state equation.
`inserted_bindingDotRelation_mem_radicals` preserves the relation under
actual insertion along any full-incidence closed common web. Proper
interval seams of a rounded disk Hom are still a further comparison.

## Remaining construction

The audit's steps 1–3 are not completed. There is still no geometric
`HomQ`, cup-basis spanning in its local-relation quotient, independence
comparison for those geometric cups, equality of its relation kernel with
the radical, or `roundHomEquiv` with the same `FoamCat₀` Homs. The
composition, placement and reflection comparisons and quotient laws have
not been transported. The smallest geometric addition described above
has been identified but not constructed in this PR. Introducing its
spanning and placement statements as hypotheses would leave precisely
the requested paper-specific work assumed.

The remaining BHPW (2.9)–(2.10) work is their use as local relations in
this geometric presentation and the bicolored isotopy/cylinder expansion.
The abstract tube and saddle evaluation signs are already supplied by
#2147 and #2151. They do not themselves give the cylinder identity (3.4).
#2139's reduced facets still permit multiple boundary components and
bindings. `WebBindingCount.lean` proves that its specified surface
relations preserve the internal circular-binding count; the new dot-moving
combination also keeps that count. Thus surface genus/dot reduction is
not yet a reduction to the geometric cups.

No new paper discrepancy is established at BHPW 500–523, 584–595,
616–627, 762–779 or 1007–1067. The missing constructions are gaps in the
formalization. No new axiom, admission or `sorry` is added. Kernel checks
of the six principal new results report only `propext`, `Classical.choice`
and `Quot.sound`. The existing C3, C9 and Detection joint-existence
`sorry` declarations remain unchanged, as do `Main.lean` and `PLAN.md`.

Validation: regenerated `ExoticS4/CILint.lean` immediately before the final
full `lake build` (35,769 jobs), which passed, and regenerated it again
immediately before the final full `lake lint`, which passed. The new Lean
files have 166, 140 and 202 lines respectively. Main was merged and the
paper-issue table checked for duplicate IDs; none were found.

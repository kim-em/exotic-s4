# C3 geometric quotient and interval dot movement

Worker `p109-c3-embedded-presentation`, based on #2151, following the
ordered route in #2122 for #2033. This work does not duplicate #2150's
arc movie construction.

The abstract Blanchet evaluation uses only ordered bindings, facet genera,
boundary attachments and dots. It therefore needs no ambient embedding.
However `HomQ` in #2122 denotes the quotient of embedded foams with corners
by relative ambient isotopy and BHPW (2.6)–(2.10), not the evaluation-radical
quotient of all abstract prefoams. These quotients have not been identified.

The first missing geometric theorem is cup-basis **spanning** in that
local-relation quotient: BHPW Proposition 2.9, lines 582–590, and Lemma 3.8,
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

The smallest adequate geometric addition is an embedded (or complete
relative movie) presentation on these disk boundaries, with its forgetful
map to abstract prefoams, actual relative isotopy and local-relation
submodule, together with the cylinder expansion and placement comparison
proved for that presentation. An `Embedding` field alone would not prove
these statements. Defining `HomQ` to be the radical quotient would assume
the missing identification. No such identification is claimed here.

This is an implementation gap, not a counterexample to the paper. Existing
paper-issue qualifications for the signed open comparison remain applicable.

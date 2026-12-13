# Embedded disk webs and product collars for C3

Worker `p114-c3-embedded-disk-foams`, continuing open
[#2155](https://github.com/kim-em/exotic-s4/pull/2155) at `0e375c928c`.
The target is steps 1–3 of the route for #2033 in #2122.

The first construction is actual planar disk webs and their product
collars, followed by embedded fillings and the comparison with abstract
prefoams. BHPW Proposition 2.9 (584–591), Lemma 3.8 (1007–1038) and
Theorem 2.10 (1040–1067) must be proved in that geometric presentation.
The existing radical disk expansion is not the cylinder identity in the
local-relation quotient. No spanning or placement theorem is assumed.

The spherical diagram work in #2161 is excluded. Existing `Lib/Movie`
normal graphs, projections and crossing constructions will be reused
where needed. Main.lean and PLAN.md remain unchanged.

This is the initial draft claim. The embedded quotient, cup basis,
`roundHomEquiv` with the same `FoamCat₀` Homs, composition, placement,
reflection and quotient laws are not yet constructed. No new paper
error is established by this initial audit.

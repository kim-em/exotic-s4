# C3 local relations and cup-basis comparison

Worker `p105-c3-full-relations-basis`, based on main `7d3b8c402`, after
[#2147](https://github.com/kim-em/exotic-s4/pull/2147).
This claims continuation of steps 1–3 in the
[#2122 route audit](https://github.com/kim-em/exotic-s4/pull/2122).
The independent arc-movie construction of p104 is excluded.

The requested target is the full embedded quotient by BHPW (2.6)–(2.10),
the cup/reflected-cap basis and its identification with the same
`FoamCat₀` coefficient Homs, followed by composition, placement, reflection
and quotient category laws. No such completion is claimed at this draft stage.
The current `WebPrefoam` records abstract incidence, genera and dots;
an ambient embedding and a presentation by embedded local insertions
remain additional constructions.

Baseline full local `nice -n 10 lake build` and `nice -n 10 lake lint`
passed after regenerating `ExoticS4/CILint.lean` immediately before each.
Final verification will follow the last source edit.

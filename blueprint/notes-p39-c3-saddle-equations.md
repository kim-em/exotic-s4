# Sewn facets for the signed saddle equations

Worker `p39-c3-saddle-equations` continues the precise comparison left in
[#2075](https://github.com/kim-em/exotic-s4/pull/2075). The order is the sewn
facet and genus comparison, the two signed equations of BHPW (2.10),
l.514–523, and preservation under gluing at l.774. No associativity is
claimed. Composition must use the incoming/outgoing convention being
corrected in [#2078](https://github.com/kim-em/exotic-s4/pull/2078).

This branch starts at #2075's commit `195021547`. Its prerequisite is
#2075; the target is the upstream default branch `main`. The initial full
local build and lint passed after regenerating `ExoticS4/CILint.lean`
immediately before each command. Final validation will be repeated.

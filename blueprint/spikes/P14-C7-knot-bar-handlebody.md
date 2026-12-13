# Initial knot-bar handlebodies and the stabilization obstruction

Worker `p14-c7-knot-bar-handlebody` claims the first consumer of the unapproved
relative Heegaard admission in draft [#2043](https://github.com/kim-em/exotic-s4/pull/2043).
The consumer remains draft, with no auto-merge, pending decision 09.
The word and basing prerequisite [#2041](https://github.com/kim-em/exotic-s4/pull/2041)
has merged and is included through main.

The admitted statement provides initial relative splittings on both actual
marked knot bars, with both complete disk systems. It provides no stabilization
operation, marked free basis for the positive inclusion, or framed surgery link.
The first additional standard construction needed is smooth relative
stabilization, including its effect on the inclusion of the positive handlebody.
No such construction will be admitted in this consumer. The precise statement,
references, genus restriction, and remaining paper-specific comparisons will be
recorded here after checking the interfaces.

Main.lean, PLAN.md and the independence condition are unchanged. No GitHub
comments are posted. The baseline full local `lake build` (34,913 jobs) and
`lake lint` passed after regenerating `ExoticS4/CILint.lean` immediately before
each command; final validation will be repeated after the Lean changes.

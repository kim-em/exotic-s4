# C3 cup basis and the embedded comparison

Worker `p97-c3-embedded-cup-basis`, based on main `dd3cd8e82` after
[#2139](https://github.com/kim-em/exotic-s4/pull/2139).
This work claims steps 1–3 for #2033 in the
[#2122 audit](https://github.com/kim-em/exotic-s4/pull/2122).
The independent arc-movie work in #2142 is excluded.

The target is the embedded local-relation quotient, its cup/reflected-cap
basis and comparison with the same coefficient Homs. The current abstract
surface reduction does not by itself construct embedded compressing disks,
red-over-blue cups or the identity resolution BHPW (3.4).
Precise proved scope and remaining constructions will be recorded here.

Baseline full local `lake build` and `lake lint` passed, regenerating CILint
immediately before each. No new admission or mathematical hypothesis is
introduced. Main.lean and PLAN.md remain unchanged.

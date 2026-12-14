# C3 fixed radial collars and diagram assembly

Worker `p146-c3-diagram-assembly`, continuing merged
[#2241](https://github.com/kim-em/exotic-s4/pull/2241).

The first construction replaces the quadratic crossing smoothings by smooth
arcs that agree with the original radial branches on fixed endpoint
neighborhoods. Regular two-port pieces and the global diagram follow.
The independent saddle-prefoam construction in #2240 is excluded.

The baseline full local `lake build` (36,093 jobs) and `lake lint` passed,
with `ExoticS4/CILint.lean` regenerated immediately before each command.
Final constructions will receive full build and lint before readiness.

No new sorry, axiom or cited statement is permitted. Main.lean and PLAN.md
remain unchanged. No GitHub comments. The stopping condition is the
calibrated signed sweep-around comparison at F 1297–1298; neither snake
identity supplies that comparison.

# C7 exterior-first splitting continuation

Worker `p113-c7-exterior-first-resume`, based on
[#2148](https://github.com/kim-em/exotic-s4/pull/2148), `9d77b7e90f`.
The requested work is the exterior identification and boundary-handle
attachment at X 1445–1451, complete bar splitting and disk systems, and
stabilization preserving the exterior data for X 3421–3425 and 3532–3541.
The planar-pants construction is excluded.

The initial full local `lake build` and `lake lint` passed with CILint
regenerated immediately before each command. The PR is a draft claim;
the requested complete splitting is not yet proved. Auto-merge stays off.

The compact bar is the actual annulus pushout in
`MarkedAnnulusAttachment.lean`, with the atlas in `SatelliteBarAtlas.lean`.
The first construction being checked separates the retained planar region
from the height interval and presents the actual compact cut complement
as its annulus attachment to the original exterior. The subsequent collar
absorption, movement of the feet, smooth surface junction, complete disk
systems and preservation through stabilization still require proofs.

No additional cited statement, admission or mathematical hypothesis is
authorized. `exists_relativeHeegaardSplitting` is retained exactly as in
[#2130](https://github.com/kim-em/exotic-s4/pull/2130). `Main.lean` and
`PLAN.md` remain unchanged. No GitHub comments.

No new error or gap in the paper has been established. The missing
constructions are formalization obligations, not counterexamples to the
paper's boundary-handle argument.

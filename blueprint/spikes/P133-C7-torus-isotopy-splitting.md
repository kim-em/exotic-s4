# C7 torus disk matching and the exterior splitting

Worker `p133-c7-torus-isotopy-splitting`, stacked on
[#2202](https://github.com/kim-em/exotic-s4/pull/2202) at `d0f90f97e`.
This work retains #2148's selected products and original smooth upper disks.
The independent planar cuffs belong to p130 and are excluded.

The first objective is an ambient isotopy of the original boundary torus
matching both absorbed handle feet to the selected lower disks, including
boundary circles and compatible parametrizations (X 1445–1451).
The boundary is explicitly `Circle × Circle`; the selected lower disks
are obtained through a topological complete-compression homeomorphism.
Consequently their coordinate maps need not be affine or smooth.
The supported extension relative to the original splitting is already
proved in #2202.

Subsequent objectives are the genus-`h+1` bar splitting retaining
`Sigma_K`, its complete positive and negative disk systems of sizes
`h+1` and `h-1`, compatible stabilization in the exterior (X 1456–1461),
and the adapter into #2149. No complete splitting is claimed at this stage.

No new admission, cited statement, axiom or geometric existence
hypothesis is authorized. `exists_relativeHeegaardSplitting` stays exactly
as in #2130. `Main.lean` and `PLAN.md` remain unchanged. This PR stays
draft with auto-merge disabled, as explicitly requested.

Baseline validation: full local `nice -n 10 lake build` passed (34,955 jobs)
and `nice -n 10 lake lint` passed. The lint imports were regenerated
immediately before each command. Final validation and the precise proved
statements will be recorded after the Lean changes.

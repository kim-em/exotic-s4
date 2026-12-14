# C7 collar reparametrization after retained-annulus straightening

Worker `p120-c7-collar-reparam`, explicitly stacked on
[#2168](https://github.com/kim-em/exotic-s4/pull/2168) at `0173490b82`.
Target main. Keep draft and auto-merge disabled. All prerequisites of
#2168 must merge first. No GitHub comments.

The task is the exterior-compatible construction at X 1445–1451 and
1456–1461, retaining the same exterior splitting used in Section 6.4
([#2159](https://github.com/kim-em/exotic-s4/pull/2159)). First construct
radial coordinates on the straightened retained planar annulus, relative
to the original outer cuff, then absorb its product into the exterior
collar. Transport both actual feet to #2148's selected lower disks before
constructing the complete bar splitting and its stabilization and adapter
to #2149. The independent planar cuffs belong to p119 and are excluded.

This initial claim does not assert any of those remaining constructions.
No new admission or substitute geometric hypothesis is authorized.
`exists_relativeHeegaardSplitting`, `Main.lean` and `PLAN.md` remain unchanged.

Baseline validation: generated CILint immediately before full local
`nice -n 10 lake build` (34,935 jobs), which passed, and again immediately
before full local `nice -n 10 lake lint`, which passed. Final validation
will be repeated after implementation.

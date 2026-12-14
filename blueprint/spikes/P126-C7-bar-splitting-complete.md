# C7 exterior-compatible bar splitting after collar absorption

Worker `p126-c7-bar-splitting-complete`, explicitly stacked on
[#2176](https://github.com/kim-em/exotic-s4/pull/2176) at `da5ef5151`.
Target main; keep DRAFT and auto-merge disabled. All prerequisites of
#2176 must merge first. No GitHub comments.

The task is the exterior-first splitting at X 1445–1451, its stabilization
at 1456–1461, and retention of the same splitting for Section 6.4 at
3421–3425 and 3532–3541, as audited in
[#2159](https://github.com/kim-em/exotic-s4/pull/2159).
The planar cuffs belong to p125 and are excluded.

The first construction will localize #2176's collar absorption relative to
the given exterior splitting. Its current fixed physical collar need not
avoid the splitting surface or old co-core neighborhoods. Scaling its
normal coordinate permits a sufficiently small closed collar rectangle;
the boundary formula for the actual feet is unchanged by this scaling.

The boundary matching to #2148's selected lower disks, complete smooth
surface and co-core systems, exterior-supported stabilization, and adapter
to #2149 remain required. No complete bar splitting is claimed at this
initial draft. The relative Heegaard existence statement from #2130,
Main.lean and PLAN.md will remain unchanged. No new sorry, axiom or cited
statement is authorized or planned.

Baseline validation: regenerated CILint immediately before the full local
`nice -n 10 lake build` (34,945 jobs), which passed, and again immediately
before the full local `nice -n 10 lake lint`, which passed. Final validation
will be repeated after the last Lean edit. Candidate filenames were checked
against main and all available open PR references. Shared package tree;
one Lake process at a time within the disk, available-memory and load limits.

Paper check: no new discrepancy established in the cited passages. The
remaining constructions are formalization obligations, and PI-040's
independent surgery-ribbon qualification remains open.

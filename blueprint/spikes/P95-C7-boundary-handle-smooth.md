# C7: smooth coordinates for the actual boundary handle

Worker `p95-c7-boundary-handle-smooth`, stacked on
[#2138](https://github.com/kim-em/exotic-s4/pull/2138) at `df53da6dd`.
Keep draft, with auto-merge disabled. No GitHub comments.

The requested construction is step 1 of the C7 audit: identify and round the
actual feet smoothly, extend the negative product to the Heegaard surface,
attach to the positive handlebody with both complete disk systems, and retain
the decomposition used by X 3421–3425 and 3532–3541. The consumer in #2045
can be replaced only after the exterior-first splitting is constructed.

The first verification concerns the native band coordinates in the actual
smooth bar atlas, including their agreement with the original foot and
co-core inclusions. Euclidean smoothness alone does not prove smoothness
through the four cuff corners. No missing comparison is assumed.

Baseline full local `nice -n 10 lake build` (34,915 jobs) and
`nice -n 10 lake lint` passed. CILint was regenerated immediately before
each. Final validation follows the last Lean edit.

The checked `exists_relativeHeegaardSplitting` from #2130, `Main.lean` and
`PLAN.md` are unchanged. No new cited statement, `sorry`, `axiom`, or
`native_decide` is permitted. The Lean skill named in the shared brief is
not installed; the pinned toolchain and repository checks are used.

Paper check: X 1445–1451, 3421–3425 and 3532–3541. No new paper error is
asserted at claim stage; smooth comparisons remain formalization work.

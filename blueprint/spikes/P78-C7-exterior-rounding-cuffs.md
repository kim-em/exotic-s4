# P78: C7 exterior fundamental group and meridian pants

Worker: `p78-c7-exterior-rounding-cuffs`. Explicit stacked base: #2118,
`codex-p76-c7-exterior-model-construction` at `4a6996fc4`. Draft, auto-merge off.

The task is the smooth exterior and rounding, face-zero fundamental-group
basis, meridian annuli and pants, and the based cuff equations of
[P75](P75-C7-design-audit.md), steps 1–2. Smoothness does not follow from
the inherited sphere homeomorphisms. The permitted topological fallback
starts with the actual two caps and face-zero prism as a contractible core,
then applies `ClosedHandles` to the remaining actual prisms. Progress and
remaining constructions will be recorded here and in the PR body.

No step 5 identification or surgery ribbons are in scope. No new admission
is permitted. Main.lean and PLAN.md remain unchanged.

Initial full local `nice -n 10 lake build` and `nice -n 10 lake lint` passed,
regenerating CILint immediately before each command. Final build and lint
will be repeated after the Lean changes.

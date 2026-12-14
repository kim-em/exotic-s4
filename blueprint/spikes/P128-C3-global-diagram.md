# C3 exterior arcs and global diagram continuation

Worker `p128-c3-global-diagram`, continuing
[#2186](https://github.com/kim-em/exotic-s4/pull/2186).
The prerequisite must merge first. This work follows literal C3 in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), within
[#2146](https://github.com/kim-em/exotic-s4/pull/2146)'s consumer scope.

The first construction is exterior-arc trimming with exact square-boundary
attachments. Cyclic checkerboard orders and the actual global `Diagram`
expression follow it. Movie coverage, signed movie comparisons, the four
presentation laws, matching rounding, coherent multisplit and the final
Laurent arc-input assembly remain until explicitly proved here.

No new geometric existence hypothesis is authorized. Main.lean and PLAN.md
are unchanged. Worker p127's embedded disk-foam construction is separate.

Baseline full local `lake build` and `lake lint` passed with generated lint
imports refreshed immediately before each command. Candidate filenames were
checked against main and all 67 open PR heads, including fetched fork heads.
The framing-check report was not present at the initial inspection.

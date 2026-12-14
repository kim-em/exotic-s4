# P119: helical wall segments for the direct C7 construction

Worker `p119-c7-helical-cuffs`. Based on #2160 at `ceed829643`, excluding
#2167: its opposite-face arcs cross the outer wall and do not provide the
planar triangulation arcs required by this construction. Keep draft and
auto-merge disabled. No GitHub comments.

Work in progress: verify the proposed clockwise ascending and counterclockwise
descending inner-wall segments, construct their simultaneous smooth embeddings,
and attempt to join them across the actual rounded caps into the full
edge-indexed pants decomposition. The fixed disk-dual generator is clockwise.
The planar connecting arcs and their based classes require an independent proof.

The suggested horizontal placement at heights `±(1-δ)` requires correction:
those points lie in the interior above an interior planar point. In the
existing smooth solid the caps are at heights `±height g z`, at least one;
only the circular walls occur between heights -1 and 1. The topological
product homeomorphism is not a smooth cap parametrization at the junction.

No complete source decomposition or unconditional C7 result is claimed.
The bar splitting remains the separate work in #2168. Main.lean and PLAN.md
are unchanged. No new admission or substitute geometric hypothesis is used.

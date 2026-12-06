# S3-20. Supported integral lift at polygon cap 0

VERDICT: REPAIR for the closed radius-one cap reading. The relative lift in the
open cap chart and its marked cut satisfy the current `CapLift` fields.

The tested quantifiers are every `j : ℕ`, every supplied `KnotBarSphere` and
every supplied marked `ClosedEvaluation` on its designated cut. The disk
construction works in any supplied `ThomModel`. To also test the closed cap
used in `KnotBarSphere.capExterior`, it suffices to take `j = 1` in any such
sphere.

For the pair at `(1,0)` and `(2,0)`, write `g(u,v) = (sin(πu),v)`. Let
`c(u,v)` be the collapse on the open rectangle `|u−2|, |v| < 1/4`. There it
has value `g(u,v) / ((1/4−|u−2|)(1/4−|v|))` in the normal plane. Outside it
has value infinity. On the boundary, `g` is nonzero and the denominator
tends to zero, which yields continuity in the one-point compactification.
The path is
`T.sphere (c (3/2 + |u−3/2| + (1−t), v))`. At time zero its horizontal
argument is at least `5/2`, so the value is the prescribed zero cocycle. At
time one the two open tubes lie about `u=1` and `u=2`. The identity
`sin(π(3−u)) = sin(πu)` makes the endpoint collapse on both tubes an exact
positive rescaling of the actual defining map. The path is constant at
every time unless `|u−3/2| < 3/4` and `|v| < 1/4`. The normal origin is hit along the graph `t = 1/2 + |u−3/2|`,
`v = 0`, for `u ∈ [1,2]`. Its projection is the joining arc, and the torus
product projects to the bounding three-manifold. These boundary checks give
the relative nullhomotopy directly in the named integral target. The degree
or absolute class alone does not provide this path.

For general `j`, translate the arc and rectangle horizontally by `2i` for
`i : Fin j`. The closed rectangles are disjoint, and the periodicity of
`g` preserves the signed normal formula. Paste the collapses and the whole
paths with infinity and zero, respectively, on the complement. Pull back
along the normal projection of the product with the torus and use the inverse
of the actual cap embedding on the image of these compact rectangles. The
frontiers have empty tube and constant path, so vacuum extension gives
`tube_cap` and `path_cap`. Every torus lies in positive cut height by
`K.cap_pos`, and there are no input balls. This proves transversality. On
the cut the normalized defining map is zero, the tube is empty and the whole
path is constant. These three facts identify the object with the marked
vacuum. Any further cut disjoint from the chart reads the same pointwise tube
and path constraints. Page and seam comparisons are separate fields.

The difference in cap conventions matters for X l.815–856 and 8164–8169.
`CapLift` uses `Set.range (K.cap 0).ι`, the image of the chart with normal
coordinates in `E2`. The group-theoretic `capExterior` removes the image of
`‖z‖ ≤ 1` in each chart. At `j=1`, the second torus has coordinate
`(2,0)` and norm 2. Injectivity excludes its image from the closed
radius-one part of chart 0, and pairwise disjoint chart ranges exclude it
from the other removed pieces. The carrier condition forces every
`FramedLift` tube to contain that torus. The claimed support in the smaller
cap would therefore be false for these fixed integer placements. To use that
smaller cap while retaining the same tori as skein classes, a future
comparison must either align the two chart conventions or provide a
supported framed re-placement into the unit disk and transport the
insertion. X l.8164–8169 chooses the parallels inside the cap, where the
construction here works.

The disk-relative step advances from TRL 3 to 6. The current open-chart
`CapLift` constructor advances from TRL 4 to 6 for the supplied marked
cut. The closed-cap handoff and geometric G.1 remain at TRL 4, and assembled
C8 stays at TRL 3.

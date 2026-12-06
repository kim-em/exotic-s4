# S3-20. Supported integral lift at polygon cap 0

The closed radius-one support and the marked vacuum cut are checked for all
multiplicities. The mismatch was in the Lean placement.

The lift works for every `j : ℕ`, every supplied `KnotBarSphere` and every
supplied integral `ThomModel`. The marked bank comparisons use a supplied
`ClosedEvaluation` on its designated cut.

In the auxiliary normal plane the first pair is at `(1,0)` and `(2,0)`. Write `g(u,v) = (sin(πu),v)`. Let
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
of the compressed cap chart on the image of these compact rectangles. The
frontiers have empty tube and constant path, so vacuum extension gives
`tube_cap` and `path_cap`. Every torus lies in positive cut height by
`K.cap_pos`, and there are no input balls. This proves transversality. On
the cut the normalized defining map is zero, the tube is empty and the whole
path is constant. These three facts identify the object with the marked
vacuum. Any further cut disjoint from the chart reads the same pointwise tube
and path constraints. Page and seam comparisons are separate fields.

X l.429–434 and 701–712 describe disks attached using the marked boundary
trivializations. Theorem 2.2 (X l.816–856) reads that same boundary marking in
the exterior group. X l.8164–8169 chooses the paired parallels in the
interior of polygon cap 0 and does not prescribe numeric coordinates.
The integer positions were originally evaluated in the exterior's cap
chart itself. At `j = 1` injectivity put the second torus outside its unit
disk. The paired fillings now use one fixed radial chart with image in the
open disk of radius `1/2` of the original normal plane. The original chart
still defines the meridian and the closed radius-one cap. A single
compression for all multiplicities preserves the placements of earlier
pairs and leaves room for the supporting rectangles.

The marked evaluation comparison identifies the actual negative-bank
restriction with the empty bank and its marked class with the exterior
vacuum. The positive-bank reading of the same lift is the prescribed
torus cycle. The signed pairing is the length-zero class at the designated
vacuum. This uses the supplied fixed-cut evaluation and its marking laws
from F l.275–280. Constructing the local product-cap cylinder and identifying
its iterated insertion under the geometric pasting map
(`VacuumSewing.capToPos_marked`, X l.8169–8172) remains separate, as does the
subsequent page and seam comparison.

# Four-plat outside annular access

Paper X (*Exotic four-spheres detected by Khovanov homology*), §3.1, Figure 4
and lines 947–955, specifies the four-plat and its crossing circle.
Section 3.2, lines 1034–1039, sets the conventions for the presentation from
the cap decomposition. The paths below join the original outside marking to
the outer radial endpoint in each cutoff half.

## Given

Take the original outside marking `crossingMark false`, represented in
`crossingOverlap` by `outsideCrossingMark`. In the complex coordinate $w$
and height coordinate $h$, this point is $((13/12)i-1,0)$. The original
overlap is the subset $|h|<1/12$, $|w+1|\ne 1$ of the plotted complement
of the strands and crossing circle. Its common punctured plane `ZeroSlice`
deletes the four real strand points at height zero. Choose either round half
$b$, with cutoff height `cutoffHeight b`, and its outer radial endpoint
`roundOuterBase b (cutoffHeight b) (cutoffHeight_le b)`.

The outer radial endpoint comes from the positive imaginary point $yi$ at
the cutoff, where $y^2=h/2+7/16$ is the squared outer annular radius. The
angular untwisting fixes that point because its squared radius is exactly the
outer boundary of the region where the angular change takes place. Radial
straightening about $-1$ gives `annularBaseZero b`. It preserves positive
imaginary coordinate and strict exterior membership $|w+1|>1$.
The map `zeroToRoundHalf b` is injective and sends this point to the specified
outer radial endpoint in the punctured round half.
[Outer annular endpoint and its preimage](../ExoticS4/Paper/Manifold/FourPlatCrossingAnnularBasePreimage.lean)

For any $w$ with $\operatorname{Im}w>0$ and $|w+1|>1$, the planar path
runs vertically from $(13/12)i-1$ to imaginary coordinate
$H=\max(1,\operatorname{Im}w)+1$, horizontally at coordinate $H$, and then
vertically to $w$. The first two segments have imaginary coordinate greater
than $1$. On the final segment the real coordinate is constant and the
imaginary coordinate is at least $\operatorname{Im}w$. These inequalities
keep the path outside the closed crossing disk, and positive imaginary
coordinate keeps it away from all four real punctures. Its lift at height zero
therefore lies in the actual `crossingOverlap` from the original outside
marking. Projection to `ZeroSlice` preserves each plane coordinate of the lift.
[Paths from the original outside marking](../ExoticS4/Paper/Manifold/FourPlatOutsideMarkPath.lean)

Applying the path construction to `annularBaseZero b` gives a path from
`overlapProjectionZero outsideCrossingMark` to that exact point. Its
`zeroToRoundHalf b` image ends at the outer radial endpoint. The factorization
`cutoffOverlap_eq_zero` identifies its source with
`heightHalfRound b (cutoffOverlap b outsideCrossingMark)`. The map takes
values in `roundHalf b`, where the unit circle at zero transverse coordinate
is deleted. The upper half-plane and exterior inequalities hold on the
zero-plane path giving this image.
[Paths to the outer annular endpoint](../ExoticS4/Paper/Manifold/FourPlatOutsideMarkAnnularPath.lean)

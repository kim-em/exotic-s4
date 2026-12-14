# Positive strand meridians based at the outside marking

Paper X (*Exotic four-spheres detected by Khovanov homology*), §3.1,
Figure 4 and lines 947–955, specifies the four-plat and the two positive full twists
on the middle strands. Section 3.2, lines 1034–1039, sets the based meridian
conventions for the cap decomposition. The following words use the stable
letters of the native lower and upper halves.

At each cutoff, both positive strand meridians start at the outer radial
endpoint. The inner meridian follows the inward annular spoke and then its
terminal meridian access. The outer meridian follows its exterior access
directly. Band straightening carries the two loops to the common zero plane.
The straightened loops start at `annularBaseZero b` and remain strictly
outside the crossing disk. Their radii about `-1` start above one by the
annular endpoint computation. They cannot take the value one because
straightening preserves the crossing circle predicate.

Concatenating the selected exterior access, the straightened meridian, and
the reverse access gives a loop at the projection of the original outside
marking. Its height-zero lift is based at `outsideMark`, with coordinates
$((13/12)i-1,0)$. Under the side inclusion, its class is represented by the
cutoff trace, the image of the same access to the exact outer annular
endpoint, the cutoff meridian, and the reverse paths. The two meridians
therefore use a common basing at the preferred point of each native half.

Write $g^b_i$ for `nativeSideLetter b i` and
$u = g^{\mathrm{true}}_0 (g^{\mathrm{true}}_1)^{-1}$.

| Positive strand meridian | Upper half (`true`) | Lower half (`false`) |
| --- | --- | --- |
| Inner | $u^{-1}u^{-1}(g^{\mathrm{true}}_1)^{-1}uu$ | $g^{\mathrm{false}}_1$ |
| Outer | $g^{\mathrm{true}}_1$ | $(g^{\mathrm{false}}_0)^{-1}$ |

[Based paths and word computations](../ExoticS4/Paper/Manifold/FourPlatOutsideMarkStrandWords.lean)

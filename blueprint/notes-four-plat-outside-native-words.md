# The two based inclusions of the crossing exterior

Paper X specifies the four-plat and crossing circle in §3.1, Figure 4 and
lines 947–955. The cap presentation uses based strand meridians in §3.2,
lines 1034–1039.

The disk cutoff trace lies in the positive transverse piece. The annular
access has a representative in that same contractible piece. This gives
the same change of basepoint in each native side for the disk circuit and
the two [transported physical meridians](notes-four-plat-outside-marked-meridian-transport.md).

The native stable letters are transported from the round sides by
`nativeSideLoopTransport` and freely generate each side group by
`exists_nativeSideGroup`. Write `a₊, b₊` and `a₋, b₋` for these letters at
indices 0 and 1 in the upper and lower sides, respectively, and put
`u = a₊ b₊⁻¹`. The two induced homomorphisms have the following values in
traversal order on the same free basis at the original exterior marking.

| Exterior generator | Upper side | Lower side |
| --- | --- | --- |
| 0, positive disk circuit | `(b₊⁻¹ a₊)⁻² u²` | `a₋ b₋⁻¹` |
| 1, inner positive strand meridian | `u⁻¹ u⁻¹ b₊⁻¹ u u` | `b₋` |
| 2, outer positive strand meridian | `b₊` | `a₋⁻¹` |

[Common basing](../ExoticS4/Paper/Manifold/FourPlatOutsideNativeBasing.lean)
and [inclusion words](../ExoticS4/Paper/Manifold/FourPlatOutsideNativeWords.lean).

# Regular outer rim patches disjoint from the closed puncture walls

Claim `I.10.satellite-regular-rim-full-puncture-wall-publication-prep`.
Paper X, §2.2, lines 648–656, specifies the three marking annuli and the
pairs of pants attached along them. Section 2.4, lines 857–874, describes
the product of a pair of pants with an interval, the gluing along the outer
cuff, and the separating curve on the satellite bar. The radii and phase
margins below belong to the Lean model of this construction.

For odd `p` and winding `n : ℤ`, `CutPants.closedPunctureWall p hp n b`
parametrizes the wall of puncture `b` in the intrinsic boundary. Its domain
is `Circle × I`, where `I = [0, 1]`. The value theorem identifies it with
the original inner circle at every height. The endpoint circles are the
native inner seams, and the middle circle maps under `physicalBar` to the
corresponding marked meridian at the same phase. Continuity on `Circle × I`
gives compactness of the wall. Either zero-depth outer rim is disjoint from
both complete walls because the outer rim has radius `2` in the planar
coordinates and the inner circles have modulus at most `15 / 8`.

For every rounding time `s : I` and every phase margin `ε > 0`,
`CutPants.exists_disjoint_regularOuterRimPatches_protect_walls` gives one
signed-depth bound `r > 0` with `2 * r < 1 / 8` for both ends and both sides.
Each compact support is the native image of the strip with phase margin `ε`
and `|depth| ≤ r`. It lies in the open patch with strict phase margin `ε / 2`
and `|depth| < 2 * r`. On the two sides, the compact strips use
`Re(2w) ≤ 1 / 2 - ε` and `1 / 2 + ε ≤ Re(2w)`. The open strips use
`Re(2w) < 1 / 2 - ε / 2` and `1 / 2 + ε / 2 < Re(2w)`.
The four patch closures are pairwise disjoint, and each lies in its native
outer seam image. Every closure, and hence each compact support, misses both
closed puncture walls, including their endpoint circles. For every `z` in
each closure, `j : Fin 3`, and `w : Circle`,
`physicalBar p hp z.val ≠ (threeCuffs p hp n s j w).val`. These are the two
original middle meridians and the rounded, based exterior cuff.

The proof applies the [disjoint rim support theorem](notes-satellite-protected-slab-and-disjoint-rim-supports.md)
with the union of the two compact walls as the closed set to avoid. The
middle meridians lie on these walls, and the support theorem already gives
avoidance of the exact rounded exterior cuff.

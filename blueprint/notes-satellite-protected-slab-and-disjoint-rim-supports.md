# Protected exterior slab and disjoint outer rim supports

Claim `I.10.satellite-protected-slab-and-disjoint-rim-supports-full-gate`.
Paper X, §2.2, lines 652–656, specifies the three marking annuli and the
attaching pairs of pants. Section 2.4, lines 864–883, describes the pants
product, the outer cuff gluing and the separating curve on the satellite bar.
The real-coordinate margins and signed depths below use the formalization's
coordinates.

`CornerRounding.protectedSlabCoordinate_fullOuterSeamRim` computes the
protected coordinate at meridian phase `w` on either native outer rim as
`Re(2w)`. The closed band of radius `r` about `1 / 2` is contained in the
protected open slab `(3 / 8, 5 / 8)` whenever `r < 1 / 8`.

Given an odd satellite parameter, a winding, a rounding time, one planar
diffeomorphism fixing `0` and `1` for each side, and a margin `ε > 0`,
`CutPants.exists_fullOuterSeam_separated_phase_strip` gives a common positive
signed-depth bound `r < 1 / 8` for both ends and both sides. The phase sets
are given by `Re(2w) ≤ 1 / 2 - ε` and `1 / 2 + ε ≤ Re(2w)`. For every
phase in the corresponding set and every depth with `|depth| ≤ r`, the
seam parameter belongs to the source of the corresponding pants replacement.
Its native boundary image avoids the closed cuff band of radius
`min (ε / 2) (1 / 16)`.

Given an odd satellite parameter, a winding, a rounding time and `ε > 0`,
`CutPants.exists_disjoint_regularOuterRimPatches` gives one `r > 0` with
`2 * r < 1 / 8`. At each end and on each side, the native image of the
closed strip of margin `ε` and depth bound `r` is compact and contained in
the native image of the open strip of margin `ε / 2` and depth bound `2 * r`.
The four open patches have pairwise disjoint closures, each in its native
seam image and disjoint from the inverse image of the exact rounded exterior
cuff under `physicalBar`. The `_avoiding` theorem also makes every closure
disjoint from a given closed set disjoint from all four zero-depth images
with margin `ε / 2`.

The disjoint neighborhoods use Mathlib's
`SeparatedNhds.of_isCompact_isCompact_isClosed`,
`SeparatedNhds.disjoint_nhdsSet` and
`Pairwise.exists_mem_filter_basis_of_disjoint` with `hasBasis_nhdsSet`.
`generalized_tube_lemma` supplies the positive depth bound in each
neighborhood, and `closure_minimal` bounds the open patch closure by the
compact strip of margin `ε / 2` and depth bound `2 * r`.

The two modules come from `8dc50ce8`. The separated phase strip uses
`SatelliteOuterSeamCompactSupport` from the local native boundary cover and
rim radius prerequisite `92ebab87` (#2201/#2209). Extract the two modules and
this note as the path-limited diff from `92ebab87`, then apply that diff over
the landed prerequisite.

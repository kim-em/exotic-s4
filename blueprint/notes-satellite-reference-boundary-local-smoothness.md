# Local smoothness of the satellite reference boundary

Paper X, §2.2, lines 652–656, specifies the three marking annuli and the
two attaching pairs of pants. Section 2.4, lines 864–883, describes the pants
product in the strand tube of the satellite bar and the separating
exterior cuff. The coordinate level and native rim parametrizations
use the formalization's model of that boundary.

Given odd `p` with witness `hp` and meridional winding `n`, the set
`smoothCuffSet p hp n` consists of the intrinsic boundary points whose
physical images lie on `roundedCuff p hp n 1`. The latter is the
winding-`n` perimeter transported by the ambient rounding at parameter
`1`. The theorem `mem_smoothCuffSet_iff_protectedSlabCoordinate` identifies
this set exactly with the level `1 / 2` of the real coordinate obtained by
undoing rounding and placement. Each native outer rim is the range of
`fullOuterSeamRim p hp e` at one of the two ends `e`. It is the joining
circle of the horizontal end and complementary annulus, at signed depth
zero in the full outer seam parametrization.

Given widths `δ i ∈ (0, 1)`, radii `R b ∈ (0, 1 / 15)`, planar
diffeomorphisms `E b` fixing `0` and `1`, and a homeomorphism `H` from
the marked genus-two surface to the intrinsic boundary, assume that `H`
satisfies the normalized rescaled pants formula at rounding parameter `1`
and the rescaled self-band formula. Let
`T = (intrinsicSmoothSelfBandCorrection hδ hR).trans H`.
The theorem `intrinsicRadialRescaledReference_local_of_off_cuff_and_outerRims`
proves that `T` is a smooth local diffeomorphism at `T.symm y` for every
`y` outside the union of the rounded exterior cuff and the two native
outer rims.

The native boundary cover reduces the proof to strict horizontal ends,
the open complementary annulus, open puncture walls, and inner seams.
On the open complementary annulus the unrounded real coordinate detects
the exterior cuff, and the preimage avoids the closed self-bands. The
existing local diffeomorphism of the rescaled comparison therefore applies
after the self-band correction. The zero-depth outer seam case is exactly
the excluded native rim.

# Corrected satellite strict ends and inner seams

Paper X, §2.2, lines 652–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 861–883, describes the knot bar as a pants product,
its self and external circles, and the separating curve on its boundary.
The comparison uses the radial local diffeomorphisms from #2181 and the
self-band height correction and puncture-wall protection from #2184.

`SatelliteIntrinsicStrictEndCoverLocal` locates each native open end point
whose inverse under the angular rounding avoids the separating chord in
one strict half-annulus. Forward radial rescaling gives the corresponding
source parameter. Given the self-band formula, the height correction
preserves the preimage of every open end point. Given also the normalized
rescaled pants formula for the same homeomorphism and planar diffeomorphisms
fixing zero and one, the corrected homeomorphism is a smooth local
diffeomorphism at each such strict end preimage.

`SatelliteSelfCorrectionProtectsInnerSeams` identifies the four native
inner seams with the two end circles of each closed puncture cylinder.
Given the self-band formula, their preimages avoid the closure of the
self-band height support, so the correction preserves both the preimages
and the germs there. With the normalized rescaled pants formula at full
rounding and the same normalization of the planar diffeomorphisms, the
corrected homeomorphism is a smooth local diffeomorphism at all four seams.
Each seam also avoids the closure of the protected exterior slab. A later
homeomorphism agreeing with the comparison wherever the comparison takes
values outside that closure preserves the preimages, germs, and local
diffeomorphism property at the seams.

The correction uses independent widths `0 < δ i < 1` and the self-band
formula uses radii `0 < R b < 1 / 15`. Smooth compatibility across the
remaining seams is required for a global smooth marked comparison.

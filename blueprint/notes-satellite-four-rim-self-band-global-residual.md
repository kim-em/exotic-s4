# Smooth local inverses for the self-smoothed four-rim comparison

Paper X, §2.2, lines 649–656, describes the two self annuli and the exterior
annulus of the genus-two marking. Section 2.4, lines 857–875, describes the
strand-tube product and its attachment along the outer cuff.

At full rounding, `exists_actual_four_rounded_rim_comparison_with_smooth_selfBands`
uses the two self-height cutoff widths, angular cutoff existence, and a positive
signed-depth bound to obtain the rescaled reference comparison `M` with its exact
self-band formula and a single simultaneous rim correction `W`. The corrected
comparison `J` is the composite of the intrinsic self-band correction with
`W.homeomorph`. The same `W` satisfies `AgreesOffOpenRectangles`, which records
agreement with `M` outside the four original open marked patches. The construction
returns the depth and width bounds and all four support inclusions for that `W`.
The local inverse proof uses these inclusions at the points in the rectangles.

On the complement of the four closed rectangle images,
`selfBandCorrection_germs_off_rectangles` identifies the forward and inverse germs
of `J` with those of the self-band-corrected reference. Off the rounded exterior
cuff and the native zero-depth outer rims, these germs give a smooth local inverse
at `J.symm y`. The closed-rectangle local inverse theorem covers every nonzero
signed depth and every zero-depth phase in either closed angular core at each end.
Consequently `selfBandCorrection_failure_locus_subset` confines the possible
failure locus to `smoothCuffSet p hp n` union
`zeroDepthOuterRimsOutsideCores p hp P`. Every target in the complement has a
smooth local inverse at its preimage under this same `J`.

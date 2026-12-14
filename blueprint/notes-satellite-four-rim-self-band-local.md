# Self-band smoothing relative to four rounded rim rectangles

Paper X, §2.2, lines 652–656, describes the three marking annuli and the
two attaching pairs of pants. Section 2.4, lines 861–883, describes the
strand-tube product, its attachment along the outer cuff, and the marked
boundary circles.

For a supplied four-rim comparison over the rescaled reference, the four
supports avoid both closed puncture walls. Precomposing with the intrinsic
self-band correction therefore preserves all three literal cuff maps and
gives the phase `w⁻¹` and prescribed `smoothSelfBandHeight` on both
closed self bands. The corrected and reference comparisons after self-band
smoothing agree off the preimage of the support union, with equal forward
and inverse germs off that union and along both puncture walls.

On each of the same four closed rectangles, the self-band-corrected
comparison has the germ of the individual rim correction. For each target,
the support inclusion for that same comparison gives avoidance of the two
closed puncture walls. At the edges it has the reference germs in both
directions. The rectangle germ transfers
smooth local inverses at every nonzero signed depth and on the two closed
zero-depth angular cores at each end. It also identifies the possible
failures within each rectangle with the failures of its individual
correction at zero depth outside its core.
[Self-band compatibility](../ExoticS4/Paper/Manifold/SatelliteActualFourRimSelfBandCompatibility.lean)

The general assembly for four disjoint regular rim patches also gives
smooth local inverses off the support union at targets away from the rounded
exterior cuff and the native outer rims, using the reference local inverse
theorem from #2227.
[General assembly](../ExoticS4/Paper/Manifold/SatelliteFourRimCorrectionsWithSmoothSelfBands.lean)

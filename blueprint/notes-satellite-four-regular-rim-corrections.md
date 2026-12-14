# Supported corrections on the four regular outer rim patches

Paper X, §2.2, lines 652–656, specifies the three marking annuli whose
removal gives the two attaching pairs of pants. Section 2.4, lines
864–883, identifies the two self cuffs with strand meridians and describes
the separating exterior cuff using the preferred longitude. These
identifications follow the repository's [boundary marking notes](notes-satellite-closed-boundary-corrections.md)
and [peripheral basing notes](notes-satellite-peripheral-basing-and-cap-slopes.md).
The line-numbered manuscript was unavailable for this check.

For `exists_fourRegularRimCorrections`, fix a winding `n`, a rounding
parameter `s`, and an intrinsic boundary homeomorphism `B` with the
rescaled cuff equations from `exists_intrinsicRadialRescaledStandardBoundary`.
In `StandardMarking`, cuffs 0 and 1 map to the strand meridians indexed by
`false` and `true`, respectively, each at `w⁻¹`. Cuff 2 maps to the rounded
perimeter at `(perimeterPhase p hp n).symm w`. The preferred-longitude
construction uses `n = longitudeWinding` and `s = 1`.
[`threeCuffs`](../ExoticS4/Paper/Manifold/SatelliteThreeCollarTargets.lean#L118) and
[`modelCuffPhase`](../ExoticS4/Paper/Manifold/SatelliteBoundaryModelEquivalence.lean#L58)
specify the actual parametrized maps.

Each supplied comparison `Bᵢ i` agrees with `B` off `B ⁻¹' K i`, where
`K i` is compact in its regular outer rim patch. The four patches are
pairwise disjoint, and the compact sets avoid all three cuff images under
`B`. The proof composes the target homeomorphisms `B.symm.trans (Bᵢ i)`
and then composes `B` with the result. Consequently `B' (markedCuff j w) =
B (markedCuff j w)` for every `j` and `w` in the intrinsic boundary. Applying
`physicalBar` gives the same three rescaled equations pointwise. Over each
patch the comparison has the germ of `Bᵢ i`, and off the compact union it has
the germ of `B`. Local smooth invertibility transfers wherever the
corresponding comparison already has it.
[`exists_fourRegularRimCorrections`](../ExoticS4/Paper/Manifold/SatelliteFourRegularRimCorrections.lean)

The disjoint rim patch theorem supplies compact supports and avoidance of the
rounded exterior cuff. The assembly requires avoidance of both self cuffs as
well as the exterior cuff. [Disjoint rim patches](notes-satellite-protected-slab-and-disjoint-rim-supports.md)

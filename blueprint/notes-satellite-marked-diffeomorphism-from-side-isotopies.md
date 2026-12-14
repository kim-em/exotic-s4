# Marked satellite boundary from straightening isotopies

Paper X, §2.2, lines 652–656, specifies the three marked cuffs. Section 2.4,
lines 864–883, describes the satellite comparison and exterior cuff.
[`exists_actualPreferredAnnuli_diffeomorph_of_sideIsotopies`](../ExoticS4/Paper/Manifold/SatelliteMarkedBoundaryDiffeomorphismOnActualSideAnnuli.lean)
uses one `ActualPreferredTransitionWitness` and the zero section, nonsmooth
locus bound, and exact central collar returned by
`exists_actualPreferredTransitionWitness_with_buffer`. Given the two prescribed
side annuli for its buffer coordinates, the isotopy track on each side is exactly
the selected annulus, with the actual smooth outer level and the prescribed
horizontal latitude as endpoints.

The depth and image bounds place the two tracks in disjoint open subsets of
the buffer image that avoid its zero section.
`exists_preferredTransition_signedAnnulusCorrections_givenIsotopies` gives the
signed corrections of the same comparison `A.Q` at a common inner half-width
below the constructed central half-width `η`. Their
expanded annuli stay inside the buffer. Each correction fixes its prescribed
levels and preserves the closed annulus image. Assembly gives the two signed
meridian maps and the inverse preferred exterior cuff phase. The resulting
diffeomorphism has the correction germs on the original and expanded closed
annuli. It agrees pointwise with `A.Q` off the preimage of the expanded annuli
and has the `A.Q` germ at each target point off their union.

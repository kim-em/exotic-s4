# Marked satellite boundary from straightening isotopies

Paper X 649–656 specifies the three attaching annuli. Lines 857–879 describe
the two strand meridians and the external circle determined by the preferred
longitude.
[`exists_actualPreferredAnnuli_diffeomorph_of_sideIsotopies`](../ExoticS4/Paper/Manifold/SatelliteMarkedBoundaryDiffeomorphismOnActualSideAnnuli.lean)
uses one `ActualPreferredTransitionWitness` and the zero section, nonsmooth
locus bound, and exact central collar returned by
`exists_actualPreferredTransitionWitness_with_buffer`. Given the two prescribed
side annuli in its collar coordinates, the isotopy track on each side is exactly
the selected annulus, with the actual smooth outer level and the prescribed
horizontal latitude as endpoints.

The hypothesis places the two tracks on opposite sides in the collar image.
`exists_preferredTransition_signedAnnulusCorrections_givenIsotopies` gives the
signed corrections of the same comparison `A.Q` at a common inner half-width
less than `η`. Their expanded annuli stay inside the collar. Each correction fixes its prescribed
levels and preserves the closed annulus image. Assembly gives the two signed
meridian maps and the inverse preferred exterior cuff phase. The resulting
diffeomorphism has the correction germs on the original and expanded closed
annuli. It agrees pointwise with `A.Q` off the preimage of the expanded annuli
and has the `A.Q` germ at each target point off their union. Constructing smooth
products on the selected annuli with their specified pointwise endpoint maps
remains an input to this comparison.

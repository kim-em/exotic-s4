# Common smooth cylinder for the transported exterior cuff band

Paper X, §2.2, lines 652–656, specifies the three marking annuli and the
two attaching pairs of pants. Section 2.4, lines 864–883, describes the
satellite bar and its separating exterior cuff defined by the preferred
longitude. [Paper X](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

The port of `8619f8e9` starts with a reference comparison `T` and the
cylinder chosen over its closed band of half-width `L`. The theorem takes
the cylinder parametrization `c`, its preferred zero-section equation,
and an actual preferred comparison `K` of support half-width `R ≤ L`
as explicit inputs. The staged reference-cylinder existence theorem
supplies those inputs with strict nesting.
[Reference cylinder](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionReferenceCylinder.lean)

For a rim-corrected comparison `T'`, assume the exact exterior cuff phase
of `T`, agreement of `T'` and `T` on all three marked cuffs, and containment
of the transported closed reference band in `W`. The staged same-rim theorem
at fixed outer levels supplies the cuff and containment facts by taking the
compact source set to be $S^1 \times [-L,L]$. The two physical cuff formulas
give pointwise agreement by injectivity of the physical bar identification.
[Same-rim compact cuff image](../ExoticS4/Paper/Manifold/SatelliteActualSameRimWitnessSmoothOuterLevels.lean)

The resulting positive comparison `Q` is the preferred comparison
`K.comparison.homeomorph` followed by `T.symm.trans T'`. Each source band
contains the preferred support, so `K.comparison.homeomorph` and `T`
agree on its complement. Their bijectivity gives equality of the band images.
Postcomposing gives the exact transported open and closed band equalities.
[Transported band equalities](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionTransportedBands.lean)

Composing the restriction of `Q` on the open band with the inverse of `c`
gives an open embedding `E` with `E (w, 0) = (w, 0)`. The image of `c ∘ E`,
viewed in the bar boundary, is exactly the open band of `T'`. The image under
`Q` of the closed band is exactly the transported reference band and the
closed band of `T'`.
[Common cylinder theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionTransportedCylinder.lean)

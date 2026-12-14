# Smooth cylinder containing the closed reference band

Paper X, §2.2, lines 652–656, specifies the cuff marking of the genus-two
boundary. Section 2.4, lines 864–883, describes the satellite bar, its
boundary pairs of pants, and the separating exterior cuff defined by the
preferred longitude. The exact rescaled cuff and exterior collar equations
are the hypotheses of the reference cylinder construction.

[`SatellitePreferredTransitionReferenceCylinder`](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionReferenceCylinder.lean)
proves that for each positive `ε` there is an open subset `W` of the intrinsic
bar boundary, a smooth cylinder parametrization of `W` with the preferred
smooth cuff as its zero section, and half-widths `0 < R < L < ε`. The
original comparison maps the closed band at half-width `L` into `W`. The
same reference comparison admits an actual preferred bicollar comparison
with outer support half-width `R`. The uniform width follows from the tube
lemma applied to the open inverse image of `W` around the compact cuff.

For the same closed reference band `S` and open cylinder `W`,
`PreferredTransitionReferenceCylinder.exists_rimCorrection_image_closedBand_subset`
uses the open neighborhood of the diagonal
`(Sᶜ × Y) ∪ (Y × W)` in the square of the boundary `Y`.
The existing `isCompact_preferredTransitionAnnularBand` theorem gives
closedness of `S`. If corrections satisfying `P` can be chosen with their
graphs in arbitrary open neighborhoods of the diagonal, the theorem
chooses one that maps `S` into `W` and satisfies `P`. The predicate can
express the support conditions of the subsequent correction.

## Migration from `8619f8e9`

The reference cylinder record contains `W`, `L`, and `closedBand_subset`,
which the correction theorem uses. Destructure
`exists_preferredTransitionReferenceCylinder` to obtain the former
`C.c` and `C.R` as existential witnesses, the nesting and zero-section
equations as conclusions, and the former `C.K` by eliminating the
`Nonempty` conclusion. The positive half-width conclusion `0 < R`
replaces `C.radius_pos` and implies `0 < L` by transitivity.

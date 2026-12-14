# Exact central collar and outer germs of the transported comparison

Paper X, §2.2, lines 652–656, specifies the three marking annuli and the
attaching pairs of pants. Section 2.4, lines 864–883, identifies the
separating exterior cuff of the satellite bar using the preferred longitude.

The [narrow central collar theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionNarrowCenterGerms.lean)
adapts `72c99dd0` to the same physical support `F` supplied by the
[four-rim comparison](../ExoticS4/Paper/Manifold/SatelliteActualSameRimWitnessWithPhysicalSupport.lean).
After `F` is fixed, its disjointness from the rounded preferred cuff gives a
uniform open depth interval on which the rim correction fixes the preferred
collar pointwise. Choose a smaller closed strip within that interval and
strictly below the preferred collar and reference cylinder half-widths.
The combined comparison `Q` then sends the positive marking coordinates
$(w,t)$ to $K.\mathrm{collar}(w,-t)$, and the original cuff coordinates
$(w,t)$ to $K.\mathrm{collar}(w^{-1},t)$. The same coordinate embedding
`E` from the [transported cylinder](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionTransportedCylinder.lean)
has smooth local inverses throughout the closed strip, including its
boundary circles.

At the two outer levels of absolute depth `R`, the complement of the
transported compact preferred transition support is an open neighborhood
of both rim-corrected level circles. On this neighborhood `Q` and the
rim-corrected reference `T'` have identical germs. Hence local smooth
invertibility at the inverse images transfers from the fixed outer levels
of `T'` to `Q`.

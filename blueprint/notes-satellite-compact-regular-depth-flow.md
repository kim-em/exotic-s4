# Flow across a compact regular depth band

Paper X, §2.2, lines 652–656, specifies the cuff marking for the attachment
of the bar. Section 2.4, lines 864–883, describes the satellite bar, the two
pairs of pants on its boundary, and the separating exterior cuff.

Given a smooth real-valued depth function on a boundaryless
finite-dimensional smooth Riemannian manifold, a compact preimage of a
closed interval, and nonvanishing differential throughout that preimage,
`exists_normalizedDepthFlow` supplies a complete jointly smooth flow.
If the initial and prescribed final depths lie in the interval, the flow
changes depth by the prescribed time. `mapsTo_depthFlow_uIcc` keeps the
entire intervening orbit segment in the preimage for either sign of the time,
including its endpoints.

For the annular product construction on the satellite boundary, a regular
band satisfying these hypotheses supplies the orbit through each point of
the lower level up to the upper level, with the reverse flow providing the
return. The satellite depth function and the prescribed cuff parametrizations
are geometric inputs to this application.

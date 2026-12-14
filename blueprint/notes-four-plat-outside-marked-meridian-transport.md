# Positive meridians at the original outside marking

Paper X, §3.1, Figure 4 and lines 947–955 specify the four-plat and the
crossing circle. Section 3.2, lines 1034–1039 use based strand meridians in
the cap presentation.

For each exterior strand, the positive meridian loops at the two cutoffs
are homotopic relative to `outsideMark` for any of the specified upper exterior
access paths.
The homotopy combines the annular marking path with the straightened cutoff
access, including the inward annular spoke for the inner strand. The reverse
of this composite path closes the positive meridian loop. Exterior height
transport compares these based loops in the common height-zero exterior.

The physical winding comparison identifies the inner and outer classes under
`outsideMarkGeometricGroup` with `FreeGroup.of 1` and `FreeGroup.of 2`,
respectively. These are the same marked loops whose images give the existing
[upper and lower strand words](notes-four-plat-outside-mark-strand-words.md).

[Based homotopies and basis identifications](../ExoticS4/Paper/Manifold/FourPlatOutsideMarkedMeridianTransport.lean)

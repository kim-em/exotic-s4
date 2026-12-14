# Upper-cap meridians of the four-plat

Paper X, §3.1, lines 926–955 and Figure 4, describes the four-plat with its
crossing circle. Section 3.2, lines 1034–1039, uses meridians based above
the twist box.

Given a path class from the upper van Kampen basepoint to the cap basepoint
in the positive transverse piece, `capUpperDiskLoop_word` identifies the
left disk loop with the first stable letter and the right disk loop with
the inverse of the second. Both disk loops use the original incoming
whisker. After straightening the diameter relative to its endpoints, the
left passage goes from overlap component 0 to 2, and the right passage
goes from 2 to 1. Component 2 gives the identity stable letter.

In the spherical link complement, the first retained cap meridian is the
inverse of the left disk loop class, and the third is the right disk loop
class in path order.
[Lean formalization](../ExoticS4/Paper/Manifold/FourPlatUpperCapCalibration.lean)

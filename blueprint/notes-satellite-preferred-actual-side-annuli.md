# Compact annuli between actual outer levels and horizontal latitudes

For the cuff marking and knot-bar boundary of Paper X, §2.2, lines 652–656,
and §2.4, lines 864–883, the modules below construct compact topological
annuli between the two actual outer levels and opposite horizontal latitudes.

The [latitude selection](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideLatitudes.lean)
uses the open buffer embedding that fixes the depth-zero circle pointwise.
The images of the two source halves have opposite target depth signs. A
neighborhood of the compact zero circle in the image of the strip between
the actual outer levels contains a full horizontal band. The minimum
absolute depth of the two compact actual outer levels is positive. These
two bounds give latitudes of depths `-d` and `d` in oriented target depth,
each in the image of the corresponding open half and strictly between the
zero circle and the entire actual outer level.

The [one-side annulus theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnuli.lean)
uses exponential polar coordinates and the TauCeti Jordan annulus theorem.
In positive oriented depth, the planar region is the filled hull of the
actual outer curve with the open disk of radius `exp d` removed. The filled
hull is the union of the closed unit disk and the image of the closed
source collar up to the actual outer level. Since `exp d > 1`, the annular
region lies in the corresponding truncated positive source image. The
angular projection has degree one by homotopy through the buffer to the
zero circle. This allows both endpoint parametrizations to be prescribed.

The [two-side theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnuliAssembly.lean)
applies this construction with the same chosen latitudes and transports both
annuli to the original target cylinder. Each annulus is compact, is contained
in the image under the actual buffer embedding of the corresponding
half-open source band, and has absolute target depth at least `d`. The two
annuli belong to opposite target depth half-cylinders. A smooth annular
product or a smooth regular depth for the same two curves remains open.

Lean `4.37.0-rc1` elaborated the three modules with the manifest-pinned
dependencies and a source-matched closure of 62 existing project modules.
Scoped Batteries lint passed for all three modules. The four exported
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

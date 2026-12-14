# Common basing for the compact satellite boundary slopes

The positive meridian of the attaching annulus and the preferred longitude at
height zero are based on the original boundary torus of the surviving component
\(D(0)\). The common path holds the meridional coordinate equal to \(1\) and
takes \((1,\operatorname{longitudeArc}(0))\) to \((1,1)\). Its image under the
compact boundary parametrization and the inclusion into the satellite exterior
is `compactBarBoundaryBasePath`. Paper X, §2.4, lines 857–898, gives the
attaching annulus and preferred framing. Section 3.1, lines 953–961, gives
the torus slope conventions.

The two slope theorems identify the path-order classes along this same path
with the images of the slopes of degree pairs `(1, 0)` and
`(DrilledTube.longitudeWinding, 1)`, respectively. The second pair comes from
the preferred closing loop used in the compact bar assembly (X, lines 870–879
and 960–961). [Lean source](../../ExoticS4/Paper/Manifold/SatelliteCompactBoundarySlopes.lean)

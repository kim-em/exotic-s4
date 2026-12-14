# Relative winding of the four-plat meridians

Paper X, §3.1, lines 947–961, describes the crossing circle and the
satellite gluing in Figure 4 and identifies the peripheral classes on the
surviving component with those of D(0). Section 3.2, lines 1034–1039, fixes
the top-cap meridian conventions.

Given the original stereographic placement and its selected oriented tubes,
`FourPlat.crossingCompactMeridianSign_eq_chart_sign` identifies the compact
crossing meridian sign with the sign of `plottedVolume 0`. This volume is
evaluated with the outward radius first and the real, imaginary and height
coordinate derivatives in that order. The derivative of the plotted normal
coordinate is `(−x, h)` in the quotient by the positive core tangent. On the
exact crossing normal disc this derivative is composed with the plotted tube
derivative and the positive half-radius rescaling. The normal determinant
has the sign of the plotted tube Jacobian. Positivity of the tube frame in
the ambient orientation identifies that sign with the chart volume sign.

Given a longitude `z` of the surviving tube whose core lies at an interior
point of the left inner strand,
`FourPlat.crossingCompactMeridianSign_eq_leftInnerKnotTubeMeridianDegree`
gives a radius bound `0 < ρ ≤ 1` for that point. For every `0 < r < ρ`, the
positive circle of radius `r` in the exact tube disc at `z` lies in the twist
interior and `knotTubeMeridianDegree` equals `crossingCompactMeridianSign`.
The degree in the moving punctured plane agrees with the winding of the
plotted horizontal displacement from the left inner strand at the same
height. If `(dₓ, dᵧ)` is the derivative of the strand's horizontal profile
with respect to height, the normal differential is
`(x − dₓ h, y − dᵧ h)`. Positive circle rotation of the core has positive
height derivative there, so the surviving normal determinant has the sign
of its plotted tube Jacobian. The two Jacobians have the same sign because
both tube frames are positive and the plotted chart volume has constant
nonzero sign.

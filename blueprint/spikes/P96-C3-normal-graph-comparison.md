# C3 smooth comparison in normal coordinates

Worker `p96-c3-arc-movies-smoothing`, continuing merged
[#2136](https://github.com/kim-em/exotic-s4/pull/2136), main base `6eddd4002`.
This work claims the next smooth framed comparison in literal C3 step 1 of
[the route audit](https://github.com/kim-em/exotic-s4/pull/2122).
The separate rounded-Hom and foam-quotient work in
[#2139](https://github.com/kim-em/exotic-s4/pull/2139) is excluded.

The construction under investigation is interpolation in the disjoint smooth
tubes retaining the original normal equation. The comparison must preserve the
circle parameters and the full ordered normal germ. Polygon containment alone
is insufficient to assert that a polygon is a normal graph or that its chosen
rounding has the prescribed orientation and framing.

Precise proved scope, remaining constructions, validation, and the checks of
F 1189–1195 and 1272–1306 will be recorded here before marking the PR ready.
Main.lean and PLAN.md are unchanged. No new admission is authorized.

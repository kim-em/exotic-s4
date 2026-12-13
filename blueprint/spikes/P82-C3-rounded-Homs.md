# C3 rounded Hom comparison

Worker `p82-c3-round-hom-equiv`, branched from main `63ca549ef`.
This work claims steps 1–3 of the coefficient-comparison route in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), restricted to the
disk webs needed by [#2033](https://github.com/kim-em/exotic-s4/pull/2033).
It does not continue the raw open-prefoam associator construction.

BHPW Theorem 2.10 (594–595), the rounding isomorphism (2.19) (616–620)
and Theorem 2.13 (757–779) distinguish the embedded local-relation
quotient from the evaluation-radical quotients currently defined in
`WebUniversalConstruction.lean` and `CircleUniversalConstruction.lean`.
The coefficient equivalence `MatchingModel.homEquiv` is not an embedded
foam comparison. The first construction is the cup expansion in the
existing universal state space, using the actual closed evaluation and
all genera, dots and ordered internal bindings. Its exact scope and any
remaining geometric comparison will be recorded here before completion.

No new admission or paper error is asserted. Main.lean and PLAN.md are unchanged.

# General interval sewing for C3

Worker `p27-c3-interval-sewing-bhpw` claims the arbitrary-surface
comparison stated in [#2063](https://github.com/kim-em/exotic-s4/pull/2063),
followed by BHPW (2.10), l.514–520, and preservation at l.774.
The starting statement is exactly the boundary-state comparison in
`notes-p24-c3-binding-intervals-bhpw.md`. Open-web composition and
associativity belong to p26 and are excluded here.

The first construction under investigation is the circular collar of
the elementary interval sewing. One input circle is retained for every
original cut-boundary circle. Recovering the original sewn surface
requires a component equivalence and its componentwise Euler formula.
No evaluation compatibility is assumed.

Baseline validation: regenerated `ExoticS4/CILint.lean` immediately before
full local `nice -n 10 lake build` and again immediately before full local
`nice -n 10 lake lint`; both passed. No new theorem is asserted in this
initial claim. `ExoticS4/Main.lean` and `PLAN.md` are unchanged.

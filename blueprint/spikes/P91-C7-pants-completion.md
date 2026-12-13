# C7 exterior pants, cuff classes and rounding

Worker `p91-c7-pants-complete`, continuing
[#2126](https://github.com/kim-em/exotic-s4/pull/2126) at `b2de3c7a4`.
The explicitly requested base is `codex-p83-c7-meridian-pants-construction`.
Keep the PR draft, with auto-merge disabled. No GitHub comments.

The ordered task is to complete the oriented pants decomposition on the
actual compact exterior, identify its based cuff classes with the ordered
two-face differences, and then construct compatible smooth rounding.
The first construction gives exact inverse strip coordinates and the
covering and intersection equations for the already defined annuli and
central double-hexagon regions. These equations alone will not be called
a smooth pants decomposition. All names inherited from #2126 remain stable.

The independent handlebody realization in
[#2134](https://github.com/kim-em/exotic-s4/pull/2134) is excluded.
No new cited theorem, sorry, axiom or unused mathematical hypothesis is
authorized. Main.lean and PLAN.md remain unchanged.

Paper check: X 1489–1496 uses the exterior of the dual graph, with the
face-zero crossing as reference and edge differences up to conjugation
and inversion. X 1512–1522 prescribes the marking by Nielsen moves.
No new paper error is asserted at the claim stage; PI-040 remains open.

Baseline full local `nice -n 10 lake build` passed (35,439 jobs).
CILint is regenerated immediately before each full build and lint.
Final verification and precise proved scope will be recorded below.

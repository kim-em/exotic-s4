# C7 full cuff system: uniform angular representatives

Worker: p70-c7-full-cuff-system. This continues #2110 at `9cb294119`.
It remains a draft stacked on #2110, with auto-merge disabled.

The first task is the simultaneous smooth edge-indexed cuff system and its
complementary pants on the actual model boundary (X 1489–1496). The existing
three reference cuffs have their complete based-loop word homotopies.
The full placement is not yet constructed.

The construction being checked uses the complete angular loops of all
nonreference walls, with boundary basing paths retaining the original
basepoint. The ordered product at each edge is uniform in its two endpoints.
These products are based loops, not embedded cuff circles or complementary
pants maps. Their word comparison does not establish smooth placement.

Both actual framed surgery ribbons (X 976–978, 1445–1455) and assembly with
the stabilized basis on both knot bars (X 1512–1522) remain open. Decision 11
retains its existing interface and is neither proved nor admitted.
Main.lean and PLAN.md are unchanged. No new admissions or GitHub comments.

The unmodified base passed full local `nice -n 10 lake build` and
`nice -n 10 lake lint`, regenerating CILint.lean immediately before each.
Final validation will be repeated after the last change.

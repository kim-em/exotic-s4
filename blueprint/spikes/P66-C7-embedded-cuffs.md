# C7 reference edge cuff annuli on the actual boundary

Worker: p66-c7-embedded-cuffs. Based on #2105 at `71a4a1600`.
The continuation stays draft, targets #2105, and has auto-merge disabled.

The task remains the actual edge-indexed smooth cuff system and complementary
pants, followed by the oriented cuff homotopies, the two framed surgery
ribbons, and assembly on both knot bars. The initial subsystem under
construction consists of the three edges incident to vertex zero. Their
other endpoints are vertices 1, 2 and 19, which already have disjoint actual
circular walls. Their ordered edge words are the inverses of the respective
nonreference vertex words. Matching an inverse angular parametrization with
those words still needs a proof of the actual wall loop class.

No full pants decomposition or cuff-word realization is asserted. The
remaining `3g-6` edges, the complementary pants and their leg parameters
remain unconstructed. Decision 11 retains its original interface and is
neither proved nor admitted. Main.lean and PLAN.md are unchanged.

No new discrepancy in X is asserted. PI-040 remains open at X 976–978,
1445–1455, 1489–1496 and 1512–1522. No new admission is made.

The unmodified base passed full local build and lint with CILint regenerated
immediately before each command. Final validation will be recorded here.

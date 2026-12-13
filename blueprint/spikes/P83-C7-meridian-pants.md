# P83: meridian annuli and pants on the compact C7 exterior

Worker: `p83-c7-meridian-pants`. Explicit stacked base: [#2120](https://github.com/kim-em/exotic-s4/pull/2120), `codex-p78-c7-exterior-rounding-cuffs-construction` at `35b75d1b8`. Keep draft with auto-merge disabled; the prerequisite must merge first. No GitHub comments.

The ordered task is the boundary meridian annuli and pants with the triangulation incidence and leg parametrizations, then actual cuff conjugacy to the two-face loops, then smooth rounding. Step 5 and decision 12 remain excluded; no ribbons. The existing face-prism basis and inclusion-induced isomorphism are retained.

Baseline full local `nice -n 10 lake build` passed (35,411 jobs), and full local `nice -n 10 lake lint` passed. CILint was regenerated immediately before each. Final verification and precise proved scope will be recorded after the constructions.

The compact exterior's entire topological frontier is now covered exactly by the original truncated-triangle boundary pieces. Every original edge has a closed embedded rectangular meridian on that frontier. The actual two-point edge links supply transverse strips on both sides, giving all `3g−3` pairwise disjoint closed embedded annuli, with the original meridians as their central circles pointwise. The transverse link order is an auxiliary choice; no positive peripheral orientation follows from it. The annuli use actual points of the sphere and its original suspension, and are not the lateral annuli of the face prisms.

Interim full local `nice -n 10 lake build` passed (35,433 jobs), without warnings, after regenerating CILint. The complementary pants, their positive leg parametrizations and incidence, actual based cuff homotopies, and smooth rounding still remain. Further progress and final validation will replace this interim account.

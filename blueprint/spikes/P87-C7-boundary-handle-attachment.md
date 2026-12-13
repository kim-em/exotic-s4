# C7: boundary-handle attachment to an exterior splitting

Worker `p87-c7-boundary-handle-attach`; starts at #2130,
`ad1a2316c91acba5ba4d379a7eacf3a34802ee06`. This is an incomplete draft,
with auto-merge disabled. The prerequisite is #2130. The target is upstream
main, following the supplied repository instructions.

The ordered task is the smooth negative collar and actual disjoint feet,
the positive handle attachment, extension of both complete disk systems,
and retention of the decomposition ∂H → Σ → Σ_K. The initial inspection
found the proved Tau Ceti smooth collar theorem. A collar near ∂E(K) can
therefore be constructed without an additional admission; extending it
through the negative compression body to the chosen Heegaard surface
still requires proof. The topological complete compression in #2130 is
not a smooth product parametrization.

Baseline validation: CILint was regenerated immediately before each of
the full local `nice -n 10 lake build` and `nice -n 10 lake lint`; both
passed. Final checks will follow the last changes. No new admissions;
Main.lean and PLAN.md are unchanged. No GitHub comments.

Paper check: X 1445–1451 is the target. No new discrepancy is asserted at
the claim stage. Surgery ribbons are outside the requested scope.

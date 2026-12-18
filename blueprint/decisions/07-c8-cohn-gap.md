# 07: The DG-vs-stable comparison (7173) rests on a gap in Cohn's proof: what to do?

PR: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7173 (feat: add the DGAndStableInfinityCategories roadmap), draft.

## Context

The roadmap's headline is Cohn's theorem: the ∞-category of dg categories over k up to Morita
equivalence is equivalent to k-linear idempotent-complete stable ∞-categories (Hmo_∞ ≃ Cat^perf_k).
At my request the agent replaced its own route with Cohn's published proof, and in doing so found a
step Cohn uses without comment (§4.4 item 3): restricting to pointwise-cofibrant module categories
leaves the localization unchanged *compatibly with the action*.

The standard tool (Lurie, Higher Algebra §4.1.7) needs a monoidal model category, but the
Dwyer-Kan model structure on spectral categories is not monoidal for the pointwise smash product
(Cohn §4.6 and Blumberg-Gepner-Tabuada II §4 both say so), and Cohn's module categories carry
coherence isomorphisms rather than being strict modules. So the step is a genuine gap in the
published proof, not just an unread reference. The README now writes out exactly what is missing:
a replacement functor that keeps the action and is a natural Morita equivalence. The theorem
itself is believed and widely used.

Everything else in the roadmap (model structures, dg nerve, Cat^perf, quotients, t-structures) is
sourced.

## Options

- **A. Mark it ready with the gap stated.** The README and PR description already flag it.
  - Pro: the rest of the roadmap is useful now, and making the gap visible is itself valuable to
    the library (someone can fill it, or find the fix in the literature).
  - Con: the AI review will likely raise a P1/P2 on a headline resting on an unproved step; it may
    stall until a human accepts it.
- **B. Switch to a different published route**, for example Haugseng's rectification of enriched
  ∞-categories (dg categories as ∞-categories enriched in D(k), then compare with k-linear stable
  ∞-categories), owning the minimal enriched ∞-category theory needed.
  - Pro: may avoid the gap entirely.
  - Con: a substantial rewrite; enriched ∞-category theory is unowned (an open PR, 5440
    EnrichedHomotopyTheory, overlaps), and I have not checked that Haugseng's route is gap-free
    either.
- **C. Drop the comparison theorem from scope** and keep the rest, stating the comparison as not yet
  owned.
  - Pro: everything left is sourced; quick.
  - Con: loses the headline; 3787 and 3788's later rewrites lean on the comparison (§5.1 and Layers
    2, 5, 7), so less of them would become corollaries.

## Recommendation

A. The gap is precisely located and written out, the theorem is standard, and the roadmap is the
natural place to record what a complete proof needs. If the review stalls on it, fall back to B.

## Question for you

Mark 7173 ready with the gap stated (A), rewrite via Haugseng (B), or drop the comparison (C)?

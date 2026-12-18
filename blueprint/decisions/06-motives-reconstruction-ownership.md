# 06: MotivesAndAlgebraicCycles §5.2 can't become a corollary without reversing ownership: do it, drop it, or queue it?

## Context

The proposals listed "MotivesAndAlgebraicCycles §5.2 as a corollary of the Hopf-algebroid
reconstruction of NonsymmetricTannakaReconstruction (3786)". The agent checked it and opened no PR.

- **The mathematics matches.** MotivesAndAlgebraicCycles' `coalgebra_reconstruction` over a field
  is exactly the `R = k` case of NonsymmetricTannakaReconstruction §1.0 (same base, same exact
  faithful fiber functor to finite-dimensional vector spaces, right comodules). Its neutral Hopf
  reconstruction (§§6.1-6.2) is likewise a special case of NonsymmetricTannakaReconstruction §§2.2,
  2.3 and 3.3, which assume less.
- **But the direction is reversed.** NonsymmetricTannakaReconstruction (which merged as 3786)
  deliberately consumes MotivesAndAlgebraicCycles §5.2 and §§6.1-6.3, 6.5, 6.6, 6.8 for the field
  case, and leaves that case to it. So making §5.2 a corollary would create a supplier cycle.
- **The proposal also overstated §5.2.** Most of §5.2 is Nori's diagram category for an arbitrary
  quiver representation. Only its last paragraph is a reconstruction, and it is coalgebra (not Hopf)
  reconstruction.

## Options

- **A. Reverse ownership.** NonsymmetricTannakaReconstruction (general base ring) would own
  coalgebra reconstruction over a field, the neutral Hopf reconstruction and the coefficient
  presentation. MotivesAndAlgebraicCycles §5.2 (its reconstruction paragraph), §§6.1, 6.2 and 6.6
  would become corollaries, and TannakianCategories' exclusion would be retargeted.
  - Pro: the general theory owns the field case, as "generality first" asks.
  - Con: a sizeable refactor of three merged roadmaps, with about 20 merged roadmaps citing
    MotivesAndAlgebraicCycles §§6.1-6.3 (they can keep citing it as a corollary, so no edits there).
    Seven open PRs by other authors cite these roadmaps (6766, 6828, 6833, 6838, 6854, 6890, 7021),
    so conflicts are possible.
- **B. Drop the item.** The field case stays in MotivesAndAlgebraicCycles and the general case in
  NonsymmetricTannakaReconstruction, which consumes it. That is a coherent division (special case
  first, general case built on it), just not the "general owns special" pattern.
  - Pro: no churn.
  - Con: two layers of the library do overlapping reconstruction work.
- **C. Queue A for after the batch** as a separate item with its own survey, together with the
  similar LinkDiagrams question (decision 05).

## Recommendation

B. Unlike decision 05, the current arrangement is not wrong: NonsymmetricTannakaReconstruction
genuinely builds on the field case rather than restating it, and nothing is proved twice. The
reversal would cost a lot of churn across heavily cited roadmaps for an aesthetic gain.

## Question for you

Reverse ownership now (A), drop the item (B), or queue the reversal for after the batch (C)?

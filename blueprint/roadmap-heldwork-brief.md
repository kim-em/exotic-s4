# Brief for the held generality work (Tier B rewrites, Tier C and new-gap roadmaps)

Kim (the maintainer) approved on 2026-12-18 the items of
`/home/kim/exotic-s4/blueprint/roadmap-generality-proposals.md` whose inputs are already on
`TauCetiProject/TauCetiRoadmap` main. Your item is named in your prompt.

## Rules

- Read `/home/kim/exotic-s4/blueprint/roadmap-brief.md` in full and follow it: confidentiality,
  "Generality first", survey before you specify, layout, style, every Lean invocation through
  `flock /tmp/tcr-build.lock`, never `lake exe cache get` or `lake update` in a worktree, push
  early, open as a **draft**, no labels, no comments, no review requests. Its "Variant: extending an
  existing roadmap" applies to Tier B items.
- Follow the "House rules learned from reviews" at the end of
  `/home/kim/exotic-s4/blueprint/roadmap-review-brief.md`. In addition: the pins moved (Tau Ceti
  f98bd9c, Lean 4.37.0-rc1) and some modules are now `.../Basic`; where Tau Ceti now proves something,
  cite the library rather than restate it.
- Read the repository's current `README.md` "Writing a roadmap" and `CONTRIBUTING.md` at
  `origin/main` (fetch first): they are normative and change.
- Batch list: `/home/kim/exotic-s4/blueprint/roadmap-prs.tsv`. Do not edit it; report new PR
  numbers and the coordinator adds them.
- Do not edit any open batch PR. If your item would make part of an open PR a corollary, say so in
  your report; the coordinator handles it after that PR merges.
- Verify every reference locator you add against the source (arXiv sources are fine; download into
  a fresh empty directory under `/tmp`). If a source cannot be read, say so in the PR description
  rather than guessing a locator.
- Do not widen a claim beyond what a source states unless you write out the argument in the README
  and check it yourself; an unverified generalization is worse than a correct special case.

## Tier B (rewrite a merged roadmap to consume a general theory)

The general theory is already owned by a merged roadmap. Make the target roadmap consume it: replace
the duplicated development by a short corollary statement with a citation (roadmap name and
section), update Summary, Scope and ownership, supplier contracts, `Suggested.lean` (delete
declarations that are now corollaries elsewhere, or restate them as instantiations), and the
consumers' citations if any merged roadmap cited the removed sections. Check for supplier cycles
(the owner must not already consume the target). Branch `roadmap-ext-<kebab>`, title
`refactor: derive <what> in <Target> from <Owner>`, body opening "This PR makes the <Target>
roadmap consume ...". If the general theory in the owner turns out to be too narrow for the target's
use, extend the owner in the same PR and say so.

## Tier C and new gaps (new roadmap)

As in `roadmap-brief.md`. The scope line in the proposals file is a starting point, not a contract:
survey first and draw boundaries with existing roadmaps (merged and open). If the survey shows the
material is already owned, stop and report instead of writing a duplicate.

## Report back

Under 300 words: PR URL(s), what moved where (Tier B) or the layers (Tier C), suppliers that do not
yet exist, open batch PRs that should later consume your work, and mathematical doubts or scope
questions for a human reviewer.

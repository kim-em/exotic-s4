# 04: Start the held work now?

## Context

On 2026-12-06 you asked to hold this work until most of the batch has merged (it is also on your
TODO list). It is listed in `../roadmap-generality-proposals.md`, "Held until most of the batch has
merged":

- Tier B (B1-B8): rewrite merged roadmaps so they consume batch PRs instead of restating them.
- Tier C remainder: C4 SoergelBimodules, C6 h/s-cobordism and two-parameter Cerf theory, C7
  GeometricMotivicIntegration, C8 DG versus stable infinity-categories, C9 smaller items.
- New gaps: BGG category O, Brundan-Kleshchev, Chapman's topological invariance of Whitehead
  torsion, s-cobordism and Kirby calculus, motivic integration, a KacMoodyPartII extension,
  MotivesAndAlgebraicCycles §5.2.

Batch status (2026-12-18 10:36 AEDT): 25 of 37 merged. All 12 open PRs have passed the AI
review. Two (3771, 3779) wait only on a human approval; the other ten are labelled
awaiting-dependencies.

## Options

- **A. Start now, with the items whose inputs are already on main.** Examples: B1 (consumes 3790),
  B3 (3782), B6 (3789), B2's §7.5 half (3921), and the Tier C and new-gap roadmaps that don't depend
  on open PRs. Progress continues while reviewers are active. Items that consume open PRs (B2 §7.8
  needs 3771; B4 needs 3774) wait. Downside: more open PRs competing for the same reviewers.
- **B. Start everything now.** Fastest, but rewrites against open PRs may need another pass if those
  PRs change in review.
- **C. Wait until about 30 of 37.** Fewer moving parts and less load on reviewers. Downside: ten of
  the open PRs wait on suppliers and could take a while, so this could be a long pause.

## Recommendation

A: two thirds of the batch is in, and everything that only depends on merged PRs is now safe to
start. I would run about five agents at a time, as before, with Lean builds through the shared lock.

## Question for you

Start the items whose inputs have merged (A), everything (B), or wait for about 30 of 37 (C)?

## Outcome

Decided: A (Kim, Fri 18 Dec 10:40 AEDT). Start the items whose inputs are on main; see ../roadmap-generality-proposals.md, "Execution of the held work".

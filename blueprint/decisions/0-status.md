Updated Fri 18 Dec 11:13 AEDT

# Tau Ceti roadmap batch (exotic-s4 prerequisites): ledger

## Working on

- Roadmap PR watcher (`../watch-roadmap-prs.sh`), restarted 11:09 AEDT.
- Wave 2 agents: C6 (10:49), C4 SoergelBimodules (10:54), BGG category O (10:56),
  Brundan-Kleshchev (11:10). Wave 3: C7 motivic integration (11:13).

## Needs your decision

- /home/kim/exotic-s4/blueprint/decisions/05-b2-khovanov-movie-cycle.md: B2 creates a cycle; restructure, drop, or close and queue a LinkDiagrams extraction?
- /home/kim/exotic-s4/blueprint/decisions/06-motives-reconstruction-ownership.md: Motives §5.2 needs an ownership reversal; reverse, drop, or queue?

## Problems

1. Batch merge progress: 25 of 37 original PRs merged; 12 open, all AI-accepted.
2. ~~3771: Paul's thread unanswered~~: reply posted 10:40 (decision 01); awaiting human approval.
3. ~~3780 labels missing ai-found-no-errors~~: fixed by the bot itself (decision 02).
4. ~~3787: stale "changes requested" from julianAI-bot~~: re-review requested 10:40 (decision 03);
   waiting on julianAI-bot.
5. Held work: running (decision 04). Plan in ../roadmap-generality-proposals.md, "Execution of the
   held work"; brief ../roadmap-heldwork-brief.md.
6. ~~Zulip message update for 3921~~: done on retry after a Zulip outage.
7. exotic-s4 PR #826 (coordination files): after it merges, switch the local checkout to main and pull.
8. B2 (7143) creates a KhovanovHomology/KnottedSurfaceMovies cycle (decision 05).
9. NeronModels PartII §6.1 split (Castelnuovo-Zariski into its own section): waits on PR 4629.
10. MotivesAndAlgebraicCycles §5.2 corollary would be a cycle (decision 06).

## Details

### 1. Open PRs of the original batch (as of 10:36 AEDT)

- Waiting only on a human approval: 3771, 3779.
- AI-accepted, waiting on suppliers (awaiting-dependencies): 3774, 3776, 3777, 3778, 3780, 3784,
  3787, 3788, 4019, 4041.

### 5. Held work

New PRs (ready for review unless noted):
- B1: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7157 (char 5 widening removed)
- B2: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7143 (draft, decision 05)
- B3: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7146
- B4: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7156
- B6: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7139 (HilbertModularSurfaces only; the
  PartII half would be a cycle)
- B8: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7144

Remaining:
- Wave 2: C6, C4, BGG O, Brundan-Kleshchev running; MotivesAndAlgebraicCycles §5.2 stopped (cycle, decision 06).
- Wave 3: C7 running; C8 DG vs stable infinity-categories (new roadmap only);
  KacMoodyPartII canonical bases of tensor products; B7 Schur-Weyl/Brauer/BMW; C9 items.
- Waiting on open PRs: B2 §7.8 (3771); B4 for 3771/3774; B5 (3784); C8 rewrites of 3787, 3788.

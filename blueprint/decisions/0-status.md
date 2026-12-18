Updated Fri 18 Dec 14:39 AEDT

# Tau Ceti roadmap batch (exotic-s4 prerequisites): ledger

## Working on

- Roadmap PR watcher (`../watch-roadmap-prs.sh`), restarted 14:39 AEDT.
- No agents running. 7173 waits on decision 07.

## Needs your decision

- /home/kim/exotic-s4/blueprint/decisions/05-b2-khovanov-movie-cycle.md: B2 creates a roadmap-level cycle; restructure (A), drop (B), close and queue LinkDiagrams (C), or keep as is since the AI review accepts it (D)?
- /home/kim/exotic-s4/blueprint/decisions/06-motives-reconstruction-ownership.md: Motives §5.2 needs an ownership reversal; reverse, drop, or queue?
- /home/kim/exotic-s4/blueprint/decisions/07-c8-cohn-gap.md: 7173 headline rests on a gap in Cohn; ready with the gap stated, rewrite via Haugseng, or drop the comparison?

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
11. 7162 (PseudoIsotopy) cites HeegaardFloer M.5 for jet transversality, which 7146 moves to CerfTheory: retarget when 7146 merges or 7162 is reviewed.
12. 7146: preliminary passes found two P2 findings (MorseNovikov: §2.5 does not cover local potentials; CerfTheory: derivative-loss claim wrong, and §3.2 disc embedding duplicates HeegaardFloer M.0a); the bot is self-applying fixes (MorseNovikov a43b0f8, CerfTheory f4c3671). Left over: HeegaardFloer M.0a should cite CerfTheory §3.2 for embedded discs. Intervene only if something is left after the final review.
13. 7173 headline rests on a gap in Cohn's proof (decision 07).
14. Gersten-Stallings triangles of groups: extension of PR 7160 (other author) after it merges.
15. 7166 KirbyCalculus: first review found four findings (missing orientation hypothesis in §1.3, closed case of §4.1-4.2, a false Check in §2.2, overlap with ReshetikhinTuraevSurgeryInvariants); the bot fixed F01-F03 in cb646db; wait for the final review.
16. 7162 PseudoIsotopy: preliminary pass CHANGES NEEDED (02:42 UTC): two P1s (Wh₁⁺ in §4.1 defined on ℤ[Γ × π] instead of Γ[π]; §3.1 claims excellent ordered functions form a connected space) plus nine further findings (misquoted Hatcher-Wagoner/Cerf targets, two false Checks, K₂(ℤ) owner is K2SymbolsBrauer, disc corollary missing from Suggested.lean). The bot self-fixed in d0dc0ec (03:08 UTC); wait for the final review.

## Details

### 1. Open PRs of the original batch (as of 10:36 AEDT)

- Waiting only on a human approval: 3771, 3779.
- AI-accepted, waiting on suppliers (awaiting-dependencies): 3774, 3776, 3777, 3778, 3780, 3784,
  3787, 3788, 4019, 4041.

### 5. Held work

New PRs (ready for review unless noted):
- B1: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7157 (char 5 widening removed; review findings self-fixed by the bot in 685010f)
- B2: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7143 (draft, decision 05)
- B3: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7146
- B4: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7156 (CombinatorialHeegaardFloer and EquivariantGlNLinkHomology approved in the first pass, 2 of 3 folders)
- B6: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7139 (HilbertModularSurfaces only; the
  PartII half would be a cycle)
- B8: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7144 (Gabber-Kac now cited)
- BGG O: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7170
- C4: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7172 (unsourced claims narrowed)
- C8: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7173 (draft, decision 07)
- BK: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7174 (Ariki derived; cites GeometricKLRAlgebras)
- C7: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7175
- KMII: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7176
- C9 Tannaka stacks: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7182
- C9 Birman-Hilden: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7183 (Kerckhoff now cited)
- Geometric KLR: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7184 (self-reviewed, shifts pinned)
- C9 odd Khovanov: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7187
- B7 follow-ups: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7178 (SchurWeyl cites TauCeti.BrauerAlgebra), https://github.com/TauCetiProject/TauCetiRoadmap/pull/7188 (BMWAlgebras)
- C9 resultants: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7190 (Poisson route written out)
- C9 KLF: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7192
- C9 Weil rigidity: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7194
- C6: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7153 (WhiteheadTorsionAndSCobordism; first-pass findings self-fixed in bef3f02), https://github.com/TauCetiProject/TauCetiRoadmap/pull/7162 (PseudoIsotopy), https://github.com/TauCetiProject/TauCetiRoadmap/pull/7166 (KirbyCalculus)

Remaining:
- Wave 2: C6 done (7153, 7162, 7166); C4, BGG O, Brundan-Kleshchev running; MotivesAndAlgebraicCycles §5.2 stopped (cycle, decision 06).
- Wave 3: C7, C8 running;
  KacMoodyPartII done (7176); B7 replaced by SchurWeyl refresh + BMWAlgebras (running); other C9 items next.
- Waiting on open PRs: B2 §7.8 (3771); B4 for 3771/3774; B5 (3784); C8 rewrites of 3787, 3788.

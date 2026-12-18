# 01: Post the reply to Paul Wedrich on 3771?

PR: https://github.com/TauCetiProject/TauCetiRoadmap/pull/3771 (feat: add the GlNLinkHomologyFunctoriality roadmap)

## Context

Paul left an inline comment (id 4822620699, thread still unresolved) asking that:

- §4.2 name the distinct-root crossing calculation it needs from the equivariant gl(N) roadmap §5.2;
- §4.3 explicitly select the ETW normalization, and say how a fork-compatible normalization
  transports maps and Koszul signs, ideally with a check where two factors become odd.

Both were done on the branch (commits e1c6554c5, 53837f00a, 733152d). The PR has since passed the
AI review and is labelled awaiting-human-approval, so Paul's thread is the main thing between it
and a human approval. A human will read the reply, so it needs your approval.

The full draft is in `ref-3771-paul-reply-draft.md` (same directory). It says, in short: §4.2 now
names the ladder-term input and the splitting/diagonality statements; §4.3 uses the fork-compatible
normalization only through the comparison isomorphism, with scalars computed in the ETW
normalization; a new Check shows that interchanging the two Hopf-link crossings acts by −1 in the
fork-compatible normalization, so the comparison does not commute with renumbering.

## Options

- **A. Post the draft as is.** Answers Paul point by point with commit references, and lets him
  resolve the thread. Downside: it is dense; Paul may prefer a shorter note pointing at the diff.
- **B. Post a shortened version** ("Both done in e1c6554c5: §4.2 now ..., §4.3 now ...; new Check
  ..."). Easier to read, but drops the reasoning he would otherwise have to rederive from the diff.
- **C. Hold.** Only sensible if you want to read the README changes yourself first.

## Recommendation

A. Paul asked precise mathematical questions, and the draft answers them precisely.

## Question for you

Post the draft in `ref-3771-paul-reply-draft.md` as a reply in Paul's thread (A), shorten it (B),
or hold (C)?

## Outcome

Decided: A (Kim, Fri 18 Dec 10:40 AEDT). Posted: https://github.com/TauCetiProject/TauCetiRoadmap/pull/3771#discussion_r4970812230

# 05: B2 (KhovanovHomology §7.5 from KnottedSurfaceMovies) creates a cycle: restructure or drop?

PR: https://github.com/TauCetiProject/TauCetiRoadmap/pull/7143 (refactor: derive the movie presentation theorem in KhovanovHomology from KnottedSurfaceMovies), still a draft.

## Context

B2 was to make KhovanovHomology §7.5 (the movie presentation of surfaces in R^3 x I) a corollary of
KnottedSurfaceMovies, which proves movie presentations in general (any M x I, rel boundary).

The obstacle: KnottedSurfaceMovies already consumes KhovanovHomology, and not for Khovanov homology.
It uses KhovanovHomology's general link-diagram theory:

- §§1.5-1.6 (planar codes, disc/band models), and
- Layer 8, "plane geometry, relative extension and smooth link comparison": plane realizations of
  PD-codes, faces and orientations, relative general position, relative ambient extension, the
  relative labelled Reidemeister theorem, braid closures.

So if KhovanovHomology §7.5 consumes KnottedSurfaceMovies, the two roadmaps cite each other. The
house rule forbids that (the AI reviewer enforces it). Moving the one comparison in §4.5 doesn't
help, because KnottedSurfaceMovies §§3.1, 3.2, 4.2 and 4.3 all use Layer 8.

The underlying problem is architectural: Layer 8 is general knot-diagram theory (PD codes, the
Reidemeister theorem) and has nothing to do with Khovanov homology. It lives in KhovanovHomology
only because that roadmap needed it first. Other consumers include DiagrammaticCoherence.

## Options

- **A. Move the link-diagram theory into its own roadmap** (for example `LinkDiagrams`: PD codes,
  plane realizations, general position, the Reidemeister theorem, braid closures; §§1.5-1.6 and
  Layer 8 of KhovanovHomology). KhovanovHomology, KnottedSurfaceMovies, DiagrammaticCoherence and
  the others then consume it, and B2 goes through without a cycle.
  - Pro: the right home for a basic theory; every knot-theory roadmap can cite it without pulling
    in Khovanov homology. Fits "general and universal".
  - Con: a large refactor across several merged roadmaps (one new roadmap plus repointing every
    citation of KhovanovHomology §§1.5-1.6 and Layer 8). More reviewer load, and more risk of
    conflicts with other people's open PRs on those roadmaps.
- **B. Drop B2: close 7143.** KhovanovHomology keeps its own §7.5; KnottedSurfaceMovies keeps
  consuming KhovanovHomology.
  - Pro: no churn.
  - Con: the movie theorem stays proved twice (the R^3 case in KhovanovHomology, the general case
    in KnottedSurfaceMovies), and link-diagram theory stays inside KhovanovHomology.
- **C. Close 7143 now, and do A later** as a separate item after the batch settles.
  - Pro: no half-finished PR open in the meantime; A gets its own survey and scope.
  - Con: B2 waits longer.

## Recommendation

C. A is the right end state, but it is a new refactor of merged roadmaps with its own scope, not a
fix-up of 7143. Closing 7143 now avoids a PR that can't pass review in its current form. I would
add A to the held list as "LinkDiagrams: extract KhovanovHomology §§1.5-1.6 and Layer 8", and run
it in wave 3 with a survey first.

## Question for you

Restructure now (A), drop B2 for good (B), or close 7143 and queue the LinkDiagrams extraction for
wave 3 (C)?

## Update (Fri 18 Dec 12:03 AEDT)

The AI review's first pass on 7143's KhovanovHomology folder approved it with no finding. It
confirmed there is no cycle among *sections* and left the mutual roadmap-level supply as a
question for human reviewers, rather than blocking on it. So a fourth option exists:

- **D. Keep 7143 as is and mark it ready**, leaving the mutual citation for the human reviewers.
  - Pro: no extra work; the AI reviewer accepts section-level acyclicity.
  - Con: contradicts our own stricter house rule (no roadmap-level cycles), which came from earlier
    reviews; a human reviewer may reject it, and the architecture problem (diagram theory inside
    KhovanovHomology) stays.

Recommendation unchanged (C), but D is now viable if you prefer less churn.

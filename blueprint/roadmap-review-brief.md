# Responding to an AI review of a batch roadmap PR

An AI reviewer (comment headed "🤖 AI review", usually posted by the TauCeti review bot account)
has reviewed one of our roadmap PRs in TauCetiProject/TauCetiRoadmap. Follow the general rules in
/home/kim/exotic-s4/blueprint/roadmap-brief.md (standalone mathematics, style, flock for every
Lean invocation, never `lake exe cache get` in a worktree) and the worktree recipe in
/home/kim/exotic-s4/blueprint/roadmap-amend-brief.md. Batch list:
/home/kim/exotic-s4/blueprint/roadmap-prs.tsv.

1. Read the whole review (`gh pr view <N> -R TauCetiProject/TauCetiRoadmap --json comments`, and
   inline review threads via `gh api repos/TauCetiProject/TauCetiRoadmap/pulls/<N>/comments`).
   Read the repository's current `README.md` "Writing a roadmap" section and CONTRIBUTING.md at
   `origin/main` (fetch first): they are normative and may have changed.
2. For each finding, verify it yourself against the README, the cited roadmaps and the sources.
   Fix every finding that is correct. Contest a finding only when it is wrong, citing the evidence
   (for example, a finding that contradicts the repository README). Do not contest something merely
   because it is work.
   - Ownership overlaps with roadmaps on main: defer to the existing owner, cite it, and remove our
     duplicate unless our version is genuinely different (then say how).
   - Citing batch roadmaps: cite by roadmap name and section. Keep the citation even though the
     supplier is unmerged; a PR number may appear once in parentheses on first mention if the
     reviewer's rubric does not forbid it, otherwise use the name only.
   - `Suggested.lean`: make headline results statable at the pins actually stated; never leave
     `sorry` in a definition's fields (prove them); keep imports in whatever form the current
     README / reviewer rubric requires.
3. Rebuild under flock, run the topic check, commit (`doc: address AI review` plus Co-Authored-By
   trailer), push. Update the PR description if it is now inaccurate (`gh pr edit --body-file`).
4. Post ONE reply comment on the PR (this is permitted without human approval because it is
   addressed to an AI reviewer):
   `gh pr comment <N> -R TauCetiProject/TauCetiRoadmap --body-file <file>`. It must begin with
   `:robot: Claude says:` and then, per finding ID (F01, C02, N03, ...), say in one or two lines
   what was done ("fixed in <short sha>: ...") or why it is contested (with evidence). Answer the
   reviewer's questions. No praise, no filler, no em-dashes. Do not change labels. If a finding
   needs a human decision, do not answer it in the comment; put it in your report instead.
5. Report back (under 200 words): findings fixed, findings contested and why, anything needing a
   human decision, and whether the same issue probably affects other batch PRs (name the issue
   pattern so the coordinator can fix it across the batch).

## House rules learned from reviews

- No `def`/`abbrev`/data `instance` with body `sorry`: give a real body, state an existence theorem
  with the characterizing property, or remove it and name the missing carrier in the docstring.
- No axiomatised stand-in classes for objects that do not exist at the pins: if a headline is not
  statable against real carriers, list it as not statable in the docstring and state nothing in
  its place.
- Every code-font name the README presents as this roadmap's own must be declared in
  `Suggested.lean`.
- `Suggested.lean` begins `import Mathlib` (or `public import Mathlib`), then Tau Ceti modules.
- No supplier cycles: a roadmap never cites as supplier one that consumes it (check supplier
  tables as well as `### From` headings). Do not cite stalled unmerged roadmaps (e.g. SurfaceTopology).
- The README is the record of what the library contains: when the library now proves an item, keep
  its statement and add an `*In Tau Ceti:*` (or `*In Mathlib:*`) line naming the declaration; never
  delete a completed item.

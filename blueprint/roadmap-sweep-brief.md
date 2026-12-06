# Pre-review sweep over the roadmap batch

The first two AI reviews of our batch (PRs 3795 and 3796, read them:
`gh pr view <N> -R TauCetiProject/TauCetiRoadmap --json comments`) found problems that probably
recur across the batch. Fix them in the PRs you own (named in your prompt) before their reviews
arrive. Follow the general rules in /home/kim/exotic-s4/blueprint/roadmap-brief.md (style, flock for
every Lean invocation, never `lake exe cache get` in a worktree) and the worktree recipe in
/home/kim/exotic-s4/blueprint/roadmap-amend-brief.md. Existing worktrees are at `/tmp/tcr-<Name>`
(`git pull` first). Read the current README "Writing a roadmap" section at `origin/main`.

For each PR you own, check and fix:

1. **Overlaps with roadmaps on `main`.** Grep `origin/main:TauCetiRoadmap/*/README.md` for the main
   targets your roadmap claims to own (e.g. KTheoryLowDegrees, SchemeKTheoryOperations,
   ClassicalArithmeticCompletion were missed in 3795). Where a merged roadmap already plans the
   result, cite it by name and section and remove the duplicate (keep at most a restatement in local
   notation, marked as such). Fix any supplier/consumer direction that is backwards.
2. **PR numbers in roadmap text.** Roadmaps are timeless: cite other roadmaps (merged or not) by
   roadmap name and section only, never "(open PR N)". Keep every citation of unmerged batch
   roadmaps, just without the number. PR numbers belong in the PR description only. Links to
   Mathlib PRs in supplier contracts may stay. Also remove "Tau Ceti `main`" style wording.
3. **`Suggested.lean`.** Every headline theorem of the Summary should be stated as a Lean signature
   if it is statable with the declarations present; docstrings must not call statable results
   "not statable". No `sorry` inside the fields of a definition or structure instance: prove them
   or restructure. Keep the standard "not exhaustive" note. Imports: leave as they are unless they
   break the README.
4. **Code-font names.** Every name in backticks that looks like a Lean declaration must either exist
   (grep Mathlib / TauCeti at /tmp/tcr-base/.lake/packages) or be declared in `Suggested.lean`, or be
   explicitly marked as a proposed name.
5. **References.** Every entry in References must be cited at a specific claim with a locator
   (theorem/section number). Drop entries never cited; add locators where you can verify them
   (arXiv sources are fine). Do not invent locators; list ones you could not verify in your report.

Then rebuild under flock, run `python3 .github/scripts/check_roadmap_topics.py`, check the branch
still merges with main, commit (`doc: pre-review cleanup` plus Co-Authored-By trailer), push. Update
the PR description if it became inaccurate. No comments, no labels, no review requests.

Report back (under 200 words for all your PRs together): per PR, what changed; anything a human
must decide; unverified locators.

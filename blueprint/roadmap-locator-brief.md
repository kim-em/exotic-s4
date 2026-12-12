# Locator pass over roadmap PRs

Follow /home/kim/exotic-s4/blueprint/roadmap-brief.md (style, flock for every Lean invocation,
never `lake exe cache get` in a worktree) and the worktree recipe in roadmap-amend-brief.md.
`git pull --rebase` in each worktree before editing (bots and other agents push to these branches).

For each PR you own: every entry in References and every citation with a locator (theorem,
proposition, section, page) must be checked against the actual source. Sources: arXiv (export API,
download source or PDF into a fresh empty directory under /tmp), author home pages, open-access
journal pages, Numdam, EuDML, IAS/IHES scans, project Euclid open archives, zbMATH reviews (only for
existence, not numbering). Libgen and Anna's Archive may be throttled; try once, do not loop.
Do not use claims from memory.

For each citation:
- verified: leave it (or correct the number if wrong);
- verifiable only through a later paper that restates it with numbering: cite the later source with
  its locator and keep the original as historical attribution;
- unverifiable: keep the reference, remove the specific locator you cannot confirm (cite at the level
  you can confirm: chapter, section title), and list it in your report.
Also check classical attributions against later corrections (e.g. a theorem known to need an extra
hypothesis, as Beilinson's realization functor did).

Rebuild only if `Suggested.lean` changes. Commit `doc: verify reference locators` (plus the
Co-Authored-By trailer), push. No comments, no labels. Report under 250 words: per PR, numbers
corrected, locators downgraded, sources still unverifiable.

# Restructuring a roadmap PR toward the general theory

Read /home/kim/exotic-s4/blueprint/roadmap-brief.md first, especially "Generality first", and
follow its rules (style, no PR numbers in roadmap text, flock for every Lean invocation, never
`lake exe cache get` in a worktree, push early). Worktree recipe:
/home/kim/exotic-s4/blueprint/roadmap-amend-brief.md. Batch list:
/home/kim/exotic-s4/blueprint/roadmap-prs.tsv. Merged roadmaps: `git -C /tmp/tcr-base show
origin/main:TauCetiRoadmap/<Name>/README.md` (fetch first).

Kim (the maintainer) has decided that the PRs named in your prompt prove special cases directly
where a general theory exists. Restructure them so that the general theory is stated once, in the
right owner, in its most general standard form, and the special cases become corollaries. You may
edit the PRs named in your prompt. If the general theory belongs in a merged roadmap, open a new
extension PR for it (variant "extending an existing roadmap" in the brief: draft PR, branch
`roadmap-ext-<kebab>`, fork kim-em) and add a line for it to roadmap-prs.tsv
(`<N>\t<Name> extension: <scope>`). If it deserves a new roadmap, write it as a new draft PR the
same way. Survey first (merged roadmaps, open roadmap PRs, Mathlib, Tau Ceti code) so you extend
rather than duplicate.

Keep anything still genuinely needed in the restructured PR; delete what is now a corollary,
replacing it by a short corollary statement with a citation. Update Summary, Scope and ownership,
supplier contracts, consumers, `Suggested.lean`, and the PR description. Rebuild under flock, run
the topic check, check the branch merges with main, commit (`doc: restructure around <general
theory>` plus the Co-Authored-By trailer), push. Do not mark new PRs ready for review; do not
comment unless your prompt says so.

Verify every reference locator you add against the source (arXiv sources are fine; download into a
fresh empty directory under /tmp). Report back under 300 words: what moved where, new PRs (URL),
mathematical doubts, anything needing Kim's decision.

# Amending a batch roadmap PR

You are amending an open roadmap PR (now ready for review) in TauCetiProject/TauCetiRoadmap. Follow
the general rules in /home/kim/exotic-s4/blueprint/roadmap-brief.md (standalone mathematics citing
the published literature, no mention of the motivating project; style; flock for every Lean
invocation; never `lake exe cache get` in a worktree). The batch list is
/home/kim/exotic-s4/blueprint/roadmap-prs.tsv; cite batch roadmaps by name and PR number.

Worktree: reuse `/tmp/tcr-<Name>` if it exists (`git pull`), else
`cd /tmp/tcr-base && git fetch -q fork && git worktree add /tmp/tcr-<Name> -b <branch> fork/<branch>`
(branch from `gh pr view <N> -R TauCetiProject/TauCetiRoadmap --json headRefName`), and symlink
`.lake/packages` from /tmp/tcr-base. Also `git fetch origin` and check the PR still merges cleanly.

Context for what is needed (read-only; the local branch is behind, so use `git show`):
`git -C /home/kim/exotic-s4 show @{u}:blueprint/blueprint-F.md`, `...:blueprint/sec5-6.md`,
`...:PLAN.md`, and repo code via `git -C /home/kim/exotic-s4 show @{u}:<path>`. Use these only to
learn the form the result must take; specify the standard mathematics in its natural generality.

Integrate the addition properly: right layer, *Needs:* lines, Checks where they earn their place,
Summary / Scope and ownership / supplier contracts / References updated, `Suggested.lean`
signatures where the vocabulary exists. Rebuild, run the topic check, commit
(`doc: add <what>` or `feat: add <what>`, with the Co-Authored-By trailer), push. If the PR
description's opening paragraph no longer describes the PR, update it with
`gh pr edit <N> --body-file`. Do not post comments or change labels.

Report (under 200 words): what you added and where, new dependencies on other PRs, doubts.

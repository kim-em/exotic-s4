# Brief for writing one Tau Ceti roadmap PR

You are writing one roadmap for the Tau Ceti roadmap repository
(https://github.com/TauCetiProject/TauCetiRoadmap), as part of a batch of about 30 roadmaps and
roadmap extensions covering standard mathematics. The batch list, with each item's scope and
suppliers, is `/home/kim/exotic-s4/blueprint/roadmap-proposals.md`. Your item is named in your
prompt. The other items in that file are being written in parallel by other agents: where your
roadmap needs material from a sibling, cite the sibling by its roadmap name as a supplier ("the
<Name> roadmap") and draw the boundary explicitly; do not build the sibling's material yourself.

## Confidentiality

The motivation for the batch is a private, unpublished project. Do not mention exotic 4-spheres,
the papers behind `/home/kim/exotic-s4/blueprint/`, the `exotic-s4` repository, or "OAI" anywhere in
the roadmap, the commit messages or the PR. The roadmap must stand on its own as a development of
the standard literature. You may read the blueprint files to understand which forms of the
results are wanted, but cite only the published literature.

## Read first (normative)

1. `/tmp/tcr-base/README.md`, section "Writing a roadmap" and its subsections (the standing
   checklist reviewers hold you to), plus `/tmp/tcr-base/CONTRIBUTING.md` and `AGENTS.md`.
2. Two or three merged roadmaps close to your area (named in your prompt), for format and level of
   detail. `TauCetiRoadmap/KhovanovHomology/README.md` and `TauCetiRoadmap/Foams/README.md` are
   good models of the expected precision. Aim for a complete, layered specification; length
   follows from the material (typically 600-2000 lines of README).
3. Every supplier roadmap you cite: read the sections you depend on and cite them by heading.

## Generality first

The goal is a beautiful, highly general and universal library, not the minimum some downstream
user needs. State every result in the most general standard form the literature supports (all
ranks, all types, all characteristics, integral or universal coefficients, all values of a
parameter), and obtain special cases as corollaries by specialization or instantiation. Never
prove a special case directly when a general theory exists or is planned in another roadmap: cite
that roadmap and derive the special case, or extend that roadmap. If the general theory is unowned,
own it (or propose a new roadmap for it in your report) rather than building the special case.

## Survey before you specify

- Tau Ceti code is at `/tmp/tcr-base/.lake/packages/TauCeti/TauCeti/`, Mathlib at
  `/tmp/tcr-base/.lake/packages/mathlib/Mathlib/`. Every Lean name you cite must exist: grep for it.
  Prefer existing Mathlib and Tau Ceti vocabulary.
- Search open roadmap PRs (`gh pr list -R TauCetiProject/TauCetiRoadmap --state open --search <kw>`)
  and Mathlib PRs (`gh pr list -R leanprover-community/mathlib4 --search <kw>`) for overlapping
  work; cite and defer to their design as the README requires.
- The lowest layer must rest on material that exists today (Mathlib, Tau Ceti code, or merged
  roadmaps). Higher layers should cite open roadmap PRs and sibling roadmaps from the batch:
  citing unmerged roadmaps is good practice here, so never drop a citation because the supplier is
  not yet on `main`. Sibling PRs already open are listed (PR number, then description) in
  `/home/kim/exotic-s4/blueprint/roadmap-prs.tsv`; read them with
  `gh pr diff <N> -R TauCetiProject/TauCetiRoadmap` and cite them by roadmap name and PR number.

## Layout

`TauCetiRoadmap/<Name>/` containing:
- `README.md`: `# Roadmap: ...`, then a `**Summary.**` overview (headline theorems with real
  hypotheses, the 2-5 most important neighbouring roadmaps, a guide to the layers), then
  `## Conventions`, `## Layer k: ...` sections (each subsection with a *Needs:* line and Checks
  where they earn their place), `## Scope and ownership`, `## Exact supplier contracts` with
  `### From ...` subsections, `## References` last.
- `Suggested.lean`: suggested signatures with `sorry`, opened with the standard note (copy it
  from an existing `Suggested.lean`), namespace `TauCetiRoadmap.<Name>`, importing only the
  individual Mathlib / TauCeti modules it needs. It must compile. No `Prop`-valued placeholder
  fields or `def _ : Prop := sorry`.
- `metadata.toml` with `topic = "math.XX"`.
Do not touch the root README, `TauCetiRoadmap.lean`, or issue templates.

## Style

No em-dashes (use commas, colons, parentheses or separate sentences). Do not use the words
"smoke", "gate", "bridge" (in the engineering sense), "optional", "deferred", "for later". No
filler praise. Roadmaps are timeless: no process narrative.

## Build

```bash
cd /tmp/tcr-base && git fetch -q origin
git worktree add /tmp/tcr-<Name> -b roadmap-<name-kebab> origin/main
mkdir -p /tmp/tcr-<Name>/.lake && ln -s /tmp/tcr-base/.lake/packages /tmp/tcr-<Name>/.lake/packages
cd /tmp/tcr-<Name>
# write files, then:
flock /tmp/tcr-build.lock lake build TauCetiRoadmap.<Name>.Suggested 2>&1 | tee /tmp/tcr-<Name>-build.log | tail -30
python3 .github/scripts/check_roadmap_topics.py
```
**Every** Lean invocation (`lake build`, `lake env lean`, `lean`) must go through
`flock /tmp/tcr-build.lock ...` so that only one build runs on the machine at a time: several
agents share this machine and concurrent Lean builds have crashed it. Waiting for the lock is
expected; do your reading and writing meanwhile, and keep builds to your own module. Never run
`lake exe cache get` or `lake update` in a worktree, and never delete anything under
`/tmp/tcr-base/.lake`.

## Push early and often

`/tmp` does not survive a reboot. As soon as you have a first complete draft of the README and a
compiling `Suggested.lean`, commit, push to the fork and open the draft PR (next section). Then
continue with self-review, committing and pushing each round of fixes (`git push`). If your
worktree already exists or the branch already exists on the fork when you start, resume from it
rather than starting over.

## Open the PR (as a draft)

```bash
git add TauCetiRoadmap/<Name>
git commit -m "feat: add the <Name> roadmap" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
git push -u fork roadmap-<name-kebab>
gh pr create -R TauCetiProject/TauCetiRoadmap --draft --head kim-em:roadmap-<name-kebab> \
  --title "feat: add the <Name> roadmap" --body-file /tmp/tcr-<Name>-pr.md
```
The PR body: opens with a paragraph beginning "This PR adds the <Name> roadmap, which ..."
(imperative present: "adds"), stating the headline results and main suppliers in two to five
sentences; no section headings; a sentence "Drafted with Claude Opus 5.5 (survey of Mathlib and
Tau Ceti, README, Suggested.lean, self-review); not yet reviewed by a human."; and the final line
`🤖 Prepared with Claude Code`. No em-dashes. The PR must be a **draft**: do not add labels, do
not post comments, do not request reviews. (Auto-merge fires on any reviewer approval, and a human
must read it first.)

## Self-review after opening the PR

Reread your README against every bullet of "Writing a roadmap" (no gaps, unambiguous items, clear
boundaries, nothing optional, Mathlib vocabulary, pinned conventions, Checks true). Grep every
cited Lean name again. Check that each supplier section you cite says what you claim. Fix what
you find, rebuild, commit, push.

## Report back

Reply with: the PR URL; a five-line summary of the layers; the suppliers you depend on that do
not yet exist (sibling or open-PR roadmaps); and any mathematical doubts or scope questions for a
human reviewer. Keep it under 300 words.

## Variant: extending an existing roadmap

Some items extend an existing merged roadmap instead of adding a new directory. Then:
- Edit only that roadmap's directory (`README.md`, `Suggested.lean`, its `STATUS.md` only if it
  lists targets). Read the whole README first and match its conventions, numbering, notation and
  supplier-contract format exactly. Add new subsections or a new layer in the right build order;
  update its Summary, Scope and ownership, supplier contracts and References as needed.
- If the README explicitly excludes the material you are adding, replace that exclusion.
- Check `git log` on the directory and open PRs touching it
  (`gh pr list -R TauCetiProject/TauCetiRoadmap --state open --search <RoadmapName>`) and avoid
  conflicting with them; mention any such PR in your report.
- Branch `roadmap-ext-<kebab>`; commit and PR title
  `feat: add <short description> to <RoadmapName>`; the PR body opens "This PR adds ... to the
  <RoadmapName> roadmap". Everything else (draft, flock, push early, report) is as above.

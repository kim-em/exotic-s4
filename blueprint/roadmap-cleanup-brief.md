# Cleanup pass over the roadmap batch

The batch of 27 draft roadmap PRs is listed in `/home/kim/exotic-s4/blueprint/roadmap-prs.tsv`
(PR number, then description). They were written in parallel, so they cite each other
inconsistently. You own the PRs named in your prompt, and you edit only those. Read
`/home/kim/exotic-s4/blueprint/roadmap-brief.md` for the general rules (confidentiality, style,
flock for every Lean invocation, never `lake exe cache get` in a worktree). Commit messages for
fixes: `doc: <what>` plus the Co-Authored-By trailer. Keep the PRs as drafts; no comments, no labels.

For each PR you own:

1. Get a worktree for its branch: if `/tmp/tcr-<Name>` exists use it (`git pull`), otherwise
   `cd /tmp/tcr-base && git fetch -q fork && git worktree add /tmp/tcr-<Name> fork/<branch>`,
   check out the branch tracking `fork/<branch>`, and symlink `.lake/packages` as in the brief.
   Find the branch with `gh pr view <N> -R TauCetiProject/TauCetiRoadmap --json headRefName`.
2. **Sibling references.** Every mention of another batch roadmap must give its name and PR number
   ("the GraphsOfSpaces roadmap (open PR 3773)"). Fix every "not yet a PR", "cited by name only",
   "sibling being written", "no PR yet" or bare-name reference. Where a section number of the
   sibling is cited, check it against the sibling's current README (`gh pr diff <M>`), and fix it.
3. **Reciprocity.** For every batch roadmap that your PR uses as a supplier, check that the claimed
   section exists and says what you claim. For every batch roadmap that cites your PR as a
   supplier (grep all the batch diffs for your roadmap's name), check that the material it expects
   is actually in your PR at the section it names; if not, add it to your PR or note the mismatch in
   your report. List consumers in your Scope and ownership / Downstream consumers.
4. **Overlaps.** If your PR and another batch PR both claim ownership of the same target, report
   it; resolve it only where the resolution below says how.
5. Rebuild `Suggested.lean` under flock, run the topic check, commit, push.

Known resolutions (apply in the PRs you own):
- **Khovanov grading.** All batch roadmaps use the grading of the merged KhovanovHomology roadmap
  (Bar-Natan: `1` in degree `+1`, `X` in degree `-1` on the shifted circle module, so as an
  element of the unshifted algebra, multiplication by `X` lowers quantum degree by 2). For the
  equivariant ring A_{h,t} = R[X]/(X^2 - hX - t) this means degrees `X, h, t = -2, -2, -4`, as in
  PR 3774. PR 3776 currently uses `+2, +2, +4` (Khovanov's cohomological convention) and must switch
  to `-2, -2, -4`, keeping at most a one-line dictionary to Khovanov's convention in Conventions.
  Any other batch PR that grades these variables must agree.
- **Riley polynomials and double twist knots.** TanglesLongKnotsAndSatellites (3779) owns
  presentations of J(k,l), Riley's normal form, criterion and the Riley polynomial. The SL_2 trace
  identities (including the double-twist identities) are owned by the SurfaceGroupCharacterVarieties
  extension (3797). GeometricTopologyPartII (3784) owns character varieties, hyperbolicity and
  everything geometric about J(k,l), consuming 3779 and 3797. Remove duplicated targets
  accordingly.
- **Matrix invariants (FFT).** Owned by the SchurWeyl extension (3794).
- **Weierstrass data / j-map.** EllipticSurfacesAndUniruledness (3789) owns Weierstrass data on
  P^1, minimality, chi = d and the discriminant count; GenusOneCurvesAndJacobians (3790) owns the
  j-invariant of E_{I,J}, Weil's theorem and the degree of the j-map of a quartic family. Each
  cites the other; `Suggested.lean` local copies of the other's definitions should carry a comment
  naming the owner PR.
- **Two-sided bar constructions and coends over dg categories.** Owned by
  LocalizationOfDGCategories (3788) Layer 6.

Report back (under 250 words): per PR, what you changed; unresolved overlaps or mismatches with
PRs you do not own (say which PR and section); anything that a human must decide.

# Generality audit of the roadmap batch (READ-ONLY)

Do not edit, push, comment or label anything. Other agents may be editing these PRs.

Tau Ceti's goal is a beautiful, highly general and universal library; roadmaps should state results
in the most general standard form the literature supports and derive special cases as corollaries
(see "Generality first" in /home/kim/exotic-s4/blueprint/roadmap-brief.md). The batch of open
roadmap PRs we wrote is /home/kim/exotic-s4/blueprint/roadmap-prs.tsv. Merged roadmaps:
`git -C /tmp/tcr-base show origin/main:TauCetiRoadmap/<Name>/README.md` (run
`git -C /tmp/tcr-base fetch -q origin` first; list them with `git -C /tmp/tcr-base ls-tree --name-only
origin/main TauCetiRoadmap/`). Read PRs with `gh pr diff <N> -R TauCetiProject/TauCetiRoadmap`.
Open roadmap PRs by others: `gh pr list -R TauCetiProject/TauCetiRoadmap --state open --search <kw>`.

Examples of what was already fixed (so you know the pattern): Rep(SL₂) via Temperley–Lieb at δ = ±2
proved directly, now a corollary of the uniform U_q(sl₂) tilting comparison for all q and all root
data; SL₂ trace identities now corollaries of Procesi–Razmyslov–Donkin–Zubkov for all n; SL_n = E_n
over local rings now a corollary of elementary subgroups of Chevalley groups of every type; sl₂
equivariant Khovanov homology now the N = 2 case of equivariant gl(N) link homology; binary quartic
Jacobians now the n = 2 case of genus-one models of degree n ≤ 5.

For each PR you are assigned, find:
A. **Special cases of general theories.** Places where the roadmap states or proves a special case
   (one rank, one type, one characteristic, a field instead of a ring, closed instead of with
   boundary, one value of a parameter, dimension 3 or 4 only when the result is dimension-free,
   smooth only when topological or PL also holds, etc.) of a standard general result. Say what the
   general result is, a published source, and who owns or should own it (merged roadmap, batch PR, or
   unowned).
B. **Merged roadmaps that are now special cases** of something in the batch (they could be rewritten
   to consume the batch PR).
C. **Unowned neighbouring general theories** that a universal library would want next to this
   material and that no merged or open roadmap owns (e.g. 2-Kac–Moody algebras and Webster's
   categorification are unowned). Only standard, published mathematics.

Rank by value (generality gained per effort) and be concrete. Report under 400 words per batch of
PRs: a ranked list, each item one or two lines: PR / location; current special case; general form;
source; proposed owner.

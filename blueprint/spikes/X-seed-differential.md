# Differential test of torus detection against the seed sphere X_*

This note runs the proof of X Theorem 1.2 (statement X 269–272, proof X 8156–8180) on the
sphere X_* = X(K(1), K(1)) of X 888, both of whose knot bars are made from unknots. It follows
[the audit of F Section 2](F-section2-audit.md)
(https://github.com/kim-em/exotic-s4/pull/1164, doc: audit F Section 2 and the
spaces-of-exteriors step), which proposed the test.

The reason for the test: Lemma M:6.1 (M 923–1053) gives X_* a handle decomposition without
one-handles, and Theorem F:6.9 (F 4234–4268) then says that the puncture of X_* has cohomology
the vacuum line. Every torus-pair class on X_* is the image of a class of bidegree (0, 0) on
the puncture (X 281–284), so on X_* the classes c_j of Theorem 1.2 span at most a line, for
each of the four polygons. A chain of lemmas that reached independence of the c_j without
using a hypothesis that fails on X_* would contradict F:6.9.

**Verdict.** No such chain exists. Every route to independence passes through hypotheses that
fail on X_*, and they fail at the first place where they are used. The test finds no hole. It
also has limited power: X_* violates the hypotheses so thoroughly that it cannot tell which
of them is doing the work. The section "What the test cannot decide" names two spheres that
would separate them.

The algebra below is checked in
[`ExoticS4/Spikes/SeedDifferential.lean`](../../ExoticS4/Spikes/SeedDifferential.lean).
Names in `code font` are theorems of that file unless a path is given.

## The premise

**F:6.9 applies as stated.** Its hypothesis is a smooth homotopy four-sphere with a handle
decomposition without one-handles, and its conclusion over ℂ, with or without lifts, is that
H\* K_P(e) is the vacuum line in bidegree (0, 0). The complex P(S) of X 281–283 is this
evaluation at the empty link with trivial lift. A torus pair has Euler characteristic zero and
no dots, so its class has bidegree (0, 0) (X 212–213). Filling the puncture carries the
classes of the pairs and the vacuum on P(X_*) to c_j and c_0 (X 283–284). Hence
c_j ∈ ℂ c_0 on X_*. The proof of F:6.9 rests on the determinant formula F:6.1, which this
note does not re-audit.

**M:6.1 is consistent with the tables of X, and I did not verify its geometry.** Checked by
hand against Tables 1 and 2 of X (X 580–605) and the circuits (2.3) (X 665–670):

* The three framing corrections at M 968–975: e_3 − k = 1 − 1 = 0 at seam 3,
  e_0 − k = 3 − 2 = 1 at seam 0, e_1 − k = 1 − 1 = 0 at seam 1, with e_i from Table 1 and
  the self-match twists k from Table 2. The attaching slopes x_0, x_0, x_5 − x_0, x_8 of
  M 979–984 follow.
* In H_1(O; ℤ) = ℤ⟨x, y, b⟩ these slopes are x, x, −4x − y, 2x + y − b. They kill H_1(O), as
  the cancellation of all five one-handles of O requires.
* In the group ⟨p, q, y, b⟩ of (2.4)–(2.5) (X 738–742) the same five circles kill p, q, then
  y through x_5 = (q³y)⁻¹, then b.
* The lists (0s, 67, 5s, 03), (3s, 12), (1s, 67, 4s), (2s, 45) of M 1048 agree with
  the transition column of (2.3). In the order of M 1049–1052 (the four split self-matches,
  then 45, 4s, 5s, 12, 67, 03) each cancelling circle meets its own product piece once and
  only earlier ones otherwise.

These are necessary conditions. The geometric intersection counts of M 985–1017 (the finger
through the Dehn twist, Figure M:3) are not checked here.

**An independent check on polygons 0 and 1.** On X_* the external circle d of bar 03 bounds
a separating disk D in the handlebody H (M 962–964; the word [a, λ] of X 879–884 is trivial
when λ = 1, see `satelliteExternal_one` in
[`UnknotBarMarking.lean`](../../ExoticS4/Paper/Manifold/UnknotBarMarking.lean)). The core torus
of polygon 0 is parallel to the circle factor times d (X 711–712, and the external strip of
bar 03 lies on polygon 0, X 1133). It therefore bounds the solid torus x × D in the bar, and
parallel copies bound disjoint parallel solid tori, since the framing of d from ∂H is its
disk framing. Neck cutting along a meridian disk of each solid torus leaves dotted spheres
that bound balls. So each torus is a scalar multiple of the vacuum, without F:6.9 or M:6.1,
and the same holds for polygon 1 through the external circle of bar 12. The same argument
applies to polygon 0 of X(unknot, K_1) and to polygon 1 of X(K_0, unknot) for any other knot.

The proof of Theorem 1.2 predicts c_j ↦ t^j with t the squared trace of the polygon
(X 8160–8173). On X_* the matching equations force t = 4 on polygons 0 and 1 (`seed_x`,
`seed_y`), and 4 is the value of the pair at trivial holonomy (X 1844, 1893–1896). The
formula and the geometry agree there.

## What X_* does to each hypothesis

For an unknot the preferred longitude is trivial, so the longitude parameter (3.5) (X 1083–1086)
is h = 0 on bar 03 and H′ = 0 on bar 12. The group of the bar is free on the two strand
meridians a, b (X 867 with π_1 E(K) = ℤ), and every pair (a, b) is a representation.

| Hypothesis | Source | On X_* | Lean |
| --- | --- | --- | --- |
| A pin exists: h ≠ 0, H′ ≠ 0 at an active character | X 1091–1100, 1153–1155 | There are no active characters, and h = H′ = 0 identically | `isEmpty_matchedPinData_of_long` |
| x, y differ from ±2 (slot traces differ from 0 and 4) | X 1851–1852, 5493, 5514–5519 | (3.6) reads x − 2 = 0 and y − 2 = 0 | `seed_x`, `seed_y`, `seed_iff` |
| Irreducible trace triple on each seam | X 1852, 5514–5519 | Seam 0 carries polygon 0 on all three cuffs, and the reducibility polynomial on the diagonal is −(t − 1)(t − 4)² | `seam0_slots`, `pants_reducibility_diagonal`, `pants_reducibility_seed` |
| x, y, X, Y have nonzero differential with the knot data fixed | X 1158–1160, 6094–6098 | dx = 0 and dy = 0 | `jacobian_x_rank_of_h`, `jacobian_y_rank_of_H'` |
| No rational curve of matched external characters through the pin | X 1161–1163 | The matches are the surface Z² = 4(Y − 2) with X free, which is ruled by lines | `seed_iff`, `seed_line` |
| A_f is a domain in which t is transcendental | X 6090–6098, 8176–8180 | A_f is the zero ring | `subsingleton_final_of_h03`, `subsingleton_final_of_h12` |

Two points go beyond X_*.

* **Polygon 0 needs both knots.** If H′ = 0 alone, then y = 2, and the first equation of
  (3.6) becomes x − 2 = h(x − c)², which pins x to one of two constants of the knot field.
  So dx = 0 as soon as either knot is unknotted (`jacobian_x_rank_of_H'`). The trace of
  polygon 0 varies only because that of polygon 1 does.
* **The traces of polygons 2 and 3 still vary on X_*.** On bar 45 the generator on polygon 0
  is unipotent, and the external trace is Y = 2 + r² for a free entry r of the other
  generator (`unipotent_commutator_trace`); X is free as well. By F:6.9 and M:6.1 their torus
  pairs are nevertheless multiples of the vacuum. So "the squared trace varies on the matched
  characters" does not by itself give independent classes: the regular semisimple values on
  the *other* polygons, or the rigidity, are needed. No shortcut that localizes only at the
  polygon carrying the tori can be correct.

## Where the hypotheses enter the proof

The chain is V(X) → W^ini ← W^0 → W → W^e → W^clv → W^fin, with only the second arrow
inverted (X 1677–1687, 8162–8165), followed by A_f → H⁰ N_f → H⁰ W^fin (X 317–322).

| Step | Lines | What it uses | How | On X_* |
| --- | --- | --- | --- | --- |
| External localization, W^ini | X 1998–2024 | The pin as a point of the matched characters | Denominators are the polynomials in external squared traces that do not vanish at the pin | A point with x² ≠ 4 is not a matched character, so by the support argument of X 2044–2084 the localized sewing has empty support |
| Gram minors on each page | X 2086–2096, 3495–3500 | Zariski-dense image on a single vertex group (3.2(1)) | Nine words with nondegenerate adjoint trace form recover the representation and kill the belts | Density can hold (two unipotents generate a dense group), so this step alone does not see the unknot |
| Realizing points of A_ext | X 2130–2138 | Distinct eigenvalues of the gluing meridians, c² ≠ 4 | Glue the vertex characters along regular peripheral matrices | The gluing of link and companion is absent |
| **Theorem 5.A**, exclusion of poles | X 2143–2219 | **Rigidity 3.2(2)**, with the narrow markings 3.4(1) | A pole, rescaled in a valued field, gives a nonconstant map from an open of ℙ¹ to Spec A_ext through the pin | Fails: `seed_line` |
| Theorem 5.B, Proposition 5.4 | X 2397–2412, 2512, 2605–2609, 3025–3032 | Multiplicative independence of eigenvalue ratios (3.4(2)), slot traces ≠ 4, irreducible triples | Rotation acts on a pair of eigenlines by the ratio of eigenvalues, and orthogonality of charges needs the ratio minus one invertible | At t = 4 the ratio is 1 on polygons 0 and 1, so charges are not separated at six of the eleven slots |
| Lemma 4.1 | X 1848–1905 | Transcendental leg values and the reducibility polynomial | PGL₂-torsor over the localized character space of the pants | Fails at seams 0 and 3 |
| Lemma 6.7, Theorem 6.8 | X 3549–3560, 3742–3775 | A projective local system on each knot exterior | The cap transformation exists only for a local system on the whole three-dimensional cap | The only local systems on a solid torus have trivial longitude |
| Lemma 10.1 | X 6090–6177 | 3.2(1): smooth surface, four nonzero differentials | A is a domain with nonzero slot first jets | dx = dy = 0 |
| Theorem 8.5(2), (3) | X 5470–5487, 5493, 5514–5519, 5615–5623 | t_0(t_0 − 4) a unit, irreducible chart, a unit first jet on one cuff, density in the jet group | Classical pants algebra finite étale over the jets, and the full-boundary change strict | Fails at seams 0 and 3 |
| Theorem 11.1 | X 6730–6745 | Ordinary localization at all eleven slots | Page estimate over R′_o | No regular assignment extends to matched characters |
| Section 13, (13.1) | X 7967–7974, 8018–8026 | First jets at seam 3 and at the pants of seams 0, 1, 2, each on all incident cuffs | Strict changes of algebra from F′ to R | Seam 0 has only polygon-0 cuffs and seam 3 only cuffs on polygons 0 and 1 (`seam0_slots`, `seam3_slots`) |
| End of the proof | X 8177–8180 | t transcendental over the constants | Powers of t independent in A_f | t = 4 |

Proposition 3.3 enters Theorem 1.2 only through Proposition 3.4, which chooses the Heegaard
curves at a good reduction (X 442–446, 1430–1437). The congruences p_ij ≡ 1 mod ℓ^i and the
orbit statement 3.3(3) serve M, not torus detection.

The picture that results: the page estimate omits seam 3 (X 6733–6735), and is a statement
about O alone, for any right module in nonnegative degrees. Seam 3 is exactly where the two
external circles of the knot bars arrive (slots 03, 13, 23), and seam 0 lies wholly on
polygon 0. Restoring them is the step that needs the first jets of polygons 0 and 1, hence
h ≠ 0 and H′ ≠ 0 together. This matches M:6.1, where the separating disks of the two unknot
bars are attached at 0|3, 0|3, 0|5 and 1|3 to cancel the one-handles of O.

## Soundness of the uses

* **h ≠ 0 generically** (X 1091–1100) is a statement about the double-twist knot J(4, 2n) and
  is supported by the mod 41 points of [S3-14](S3-14-good-prime-tail.md) (h = 16 and h = 31).
* **The differentials** are the conic parametrization of X 1166–1189. In Lean the condition is
  the field `MatchedPinData.jacobian` of
  [`MatchedPin.lean`](../../ExoticS4/Paper/MatchedPin.lean).
* **Rigidity** is proved in Lean from the satellite presentation and the degree-36
  certificate: `rigid_of_marked_satellites` in
  [`MatchedPinRigidity.lean`](../../ExoticS4/Paper/Characters/MatchedPinRigidity.lean).
* **The step from rigidity to width zero** (X 2143–2252) is the place where the test gives no
  information, and it carries the most weight: it is the only inverted arrow. See PI-051 for
  the realization of points of A_ext, and "What the test cannot decide" below.
* **The first map on the torus classes** (X 8164–8173) is PI-054.

## The Lean interface

* `MatchedPinData` requires `generic : c² ≠ 4 ∧ h ≠ 0 ∧ C² ≠ 4 ∧ H' ≠ 0` and the Jacobian
  ranks, and `MatchedPin` adds `rigid`. Bar groups with a trivial longitude admit no pin
  (`isEmpty_matchedPinData_of_long`). A `DetectionSetup` is therefore not available for X_*.
* `rigid` is consumed by the formalized pole exclusion: `external_family_constant`
  ([`PinPoint.lean`](../../ExoticS4/Paper/Characters/PinPoint.lean)), then
  `no_unit_low_coefficient`, `external_low_coeff_zero` and
  [`SewingWidthValuation.lean`](../../ExoticS4/Paper/SewingWidthValuation.lean). No module on
  the path to `exists_exotic_sphere` imports that file: `thm_5A` takes its input from the
  field `signedWidthTests`, and the nonconstancy of t comes from `polygonCoeff_zero_ne_scalar`,
  which needs only that A_f is nontrivial. So on that path no proved theorem consumes
  `generic`, `jacobian` or `rigid`, and all the dependence on the knots sits inside
  `exists_detectionSetup`.
* The field `PolygonData.matchedActive` (the data c, h, C, H′ defining A_f) is free: nothing
  equates it with the `c, h, C, H'` of the pin. The interface is still safe against the seed,
  because `afDomain` requires A_f to be a domain, and A_f = 0 when h03 = 0 or h12 = 0
  (`PolygonData.h03_ne_zero`, `PolygonData.h12_ne_zero`). Tying `matchedActive` to the pin
  would be a faithful strengthening of the interface.
* The first jets inverted by `PolygonData.boundaryFirstJet` lie on polygons 0 and 1
  (`first_cuff_polygon`), as in the paper.

## What the test cannot decide

X_* fails the first hypothesis (no pin, A_f = 0), so every later statement is vacuous on it.
The test shows that the proof does not prove too much on X_*. It does not show that each
hypothesis is necessary, and it says nothing on whether Theorem 5.A is correct.

Two spheres would be sharper.

* **X_prod**, with the product bar S¹ × Σ_{1,1} × I in all three positions (the original W of
  X 624–632, a homotopy sphere by Theorem 2.2). Its matches are three Fricke cubics. All
  four polygon traces vary, the images are dense, the seam triples are generic, and only
  rigidity fails, because cubic surfaces are rational. If X_prod has a handle decomposition
  without one-handles, then F:6.9 shows that the conclusion of Theorem 5.A is false there,
  which would confirm that rigidity is used essentially. If instead the proof of Theorem 5.A
  could be run on X_prod without rigidity, the papers would be inconsistent. The cancellation
  of M:6.1 does not transfer directly: it uses disks bounded by the external circles, and in
  the product bar the external circle is the commutator of the free basis
  (`productBarExternal_ne_one`).
* **X(K(p), unknot)**. Polygon 1 is geometrically trivial by the solid torus argument, and x
  is a constant of the knot field different from ±2. The ordinary chart exists at polygon 0
  and the first jets vanish. This isolates the first-jet localization.

## Summary of ledger entries

PI-fable-seed and PI-fable-seeda in [the ledger](../paper-issues.md), and one row in its
table of retracted suspicions.

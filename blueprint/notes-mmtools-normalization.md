# Shaded movie normalization audit (mmtools)

This is an implementation gap, not a contradiction in ETW or F. No claim that the
current matrices agree with ETW's normalization is justified yet.

Line references are to the shared `pdftotext` copies in `~/spc4-work`.
Sources: [ETW, *Functoriality of colored link homologies*](https://arxiv.org/abs/1703.06691),
[Bar-Natan, *Khovanov’s homology for tangles and cobordisms*](https://arxiv.org/abs/math/0410495),
and the [F blueprint and source audit](blueprint-F.md).

* F lines 1272–1275 invoke the **signed** ETW movie functor on mirrored movies;
  lines 1276–1283 specify the additional framed grading. Checking the two crossing
  degrees and curl shifts verifies the grading clause, not the invoked signed functor.
* ETW lines 1400–1410 (Lemma 3.18, R1) require an `r(A)` factor for the direction
  increasing writhe. Lines 1411–1441 give the orientation-dependent R2 factors.
  For labels `a = b = 1`, the exponent `min(a,b)(a-b)` is zero, so the displayed
  R2 epsilon is +1. This arithmetic alone does not identify the displayed foams.
* ETW lines 1457–1473 explain how relations and idempotent decorations determine
  these factors. A comparison needs the actual foam evaluation in the chosen basis,
  not just dimensions or mutually inverse maps.
* ETW lines 1842–1848 (Lemma 4.6) prove the relevant degree-zero endomorphism
  dimension bound after **invertible** boundary crossing operations. The formal
  `DiagramContext.map_homotopic` is covariant; it does not reflect homotopy for
  arbitrary closure operations. A cup or cap may lose information. A bending
  reduction needs an inverse, triangle identities and the relevant grading shifts.
* ETW lines 1870–1881 (Lemmas 4.9–4.10) justify computing a scalar on a nonzero
  simple-resolution component after specialization. Lines 1896–1898 explicitly
  retain dependence on strand orientations/labels and height ordering. Remark
  4.21, lines 2399–2404, transfers the scalars for **those normalized maps** to
  the integral setting. It does not identify a separately constructed movie functor.

The present [`ReidemeisterEvent`](../ExoticS4/Lib/Gl2/Tangle/Movie/Reidemeister.lean) inputs are shaded `Diagram` expressions. They do
not record blue boundary orientation, writhe, a mirrored geometric realization,
or an orientation-preserving identification with ETW's decorated foams. The
missing comparison is therefore precisely:

1. choose oriented and mirrored presentations for each R1/R2 (and eventually R3)
   variant and match its endpoints, cube order, quantum shifts and simple resolution;
2. construct the evaluation/comparison of the ETW generating foams with the
   `Web` matrices, including its behavior under bending and normal framing;
3. evaluate the specified component on each event and verify the factors of
   Lemma 3.18 and Lemmas 3.19–3.21, then transfer through the actual clips.

The existing [R1](../ExoticS4/Lib/Gl2/Tangle/Reidemeister/One.lean) /
[R2](../ExoticS4/Lib/Gl2/Tangle/Reidemeister/TwoMaps.lean) inverse identities establish no such comparison:
simultaneously negating an insertion and its removal preserves both inverse
identities. The formal [sign-ambiguity example](../ExoticS4/Lib/Gl2/Tangle/Movie/NormalizationAudit.lean)
checks coefficients +1 and -1 by `rfl` and distinguishes the maps by `decide`. Thus these identities
cannot by themselves fix the event normalization.

The [generated foam lattice normal form](../ExoticS4/Lib/Gl2/Tangle/MatchingLattice.lean)
is also still missing; [matching generators](../ExoticS4/Lib/Gl2/Tangle/MatchingGenerators.lean)
prove the construction direction, not the reverse containment.
[`SupportedCat`](../ExoticS4/Lib/Gl2/Tangle/ForgetDegree.lean)
forgets that lattice and is only a faithful equality-testing target in each
specified degree. Computing the dimension of all supported generic-fibre matrices
would not prove the required degree-zero foam Hom bound. In particular, the
[`SimpleLocalHom.spans`](../ExoticS4/Lib/Gl2/Tangle/Movie/Certificate.lean) fields remain obligations for
the actual MM6–MM15 reduced models. The exact MM11 matrix equalities now in
`Movie/MM11.lean` avoid the need for such a bound for that comparison.

No new paper discrepancy is claimed. The exact unverified invocation remains
F lines 1272–1275; the missing formal work is listed above.

The delivered [placement calculus](../ExoticS4/Lib/Gl2/Tangle/Movie/Placement.lean)
constructs closure exteriors and transports maps through explicit endpoint isomorphisms.
The [single-term Hom helper](../ExoticS4/Lib/Gl2/Tangle/Movie/SingleHom.lean) constructs
simplicity from a proved base-Hom equivalence and has a rank-one free-module example.
The separate coefficient tool PR [#230](https://github.com/kim-em/exotic-s4/pull/230)
provides scalar detection and actual inverse-cancellation examples. None of these replaces
the missing movie-specific foam bound or oriented ETW comparison.

## Verified R1 coefficient arithmetic

[`OneCoefficients.lean`](../ExoticS4/Lib/Gl2/Tangle/Reidemeister/OneCoefficients.lean)
now computes the four actual named R1 components after transporting by the proved
core-strand and bare-circle cylinders. On strand pigment `s` and circle pigment
`t = !s`, positive insertion / negative removal have coefficient `r_t⁻¹`, and
positive removal / negative insertion have coefficient `r_t`. Both decorated maps
vanish on equal pigments. The two dot eigenvalues satisfy
`λ_t - λ_(!t) = r_t²`, the singleton factor from ETW Lemmas 2.30–2.31 (lines 910–931).
The decorated-cap coefficient is exactly this factor times the undotted-cap
coefficient (`positiveRemoval_factor`), as required by the arithmetic of Lemma 3.18.

The factor here belongs to the **circle pigment**. Identifying it with the geometric
color `A` in Figure 7, choosing the oriented/mirrored writhe convention, and comparing
the undotted generating foams remain unproved. Thus this delivers part of step 3
above in fixed shaded coordinates, with steps 1–2 and the full signed comparison
still open. It supplies no MM certificate and makes no new paper discrepancy claim.

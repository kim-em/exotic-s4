# Notes B: Sections 6 and 7 (main paper lines 3100-4930)

Source: `/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt`. Companion: `/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt` ("F", line numbers prefixed F).
Scratch check script: `/tmp/spc4/scratch-B/check.py` (exact rational arithmetic, all checks pass; see D.4).

Conventions used throughout the range: bidegree (h, q), differential of degree (1, 0), delta = h + q. Weights z_i, u, eta have bidegree (2, -2) (delta = 0); lattice parameter r has (-2, 2). "Internal shift" = change q at fixed delta. "Perverse" = t-structure for delta.

Size key: S < 200 lines Lean, M 200-1000, L 1000-5000, XL more or needs a new theory. All sizes assume the stated prerequisites exist; nearly every geometric item silently presupposes the whole of [F] Sections 1-5 (an infinity-categorical extended TQFT with coends, lifts, sweeps), which is itself far beyond XL.

---

## Headline findings

1. Section 7 does NOT use Grigsby-Licata-Wehrli, Queffelec-Wedrich, Hogancamp-Rose-Wedrich, or Sutton-Tubbenhauer-Wedrich-Zhu as black boxes. They are cited only as "precedents" / "related work" (lines 3814-3820). [48] (Queffelec) is used as a proof template ("Following the linearity argument of [48]", line 4234). The real black boxes of Section 7 are: Brundan-Stroppel I [51, Eq. (6.7)-(6.8), Cor. 5.4]; Jantzen [43] (tilting theory of SL2); Deligne-Milne [54] (neutral Tannakian reconstruction); EGNO [55] (reconstruction of a Hopf algebra from a non-symmetric fiber functor); Takeuchi [56]; and from [F]: Theorem F:1.1, Lemma F:2.2, Prop. F:3.1, Lemma F:3.2, Prop. F:3.6, Lemmas F:4.1, F:4.2. Several further standard results are used with no citation at all (simple-minded collections give bounded t-structures; universal property of D^b of an abelian category as stable hull; BBD comparison Ext^i_heart vs Hom^i; Hochschild-Serre for affine group schemes; HH of an algebra with a full exceptional collection; theorem on formal functions; normality of the nilpotent cone).

2. The "arc group" theorem (7.1) passes every numerical sanity check I could do by hand (D.4): for a single strand V the annular Hom is HH_*(k[X]/X^2), with classes in (delta, q) = (0,0), (1,2), (2,2), (3,6), (4,6), ...; while Ext^*_{J^g}(V,V) = k in (0,0) plus k in (1,2) (the latter from H^1(U, k)_{q=2} = Ad^*). So the comparison is iso in delta = 0, 1 and the cofiber starts in delta = 2 with the dot (2,2), an Ad-vector that is not J-invariant. This is exactly the shape Theorem 7.1 asserts. In characteristic 0 Lemma 7.9 is the classical statement H^*(g[t], g) = k (Garland-Lepowsky), so that piece is not new.

3. The whole of Section 7 is on the critical path (via Prop. 8.1, Lemma 8.2 and later uses of Props. 7.2, 7.3 at lines 5739-5778, 5862, 6322, 7546, 7764-7791). But in characteristic 0 a large fraction of the TEXT of Section 7 is unnecessary: all tilting / positive characteristic material ("From powers to pure labels", lines 4137-4201; the tilting recollection 3965-3981; Jantzen; the perfect-field descent) collapses because every pure label is a direct summand of a power.

4. A second color cannot be removed from the one-color critical path. The construction of nu: Pi -> GL2[[u]] ("moving wire", lines 4355-4374), Lemma 7.4 (bead with curvature eta X), and Lemma 7.8 (crossing switch over k((u))) use the two-color affine disk theory of [F] Section 3 (Prop. F:3.1, Lemma F:3.2, Prop. F:3.6) with weights (0, u) at every Artin order. So "one color, char 0" still needs the F Section 3 machinery for one fixed color plus one formal color.

5. Section 6: the one-color char-0 path needs Lemma 6.1 (first sentence only), 6.2, 6.3, 6.4, Prop. 6.5, Lemma 6.6, Lemma 6.7 (one-color disk + surfaces/caps paragraphs), Theorem 6.8 (existence of a vacuum-preserving map W^red -> W^clv only). Collision, lattice, valuation-ring, and beta compatibilities are off that path (they serve [M] and Section 14-15). The first-order shift "partial" compatibility is probably off-path too (it feeds Section 8.3 "translation on the arc group", used for horizontal vectors); the lead should confirm with whoever reads Sections 8-10, since first-jet INVERSION (t_1) is definitely on-path but t_1 is defined through Theorem 7.1, not through partial.

6. Proof quality: Section 7 is written as real proofs with checkable steps (I found no step that is clearly false). Section 6 is written as proof sketches: Lemmas 6.1, 6.4, Prop. 6.5, Lemma 6.6, Lemma 6.7, Theorem 6.8 each rely on objects (W^e, W^red, denominator systems a, b, d, "external words", "pin", "offset", "charge decomposition") defined in Section 5, and on "the descent argument in the proof of Theorem 5.A". None of 6.x has a statement precise enough to formalize as written.

---

## (A) Item-by-item

### Section 6 preamble (3100-3121)
Standing conventions: signed conventions for circle factor x; e = empty configuration with trivial lift; "cap" = module of a bordism on its boundary categories; pairings = derived coends; opposites suppressed; "All the bar constructions retain the unit entry that represents the vacuum." (3120-3121).
Critical path: yes (conventions). Size: n/a.

### 6.1 Standing definitions: W^e, W^red, p_{g,i} (3122-3146)
- W^e: "restricted sewing" of Prop. 5.4 on vacuum-generated categories, "with the indicated denominators".
- p_{g,i}: value at primary weight z_i of the paired sweep of external word g at the vacuum object.
- W^red: vacuum-generated subcategory on x × Sigma with full Hom complexes; invert, separately for each color i, polynomials in p_{g,i} nonzero at the pin, coefficients in the bidegree (0,0) constant ring; keep leg localizations and vacuum restrictions at other cuts.
Deps: Prop. 5.4, Theorem F:4.4, Section F:5.3. Critical: yes (one color). The definition is prose only; no formula.

### Lemma 6.1 (3147-3193)
Statement: (i) with individual denominators, W^e = W^red; on the lattice it specializes at r = 0 to the tensor of one-color sewings. (ii) char 0, z_i = alpha_i z: on the overlap z = r^{-1} there is a map W^red -> (vacuum sewing with total-residue localization); commutes with expansion at z = 0 and with simultaneous shift. (iii) a statement about a class xi in H(V_I) with a lattice lift whose rooted image is affine horizontal: its charge-zero projection is sign invariant and its collision agrees with the collision of the lattice neutral projection.
Deps: Prop. 5.4, Prop. 5.3, Theorem F:4.4 (regularity at vacuum), Section F:5.3, Lemma F:3.7.
Critical path: only (i) in one color (W^e = W^red because at the vacuum the paired sweep is regular, negative Laurent coefficients vanish and the coefficient of (u - z_i)^j has q = 2j > 0, so bidegree-zero test polynomials involve only p_{g,i}). (ii), (iii) are multi-color/[M] only (used at 8309, 8411, 8538-8561).
Size: (i) S given F:4.4 and a definition of the localizations; (ii)-(iii) L.
Proof sketch: vacuum loops avoid all strands, so the sweep is regular (F:4.4 "At the vacuum the series is regular"); degree count; nilpotent-thickening argument for collisions; orthogonal charge decomposition commutes with localization; F:3.7 makes expansions constant.

### 6.2 Definitions: B, V(U), j_U (3194-3210)
- B = C(x × D^2; e): lifted link category of the solid torus with empty ends, as an oriented-disk (E_2 with rotation, plus x-translations) algebra in perfect categories.
- V(U) = int_U B (factorization homology) for an oriented collared surface U.
- j_U: V(U) -> C(x × U; e), placement.
Critical: yes. Size: XL (needs factorization homology with values in stable categories; not in Mathlib).

### Lemma 6.2 (Transverse excision) (3211-3242)
Statement: if every component of U has boundary, j_U is fully faithful; morphism complexes in V for a cut along arcs/circles are coends over the cut-collar categories: Hom = int^{b in V(collar)} Hom(vb, v') ⊗ Hom(w, bw') (self-gluing: Hom(vb, bv')); band adjoints are reflection with shift zero; placement preserves collar actions and balances.
Deps: [45] Ayala-Francis excision; Theorem F:1.1(2),(3) (band adjoints z-bar{-/+d}, d = 0 at empty ends; excision coend (1.1)).
Critical: yes. Size: L-XL.
Proof: excision gives relative tensor product; resolve by two-sided bar, move actions across Hom by adjunction, co-Yoneda. Cut U into disks by arcs; at an arc the index category in the actual Hom formula is all of C(x × I × I; e, e) = B, which equals the vertical index; induct over cuts; circles follow once rigidity is known from arcs.
Note: not claimed for closed surfaces; those need Lemma 6.4.

### "Compression caps" (3244-3252)
Definition: for a product U × I the cap on the double is the vertical Hom; composites by derived coends; j_U induces cap maps preserving balances. "This is the product-cap calculus of [F] at the trivial configurations."
Deps: F:1.1(4), Lemma F:1.2. Critical: yes. Size: L.

### Lemma 6.3 (Disjoint handle attachments) (3253-3272)
Statement: for two systems a, b of 3-dimensional 1-handles with disjoint feet on a closed surface U, the composites U_a -> U_ab -> U_b and U_a -> U -> U_b have equivalent vertical caps as pointed modules.
Deps: co-Yoneda, Fubini for coends, "reassociation preceding Lemma F:1.2" (F line 683).
Critical: yes (used in Theorem 6.8). Size: M given a coend calculus.
Proof: write U = feet disks ∪ complement; each handle is a kernel linear over boundary bands; both composites pair the same three kernels in different order; Fubini.

### "Comparing word values on the two boundaries" (3274-3309)
Unnumbered but load-bearing. Claims: p_{g,i} on disk placements is regular, bidegree (0,0), lift-preserving; operators commute, depend only on free homotopy, satisfy squared-trace identities; pre- and post-composition differ by a locally nilpotent operator (F:4.4); for closed surfaces, defined via a puncture and independent of it; local nilpotence passes to coends by a finite-bar-length argument; in a compression cap, a word away from the feet has "equal readings at every point of support" on old and new boundary; words freely homotopic after capping a belt agree on support.
Deps: Theorem F:4.4, Lemma 6.2, Lemma 6.3, Section 5.1.
Critical: yes (input to Lemma 6.6). Size: L. Proof is a sketch.

### "Change of coefficients" (3311-3324)
Compatibility of placements, supports, caps with r = 0, collisions, infinitesimal translation, base change. Critical: no (multi-color / residue), except trivially. Size: L.

### 6.3 Definitions B_H, A, B_H^b, A^a (3325-3352)
B_H = V(∂H), A = V(Sigma) (tensor over three bars); B_H^b = localization at cuff tests at a, b, d and joint tests in each seam piece; A^a = localization at leg tests and joint external word tests individually in each primary color. Critical: yes. The denominators are specified only by reference to Section 5.

### Lemma 6.4 (Localized comparison at a closed surface) (3353-3375)
Statement: in the separated systems the leg-localized comparison on ∂H and Sigma is fully faithful into the actual width-zero category, with image the factor generated by the vacuum. Holds on the separated lattice and in one color over the valuation ring.
Deps: Lemma 6.2, Section 5.3 charge decomposition (Theorem 5.B, Prop. 5.1), Section 4 parallel-core reduction.
Critical: yes (one-color case). Size: L.
Proof: disk placements have zero offset at every cuff; zero-offset part is generated by the vacuum (Section 5.3); orthogonality of pants blocks forces contributing band charges to be vertical; so vertical and actual Hom coends agree.

### Proposition 6.5 (Vertical computation of the neutral gluing) (3376-3420)
Statement: in W^red the handle coefficient may be computed by vertical compression caps, pairing the two sides over A^a and localizing the exterior face over B_H^b; result agrees with W^red compatibly with vacuum, coefficient and collision comparisons.
Deps: Lemmas 6.2, 6.3, 6.4, "Comparing word values" (opposite end actions have locally nilpotent difference), Morita invariance.
Critical: yes. Size: L.
Proof: zig-zag through a third computation (vertical caps paired only over End(e) in A^a); the map to actual W^red is an equivalence by Lemma 6.4 plus induction over handles; the map to the full vertical pairing is an equivalence because the vacuum generates A^a (Morita).

### 6.4 Definitions Q, a, b, d, D, M_a, F_Q (3421-3463)
Q = V(Sigma_{K03}) ⊗ V(Sigma_{K12}) ⊗ V(∂H^{45}); d = denominators on B_H ⊗ Q: polynomials in primary values of (words in free pair, external match circle, match cuffs on outer surfaces of knot bars; all words on outer surface of bar 45; on Sigma_K all representatives of words lying up to conjugacy in the link or companion group) nonzero at the prescribed values, plus leg tests b. D = (B_H ⊗ Q)_d. M_a = composite of two compression modules over A^a; F_Q = cap of remaining positive pieces at Q.
Deps: Prop. 3.4 (Heegaard surface of E(K)). Critical: yes.

### Lemma 6.6 (3464-3530)
Statement: in every separated system, after extending at the two outer surfaces to D and pairing with the exterior representable at m and with F_Q, localizing the middle surface from A to A^a induces an equivalence on the composite of the two compression modules.
Deps: Lemma F:5.1 (compatible primes along a bar); Theorem F:4.4; "Comparing word values"; "the descent argument in the proof of Theorem 5.A" (trace identities give a projective representation: integrality of the det-one trace ring over the squared-trace ring, [44] Chenevier presumably); Zariski density of the pinned image of the free pair and of the link group (Section 3).
Critical: yes. Size: L-XL. This is the key lemma of Section 6.
Proof: cofiber = insertion of cofib(Delta_A -> Delta_a). If nonzero, F:5.1 yields a point of the symbol spectrum where word values on A agree at both ends, all d-denominators are nonzero and some a-denominator vanishes. Nine words v_i in the free pair with det(p_{v_i v_j} - 1) ≠ 0 (Gram matrix of the trace form on Ad-images spanning M_3). Then: p_{cv} = p_v forces Ad(c) = 1; belt relations p_alpha = 4, p_{v alpha^{±1}} = p_v force belts trivial. So the projective readings on A factor through the bar group, every a-test word has the value of a d-test word, contradiction.

### 6.5 / Lemma 6.7 (Evaluation at a fixed local system) (3542-3718)
Statement: for a transverse surface U and a rank-two projective local system rho (bidegree (0,0) transports, fixed as weights vary), exact functors eps_{U,rho}: V(U) -> Perf(B) (B = coefficient ring: one color, char-0 ray, or lattice), vacuum ↦ unit; primary paired sweep of g acts by p_g(rho) = tr(G) tr(G^{-1}); compatible with placement, frame change, reflection, band adjunctions; a local system on a presented 3-dimensional cap gives a transformation from the vertical cap module to the tensor of boundary evaluations; respects pasting. Compatibilities: good fibers, collision, lattice, r = 0, first-order shift.
Deps: Section 4 ((0,0) calculation = tensor calculus of GL2/PGL2; Homs between parallel core words in h ≤ 0, and q ≥ 0 at h = 0); Prop. F:3.6 (collision end); Lemma 6.2.
Critical: one-color part yes (paragraphs "The one-color disk", "Surfaces and caps", simple-loop scalar: lines 3569-3632). "The collision end" (3633-3670), "The separated lattice" (3671-3718): off-path (but 5105 uses "the first-order comparison of Lemma 6.7" in Section 8.3; see headline 5).
Size: one-color part L; full statement XL.
Proof: connective truncation to H^0_h, quotient by the ideal of q > 0 arrows, apply ordinary tensor evaluation; transformations between such functors form a discrete space (source arrow strings in h ≤ 0, target in degree 0), so coherence reduces to checking ordinary equalities; glue over U by parallel transport of rho between disk centers; caps via RHom_B(D, D') = D' ⊗ D^vee. Collision end: obstruction theory order by order in h ≥ 2j; Perf_gr(R) = lim Perf_gr(R/I^n) by positivity of h-degree; lattice by tau_{≤0} of Laurent Homs.

### 6.6 Definitions L_j, R, K, N (3719-3741)
L_j (j = 03, 12) = cap of the additional boundary handle paired at C_T = V(∂E(K)) with eps_{T,rho}; L_45 = product handlebody cap. R = vacuum algebra on Y = derived tensor of eight seam vacuum algebras over the slot vacuum algebras with leg localizations. K = cap of O restricted to R. N = handle caps L_03 ⊗ L_12 ⊗ L_45 with the cable, polygon and match pairings on localized vacuum categories.
Critical: yes (these are the objects of Parts III-IV).

### Theorem 6.8 (Vertical reduction) (3742-3788)
Statement: in each separated system there is a vacuum-preserving map W^red -> W^clv := N ⊗^L_R K, commuting with scalar changes and enlargements of denominators (incl. good reduction in one color); in char 0 with inversion of r, r = 0, expansion to a single color, and partial; in one color with beta.
Deps: Prop. 6.5, Lemma 6.6 (inverted), Lemma 6.3, Lemma 6.7, co-Yoneda, Lemma 6.1; Prop. F:6.8 (beta).
Critical: existence of the vacuum-preserving one-color map is on-path (used at 8163 in the proof of Theorem 1.2). All commutation clauses except "preserves the vacuum / unit" look off-path for Theorem 1.2.
Size: M on top of 6.5-6.7.
Proof: vertical coefficient (6.5); extend to D; invert the 6.6 equivalence; swap handles (6.3) so the middle surface is ∂E(K); apply cap transformations of 6.7 on the two pieces adjacent to Sigma_K and contract over Perf(B); denominators d descend to d_rho by the squared-trace rule.
Note: this is only a MAP (an "augmentation" of the knot exterior at rho), not an equivalence. The paper's top-level argument needs only a map.

### Part III intro (3796-3856)
- Definition (3803-3805): a left A-module L has relative bound d over A if H^{delta<d}(M ⊗^L_A L) = 0 for every right module M with H^{delta<0}(M) = 0.
- Definition (3806-3807): an algebra map A -> A' is strict when its cofiber has bound one as a left and as a right A-module.
- Observation (3807-3810): for strict A -> A', M supported in delta ≥ 0, L of relative bound d over A, the relative bar for M ⊗_{A'} L has bound d.
Critical: yes (organizing notion for Sections 8-13). Size: S-M (pure homological algebra, formalizable now; see C.1).

### Section 7 conventions (3859-3882)
k algebraically closed, char 0 or odd l. B^unl = unlifted signed link category of the solid torus with braided product by transverse disk placement; signed winding d (blue +1, red +2); winding-zero component = lifted B of 6.2. V = positive blue core, product framing. Restrict to the subsystem generated by powers (transverse products of V, V^vee) and EVEN internal shifts. G[[u]](A) = G(A[[u]]). Rep_gr = finite-dimensional rational representations of the group together with the grading torus; grading-torus character = q/2; u has q = -2, torus character -1, perverse degree 0; j-th arc coefficient has q = 2j.

### Theorem 7.1 (Annular heart) (3883-3901); proof spread over 3902-4926
Statement:
(a) J^g(A) = {g in GL2(A[[u]]) : det g in A^×}, J = PGL2[[u]]. For even quantum shifts, the perverse heart of B^unl in all windings is equivalent as a symmetric tensor category to Rep_gr J^g; winding = character of the constant scalar torus; winding-zero part = Rep_gr J. The core with formal weight u, to every Artin order, is the standard representation "evaluated at u" (i.e. A_s^2 with g(u) acting).
(b) The inclusion of the heart extends to a braided monoidal realization L: D^b(heart) -> B; right adjoint R on Ind-completions; D = R(1); RL(X) = D ⊗ X; cofib(1 -> D) in delta ≥ 2; (H^2_delta D)^J = 0.
(c) With odd shifts: same representations with all integral q-gradings and symmetry (-1)^{qq'} flip.
Deps: Props. 7.2, 7.3, 7.7, Lemmas 7.4, 7.5, 7.6, 7.8, 7.9; [54], [55], [56]; Prop. F:3.6, F:3.1, Lemma F:3.2.
Critical: yes. Size: XL overall.

### Proposition 7.2 (Planar Hom bounds) (3934-4201)
Statement: in quantum weight zero the unshifted annular powers have the symmetric tensor calculus of the defining GL2-module; projection to q = 0 extends to a braided projection to D^b(Rep^fd GL2) with a braided section. For pure labels (unshifted representations placed on axes of a sphere F with 2, 3 or 4 holes, or annular sectors):
(1) between planar generators Hom is in h ≤ 0, delta ≥ 0, and at delta = 0 concentrated in q = 0;
(2) between pure labels Hom is in delta ≥ 0 with q = 0 on delta = 0; the weight-zero Hom is the derived representation Hom for the product of axis groups; irreducible products have scalar End in (0,0) and distinct ones have zero Hom in (0,0);
(3) the map (tensor of annular Homs) -> (Hom of placements) has cofiber in delta ≥ 1.
Deps: Section 4; Theorem F:1.1 (cut formula, lifts), Lemmas F:4.1, F:4.2, F:2.2 (via Section 4); [51, Eq. (6.7)-(6.8)], [51, Cor. 5.4]; [43].
Critical: yes. Size: XL (L for the annulus alone in char 0).
Proof: (annulus) cut formula = normalized Hochschild chains of the arc (matching) algebra relative to idempotents; this is a corner of the Brundan-Stroppel extended arc algebra K, which is positively graded and quasi-hereditary, so HH(K) is k^n in weight 0; in weight q > 0 chains have length ≤ q, and a length-q cycle would be a boundary of a nonexistent length-(q+1) chain; the corner's normalized chains form a subcomplex, so it also has no length-q cycles; delta = q - length. (surface) ribbon spine, "tracks" = parallel passages of a primitive curve; degree formula h = -r, delta = (N/2 - c) + 2d + sum(deg_q a_i - 1); subcomplex A of track-respecting words; a cancellation/induction argument shows C/A has no degree-zero cycles; A ≃ tensor of annular complexes (Eilenberg-Zilber). (pure labels, char p) adjacent-pair cup resolution of Sym^m V by powers, "padding" simplex argument, projective/injective resolutions with standard/costandard filtrations; then embedding labels into sums of powers.

### Proposition 7.3 (Exact stacking and collar blocks) (4202-4293)
Statement: internal shifts of products of irreducible axis labels are the simples of a bounded finite-length heart for delta; pure labels are in the heart; stacking by a planar generator on either side is exact on it, as is placement of a separately liftable peripheral pure label in a disjoint collar. Block statement: fixing simple labels away from selected collars and parities there, the placement functors from the tensor of annular categories generate, with Hom-comparison cofiber in delta ≥ 1; each block identity is a retract of a composite through the regular module of the tensor of winding-zero collar categories.
Deps: Prop. 7.2; Theorem F:1.1(2) (bending adjunction); [48] as template; unnamed "simple-minded-system construction of a heart".
Critical: yes (7546, 5739-5775, 7791). Size: L-XL.
Proof: simple-minded collection gives t-structure; for stacking, induct on geometric intersection number i(A, B): a tilting complex for B with one full-width power; resolving crossings in a collar of alpha either keeps full width (delta-shift zero, no contractible circles) or reduces intersection; a nonzero negative-degree Hom to or from a simple w with i(A, w) < i(A, B) is moved across by adjunction and excluded by induction.

### Section 7.2 unnumbered constructions (4294-4398)
(i) Fiber functor and Tannaka (4294-4314). See section "Tannakian reconstruction" below. Output: Pi = GL2 ⋉ U, P = Pi/G_m = PGL2 ⋉ U, U pro-unipotent, O(U) in nonnegative even weights, O(U)_0 = k.
(ii) Derived realization (4316-4353): exact functor D^b(H) -> B extending the heart inclusion; braided monoidal; RL(X) = D ⊗ X; Ext^i_H -> Hom^i iso for i = 0, 1, injective for i = 2, hence D_+ = cofib(1 -> D) in delta ≥ 2; End(1) = k as a complex, hence H^1(Pi, k) = H^1(P, k) = 0 in every internal weight.
(iii) The moving wire (4355-4374): the wire with weight u over A_s = k[u]/(u^s) is a heart object with A_s-action and free fiber, giving compatible graded maps Pi -> GL2(A_s), hence nu^g: Pi -> J^g (determinant ratio is constant because H^1(Pi, k) = 0) and nu: P -> J.
(iv) Realization over an Artin base (4376-4398): converse passage from compatible matrices to objects.
Deps: [54]; Prop. F:3.6 and "the affine disk comparison of [F]".
Critical: yes. Size: (i) M given Tannakian reconstruction for affine group schemes (not in Mathlib) ; (ii) L-XL (stable infinity-categories); (iii)-(iv) L.

### Lemma 7.4 (First jet of the wire) (4399-4470)
Statement: the coefficient of u induces nu^*: Ad^* ≅ O(U)_2 (Ad = sl2), and H^2(Pi, Ad)_{q=2} = 0.
Deps: Prop. F:3.1 (bead, curvature eta X); Prop. 7.2; tilting facts [43].
Critical: yes (used in Prop. 7.7). Size: L.
Proof: (injective) over A = k[eta]/eta^2 the moving wire is generated by the bead with odd B = [[0, eta],[X, 0]], B^2 = eta X; functional H_0(f) = str(B' f), H_1(f ⊗ g) = -str(f g') satisfies H∘d_tot = eta·str|_{X=0}, so cycles have supertrace in eta·A, so the identity does not lift, so the first-order extension of V is non-split, so nu^* ≠ 0 on Ad^* (simple for l > 2). (surjective) Hom_{GL2}(T, O(U)_2) = H^1_delta hom_B(T, 1)_{q=2} for T = V^{⊗2e} ⊗ det^{-e}; Euler characteristic of the weight-two arc Hochschild complex is 0 and H at length two vanishes, so the dimension equals the weight-two cocenter, which is spanned by outer marks = ballot paths 0 -> 2 = multiplicity of the weight-2 Weyl module; Weyl-costandard orthogonality. Then H^2(Pi, Ad)_{q=2} = H^1(GL2, Ad ⊗ Ad^*) = 0 (tilting).

### Section 7.3 definitions (4471-4501)
T = unlifted category of the thickened annulus with one radial blue strand (ends fixed, product framings), monoidal by radial concatenation. Labels Lambda = {(d, n) in Z^2 : d ≡ n mod 2}; U_{d,n} planar representative with shifts zero.

### Lemma 7.5 (4502-4547)
Statement: every object of T is in the perfect closure of the U_{d,n}; radial product adds labels; Hom cohomology between them has h ≤ 0, delta ≥ 0; at delta = 0 or q = 0 only scalar identities; morphisms preserve d; from winding n to m, q ≡ (m - n)/2 mod 2.
Deps: Lemmas F:4.1, F:4.2, F:2.2; Prop. 7.2 degree formula.
Critical: yes. Size: M-L.
Proof: reduce to Hom(U_{0,0}, U_{0,n}); cut along a radial interval; N = |n| + 2 intervals, at least one vertex circle longer than a digon so N/2 - c ≥ 1; parity by c + j invariance under flips.

### "The radial fiber" and "Comparing the two gradings" (4549-4597)
tilde-U_{d,n} = U_{d,n} shifted up by a(d,n) = (d - n)/2; these and even shifts are the simples of a finite-length heart H(T); radial fiber: tilde-U_{d,n} ↦ line labelled (d, n) in q_* = delta = 0, monoidal after trivializing an associator cocycle (H^3(Z^2, k^×) = 0). Placements i_± of parallel inputs above/below the radial strand; 0 -> H -> i_± V -> L -> 0; table of (n, Q, q_*); equation (7.1): (t, q) = (n, q_*) for i_+, (t, q) = (-n, q_* + d - n) for i_-.
Critical: yes. Size: M.

### Lemma 7.6 (4598-4635)
Statement: annular augmentation followed by restriction to the diagonal torus agrees monoidally with the radial fiber in the grading (7.1), for either placement; both placements are exact on hearts; in signed degree zero the two radial fibers can be given the same associative tensor structure.
Deps: Prop. 7.2, Section 4, Lemma 7.5.
Critical: yes. Size: M.
Proof: normalize the image of the antisymmetrizer e using e_12 e_23 e_12 = e_12/4 to get a = d' = 1/2; twist the tensorator by a bicharacter of Lambda to get b = c = -1/2, trivially on ker d; then 1 - 2e is the flip; discreteness extends to enhanced functors.

### Proposition 7.7 (4641-4745)
Statement: for either placement, restriction from Pi to I^g (preimage of the upper triangular Borel) realizes i_± under an exact tensor equivalence Rep_gr I^g ≃ H(T), compatible with the fiber of Lemma 7.6 and with derived realization.
Deps: [55] (non-commutative Hopf reconstruction); Lemma 7.4; Lemma 7.5; Theorem F:1.1(2); relative duality on a P^1-bundle of classifying stacks.
Critical: yes. Size: XL (QCoh on BI^g -> BPi, relative Serre duality).
Proof: Hopf map O(Pi_gr) -> H_T factors through O(I^g) since the universal matrix preserves H; to show equivalence prove (7.2) cofib(1 -> D_T) in delta ≥ 2. With p: BI^g -> BPi (a P^1-bundle) and C = cofib(p^*D -> D_T): (7.3) Rp_*C = D<2,2>, Rp_*(C ⊗ L) = 0, from j i X = X ⊕ X<2,2> and V ≅ jL; O, O(-1) generate so C ≅ p^*D ⊗ L^{-2} ⊗ det<2,2>[1]; H^1_delta C is a line; the connecting map H^1_delta C -> p^*H^2_delta D is nonzero by a weight-two computation after twisting by E = L^2 ⊗ det^{-1}, using H^2(Pi, Ad)_{q=2} = 0 and Lemma 7.5 (h ≤ 0).

### Section 7.5: sigma and (7.4) (4746-4754)
In scalar degree zero the two descriptions of the radial heart give an automorphism sigma of I with its grading torus; on weights (t, q) ↦ (-t, q - t).

### Lemma 7.8 (Flag reflection) (4755-4794)
Statement: for some c in k^×, nu(sigma(x)) = w_c nu(x) w_c^{-1} for x in I, with w_c = [[0, 1],[cu, 0]], as an identity in PGL2 over Laurent series.
Deps: Lemma F:3.2 (passage of two colors, regular after multiplying by the weight difference); moving wire; Prop. 7.7.
Critical: yes. Size: L.
Proof: switching the crossing of the color-u wire with the color-0 radial strand identifies i_+ and i_- over k((u)); on the balanced pair V(u) ⊗ V(u)^vee this is an algebra isomorphism of matrix algebras of degree zero; gradings force E_12 ↦ c u E_21, E_21 ↦ c^{-1} u^{-1} E_12.

### "Surjectivity at finite jet order" (4796-4808)
nu(P(k)) contains all elementary matrices 1 + a u^j E_12, 1 + a u^j E_21 (alternate w_c-conjugation and the constant Weyl element), these generate SL2(k[u]/u^N); jet groups are smooth so nu^* is injective on O(J); by [56] nu is faithfully flat.
Critical: yes. Size: M.

### "The kernel of the formal representation" and (7.5) (4810-4826)
K = ker nu ⊂ U is stable under sigma and the Weyl element, so weights of O(K) are stable under (t, q) ↦ (t, q + jt); nonnegativity of q forces t = 0; so the torus, hence J, acts trivially on H^1(K, k); Hochschild-Serre + H^1(P, k) = 0 gives H^1(K, k) ↪ H^2(J, k).
Critical: yes. Size: M-L.

### Lemma 7.9 (Cohomology of rank-two arcs) (4830-4913)
Statement: over an algebraically closed field, rational cohomology of SL2[[u]] with trivial coefficients is k in degree 0; same for PGL2[[u]] if char ≠ 2.
Deps: none from [F]; standard algebraic geometry (nilpotent cone normal, formal functions, cohomology and base change, Zariski descent), Jantzen (H^{>0}(SL2, k) = 0).
Critical: yes, in degrees 2, 3 (Theorem 7.1) and 4 (Lemma 8.2, line 5053). Size: XL as written (affine Grassmannian); in char 0 it can be replaced by a citation or a Lie algebra cohomology computation (see C.6).
Proof: Q_d = rank-d quotients of A[u]^2 with nilpotent u; normal; RGamma(Q_d, O) = k by induction through a P^1-bundle correspondence; lim Q_{2m} = L/P_+ for the Laurent polynomial loop group L; so regular cochains of L and P_+ are quasi-isomorphic, likewise P_-; P_+ has weights ≥ 0 and P_- weights ≤ 0, so only weight zero survives, which is H^*(SL2, k) = k.

### "Conclusion of Theorem 7.1" (4915-4926)
H^1(K, k) = 0, K pro-unipotent, so K = 1 and nu is an isomorphism; nu^g too. RGamma(J, D) = End(1) = k, Lemma 7.9 gives RGamma(J, D_+) = 0, hence (H^2_delta D)^J = 0.

---

## Section 7 in detail: what is defined and how reconstruction is invoked

1. The category. Start from the E_2-monoidal (braided) k-linear stable category B^unl of [F] for the solid torus S^1 × D^2 (unlifted, signed: blue = label 1, red = label 2 = determinant strand). Restrict to the thick subcategory generated by transverse products of V and V^vee and EVEN internal shifts (shifts of q by even amounts at fixed delta; equivalently shifts by (h, q) = (-2j, 2j)... i.e. multiples of the degree of u^{-1}). On it define a t-structure "for delta" whose heart H has as simples the even internal shifts of irreducible GL2-labels (Prop. 7.3, annular case of "products of irreducible axis labels"). An irreducible label is the image of an irreducible rational GL2-representation under the braided section Rep(GL2) -> B^unl of Prop. 7.2 (in char 0 a summand of a power cut out by a weight-zero idempotent).

2. The fiber functor (4294-4304). "augmentation" = the braided projection of Prop. 7.2 from the powers to their quantum-weight-zero morphisms, landing in D^b(Rep^fd GL2) with even internal shifts recorded as a grading. It sends simples to shifted irreducibles, so it is t-exact; exact and faithful on H. Composing with "forget the GL2-action and the grading" gives omega: H -> Vect_k. Symmetry: omega is braided to a symmetric target and faithful, so the double braiding of H is the identity; H is a symmetric tensor category and omega a symmetric tensor functor. Rigidity: duality preserves the heart. End(1) = k.

3. Reconstruction. Quote (4300-4306): "Forgetting the action of the constant group and the internal grading therefore gives an exact symmetric fiber functor on a rigid abelian category with End(1) = k. The group of this fiber functor maps to the grading torus by its action on internal shifts of the unit. The grading of the fiber splits this map. Write Pi for the kernel. Neutral Tannaka reconstruction [54] and the split inclusion of pure labels give Pi = GL2 ⋉ U, P = Pi/G_m = PGL2 ⋉ U." The theorem used is Deligne-Milne Theorem 2.11 (neutral Tannakian categories: rigid abelian k-linear tensor category, End(1) = k, exact faithful k-linear tensor functor to Vec_k implies C ≃ Rep_k(Aut^⊗ omega) with Aut^⊗ omega an affine group scheme). The paper does not cite the theorem number. The semidirect decomposition uses the functors Rep(GL2) -> H -> Rep_gr(GL2) composing to the identity (Deligne-Milne Cor. 2.9 / Prop. 2.21 style functoriality, also not cited by number). Hypotheses are all addressed in the text; the non-trivial ones are (a) H is an honest abelian category with exact biexact tensor product (from Prop. 7.3 and the t-structure), (b) omega is a tensor functor (from Prop. 7.2's braided projection), (c) symmetry (argument above).

4. Identifying the group. Not by matching Hopf algebras with a known answer, but:
   - a homomorphism nu^g: Pi -> J^g from the "moving wire": the core with formal weight u over k[u]/(u^s), viewed via the Artin-order color comparison (F:3.6 / F Section 3.1) as a heart object with k[u]/(u^s)-action and free rank-2 fiber;
   - first jet (Lemma 7.4): nu^* is an isomorphism Ad^* -> O(U)_2;
   - a second, non-symmetric reconstruction (Prop. 7.7, [55]) identifies the heart of the radial-strand category T with Rep_gr of the Iwahori-type subgroup I^g ⊂ Pi, in two ways (placements i_±), giving an automorphism sigma of I;
   - Lemma 7.8: nu ∘ sigma = Ad(w_c) ∘ nu with w_c = [[0,1],[cu,0]] (the element of PGL2((u)) normalizing the Iwahori and swapping the two affine simple roots);
   - surjectivity: w_c and the constant Weyl element move the constant root group to all 1 + a u^j E_{12}, 1 + a u^j E_{21}; faithfully flat by Takeuchi [56];
   - injectivity: K = ker nu has only torus weight t = 0, so J acts trivially on H^1(K, k), which injects into H^2(J, k) = 0 (Lemma 7.9); K pro-unipotent with no additive characters is trivial.

5. The derived comparison. L: D^b(Rep_gr J^g) -> B^unl is the realization functor of the heart; it is NOT an equivalence. D = R(1) in Ind(D^b Rep) measures the failure: Hom_B(LX, LY) = RHom_J(X, D ⊗ Y). Output used later: D_+ = cofib(1 -> D) lies in delta ≥ 2 and (H^2_delta D)^J = 0.

---

## (B) External black boxes

### B.1 From [F]

| Ref | Where used (main) | Form used | F statement (F line) | Match? |
|---|---|---|---|---|
| Theorem F:4.4 | 3127, 3282, 3476 | sweeps T_g, paired sweeps P_g; "At the vacuum the series is regular"; left and right actions differ by a locally nilpotent operator on Hom cohomology; trace identities; P_g defined for closed Q via punctures | F2456-2500 | Yes. Requires 2 invertible. Note T_g exists only unlifted with ∂Q ≠ ∅; only P_g = T_g T_{g^{-1}} preserves lifts. |
| Section F:5.3 | 3128 | "total-residue localization" and "individual test" on the lattice | F3113-3140 | Yes. |
| Lemma F:3.7 | 3193 | "Lemma F:3.7 therefore makes the expansion constant." | F2172-2181: char 0, class invariant under uniform translation AND horizontal | Lemma 6.1 says only "affine horizontal"; translation invariance must be part of that term. Off critical path. |
| "reassociation preceding Lemma F:1.2" | 3265 | co-Yoneda contraction of diagonal | F683 "This proves reassociation." | Yes (it is an unnumbered paragraph of F Section 1.3). |
| "product-cap calculus of [F]" | 3250 | F:1.1(4), Lemma F:1.2 | F267-283, F726 | Yes in substance. |
| Lemma F:5.1 | 3473 | "gives a string of geometric inputs with compatible word values in a common extension field" | F3001-3011: over a field k; if p in Supp then some bar string has a prime q with q ∩ S ⊆ p, restricting into the support of each factor | Yes; direction of containment is the right one for 6.6 (d not in p implies d not in q). F:5.1 is over a field: 6.6 says "First work over a field." |
| Prop. F:3.6 | 3636, 4363 | (3636) "the common-list comparison of Proposition F:3.6 identifies the source with the constant one-color source"; (4363) "For the comparison on the wire we use Proposition F:3.6 and the affine disk comparison of [F] (equivalence at every Artin displacement)" | F2103-2109: a homomorphism e_{I,J}: H V_I -> (H V_J)[[t]][...] on cohomology of closed evaluations | MISMATCH (moderate). The STATEMENT of F:3.6 is about cohomology of closed evaluations. Both uses need the category-level finite-order equivalence V_{I,pi} ⊗ R_a -> U_a <- V_J ⊗ R_a "on cap modules and the Homs in cut categories", which appears only inside F's PROOF (F2135-2145: "The same argument compares the cap modules and the Homs in cut categories ... the inclusions are Morita equivalences"). A blueprint must promote that to a stated result. |
| Theorem F:1.1 | 3930, 4161, 4276, 4691 | (3930) "lift comparison"; (4161) "coend fusion"; (4276) "bending adjunction"; (4691) adjunction unit shift | F237-285, stated "Over a field of characteristic zero" | Partial. (i) F:1.1 is stated only in char 0, while Section 7 runs in odd characteristic too (covered only by the unnumbered F Section 2.5 "Integral coefficients", over Z[1/b_0] for an unspecified even b_0, F1547-1560). Not an issue for the char-0 path. (ii) "coend fusion" is not a term in F; presumably "Several cuts may be performed simultaneously or successively" (F262). (iii) "lift comparison": F:1.1 has no clause saying lifted and unlifted Homs agree when the lift space is connected; F Section 1.5 (F924-926) even warns "forgetting lifts can change the endomorphism complexes". The main paper supplies the reason (H^1(F × I, ∂) = 0, line 3929; H_2(S^1 × D^2) = 0, line 3583) but the cited statement does not contain the conclusion. |
| Lemma F:4.1 | 3930, 4511 | disk substitution in mixed diagrams; crossing shifts | F2245-2260 | Yes. |
| Lemma F:4.2 | 3930, 4511 | bare-orientation correction | F2371-2375, needs H_1(M; Z) without 2-torsion | Yes (F × I, annulus × I satisfy it). |
| Lemma F:2.2 | 4528 | "signed disk normalization": Hom(z_a, z_b) = q^{m - c(a,b)} (A[X]/(X^2 - T))^{⊗c} | F1201-1211 | Yes. Stated over k = Q (F1196 "We use k = Q here"); used in odd characteristic in Section 7 via 2.5. |
| Prop. F:3.1 | 4414 | bead with curvature eta X | F1614 and F1610-1612 ("Its differential squares to (w_j - w_i)X") | Yes. |
| Lemma F:3.2 | 4775 | "cups and caps there are pure, and slide through the two opposite switches by Lemma F:3.2" | F1734-1740: wires of two colors with invertible weight difference pass through each other; compatible with homotopies of paths relative to embedded ends; writhe-decreasing passage regular after multiplication by one weight difference | Roughly. F:3.2 does not literally state naturality of the passage with respect to cups/caps of the other color; the main paper needs that. The pole/regularity clause matches the factor "cu" in w_c. |
| Prop. F:6.8 (beta) | 3750, 3787 | last-ball operation | F4205 | Exists; off the path to Theorem 1.2 as far as this range shows. |

Also note F has two different items both labelled "Lemma 2.1" in the text flow (F1045 "Recovery of spatial operations" is the lemma; F1182 is a sentence referring to it), no clash.

### B.2 Bibliography

- [45] Ayala-Francis (3215): "Use ordinary oriented factorization homology in perfect categories [45]. Excision presents the category on a glued surface as a relative tensor product." Form used: ⊗-excision for oriented 2-disk algebras valued in k-linear idempotent-complete stable categories. Ayala-Francis prove excision for a symmetric monoidal target that is ⊗-presentable (tensor commutes with sifted colimits); Cat^perf_k qualifies, but this instance is usually attributed to Ben-Zvi-Brochier-Jordan. No stronger property used. The real content is that B is an oriented disk algebra, which is F:1.1(1) ("Spaces of placements act coherently by exact multilinear functors").
- [44] Chenevier: not cited in the range but is the natural source for "integrality of the determinant-one trace ring over the squared-trace ring and realization of the lifted character" (3504-3505), which is invoked from the proof of Theorem 5.A. Whoever reads Section 5 should record the exact form.
- [51] Brundan-Stroppel I (3984-3985, 3997): "This algebra is the matching corner of the positively graded Brundan-Stroppel extended arc algebra (the block K^m_m at 2m feet), by [51, Equations (6.7)-(6.8)]" and "The extended algebra is split quasihereditary [51, Corollary 5.4]." What the source proves: Khovanov's arc algebra H^m is the subalgebra ⊕ e_a K e_b over weights of maximal defect in K = K^m_m; K is positively graded with K_0 spanned by idempotents and is quasi-hereditary (I am confident of the results; I cannot confirm the equation and corollary numbers from memory). FLAG: Brundan-Stroppel work with Khovanov's original arc algebra (original sign conventions). The paper's matching algebra is the gl2-foam (blue/red) one from [F]. The identification with Khovanov's arc algebra is asserted in two sentences (3987-3996: "Indeed the matchings, dotted disks and surgery arrows in these orientations use only blue."). The known comparison of gl2 web algebras with arc algebras (Ehrig-Stroppel-Tubbenhauer) needs nontrivial sign bookkeeping and is not cited. The paper's own text concedes sign subtleties elsewhere ("unit coefficients by the alternating dot convention", 4457; F: "the dot changes sign each time the blue direction reverses"). The HH argument needs only an isomorphism of graded algebras onto the corner, so this is repairable but currently unproved.
- [52] Brundan-Stroppel III, [50] Khovanov: cited only generically (3819).
- [43] Jantzen (3972, 1803): highest weight category facts for SL2 in char p: Ext-vanishing between standards and costandards, tilting modules indexed by highest weight generate D^b, powers of V are tilting, nabla(m) = Sym^m V. All standard (Jantzen II.4, II.E). Only needed in characteristic p; trivial in char 0.
- [53] STWZ, [46] HRW, [47] QW, [49] GLW: NOT used as inputs ("For related work on surface categories, positivity and tilting modules see [46, 48, 53]", 3819-3820). GLW is described as "an exterior current algebra action on sutured annular Khovanov homology" (3816-3817): note that GLW's algebra is the EXTERIOR current (super)algebra sl2(∧), acting on annular Khovanov homology of a link, while Theorem 7.1 produces the POLYNOMIAL arc group PGL2[[u]] acting on the heart; the two are Koszul-dual pictures and Theorem 7.1 is not a corollary of GLW. Nothing in the literature I know states Theorem 7.1; it is a new claim with a self-contained proof.
- [48] Queffelec (4234): "Following the linearity argument of [48], we show that any factor occurring outside the heart has smaller intersection with A." Used as a template; the argument is then given in full (4237-4280). arXiv preprint 2022; nothing from it is used as a black box.
- [54] Deligne-Milne (4304): neutral Tannakian reconstruction, Theorem 2.11. Hypotheses verified in the text (see above). No stronger form used. No theorem number cited.
- [55] EGNO (4656-4657): "This argument uses associative tensor reconstruction, which permits a noncommutative target Hopf algebra (for reconstruction see [55])." Form used: an exact faithful monoidal (not braided) functor from a rigid finite-length k-linear monoidal category to Vect gives a Hopf algebra H_T with the category ≃ finite-dimensional comodules; functoriality in the fiber functor. EGNO Theorem 5.2.3 / 5.4.1 treat finite or locally finite categories; fine.
- [56] Takeuchi (4807-4808): "A commutative Hopf algebra over a field is faithfully flat over a Hopf subalgebra [56]." Correct (Takeuchi 1972, Theorem 3.1).
- Unciteds:
  - "The simple-minded-system construction of a heart" (4215-4216). Standard (Al-Nofayee; Koenig-Yang; Rickard-Rouquier) for a simple-minded collection generating the triangulated category; here the collection is infinite (all shifts, all labels). The claim "This bounded construction extends to summands" (4219) is true because a triangulated category with a bounded t-structure is idempotent complete (Le-Chen), but no reason is given.
  - Universal property of D^b(H) as stable hull (4317-4324): "an enriched additive functor from H to a stable category extends uniquely ... factors through D^b H precisely when it kills the bounded acyclic complexes". Known (Bunke-Cisinski-Kasprowski-Winges; Klemenc 2022 "The stable hull of an exact infinity-category"). The braided monoidal extension "in each variable" (4328-4329) is a multi-variable version that I have not seen stated in the literature in the E_2 form; plausible, needs care.
  - BBD comparison Ext^i_H -> Hom^i (iso i ≤ 1, injective i = 2): proved in the text (4333-4336).
  - Hochschild-Serre for affine group schemes via fpqc descent (4821-4826): sketched.
  - HH_* of a finite-dimensional algebra with a full exceptional collection of standards is k^n in degree 0 (3998-4000): standard, argued in one sentence.
  - Lemma 7.9 in char 0 is equivalent to H^*(g[t], g; k) = k, i.e. Garland-Lepowsky's H^*(g[t]) = H^*(g). Not cited; the paper gives an independent proof valid in all characteristics ≠ 2.

---

## (C) Algebraic / computational cores formalizable early

C.1 Relative bounds and strict maps (3803-3810). For dg algebras over k with a grading delta: definition of relative bound; lemma: A -> A' strict, M an A'-module in delta ≥ 0, L of relative bound d over A implies H^{<d}(M ⊗^L_{A'} L) = 0. Needs derived tensor products of dg modules and the relative bar filtration. Mathlib: derived categories exist; bar constructions for dg algebras do not. Size M.

C.2 PGL2 trace identities (3488-3512). Formalized in part. (a) `Lib/Algebra/AdjointSL2.lean`: `trace_adMat`, `trace_adMat_eq_trace_mul_inv` (tr Ad g = tr g · tr g⁻¹ − 1), `trace_adMat_mul` (tr(Ad g · Ad h) = tr(gh)·tr((gh)⁻¹) − 1, the `p_{gh} − 1` form), plus `adMat_eq_one_iff` / `adMat_eq_one_of_span_eq_top`. (a′) `Lib/Algebra/AdjointAbsoluteIrreducibility.lean`: over a field of char ≠ 2, invariant subspaces of the adjoint representation on sl₂ are `⊥` or `⊤`, and any nonzero orbit spans `K³`. Burnside half of (b) (PR #1784): `Lib/Algebra/AdjointBurnside.lean` — for `ρ : G →* SL₂(K)` with `K` algebraically closed and the adjoint action on `K³` irreducible (hypothesis on the representation, not derived), `Submodule.span K (range (adMat ∘ ρ)) = ⊤` (`span_adMat_range_eq_top`), the generated subalgebra is `⊤` (`adjointAdjoin_eq_top`), and nine group elements exist whose adjoint matrices span `M₃(K)` (`exists_nine_span_top`). Assumes algebraic closure for Burnside; no characteristic hypothesis. Not derived there: Zariski density (the paper's route to irreducibility) and the Gram-determinant condition on the nine words. The determinant-nonvanishing half of (b) is not formalized (the witness in `Lib/Algebra/NineWordGram.lean` proves det ≠ 0 for one explicit nine-word family, not from irreducibility). Trace-form nondegeneracy on `M_n` (the (c) input): `Lib/Algebra/TraceFormRadical.lean` (`tr_mul_eq_zero`, `eq_zero_of_forall_trace_mul_eq_zero`, `sub_eq_zero_of_forall_trace_mul_eq`). (c) `eq_one_or_neg_one_of_span_eq_top` and `adMat_eq_one_of_span_eq_top` in `AdjointSL2.lean` give the spanning-set consequence over an IsDomain with `2 ≠ 0`. (d) belt-unipotent machinery in `AdjointSL2.lean` (`belt_unipotent_diff_pos`, `belt_unipotent_diff_neg`, `belt_unipotent_second_diff`, `belt_fixes_eigenline_of_sqTrace_eq`). Spanning/density: `Lib/Algebra/AdjointBurnside.lean` for the `alg. closed, char ≠ 2` case. The full statement (Zariski-dense image for an arbitrary irreducible PGL2(k) subgroup acting on sl2, k arbitrary with 2 ≠ 0) is not assembled; `PGL2` as a quotient is not in Mathlib.erves the fixed line of alpha (for det-1 v = [[a,b],[c,d]], alpha = [[1,1],[0,1]]: the two equations are 2tc + c^2 = 0 and -2tc + c^2 = 0, so c = 0 when 2 is invertible). Pure matrix algebra; Mathlib has Burnside's theorem on matrix algebras (recent) and trace forms. Size S-M.

C.3 Hochschild homology of k[X]/X^2 and of arc algebras in low weight (3982-4007, 4442-4461). (a) Normalized HH of k[X]/(X^2), |X| = 2, char ≠ 2: classes 1 ⊗ X^{⊗n} (n odd) and X ⊗ X^{⊗n} (n even). (b) Partially formalized: `Lib/Homological/Hochschild/DirectedGraded.lean` (`chains_subsingleton_of_weight_lt_length`, `no_top_length_cycles_of_hh_zero`, `corner_subcomplex_no_top_length_cycles`, `corner_hh_top_subsingleton`) — for an `IdempotentSplitAlg` (nonnegatively graded, A₀ a product of copies of k), length ≤ weight, and vanishing of top-weight HH passes to idempotent corners. (c) Directed algebras: `directed_positive_chains_subsingleton`, `directed_zero_pos_chains_subsingleton`, `directedHHEquiv` give HH_p = 0 for (p, q) ≠ (0, 0) and HH_0 ≃ k^ι for a directed such algebra. The normalized-vs-unnormalized and relative-to-idempotents identifications in general, and (a) and (d), are not formalized. (d) Weight-2 Euler characteristic count m - (m + f) + f = 0 for the arc algebra. The repo's `IdempotentSplitAlg` in `DirectedGraded.lean` is a hand-rolled replacement for the missing graded-algebra Hochschild API. Arc algebra H^m itself (Khovanov) is a finite combinatorial object: S-M to define, M-L for (b)-(d).

C.4 Adjacent-pair resolution of Sym^m V for dim V = 2 (4142-4153). Complex with term in degree -j = sum over sets J of j pairwise disjoint adjacent pairs of V^{⊗(m-2j)}, differential inserting cups with sign (-1)^{a-1}; exact with H^0 = Sym^m V over any field (char 2 excluded by the paper's standing assumption, though the lexicographic-leading-term argument does not seem to need it). I checked the Euler characteristic equals m + 1 for m ≤ 8. Mathlib: tensor powers, symmetric powers exist. Size M.

C.5 Representation theory of GL2/SL2 in char 0 (Section 4 input, 4442-4470): Hom_{GL2}(V^{⊗2e} ⊗ det^{-e}, Ad) has dimension = number of ballot paths of length 2e from 0 to 2 (= C(2e, e-1) - C(2e, e-2)); e_12 e_23 e_12 = e_12/4 for the antisymmetrizer on a 2-dimensional V (checked); Temperley-Lieb at loop value 2 ≅ End_{GL2}(V^{⊗n}) (Schur-Weyl for GL2). Mathlib has little algebraic-group representation theory; in char 0 this can be done with sl2 Lie algebra representations (Mathlib has sl2 triples and weight theory). Size M-L.

C.6 The arc group PGL2[[u]] and its cohomology (4796-4826, 4830-4926), independent of all topology:
 (a) SL2(k[u]/u^N) is generated by elementary matrices (local ring). S.
 (b) w_c = [[0,1],[cu,0]] conjugates 1 + a u^j E_12 to 1 + c a u^{j+1} E_21 and E_21 to (cu)^{-1} E_12; normalizes the Iwahori (checked). S.
 (c) Weight bookkeeping: the involution (t, q) ↦ (-t, q - t) composed with (t, q) ↦ (-t, q) generates (t, q) ↦ (t, q + jt). S.
 (d) A pro-unipotent affine group scheme with Hom(K, G_a) = 0 is trivial. M (Mathlib lacks affine group schemes in usable form; Hopf algebra version: a connected-filtered commutative Hopf algebra with no primitives is k).
 (e) Lemma 7.9: H^i(PGL2[[u]], k) = 0 for i = 1..4 (only these degrees are used: 2 in (7.5), 2-3 for (H^2 D)^J = 0, 3-4 in Lemma 8.2). In char 0 this is H^i(u·sl2[[u]], k)^{SL2} = 0 for i = 1..4, a graded Lie algebra cohomology statement; by Garland-Lepowsky H^n(u sl2[u]) = L(2n) in u-degree n(n+1)/2. A direct formalization would need Chevalley-Eilenberg cohomology of a graded pro-nilpotent Lie algebra and a Kostant-type argument (Laplacian or the paper's Grassmannian route). XL either way; a good candidate to state as an explicit hypothesis first.
 (f) Hochschild-Serre low-degree sequence for an extension of affine group schemes. L.
 (g) Takeuchi: commutative Hopf algebras are faithfully flat over Hopf subalgebras. M-L (Mathlib has Hopf algebras, not this).

C.7 Tannakian reconstruction (Deligne-Milne 2.11) and the split-extension corollary. Not in Mathlib. XL but independent and reusable; alternatively state as a hypothesis.

C.8 Bead supertrace computation (4406-4429): over A = k[eta]/eta^2, 2×2 graded matrices over A[X]/X^2 with differential [B, -], B = [[0, eta],[X, 0]]; the functional H_0(f) = str(B' f), H_1(f ⊗ g) = -str(f g') satisfies H ∘ d_tot = eta · str|_{X=0} on the cyclic bar complex in lengths 0, 1, 2. Finite, explicit, S-M. Done: `Lib/Algebra/BeadSupertrace.lean` (`length_zero`, `length_one`, `length_two` face identities; `hDtot_length_zero`, `hDtot_length_one`, `hDtot_length_two` assemble them as H∘d_tot = eta·str|0 (length 0) and = 0 (lengths 1, 2) by explicit parity case analysis; `straight_pairings` and `no_splitting_residue_pairing` record the residue-disk consequence). Still open: length ≥ 3 statement; the full cyclic-bar-complex assembly; and the geometric reading (no splitting of the moving-wire extension) used in the paper's proof.

C.9 Geometry of Q_d (4841-4865): nilpotent cone of gl_d is a normal complete intersection; RGamma(Q_d, O) = k. Algebraic geometry far beyond current Mathlib; XL. Avoidable in char 0 by C.6(e).

C.10 Combinatorial "track" lemma of Prop. 7.2 (4016-4114): on a planar surface with ribbon spine, cyclically reduced edge words of essential simple closed curves are primitive, not conjugate to their inverses, and determine the curve; plus the purely combinatorial statement about degree-zero cycles in C/A. The first part is combinatorial group theory in a free group (Mathlib has free groups; M). The second is a bespoke chain-complex argument (L).

C.11 Perf_gr(R) ≃ lim Perf_gr(R/I^n) for a graded polynomial ring with positively graded parameters (3651-3667). Commutative algebra of graded minimal complexes; M-L. Off the one-color path.

---

## (D) Gaps and concerns, ranked

### D.1 Potentially fatal if wrong, on the critical path

D.1.a Section 6 statements are not self-contained mathematical statements. Lemma 6.6 (3464-3467) is the hinge of the "change of cut", and its hypotheses are the denominator systems a, b, d, defined in prose (3431-3446) in terms of "external words", "the pin", "prescribed values", and group-theoretic conditions ("words that, in the knot group, belong up to conjugacy to the link or companion group"). The proof's core is delegated: "We can now use the descent argument in the proof of Theorem 5.A. Let us recall precisely what it needs." (3502-3503), and then lists two needs but uses a third ingredient without proof here: "the punctured-surface identities give a projective representation over an algebraic closure, by integrality of the determinant-one trace ring over the squared-trace ring and realization of the lifted character" (3503-3505). On a CLOSED surface (A = V(Sigma), Q) only paired sweeps P_g exist and their identities hold only "on support"; the passage from a point of the support (a prime of a symbol ring) to an honest representation of the punctured-surface free group is the crux and is not in this range. The blueprint needs a precise statement of that reconstruction (input: values p_g for all words g of a free group satisfying which identities exactly; output: a homomorphism to PGL2 of an algebraically closed field with tr·tr^{-1} = p_g). Note the squared trace determines tr(g)^2/det only; recovering a PGL2 representation from squared-trace data alone is a real theorem (sign ambiguities of traces), not a formality.

D.1.b Lemma 6.6, final step (3519-3524): "Every word in an a-test now has the same value as its representative in the free pair or at the outer match on B_H, or as its link or companion representative on Q ... Since the tests are joint over the indicated surfaces, the entire a-polynomial has the value of a d-denominator at this point." This requires that the a-denominators (Heegaard denominators of Theorem 5.A, defined at 2032 ff. using "external words") are EXACTLY polynomials in words whose images in the bar group are conjugate into the subgroups tested by d, with the same prescribed pin values. That is a compatibility between two definitions given 1400 lines apart in prose. I could not verify it from the range; it must be checked against Section 5.

D.1.c Theorem 6.8 composes a forward map, an inverted equivalence (Lemma 6.6), a handle interchange (6.3), and an augmentation (6.7), and asserts "All intermediate forward maps use the unit on the vacuum entry" (3775). For Theorem 1.2 the only thing that matters is that the class c_j (j parallel torus pairs in a polygon cap) maps to t^j ⊗ k_O (8163-8170). The proof of 6.8 never tracks a non-vacuum class explicitly; that tracking happens at 8160-8170 with the sentence "The vertical comparisons act away from the cap". This is plausible (the polygon caps are untouched by Section 6) but depends on every equivalence in 6.5/6.6 being a map of modules over the exterior (polygon/match) actions; 6.5 asserts "These are maps on the entire exterior face, so they preserve its balances" (3394-3395) without proof.

D.1.d Lemma 6.4 (3353-3375) rests on undefined-here notions "offset", "charge decomposition in Section 5.3", "orthogonality of the pants blocks", and on "the parallel-core reduction generates the separated category using parallel powers of the regular fiber with total signed class zero in each lift group" (3358-3360). The proof is seven sentences for a statement that the vertical model sees exactly the vacuum block of a closed-surface category after localization. Cannot be assessed without Theorem 5.B; treat as dependent on it in full.

D.1.e Gl2-foam arc algebra vs Brundan-Stroppel (see B.2 [51]). Prop. 7.2(1) at delta = 0 (the foundation of the whole heart) uses: the foam matching algebra with its q-grading IS the corner of K^m_m. The paper proves this by "Pairing with the basis disks reduces each structure coefficient to closed blue evaluations. By neck cutting, the value on a component of genus g with b dots is the Frobenius trace of (2X)^g X^b." (3994-3996). Sign-coherence of gl2 foams (the reason gl2 is used at all) means the structure constants could differ from Khovanov's by signs; an isomorphism exists by Ehrig-Stroppel-Tubbenhauer, not cited. Severity: serious rather than fatal (the conclusion needs only some graded isomorphism), but as written it is an assertion.

### D.2 Serious

D.2.a Coherence claims by "discreteness" (3584-3598, 4325-4329, 4625-4630). Repeated pattern: "the transformation space is discrete ... It suffices to check compatibility of the specified ordinary maps." This is valid when source arrow strings are in cohomological degree ≤ 0 and targets in degree 0, but each use also needs the Hom bounds at chain level for ALL strings of generators including placements on surfaces ("The same argument works on lists of placements. Indeed tensor products of the source Homs have h ≤ 0", 3588-3589), i.e. it needs Prop. 7.2-type bounds for surfaces BEFORE Section 7 (Lemma 6.7 cites only "the parallel-core and symmetric tensor calculations at the beginning of Section 4", which at 1893-1895 give h ≤ 0, q ≥ 0 for surfaces with boundary in char 0). For closed surfaces the bound is asserted by "persist under transverse arc cuts, then under circle cuts" (3606-3607). Acceptable as a sketch; a formalization needs these as explicit lemmas.

D.2.b The t-structure and its heart (Prop. 7.3, 4214-4222): infinite simple-minded collection, no citation, six sentences. Also the claim that the tensor product is exact on the heart in each variable (needed for Deligne-Milne) is in 4298-4299: "Duality and tensor product preserve the heart by their action on simple labels and exactness on finite extension towers." For the annulus this needs: the transverse product of two irreducible labels on the SAME axis is the pure label of the tensor product representation. That is "On parallel axes placement realizes their ordinary tensor product" (4221), which is part of Prop. 7.2's braided section. Fine, but in char p the tensor product of two simples is not semisimple and one needs "Pure labels belong to the heart" for arbitrary (non-simple) representations, which is proved via "Ordinary composition series of labels give triangles under the weight-zero realization" (4220-4221). OK in char 0.

D.2.c F:3.6 mismatch for the moving wire (B.1). The object "wire with weight u over A_s" must be produced as an object of B ⊗ A_s with free augmented fiber. The text (4356-4364) says "The formal color comparison with color zero places it in the constant annular category at each order." This uses a Morita equivalence from the proof of F:3.6 restricted to "empty ends or fixed ends belonging to the shorter list" (F2143-2144). Fine for a closed core. But Lemma 7.8 uses the same wire crossing a radial strand with fixed ends of color 0, over k[u]/(u^a) and over k((u)); the fixed ends belong to the shorter list {0}, so it is covered, but nothing in F states the compatibility of this Artin-order comparison with the passage isomorphisms of F:3.2 at the level needed ("Any identity holding after inversion also holds before inversion after multiplication by a further power of u", 4781-4782, presupposes u-torsion-freeness of the relevant Hom modules over k[[u]], which is true for free fibers of heart objects but is applied to morphisms in the radial category).

D.2.d Prop. 7.7, P^1-bundle argument (4673-4717), is carried out on classifying stacks of pro-algebraic groups with coefficients in Ind(D^b Rep) objects D, D_T that are unbounded above. "The inputs are bounded below, so one can compute flag pushforward on the projective line after passing to the point atlas" (4683-4684) and "By relative duality there is a map C -> p^*D ⊗ L^{-2} ⊗ det<2,2>[1]" (4709-4712). The logic is sound (I checked: omega = L^{-2} ⊗ det; Rp_*(p^*D ⊗ omega[1]) = D; Rp_*(p^*D ⊗ omega ⊗ L) = 0; O and O(-1) generate). The use of IndCoh-type completions vs QCoh(BG) is handled only by the remark at 4345-4353. Formalization cost is very high; mathematically I found no error.

D.2.e Sign/shift sensitivity in Prop. 7.7 (4734-4737): "Its unshifted Hom would need (delta, q) = (2, 1), hence h = 1, excluded by Lemma 7.5." If the internal shift convention were reversed, the needed degree would be (delta, q) = (2, 3), h = -1, which Lemma 7.5 does NOT exclude, and the argument would fail. I checked the convention against F's crossing shifts (F: nonoriented smoothing has shift (-1, 1) at a positive crossing; the table at 4586-4587 and (7.1) are internally consistent under "an object with shift Q sits in q = Q"), and it comes out as the paper says. Still a place where one sign error kills the proof of 7.7.

D.2.f Prop. 7.7 (4690-4691): "Its quantum shift is +1, since the adjunction unit creates an unknot by an undotted disk of degree -1 before the shift (Theorem F:1.1)". F:1.1(2) gives right adjoint z-bar{-d}, left adjoint z-bar{d}, d = (|p| - |p'|)/2. For the band with ends (2 points, empty) d = ±1 depending on direction; the sign convention for {j} vs "shift +1" is not pinned in the range. The conclusion j i X = X ⊕ X<2,2> (rather than X ⊕ X<-2,-2>) depends on it, and (7.3), hence the sign of the whole delta ≥ 2 estimate, depends on that. Consistency evidence: with <2,2> the cofiber C starts in delta = 1 and its line matches the lowest-weight vector of the dot class in H^2_delta D (an Ad at q = 2), which is independently visible in HH_0(k[X]/X^2). So the sign is right if Theorem 7.1 is right; but as a proof step it leans on an unverified convention.

D.2.g Lemma 6.7's cap transformation (3613-3620) is a lax structure: "A local system on a presented three-dimensional cap gives a transformation from its vertical cap module to the tensor product of the evaluations at the boundary inputs". Theorem 6.8 then applies it to both pieces adjacent to Sigma_K and contracts "by co-Yoneda" (3759-3763). For this the transformations must be compatible with the coend over V(Sigma_K), a closed surface, where j_U is not fully faithful and Lemma 6.2 does not apply; the text relies on "The bounds on Homs of placed core generators persist under transverse arc cuts, then under circle cuts" (3606-3607). Sketch-level.

D.2.h Lemma 7.4 upper bound (4447-4461): the list of weight-two chains ("one generator per marked arc ... a dotted letter for each such mark and a term for each oriented matching flip paired with its reverse ... Length two has one term per oriented flip") and the neck-cutting relation "with unit coefficients by the alternating dot convention" are asserted. Count check for e = 1: Hom_{GL2}(V ⊗ V^vee, Ad^*) = 1 = HH_1(k[X]/X^2)_{weight 2} (the class 1 ⊗ X), consistent. For e ≥ 2 I did not verify the cocenter spanning argument. Also "Flip an inner marked arc with its immediate parent" needs the alternating orientation; signs again.

### D.3 Minor

- 3147: Lemma 6.1 statement mixes three unrelated assertions; the third paragraph (3154-3160) has hypotheses phrased as "Suppose the restriction of xi to the overlap comes from a lattice class" with no quantifier structure. Off-path.
- 3165-3167: "Every test polynomial of bidegree zero in the Laurent coefficients therefore reduces to a polynomial in the p_{g,i}" is right only because coefficients are restricted to "the constant coefficient ring in bidegree (0, 0)" (3137-3138); otherwise (z_i - z_j)^j times the j-th coefficient has bidegree zero. Consistent, but F:5.3's individual test says only "bidegree-zero polynomials in the Laurent coefficients" (F3136-3137).
- 3211: "If every component of U has boundary, j_U is fully faithful": the essential image is not characterized (it is the "all disk windings zero" part). Fine.
- 3488-3490: "there are nine words v_i in the free pair for which det(p_{v_i v_j} - 1) ≠ 0 at the pin": needs the pinned representation of the free pair to act irreducibly on sl2 (true for Zariski-dense image, char ≠ 2); density is an input from Section 3. Verified numerically for a random pair with words 1, a, b, ab, ba, a^2, b^2, a^2b, ab^2.
- 3494-3498: mixed-characteristic paragraph. Off-path.
- 3859: "Let k be an algebraically closed field of odd characteristic l or characteristic zero over which the signed disk operations and their integral comparisons are defined": by F 2.5 this excludes an unspecified finite set of primes (divisors of b_0). Theorem 7.1's sentence "The exclusions on l are independent of tensor power" (3900-3901) is the only acknowledgment. Off-path.
- 3866-3871: restriction to even internal shifts and the claim "Cohomological signs in delta then agree with the original signs in h" (since q even). The odd-shift extension (3902-3906) is argued in four sentences.
- 3977-3981: "between matchings a, b at 2m feet, the parity is m - c ... so telescopes on Hochschild chains" (evenness of annular weights): terse; matches F:2.2 (degree m - c + 2·dots).
- 4000-4001: "a string of reduced arrows travels strictly forward and cannot close up" is the whole proof that HH of the exceptional collection is k^n. Standard.
- 4025-4029: "an essential simple closed curve in F separates two nonempty sets of boundary circles and has nonzero primitive homology class" uses that F is planar (stated: spheres with 2-4 holes). Fine.
- 4059-4114 ("Propagation of the matching along a track"): I followed the cancellation argument and found no error, but it is long, informal, and uses a schematic figure that did not survive pdftotext (4099-4102). One unproved claim: "The face also survives modulo A" is justified, and "at most one restorative flip is planar, and its undotted generator is unique" is asserted.
- 4187-4194: "For SL2 a tensor subquotient U/Z embeds, after tensoring with det Z, in wedge^{1+dim Z} U by exterior multiplication." Char p only.
- 4304-4314: U "is pro-unipotent ... O(U) has nonnegative even weights and O(U)_0 = k": the argument is three sentences; needs Ext^1_H between unshifted labels = Ext^1_{GL2} ("Within a fixed shift every extension is classical by the weight-zero derived Hom calculation"), i.e. Prop. 7.2(2) plus the BBD Ext^1 comparison.
- 4365-4370: determinant of nu^g: "The first nonzero positive coefficient of this ratio, if one existed, would be an additive character of Pi": correct (lowest-order coefficient of a multiplicative character 1 + a_j u^j + ... is additive).
- 4372-4374: "The formal positive kernel is the same for SL2 and PGL2, by étaleness of the central isogeny in odd characteristic." Fine.
- 4429: "Thus a total cycle has length-zero supertrace divisible by eta": follows from H ∘ d = eta·str (so eta·str(c) = 0 for cycles c, and Ann(eta) = eta·A). The word "nullhomotopy" is loose; conclusion correct.
- 4566: H^3(Z^2, k^×) = 0: correct (Z^2 has cohomological dimension 2).
- 4609-4614: e_12 e_23 e_12 = e_12/4 (checked exactly); "Thus a d' = 1/4 and a = d' = 1/2" uses a + d' = 1. Correct.
- 4748-4750: sigma is asserted to be an automorphism of I: "the underlying associative tensor fiber is the same in these descriptions, and the kernel of the action on shifts of the unit is I in both". Needs Prop. 7.7 for both placements and Lemma 7.6's common tensor structure in degree d = 0. Fine.
- 4803-4806: "every projective matrix there has a determinant-one representative because the ring is local, k is algebraically closed, and 2 is invertible": correct (units of k[u]/u^N have square roots).
- 4816-4821: "It normally generates a dense subgroup in J": the kernel of the J-action on a rational representation is a closed normal subgroup; fine.
- 4821-4826: Hochschild-Serre "applies to these affine group schemes by fpqc descent along the point atlas of BJ": sketch.
- 4847-4850: normality of the nilpotent cone "since its codimension is d by Jordan form ... Serre's criterion": standard, valid in all characteristics for gl_d.
- 4861-4865: R^i f_*O = 0 by formal functions: correct provided scheme-theoretic fibers are reduced P^1 or points, which the text asserts ("the fiber over (T, v_1, v_2) is the scheme of lines in ker T").
- 4898-4909: weight-by-weight comparison of P_+ and SL2[[u]] cochains: fine.
- 4923-4926: "RGamma(J, D) computes the annular endomorphisms of the unit by adjunction. This complex is k": uses End(1) = k as a complex ("Cutting the empty solid torus at zero feet", 4342) and the agreement of rational cochains with Ind-category Homs on bounded-below objects (4345-4353).
- Undefined in range (defined earlier, needed for any formal statement): "pin", "external word", "primary color/weight", "separated system", "lattice", "affine ray", "rooted/unrooted sewing", "sign invariants", "leg tests", "cuff tests", "joint tests", "slots", "matches", "seams", "offset", "charge", "width-zero", "last-ball operation beta".

### D.4 Sanity checks performed (all pass)

Script `/tmp/spc4/scratch-B/check.py` (pure Python, exact fractions):
1. p_g - 1 = tr Ad(g) and p_{gh} - 1 = tr(Ad g Ad h) for random g, h in GL2(Q): both differences 0.
2. Belt identities: for det-1 v with lower-left entry c and trace t, p(v alpha) - p(v) = 2tc + c^2 and p(v alpha^{-1}) - p(v) = -2tc + c^2: verified; hence c = 0 in char ≠ 2 (line 3508-3512).
3. Nine words 1, a, b, ab, ba, a^2, b^2, a^2b, ab^2 for a random integer pair have nonzero 9×9 Gram determinant det(p_{v_i v_j} - 1) (line 3488-3490).
4. w_c (1 + x E_12) w_c^{-1} = 1 + c u x E_21 and w_c E_21 w_c^{-1} = (cu)^{-1} E_12 (lines 4788-4798).
5. e_12 e_23 e_12 = e_12/4 for e = (1 - flip)/2 on a 2-dimensional space (line 4609).
6. Euler characteristic of the adjacent-pair complex is m + 1 = dim Sym^m V for m = 1..8 (line 4142-4153).
By hand:
7. Table at 4585-4587: all six entries satisfy Q = q_* + (d - n)/2; (7.1) gives H, L weights (1, 0), (-1, 0) and det weight (0, 0) in both placements; (7.4) is the induced involution (t, q) ↦ (-t, q - t); its composite with the Weyl reflection is (t, q) ↦ (t, q + t).
8. Degree bookkeeping: u, z, eta of bidegree (2, -2) have delta = 0, q = -2; consistent between 3634, 3879-3882, 4406 and F (|z_i| = (2, -2)).
9. HH_*(k[X]/X^2) vs Ext_{J^g}(V, V): described in headline 2. In particular H^1(J, Ad)_{q=2} = Hom_{PGL2}(Ad, (u·sl2)^*) = k matches the Hochschild class 1 ⊗ X at (h, q) = (-1, 2), and the dot X at (0, 2) is the first class of D_+ (delta = 2), consistent with "cofib(1 -> D) in delta ≥ 2" and with 4731-4733.
10. Lemma 7.4 for e = 1: one ballot path of length 2 from 0 to 2; dim Hom_{GL2}(V ⊗ V^vee, Ad^*) = 1. Consistent.
11. Relative canonical bundle of P(V) (quotient lines L, sub H = det ⊗ L^{-1}): T = Hom(H, L) = L^2 ⊗ det^{-1}, omega = L^{-2} ⊗ det; Rp_*L = V; Rp_*(L^2 ⊗ det^{-1}) = Sym^2 V ⊗ det^{-1} = Ad (char ≠ 2). Matches 4709, 4705, 4723-4724.
12. Lemma 7.9 in char 0 agrees with Garland-Lepowsky (H^n(u·sl2[u]) = L(2n), invariants only for n = 0).
13. Deligne-Milne 2.11 hypotheses are each addressed (rigid, abelian, End(1) = k, exact, faithful, tensor, symmetric).

---

## (E) Dependency edges

```
Lemma 6.1 <- Prop 5.4, Prop 5.3, F:4.4, F:Sec5.3, F:3.7
Def V(U), j_U <- F:1.1(1), [45]
Lemma 6.2 <- Def V(U), F:1.1(2), F:1.1(3), [45]
Compression caps <- Lemma 6.2, F:1.1(4), F:1.2
Lemma 6.3 <- Compression caps, F:reassociation(Sec 1.3)
Word values <- Lemma 6.2, Lemma 6.3, F:4.4, Sec 5.1
Change of coefficients <- Word values, F:3.6 (off-path)
Lemma 6.4 <- Lemma 6.2, Thm 5.B / Sec 5.3 charge decomposition, Prop 5.1, Sec 4 (Lemma 4.1 context)
Prop 6.5 <- Lemma 6.2, Lemma 6.3, Lemma 6.4, Word values, Prop 5.4, Lemma 6.1(i)
Lemma 6.6 <- Word values, F:5.1, F:4.4, F:5.3 (fraction formula), Thm 5.A (descent argument in its proof; [44]), Prop 3.4, Sec 3 (pin, Zariski density), Lemma 6.3
Lemma 6.7 <- Sec 4 ((0,0) calculus, Rep PGL2), Lemma 6.2, F:3.6 (collision part only), F:1.1
Thm 6.8 <- Prop 6.5, Lemma 6.6, Lemma 6.3, Lemma 6.7, Lemma 6.1, F:6.8 (beta clause only)
Def relative bound / strict <- (none)
Prop 7.2 <- Sec 4, F:1.1, F:2.2, F:4.1, F:4.2, [51 (6.7)-(6.8), Cor 5.4], [43]
Prop 7.3 <- Prop 7.2, F:1.1(2), [48] (template), simple-minded collection theorem (uncited)
Fiber functor / Tannaka (Pi = GL2 ⋉ U) <- Prop 7.2, Prop 7.3, [54]
Derived realization (L, R, D, D_+ in delta>=2, H^1(Pi,k)=0) <- Prop 7.3, Fiber functor, stable hull universal property (uncited)
Moving wire (nu^g, nu) <- Derived realization, Fiber functor, F:3.6 (proof), F:3.1, F Sec 3.1
Artin realization <- Derived realization, Moving wire
Lemma 7.4 <- Moving wire, Prop 7.2, F:3.1, [43]
Lemma 7.5 <- F:4.1, F:4.2, F:2.2, Prop 7.2 (degree formula)
Radial fiber / table / (7.1) <- Lemma 7.5, F:4.1
Lemma 7.6 <- Radial fiber, Prop 7.2, Sec 4, Lemma 7.5
Prop 7.7 <- Lemma 7.6, Lemma 7.5, Lemma 7.4, Derived realization, F:1.1(2), [55]
sigma, (7.4) <- Prop 7.7, Lemma 7.6
Lemma 7.8 <- sigma, Moving wire, Artin realization, F:3.2, Prop 7.7
Surjectivity of nu <- Lemma 7.8, [56]
Lemma 7.9 <- [43] (H^{>0}(SL2,k)=0), algebraic geometry of Q_d (self-contained)
Kernel / (7.5) <- Lemma 7.8, Surjectivity of nu, Derived realization (H^1(P,k)=0), Hochschild-Serre
Thm 7.1 <- Fiber functor, Derived realization, Moving wire, Lemma 7.4, Prop 7.7, Lemma 7.8, Surjectivity, Kernel, Lemma 7.9
Downstream (outside range): Prop 8.1 <- Thm 7.1; Lemma 8.2 <- Thm 7.1, Lemma 7.9, Prop 7.2; Cor 8.4 <- Thm 6.8; Thm 1.2 proof <- Thm 6.8, Prop 5.4, Thm 10.6, Thm 13.1
```

## Critical-path summary for the range (one color, char 0)

ON: Lemma 6.1(i); Def V(U); Lemmas 6.2, 6.3; Word values; Lemma 6.4; Prop 6.5; Lemma 6.6; Lemma 6.7 (one-color disk, surfaces and caps, sweep scalar); Thm 6.8 (existence, vacuum-preserving); relative bound/strict definitions; Prop 7.2 (char-0 parts: annulus, surface track argument, (1)-(3) on powers and summands); Prop 7.3; all of 7.2-7.5 including Lemmas 7.4-7.9 and Prop 7.7; Thm 7.1(a),(b).
OFF (multi-color / residue characteristic / [M]): Lemma 6.1(ii)-(iii); "Change of coefficients"; Lemma 6.7 "collision end" and "separated lattice" (with the caveat about first-order shift, headline 5); all "valuation ring", "good reduction", "mixed characteristic" clauses; Thm 6.8's commutation clauses with r, collisions, partial, beta; Prop 7.2 "From powers to pure labels" and tilting material; Thm 7.1(c) odd shifts (possibly used for signs later; check with Section 8+ reader); positive-characteristic half of Lemma 7.9.
STILL NEEDED despite "one color": a second, formal color of weight u (F Section 3 at Artin orders and over k((u))) for the moving wire, Lemma 7.4 and Lemma 7.8.

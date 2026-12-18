# Notes C: Sections 8, 9, 10 (lines 4930-6700)

Source: `/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt`. Companion [F]: `/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt`.
All line numbers refer to the main text file unless prefixed "F-line".

Conventions used below. "CP" = on the critical path to Theorem 1.2 (one color, characteristic zero). "OFF" = serves only several colors / residue characteristic / horizontal classes for [M]. Sizes S/M/L/XL as in the brief.

## 0. Headline: what the first injection (Theorem 10.6, first paragraph) actually uses

Statement on CP (lines 6380-6383): N and N_f have cohomology in delta >= 0; in one color there is an injection A_f -> H^0_delta(N_f) at bar length zero sending 1 to the vacuum and powers of a polygon squared trace to parallel torus-pair insertions; the image lies in the positive seam-volume sector (all u_j = +1).

Proof skeleton (lines 6395-6453 and 6498-6523) and exact inputs:

1. Presentation N = P (x)_{E_m} (Q_H (x)_B R_c) (line 6401, "The cleaved description gives"). P = product of polygon vacuum algebras, E_m = tensor of the 11 match torus-band vacuum algebras, Q_H = handle module L03 (x) L12 (x) L45 at exterior vacuum, R_c = cable-space vacuum algebra. This is NOT proved in Section 10. Section 6.6 (lines 3737-3741) defines N by "the original cable, polygon and match pairings on the localized vacuum categories", i.e. coends over match categories. Passing to a tensor over the vacuum endomorphism algebras E_m needs the vacuum sewing results of Part II (Thm 5.A/5.B, Prop 5.4, Thm 6.8). Whoever reads Sections 5-6 must confirm this exact formula; Section 10 gives no pointer.
2. Lemma F:5.3 (fractions), lines 6060, 6420: localized modules are computed by ordinary fractions on cohomology. See mismatch report in B.1: F:5.3 as stated does not cover first-jet inversion.
3. Corollary 8.4 (<- Prop 8.3, graph estimate (8.2), Lemma 8.2 degree >= 2, Prop 8.1, Thm 7.1, Lemma 6.7, Thm 6.8): Q_H has an exhaustive double filtration with classical term S_H and pieces (p,n), p>0, of relative bound n-p >= 1 over S_H; match jets act through S_H.
4. Theorem 8.5(1) (<- graph estimate on the annulus, Thm 7.1 formal-family clause): J_i -> E_i is an E_2 map, H^0 E_i = J_i, cofib(J_i -> E_i) has relative bound one, E_i has bound zero. Used for C_m = cofib(J_m -> E_m) (bound one), for P (bound zero) and cofib(J_pol -> P) (bound one), and for "both sets of jet actions on a polygon factor through its single jet ring" (lines 6405-6416).
5. Proposition 9.3 via Lemma 10.5 first sentence (<- Lemma 9.1 <- Prop 7.2, 7.3; Thm 8.5(1); Prop 8.1, 8.3; F self-gluing formula): R_c and cofib(J_c -> R_c) have relative bound zero over J_c.
6. Lemma 10.1 (<- Prop 3.2, eqs (3.6)-(3.7), Fricke identity, Koszul/jet-scheme commutative algebra): A = J_pol (x)^L_{J_m} (S_H (x)_B J_c) is discrete, a domain.
7. Bar bookkeeping (lines 6424-6453): normalized relative bar over J_m; length-s word P_A (x)_A C_{m,A}^{(x) s} (x)_A R_{c,A} has bound s (s+1 on positive handle pieces); shift [s]; so each layer is in delta >= 0; skeleton maps injective on H^0; A_f -> H^0(V_{0,f}) injective because cofib(J_c -> R_c) has bound zero.
8. Positive sector (lines 6367-6379, 6498-6523): needs definition (10.1) of u_j, the identity b_i^2 = prod t_e (unnumbered calculation, lines 6281-6313, which uses Section 4 oriented traces and [F] Section 1.5 lift decomposition), and a pointwise trace computation on handles and cable. This IS on CP, because Theorem 13.1 (line 8134-8135) only proves injectivity on H^0 N_f^+.

NOT used for the injection: Sections 8.2-8.3 (translation, eq (8.1)); all "intertwines translation" clauses; Lemma 8.2's H^1(P_i,M_i)=0 and weight positivity; Thm 8.5(1) exterior-algebra and derivative clauses; Definition 10.2; Lemma 10.3; Lemma 10.4; Lemma 10.5 ring presentation; the second paragraph of Thm 10.6 (goodness, profiles v_i); Lemmas 10.7, 10.8; everything about B = k[r] and good odd characteristic. Note the injection itself does not need Thm 8.5(2),(3); those enter CP later, in Section 13 (lines 8016-8027), which is why the localization f (t_1 inverted) is present at all.

## A. Item-by-item

### Section 8 intro and 8.1 conventions (4930-4970)
- Standing conventions: k characteristic zero or good odd characteristic; odd characteristic only with one color; m = 1, B = k (one color) or m colors, B = k[r], (h,q)(r) = (-2,2). G = PGL_{2,k}; P_i(A) = G(A[[u]]), P = prod P_i, jet quotients P_{<=d}. delta = h+q is cohomological degree, q/2 is internal weight; "The signs in the arc-algebra resolutions still use h" (4960). B (calligraphic) = perfect category on transverse disk, balanced sector, even quantum shifts. P (calligraphic) = D^b(Rep^fd_gr P) (x)_k B.
- CP: yes (m=1, B=k). Several-color part OFF.

### Proposition 8.1 (4971-5025)
- Statement: exact realization L : D^b(Rep^fd_gr P) (x) B -> (disk category) compatible with oriented transverse disk placements, fiber rotation, reflection with both radial adjunctions; constant-system evaluation restricted along L is the graded fiber functor with G acting by constant arcs; exterior tensor of one-color realizations.
- Deps: Thm 7.1 (one color, alg. closed field); Lemma 6.7 (constant-system evaluation); Lemma 7.9 implicitly; "stable-hull extension for exact categories ... as in Section 7" (uncited); Kunneth for rational cochains; "bar estimate for parallel words" (h upper bound).
- CP: one-color content is CP (it is Thm 7.1 plus descent from the algebraic closure to k). The separated-lattice paragraph (4995-5000) and Kunneth (5001-5005) are OFF. The descent paragraph (4982-4994) can probably be avoided for Thm 1.2 by taking k algebraically closed (the proof of Thm 1.2 says "extending scalars as needed", line 8156); the paper does not say so.
- Size: XL (infinity-categorical coherence of placements; depends on Thm 7.1).
- Proof sketch: one color = Thm 7.1. Descent: split simples over perfect fields, coend of matrix coefficients commutes with finite separable extension. Lattice: juxtaposition is an equivalence mod r, cone has r invertible and is bounded above in h, r has h = -2, so cone is zero. Coherence: test on heart objects, where mapping spaces are discrete (no negative Homs), faithfulness of constant-frame evaluation identifies composites; extend by stable hull.

### Coefficient object D, D_+ (5026-5033)
- D = L^R(1) in Ind, D_+ = cofib(1 -> D), projection formula L^R L(T) = D (x) T for dualizable T; cofiber of the Hom comparison on (X,Y) is hom(X, D_+ (x) Y). M_i = H^2_delta(D_{i,+}).
- CP: yes.

### Lemma 8.2 (5034-5073)
- Statement: D = ((x)_i D_i) (x)_k B. H^*(D_+) vanishes below degree 2, has strictly positive internal weights, is extended from k; M = H^2(D_+) = (+)_i M_i (x) B; only P_i acts on M_i; M_i^{P_i} = 0 and H^1(P_i, M_i) = 0 in all weights.
- Deps: Prop 8.1, Thm 7.1 (cofib in delta >= 2 and (H^2 D)^J = 0), Lemma 7.9 (H^4(P,k)=0), Prop 7.2 (weight-zero bars).
- CP: degree >= 2 and M^P = 0 are CP (feed (8.2) and Thm 8.5(3) full boundary). H^1(P_i,M_i)=0 is used only in Lemma 10.7 (OFF). Positivity of weights is used in Lemma 10.8 and horizontal estimates (OFF); line 5377 mentions it inside the degree estimate but the bound (8.2) does not need it.
- Size: M given Thm 7.1 and a rational-cohomology library; otherwise L.
- Sketch: hypercohomology spectral sequence E_2^{a,b} = H^a(P, H^b D_+). At (1,2) no incoming differentials, outgoing targets have b < 2, so H^1(P,M) injects in H^3(P,D_+); triangle with H^3(P,D) = H^3 End(vacuum) = 0 and H^4(P,k) = 0. I checked the index bookkeeping: correct. Weights: lowest nonpositive weight vector would give a constant-group simple W with hom(W, D_+) nonzero in nonpositive weight, contradicting the weight-zero identification.

### Section 8.2, infinitesimal translation (5074-5096). OFF.
- R = k[eta]/eta^2, (h,q)(eta) = (2,-2). Translation W -> W_eta, class t_W in H^{1,2}_{delta,q} Hom(W,W). Claims t_{V_2} != 0 and t_W != 0 for simple W nontrivial on SL_2 (char 0).
- Deps: Thm 7.1 (annular category all windings, formal weight u), Lemma 6.7.
- Size: L. Unnumbered; statement is embedded in prose.

### Section 8.3, translation on the arc group (5097-5154), eq (8.1). OFF (char 0 only, serves [M]).
- Result (unnumbered): intrinsic first-order shift on L is pullback along tau(g)(u) = g(u+eta). On H^j D_+ the comparison is 1 + eta d_coeff with [Y_l, d_coeff] = l Y_{l-1}, [Y_0, d_coeff] = 0 (8.1).
- Deps: Thm 7.1, Lemma 6.7, Section 8.2, neutral Tannaka duality with grading torus, over the base R (uncited), "formal-family argument in Section 7".
- Sketch: Tannaka gives graded endomorphism alpha of P_R reducing to identity; on Lie algebra alpha(u^l Y) = u^l Y + c_l eta u^{l-1} Y; bracket gives c_{i+j} = c_i + c_j (I verified); uniqueness via crossed homomorphisms; c_1 = 1 from V_2.
- Size: L/XL.

### Square-zero extension Q and Proposition 8.3 (5155-5249)
- Q = 1 (+) (+)_{j>=2} H^j(D_+)[-j], unit index (0,0), H^j piece index (1,j).
- Statement: vertical vacuum complexes for surfaces with boundary, product caps and pastings carry an exhaustive increasing filtration by p >= 0 (number of occurrences of D_+); its associated graded has an exhaustive increasing filtration by n >= 0 (total coefficient degree). Level p=0 is the classical symmetric disk category; the double graded is the perfect hull of free Q-modules on classical objects; prescribed constant-system evaluation uses the augmentation Q -> 1. Compatible with collar actions, radial duality, and (char 0) first-order translation.
- Deps: Lemma 6.7 (assembly by transverse disks), Prop 8.1, Lemma 8.2, t-structure orthogonality, stable hull, excision.
- CP: yes (translation clause OFF).
- Size: XL. This is the main structural input of Section 8 and is entirely infinity-operadic.
- Sketch: the arrow L: P -> B gives a filtered disk algebra (F_0 = hom_P, F_p = hom_B(L,L) for p >= 1) via the lax symmetric monoidal functor Arr -> Fil; gr_1 on a disk is hom(X, D_+ (x) Y), gr_{>=2} = 0 on a single disk, so two marks on one disk multiply to zero. Second filtration: replace D_+ along a mark by tau_{<=n} D_+; coherence by contractibility of lifts on heart inputs. Sew by excision; gr and colim commute with relative tensors.

### Section 8.5 unnumbered constructions (5250-5387). All CP.
- Caps and boundary actions (5257-5273): T_Z = tensoring of a rigid symmetric category with the homotopy type Z; cap presheaf y -> hom(y,1); relative Hom formula for pasting.
- Universal property of free modules (5275-5287): exact symmetric functors out of Perf(Free_N) = pair (F on T, algebra map F(N) -> 1).
- Classical graph category (5289-5329): for H = P_{<=d}, L_Z = [H^Edges / H^Vertices]; (P_k)_Z -> Perf(L_Z) is fully faithful; classical vacuum = RGamma(L_Z, O). "This avoids any perfect-stack hypothesis (cf. [57])".
- Transport of coefficients (5333-5349): on the double graded replace O by colim^{CAlg}_{z in Z} Q_z.
- Attaching a handle to an evaluated surface (5351-5364): parameter scheme = isomorphism torsor, a copy of P_{<=d}; squared-trace insertion = character of V (x) V^dual; immersed loops permute factors.
- Degree estimate, eq (8.2) (5366-5387): at indices (p,n) with total normalized bar length b': n >= 2p, b' <= p, delta = n - b' >= n - p; bound survives derived tensor with any ordinary S-module on an affine chart.
- Size: classical graph category L; rest XL.

### Corollary 8.4 (5388-5405)
- Statement: for L03 (x) L12 (x) L45 at the exterior vacuum: classical term = arc ring S_H of two framed holonomies and the free-pair character variety on the irreducible chart; on the (p,n) term boundary squared traces and jets act through S_H; derived tensor with any ordinary S_H-module leaves the term in delta >= n-p; so p>0 terms have relative bound >= 1. Translation compatible (char 0).
- Deps: Thm 6.8 (definition of L03, L12, L45), Prop 8.3, (8.2), forward reference to proof of Thm 8.5 for trace coordinates.
- CP: yes. Used at 6417-6423.
- Size: M on top of 8.3/8.5-graph; otherwise XL.

### Section 8.6 preliminaries (5406-5453)
- Definitions: bound d over A; strict extension (cofiber bound one on both sides); E (x)_C S for C -> E a map of E_2-algebras and C acting centrally on S, as two-sided bar in associative algebras [58]. E_i, C_i, S, R_U. t(g(u)) = tr(g)^2/det(g) = sum t_l u^l. J_i = B (x)_{k_0} (J_{i,1} (x) ... (x) J_{i,m}), J_{i,j} = k_0(t_0)[t_1, t_2, ...]. Joint localization: invert polynomials in ordinary traces nonzero at the prescribed polygon tuple.
- CP: yes.

### Theorem 8.5 (Handle pages) (5454-5721)
- (1) J_i -> C_i -> E_i strict, H^0 E_i = J_i. After ordering eigenlines C_i = rational cochains of the positive-order arc torus with trivial coefficients. Moving the wire gives the t_l. In char 0 H(C_i) is exterior over J_i on classes of degree one, weight l >= 1. J_i -> E_i is the canonical degree-zero E_2 map at any primitive axis. Weight-zero parallel labels are retracts of sums of unshifted balanced core powers on the localized band. Derivation d t_l = (l+1) t_{l+1}.
- (2) Classical S of either page (pants, punctured torus) is finite etale faithfully flat over the jointly localized ring of three squared-trace jets. Pants: S -> R_U strict. Punctured torus: R_U has bound zero and cofib(S -> R_U) bound one over the joint jet ring.
- (3) Pants, I a set of cuffs, extra primitive axis independent of the fiber: S* = C*_I (x)_{J_I} S -> S# = E_I (x)_{C_I} S -> R_U. S -> S*, S -> S#, S* -> S# strict; S# -> R_U strict if I is proper; for I = all cuffs strict after inverting t_1 on one cuff per color.
- Deps: Prop 8.3, (8.2), Lemma 8.2 (M^P = 0), Thm 7.1 (formal family), Prop 8.1 (fiber rotation, reversal), Lemma F:5.3 (punctured torus localization), [58], Poincare-Lefschetz duality with local coefficients, classification of closed subgroups of PGL_2, Levi conjugacy in char 0, graded Tannaka duality (for -I).
- CP: (1) strictness, H^0, E_2 map, wire = t_l, retract clause (used at 7172 in Section 11): CP. Exterior description is used only to name gauge classes; derivative clause OFF. (2) pants: CP (Section 13). (2) punctured torus: I found no later citation of it by name; it does not enter Theorem 10.6 (bar 45 enters through the graph chart of Cor 8.4, not through R_U of a punctured torus). The lead should check Sections 5-6 and 13 for an implicit use; otherwise it is dead weight for Thm 1.2. (3): CP in full. Section 13 lines 8016-8027 use the proper-subset case (F' -> R_3^b), the S* -> S# -> R_A chain at seam A with all three cuffs, and the full-boundary case with first jets inverted at the three H pants. So the SL_2(Z) argument, the density argument (char 0 branch only), and M^P = 0 are all CP. Odd-characteristic density branch (5625-5637) OFF.
- Size: XL overall. Separable pieces: classical charts (M), reduction-to-degree-one bar lemma (M), SL_2(Z) lemma (S), density lemma (L), relative homology step (M).
- Proof sketch: classical charts by Fricke coordinates; relative bounds from (8.2) on affine charts and from torus-weight decomposition on the annulus; E_2 map by connective truncation; wire coefficient by translating over k[v]/v^s; strictness composes (bar-shift argument); S# -> R_U reduces to the (1,2) piece = inclusion of cuff chains into pants chains with coefficients in M; kernel is H_2(U, dU; N) = N^{pi_1 U}; zero for proper I by duality, zero for full I because the two holonomies are Zariski dense in every jet group once t_1 is a unit and M^P = 0. S* -> S#: SL_2(Z) acts on V_L = H^1(L (x) E_i); shears T_x satisfy (T_x - 1)^2 = 0; -I acts by -1 on gauge classes; the (-1)-eigenspace is Std (x) multiplicity, so gauge modules for independent axes meet in zero.

### Section 9 opening: collar-placement resolution (5734-5761). CP.
- F a sphere with 2, 3, 4 boundary components; D its lifted link category on F x I; L = tensor of winding-zero annular categories of selected collars; U = direct sum of blocks (Prop 7.3); f : U -> D placement, r its right adjoint; counit resolution with terms f (rf)^n r; d = cofib(1_U -> rf); skeletal quotients f d^n r [n].

### Lemma 9.1 (5762-5795)
- Statement: for u (regular L-module to a block) and v (a block back to L) from the retractions of Prop 7.3 and B a block entry of d: v B u (z) = z (x) W with W built by extensions, retracts, filtered colimits from simple tuples shifted to delta >= 1. For entries of rf: delta >= 0. For entries of r T f with T induced by a diffeomorphism permuting collars: v B u(z) = Phi(z) (x) W, bound zero.
- Deps: Prop 7.2 (Hom bounds), Prop 7.3 (blocks, retractions, cofiber delta >= 1).
- CP: yes (used in 9.2, 9.3, Lemma 11.2 line 6848, line 7790).
- Size: L (given 7.2, 7.3 and an enriched Yoneda bar in stable categories).

### Proposition 9.2 (5796-5839)
- Statement: for continuous compact-preserving L-module functors i: D -> P, j: D -> Q, the sewing complex int^{z in D^c} hom_P(x, iz) (x) hom_Q(jz, y) is a presheaf on Q^{c,op} (x)_{L^c} P^c with an increasing filtration (counit resolution) whose layers are built by retracts, extensions, filtered colimits from representables at images of pure labels, shifted up by nonnegative amounts in delta; the filtration keeps the endomorphism action on the test pair.
- Deps: Lemma 9.1, Prop 7.3, co-Yoneda.
- CP: yes, but its consumer is Section 11 (Lemma 11.2, line 6849), not Theorem 10.6.
- Size: L.

### Proposition 9.3 (cable space) (5840-6010)
- Statement: R_cab = End(vacuum) on the mapping torus of the half-turn on pants, with two boundary-torus actions. H(R_cab) = 0 in h > 0. After localizing the two ordinary squared traces (plus joint denominators), both R_cab and cofib(J_legs -> R_cab) have relative bound zero over J_legs.
- Deps: self-gluing formula (F Thm 1.1(3), cited only as "The self-gluing formula", line 5861); Prop 7.2; Lemma 9.1; Thm 8.5(1); Prop 8.1; Prop 8.3; Section 8.5 one-loop graph; Lemma F:5.3 (line 5938).
- CP: yes (via Lemma 10.5 into Thm 10.6; also line 6879 in Section 11).
- Size: XL.
- Sketch: R_cab = Tr_D(T); h bound from 7.2 and bar suspension. Tr_L(Phi) = E (x) E. Cyclicity of twisted traces compatible with boundary actions. Layers Tr_D(T f d^n r) = Tr_U(d^n r T f) reduce to Tr_L(z -> Phi(z) (x) W) with shifts >= n, i.e. Homs on torus bands to parallel labels, which have bound zero over J_i. Length zero: all-even block gives E_legs, with cofib(J_legs -> E_legs) of bound one; other diagonal blocks bound zero. Note the unit cofiber has bound zero, not one.

### Section 10.1 conventions (6031-6089). CP for one color, char 0.
- Localizations: o (ordinary: joint polynomials in t_0's nonzero at the polygon assignment), d (exterior localization from cleaving), f (final: also invert t_1 in every slot and color). T = tensor of slot jet rings with joint ordinary localization, T_f; T_inc, (T_inc)_f for one pants. J_m (match rings before joint denominators), J_pol (four polygons), J_c (two free cable matches). S_H = arc algebra of handle data (two framed elements of PGL_2 and a free pair mod conjugacy).
- Unnumbered claim (6053-6065): on cohomology of R and its modules one can take ordinary fractions, via Lemma F:5.3, also at localization f. See B.1.

### Lemma 10.1 (6090-6177)
- Statement: after finitely many further exterior tests, A = J_pol (x)^L_{J_m} (S_H (x)_B J_c) is discrete and equals the ordinary tensor. In each color the order-zero chart is a smooth geometrically integral fourfold = (open of surface (3.6)-(3.7)) x G_m^2; A's factor is its arc algebra localized; x^2, y^2, X^2, Y^2 have nowhere vanishing differential; A is a domain, slot first jets are nonzero, translation is the total arc derivative; x and X are expressions in ordinary exterior squared readings; persists at good reduction.
- Deps: Prop 3.2, eqs (3.6), (3.7); Fricke and polarization identities; Koszul resolution of the diagonal; jet schemes of smooth varieties.
- CP: yes (discreteness, domain, nonvanishing differential of the polygon trace; these are used at 6429, 6450, 8177). Good-reduction clause and several-color product OFF. "translation is the total arc derivative" OFF.
- Size: L (pure commutative algebra and algebraic geometry, but needs jet/arc schemes, smoothness, Koszul regularity; none of this is in Mathlib in usable form).
- Sketch: explicit trace coordinates; inverse construction by diagonalizing the meridian; 9 equations in a smooth 13-dimensional ambient cut out a smooth fourfold, so the Jacobian has rank 9; jets give block lower triangular Jacobians; Koszul complex of matching equations is exact at zeros and contractible elsewhere; jet schemes of smooth geometrically integral varieties are geometrically integral.

### Section 10.2, Definition 10.2 (6178-6205). OFF.
- Good modules over T_f: smallest class containing (1) lattice generators (restriction to T_f of (H^0 Y)_f, Y of relative bound zero over A, H^0 Y in q >= 0, Leibniz) and (2) increasing generators (filtration with d F_j in F_{j+1}, gr_j -> gr_{j+1} injective), closed under differential submodules and filtered extensions. Positive: same with q > 0 in (1).
- Uses of Def 10.2 / Lemma 10.3 outside range: 8190, 8196, 8268, 8344, 8377, 8398 (all Section 14) and Section 12. None in Section 11 or 13.

### Lemma 10.3 (6206-6255). OFF.
- Statement: good modules have no horizontal vectors in q < 0, positive none in q <= 0; for lattice generators horizontal vectors lie in the lattice before first-jet inversion. F(X) = H^0(X (x)_{T_{0,f}} D_0) (D_0 with translation and bound zero) is left exact, commutes with filtered colimits, sends increasing generators to increasing generators, and sends good to positive when D_0 comes from a complex with cohomology in q > 0.
- Deps: Lemma 10.1 (etale charts, t_1 and t_2 independent), char 0.
- Size: M (core pole-removal argument is S).
- Sketch: s = t_1 regular, d s = 2 t_2 regular mod s; if y/s^m horizontal then s dy = m (ds) y, so y in sL; iterate. I checked the computation.

### Lemma 10.4 (6263-6280). OFF (several colors).
- Statement: A over k[r] with cohomology in h <= 0, M a left A-module bounded above in h; if M/r has relative lower bound j over A/r then M has bound j over A.
- Deps: none beyond homological algebra. Used at 6354, 7666, 7788.
- Size: M. I checked the argument step by step; it is correct as written.

### Section 10.3 unnumbered: the class b (6281-6313). CP.
- Claim: on a product seam (three free legs) or the cable seam (two free legs), b = lift of the union of one blue torus per free leg, bounded by the seam volume. b is central in seam cohomology, invariant under reversing all orientations, and b^2 = prod_{i free} t_i.
- Deps: Section 4 oriented traces (s s' = t, d = s/s', line 2384-2385); "[F]" with no label (line 6293) for injectivity of forgetting a fixed lift; polarization identity.
- Size: L (depends on Section 4).

### Lemma 10.5 (6314-6355)
- Statement: after ordinary localization R_c has cohomology in h <= 0 and relative bound zero over J_c. In char 0, bidegree (0,0) ring is the localization of the ring generated per color by t_L, t_R, b with b^2 = t_L t_R; several colors tensored over k.
- Deps: Prop 9.3, Prop 7.2, Lemma 10.4 (ray), b^2 identity.
- CP: bounds in one color are CP (they are Prop 9.3). The presentation is OFF (feeds profiles only).
- Size: S for the cocenter count given semisimplicity; L overall.
- Sketch: twisted cocenter of the split semisimple bidegree-zero category; fixed labels (nu,nu;lambda), nu = lambda mod 2; monomials t_L^i t_R^j b^eps have highest labels (2i+eps, 2i+eps; 2j+eps), each fixed label exactly once. I checked the bijection.

### Section 10.4 definitions (6359-6379)
- N, N_f; profile v = b/(xX) per color (OFF); seam-volume operator u_j = prod_i b_{i,j} / prod_e t_{e,j} (10.1), u_j^2 = 1, positive sector = simultaneous +1 eigenspace (CP). "Section 13.1 proves centrality on the sewn algebra" (forward reference, line 6377).

### Theorem 10.6 (6380-6523)
- Paragraph 1 (CP): see Section 0 above.
- Paragraph 2 (OFF, char 0): H^0 N_f with translation is good; profile placements give an isomorphism (x)_{i in I} k[v_i]/(v_i^2 - 1) -> ker(d | H^{0,0} N_f); constant 1 is the vacuum; all profiles lie in the positive sector.
- Deps for paragraph 2: Lemma 10.3, Def 10.2, Lemma 10.5 presentation, Lemma 10.1 (domain, geometric integrality), h <= 0 bounds.
- Size: paragraph 1 is M given all inputs (pure bar/filtration bookkeeping) but the inputs are XL. Paragraph 2: M.

### Section 10.5, eq (10.2), Lemma 10.7 (6524-6577). OFF.
- (10.2): on M (one color) [Y_l, d_M] = l Y_{l-1}, M^P = 0, H^1(P,M) = 0.
- Lemma 10.7: d_M is injective; if w in M^{G_0} is homogeneous and Y_1 w in d_M M for all Y in sl_2 then w in d_M(M^{G_0}).
- Deps: Lemma 8.2, (8.1). Pure representation theory of sl_2[u] and PGL_2[[u]] in char 0.
- Size: M. I checked both parts; the argument is correct.

### Lemma 10.8 (6585-6696). OFF.
- Statement: at first-jet localization, D = cofiber of S -> S*, S -> S#, S* -> S#, or S# -> R_U (all three cuffs) has relative bound one over T_{inc,f}, and for every good T_f-module X, H^1(X (x)_{T_{inc,f}} D) is positive.
- Deps: Thm 8.5, Lemma 10.3, Lemma 10.7, (8.2), Poincare-Lefschetz duality, density argument of 8.5.
- Used only at 8234 and 8398 (Section 14).
- Size: L.
- Sketch: all pieces except (1,2) have lattices in q > 0. The (1,2) piece is H^1(U; M (x) U_X) = coker B, B(m) = ((g-1)m, (h-1)m). Weight filtration; gr_j coker B = coker B_j / im K_j (10.3) with K_j(w) = mu(w)_* z, z the first-variation class, split by the unit t_1. Leading derivative is injective on these quotients by Lemma 10.7. I checked the intersection identity mu(M_{j+2}^{G_0}) cap d_M Hom_{G_0}(sl_2, M_j) = d_M mu(M_{j+1}^{G_0}) from [Y_1, d_M] = Y_0.

## B. External results used as black boxes

### B.1 Lemma F:5.3 (four uses: 5545, 5938, 6060, 6420). MISMATCH.
What F:5.3 says (F-lines 3155-3181): for a page S^1 x Q (or a tuple of pages) with *total-residue localization*, "On geometric generating tuples, the cohomology of the localized morphism complex is obtained by taking ordinary fractions with the target actions, or equivalently with the source actions. Kan extension of a cap module to the localized category takes the corresponding fractions of its values." The denominators are fixed in F Section 5.3 (F-lines 3118-3135): "As denominators take all bidegree-zero polynomials in the R_{g,j} and the differences z_i - z_i'" whose value is nonzero under the substitution R_{g,j} -> p_g if sum j_i = -1 and -> 0 otherwise. The local nilpotence of L - R in the proof is "by the end comparison for residues".

What the main paper uses it for:
- (i) 5545, punctured torus: "The two actions commute, so Lemma F:5.3 identifies the algebra and module localizations." The paper supplies its own local-nilpotence argument from the two filtrations. Uses the telescope argument of the proof of F:5.3, not its statement.
- (ii) 5938, cable space: "the ordinary fractions at the vacuum compute the localization for this action (Lemma F:5.3)". Closest to the statement (cap module Kan-extended over a localized band category).
- (iii) 6060, R and its two modules: "The two-sided fraction calculation for algebras and modules (Lemma F:5.3) therefore applies", stated for "either localization", i.e. including f.
- (iv) 6420, Q_H restricted to the classical boundary algebra: "the restriction after localization is obtained by taking scalar fractions (Lemma F:5.3), also on the filtered pieces."

Mismatches:
1. F:5.3 is a statement about localizing page categories at degree-zero endomorphisms f_a of geometric generating tuples. The main paper uses it as a general Ore-type principle for a dg algebra and its modules ("two-sided fraction calculation for algebras and modules"). That principle is the proof technique of F:5.3 (telescope plus local nilpotence of L - R), which is fine mathematically but is not what the cited statement says. A blueprint should state a separate lemma: if s is a homogeneous class of even degree whose left and right actions on H(R) and H(M) differ by a locally nilpotent operator, then the derived localization is computed by ordinary fractions on cohomology and (R_s (x)_R M) = M_s.
2. First-jet localization f is outside F:5.3's hypotheses. t_1 has bidegree (h,q) = (-2,2) (line 4957-4959: coefficient of u^j has weight j; delta = 0), so it is not a "bidegree-zero polynomial". In F's terms t_1 is a residue with exponent sum -2, which the pin substitution sends to 0, so it never passes F's denominator test. F's telescope must be redone with internal shifts, and the localized category is no longer the Verdier quotient F defines. The main paper's later text (8003-8008) handles first jets by "scalar extension along its collar", but line 6053-6062 cites F:5.3 for both localizations. Severity: serious for bookkeeping, probably repairable (even h-degree, so no sign problem).
3. Minor: F:5.3 covers pages S^1 x Q with nonempty boundary; the cable space is not a product. Use (ii) is covered only through the "cap module" sentence, with the localized category being the boundary band category.

### B.2 "[F]" without label, line 6292-6293
Quote: "forgetting is injective for a fixed lift on a seam with nonempty boundary [F]". Source: F Section 1.5, F-lines 964-973: for M with every component having nonempty boundary, hom_unlifted(x,y) = (+)_{xi in H^1(M, dM; Z)} hom_lifted(x~, y~ + xi). This gives the claimed injectivity as inclusion of a summand. Match is fine, but it is an unnumbered displayed statement in F, not a labelled result. Note F-line 925: "forgetting lifts can change the endomorphism complexes, even for an object with a chosen lift", consistent.

### B.3 Self-gluing formula, line 5861 (uncited)
Quote: "The self-gluing formula gives R_cab = Tr_D(T)." Source is F Thm 1.1(3) (F-lines 262-265: "For a self-gluing ... Use the same coend with integrand hom(ma, an)") and 1.1(4). F's formula is for gluing two copies of S in the boundary of one piece; applying it to a mapping torus with monodromy tau needs the diffeomorphism-naturality sentence of F 1.1(4) ("This also holds under oriented diffeomorphism"). I did not verify that F's self-gluing covers twisted identification with lifted (integral-lift) data; the cable space has H^1(M, dM) considerations for lifts that are not discussed at 5856-5864. Flag: unsure.

### B.4 [58] Lurie, Higher Algebra (line 5415)
Quote: "The extension E (x)_C S is the two-sided bar in associative algebras [58]." Form used: C an E_2-algebra, E an E_2-algebra under C, S an E_1-algebra with central C-action; then E (x)_C S is an E_1-algebra whose underlying module is E (x)_C S. This is correct via Dunn additivity (E_2 = E_1 (x) E_1) and relative tensor products in the monoidal category Alg_{E_1}; it is consistent with HA 4.4, 5.1.2, 5.3.1. No theorem number is given. Note for formalization: Mod_C for E_2-C is only monoidal, so "tensor of two algebras over C" does not make sense in general; the asymmetric hypothesis (E is E_2, S is E_1) is essential and the paper states it correctly.

### B.5 [57] Ben-Zvi, Francis, Nadler (line 5295)
Quote: "This avoids any perfect-stack hypothesis (cf. [57])." Not used as a black box; the paper proves full faithfulness directly on generators. The stack [H^E/H^V] for H a jet group of PGL_2 in char 0 is perfect in the BFN sense anyway; in odd characteristic BG is not perfect, which is presumably why they avoid it.

### B.6 Uncited "standard" inputs
- Universal property of the bounded derived category of an exact category ("stable-hull extension for exact categories, applied with diagram targets as in Section 7", 5022; "universal property of the bounded derived stable hull", 5218). This is Bunke-Cisinski-Kasprowski-Winges (2019) / Klemenc (stable hull of an exact infinity-category, 2020-22). The paper uses a multi-variable, separately exact version and a version for natural transformations and for contravariant duality. I am not sure the published statements cover multi-exact functors and transformations in the form needed. FLAG: recent infinity-categorical result used in strengthened form, uncited in this range.
- Neutral Tannaka duality over the base k[eta]/eta^2 with a grading torus (5119-5122). OFF.
- Factorization homology of a symmetric monoidal category depends only on homotopy type and satisfies excision (5257-5259: "Symmetric factorization homology has this form"). Standard (Ayala-Francis; BFN), uncited.
- Barr-Beck-Lurie monadicity and projection formula to identify Ind P_k (x) Ind P_k -> Ind P_k with modules over O(H) (5305-5314). Uncited.
- Rational cohomology of G_a^N in char 0 is exterior (5499-5501). Standard.
- Cartier/Levi: in char 0 a closed subgroup of the first jet group mapping isomorphically to PGL_2 is conjugate to constants (5621-5623). Uses H^1(PGL_2, sl_2) = 0. Standard.
- Closed subgroups of PGL_2 (5615-5619). Standard.
- Poincare-Lefschetz duality with local coefficients over an arbitrary ring, for a surface with boundary (5609-5611, 6626-6627). Standard.
- Jet schemes of a smooth variety are affine-space bundles; arc algebra of a smooth geometrically integral variety is a domain (6164-6170). Standard.
- Fricke identity and polarization (6105-6109). Verified numerically.
- Simple-minded-system / connective truncation is lax monoidal (5547-5550, used to get the E_2 map J_i -> E_i). Standard.
- No Khovanov-functoriality or gl_2/sl_2 sign issue is invoked directly in this range. Everything is phrased in the derived categories built in Parts I-II; sign conventions enter only through "signs still use h" (4960, 5739) and the regrading claim "In even quantum degrees regrading by delta preserves the signs" (5952).

## C. Pieces that could be formalized early and independently

1. Trace identities for SL_2 (lines 5505-5519, 6105-6129): Fricke tr[A,B] = a^2+b^2+c^2-abc-2; 2abc = a^2 b^2 + c^2 - tr(AB^{-1})^2; pants relation z^2 = xyw; punctured torus z^2 - xyz + xy(x+y-2-d) = 0; discriminant xy((x-4)(y-4)+4(d-2)); norm ((x-4)(y-4)-8)^2 - 16w; Z^2 = (X^2-4)(x^2-4)+4(Y-2) with Z = 2z - Xx. Mathlib: Matrix, `ring`. Size S. I verified all of these numerically with random rational SL_2 matrices.
2. Norm of alpha^a - 1 (5601-5602): with alpha + alpha^{-1} = t_0 - 2, (alpha^a - 1)(alpha^{-a} - 1) = 2 - alpha^a - alpha^{-a} is a polynomial of degree |a| in t_0 with leading coefficient -1. Done in part: `Lib/Algebra/ChebyshevPowerSums.lean` proves `aeval (z + z⁻¹) (Chebyshev.C R a) = zᵃ + z⁻ᵃ`, `(z^a - 1)(z⁻¹^a - 1) = 2 - C_a(z + z⁻¹)`, `natDegree (2 - C_a) = a` for `a ≥ 1`, and the alternating binomial sum `∑ (-1)^j C(m,j) = 0` (`m ≥ 1`), all over a field. The identification with the paper's `t_0` (which is `alpha + alpha^{-1} + 2`) and the case of negative `a` are in the same file: `normPoly R a = 2 - C_a(t_0 - 2)` with `eval_normPoly`, `eval_normPoly_eq_two_sub`, `natDegree_normPoly` (degree `|a|`) and `leadingCoeff_normPoly` (leading coefficient `-1`) for every nonzero integer `a`; see `blueprint/notes-chebyshev-normalization.md`. Mathlib: Chebyshev polynomials exist. Size S.
3. SL_2(Z) lemma (5675-5691): let SL_2(Z) act on a module over a ring with 2 invertible, -I acting by -1, and the two standard shears acting with (U-1)^2 = (V-1)^2 = 0. Then the module is Std (x) Mult, and fixed spaces of shears about axes with invertible slope determinant intersect trivially. Mathlib: SL(2,Z) presentation by S,T or the braid relation (may need to be supplied), linear algebra. Size S/M. I checked the idempotent computation.
4. Lie-algebra computation (5123-5127): a graded automorphism of (sl_2 (x) k[u]) (x) k[eta]/eta^2 reducing to identity, fixing constants, G_0-equivariant, lowering loop order by one, has c_l = l c_1. Size S.
5. Lemma 10.7 in full (6541-6577): representation theory of the current algebra sl_2[u] with a derivation. Needs: free Lie algebras, rational representations of pro-unipotent groups in char 0 (or work with locally nilpotent Lie algebra actions and rephrase H^1 as Ext^1 of Lie-algebra-with-G_0 modules). Size M. This is OFF the critical path.
6. Lemma 10.3 pole-removal core (6220-6233): L a module over a commutative Q-algebra A with derivation, s and ds regular on L and L/sL; horizontal elements of L[1/s] lie in L. Mathlib: Derivation, Localization. Size S. OFF.
7. Lemma 10.4 (6263-6280): graded homological algebra over k[r]. Needs derived tensor of dg modules over dg algebras, not in Mathlib. Size M once that exists. OFF.
8. Bar-shift lemma for strict maps (3806-3811, 5573-5577): strict maps compose; bound d over A implies bound d over A' for A -> A' strict; and its use in 6433-6445. Needs derived categories of dg algebras with a t-structure-like grading. Size M after prerequisites. CP.
9. Twisted cocenter count for Lemma 10.5 (6325-6333): bijection between {(nu,nu;lambda): nu = lambda mod 2} and monomials t_L^i t_R^j b^eps. Size S. OFF.
10. Lemma 10.1 commutative algebra (6147-6170): Koszul regularity of jet-level matching equations given order-zero Jacobian rank; jet schemes of smooth integral varieties are integral. Mathlib lacks jet/arc schemes; Koszul complexes are partially present. Size L. CP.
11. Density lemma (5615-5624, char 0): a subgroup of PGL_2(K[u]/u^{d+1}) generated by two elements whose reductions are irreducible, with nonzero traces and a transcendental trace, and with some word having nonzero first trace coefficient, is Zariski dense. Needs algebraic group theory absent from Mathlib. Size L. CP.
12. Relative homology of a pants with local coefficients (5606-5614): kernel of H_1(dU;N) -> H_1(U;N) is the image of N^{pi_1 U}; can be done with the explicit 2-term spine complex for F_2 (no topology needed). Size M. CP.
13. Rational cohomology facts: H^*(G_a^N) exterior in char 0; H^*(PGL_2[[u]], k) = k (Lemma 7.9, not in my range); spectral sequence argument of Lemma 8.2. Size L (no rational cohomology of group schemes in Mathlib).

## D. Gaps and suspicious points, ranked

### Potentially fatal if wrong (on CP)

D1. Proposition 8.3 is a sketch of a hard coherence theorem. The whole of Section 8 rests on a filtered, lax symmetric monoidal refinement of the disk comparison L: P -> B that is compatible with all placements, duality data, sewing by excision, and circular cuts, followed by a second filtration by truncations of D_+ made coherent by "Orthogonality for the cohomological t-structure gives a contractible space of lifts" (5211-5212) and "Resolving the end by strings of degree-zero arrows gives the same orthogonality term by term" (5214-5215). The orthogonality claim needs the source of each transformation to be in degrees <= n and the cofiber of the target truncation in degrees >= n+1 after applying an arbitrary classical placement f(Y_1, ..., D_+ (x) Y_i, ...) to heart objects; this requires every classical placement functor to be t-exact in the marked variable on heart inputs. That holds for tensoring with a finite-dimensional representation, but placements across a sewing also involve Ind-objects and relative tensors; the proof restricts to heart tests and extends by "universal property of the bounded derived stable hull" (5218-5219), which is an uncited multi-variable statement. Nothing here looks false, but nothing is proved in checkable detail.

D2. The formula N = P (x)_{E_m} (Q_H (x)_B R_c) (6401) is asserted with "The cleaved description gives". It is the starting point of Theorem 10.6 and is not established in this range. In particular the proof needs: (a) the match pairings are tensors over the vacuum endomorphism algebras E_m and not over the full match link categories (non-vacuum objects at the matches must have been removed by Part II); (b) the handle module with three handles and the cable enter as an external tensor over B; (c) the localizations d, o commute with this presentation. Must be checked against Sections 5-6.

D3. Positive-sector computation (6498-6523) is a pointwise heuristic. Quote: "It suffices to act on pure tensors. Indeed, the expressions are sums of length-zero placements"; "This pointwise calculation determines the scalar on the reduced match variety" (6514-6515); "Each polygon has equally many matches and slots, and all of them read its polygon squared trace" (6520-6522). Issues: (i) u_j is defined at 6370-6372 as an operator on the sewn module, but its centrality is deferred to Section 13.1 and its action on N is through eight different seam algebras; the proof computes the numerator's action on length-zero vectors only by evaluating classical functions. (ii) The identity b_i^2 = prod t_e and "b unchanged by reversing all orientations" (6286-6306) rest on Section 4 oriented-trace calculus with determinant insertions; the argument at 6295-6306 is three sentences. (iii) The sign: the claim is u = +1 exactly (not -1) on the image of A_f. I checked the count is consistent (9 handle matches + 2 cable matches = 11 = number of slots; each handle's two seam faces give self_1^2 self_2^2 ext^2), and the sign is canonical because the triple product of traces in lifts multiplying to one is lift-independent. But the equality "numerator = product of squared match traces" is an identity between a class built from lifted surfaces with bounding chains and a classical function; the proof that the bounding lifts match ("closing its trace recovers the bounding lift", 6337-6338, inside Lemma 10.5) is thin. If the sign were -1 the vacuum would lie in a sector on which Theorem 13.1 says nothing. Section 13.1 (8100-8127) gives an independent argument that u_j k_O = k_O on the K side; the two must agree for the vacuum to pair nontrivially, which is a consistency check the lead may want to trace.

D4. Theorem 8.5(3), triviality of the shear on low terms (5652-5656). Quote: "In the constant framing T_x translates the fibers over the identity of the transverse annulus. It therefore acts trivially on the classical and (1,2) terms by Proposition 8.3. Since all other positive terms have bound two, (T_x - 1)^2 = 0 on V_L." Proposition 8.3's statement lists compatibility with "collar actions, radial duality and ... translation", not with fiber rotation or with torus mapping classes. The needed fact comes from Prop 8.1 (L compatible with rotation of the circle fiber), plus an argument that a full fiber rotation, which is a nontrivial automorphism of the identity functor on the full disk category, acts trivially on gr_0 and on the lowest graded piece (1,2). I believe the claim (the loop acts through a degree -1 operation which cannot hit the bottom degree of D_+), but the paper does not give this argument, and it also needs T_x to preserve the p-filtration. This step is on CP via Section 13 step (1).

D5. Theorem 8.5(3), sign of -I on gauge classes (5657-5674). The argument constructs, by a second Tannakian reconstruction, a group automorphism induced by simultaneous reversal of fiber and stacking, identifies it as "inverse transpose up to constant conjugation, hence inner", and concludes "Every additive character of this group is therefore negated". I rechecked the sign by a direct computation on the ordered chart (holonomy d goes to a conjugate of d^{-1} by the Weyl element, which swaps eigenlines and inverts the centralizer torus; descended generators (alpha - alpha^{-1}) c_l are negated). The conclusion is consistent. The weak point is the claim that the reflected fiber functor comparison is the dual-basis one "at every Artin order" with "constant entries" (5667-5669), which again uses the formal-family clause of Theorem 7.1.

### Serious

D6. F:5.3 mismatch for first-jet inversion and for use as a general algebra lemma. See B.1.

D7. Relative bounds are asserted for derived tensor with "any ordinary S-module" via "Projectivity of the finite-stage terms" (5378) and then extended to arbitrary nonnegative modules "by truncations and filtered colimits" (5583-5584). Passing from discrete test modules to arbitrary complexes with H^{<0} = 0 uses a Postnikov-tower argument that needs convergence: a nonnegative complex is a limit, not a colimit, of its truncations tau^{<= n}; the paper says "truncations and filtered colimits". For modules over a discrete ring one can instead use a K-flat/bounded-below argument, and tensor with a bounded-below complex of flat-dimension-controlled terms is fine, but the pieces here are infinite colimits of finite-stage vector bundles. Probably repairable (the pieces are filtered colimits of projectives, hence flat, so derived tensor is exact in the test variable), but the stated justification is not the right one.

D8. Theorem 8.5 hypotheses on J_i. J_{i,j} = k_0(t_0)[t_1, t_2, ...] (5438) already inverts all nonzero polynomials in t_0 over k_0; then "The joint localization inverts ... the polynomials in the ordinary traces that are nonzero at the prescribed polygon tuple" (5439-5440), and "If two entries of the tuple coincide, we use their common value to test denominators but keep the coordinates distinct" (5441-5442). In Lemma 10.1 the polygon traces satisfy two algebraic relations over k on the matched surface (with knot characters fixed), while the denominators are tested over k_0. Whether every denominator inverted in T, T_inc, J_legs, J_m, J_pol maps to a nonzero element of the domain A depends on which field the tests are over and on the precise pin; the text says "We first make this test over the original ground field, then extend the coefficients" (6044-6045). If some inverted polynomial vanished identically on the matched fourfold, A would be the zero ring and every statement vacuous. Proposition 3.2(1) (algebraic independence of x,y,X,Y only "With the two knot characters varying independently") suggests the tests are designed around this, but it needs a careful statement: which transcendence degree is available over k_0 at the pin, and that the pin is a point of the chart. Lemma 10.1 asserts "This locus contains the chosen pin by Proposition 3.2" (6143).

D9. Lemma 9.1 reconstruction step (5782-5795). From hom_L(a, W) in delta >= 1 for all simple tuples a, the lemma concludes W is built from simples shifted to delta >= 1 while "The corresponding cell of the functor is still right tensor by the simple tuple, hence retains the left L-action". The splitting "Over the ground field each such complex is quasi-isomorphic to its graded cohomology" is applied cell by cell; the filtration of the functor z -> z (x) W by cells must be a filtration by L-module functors. This is asserted, not shown. Also "all annular Homs have delta >= 0" between simple tuples of the tensor product L = B^{(x)3} uses Prop 7.2(2) for products of annuli. CP.

D10. Proposition 9.3, comparison of exterior placement with composition (5935-5957). The step "By enriched Yoneda this gives an associative algebra map J -> B_0^op" and the identification of two A_infinity actions by "both maps factor through nonpositive truncation ... Their equality on H^0 identifies the unital associative actions" is correct only if B_0 has no negative delta-cohomology and the relevant mapping spaces from tensor powers of J into B_0 are discrete; J is a huge localized polynomial ring (not projective as a bimodule), so mapping spaces Map_{Alg}(J, B_0) see Hochschild cohomology of J with coefficients in B_0, and discreteness needs an argument that negative-degree Ext groups vanish, which holds because B_0 is coconnective in delta and J is discrete. The text has it the right way around but compresses it to one sentence. The bootstrapping order is also delicate: nonnegativity of R_cab is proved first with exterior placement (6008), then the comparison is applied.

D11. Section 8.5 "Transport of the coefficients" (5333-5349). The identification of the double-graded vacuum with RGamma of colim^{CAlg}_{z in Z} Q_z, where Q is only a finite-dimensional truncation ("first take a finite-dimensional graded subrepresentation of the square-zero ideal of Q over k"): a subrepresentation of the ideal gives a sub-square-zero-extension, fine, but the filtered-colimit passage back to the full Q and to all jet orders d (5379-5387) interchanges an inverse system of jet groups with a direct system of coefficients and derived tensor with a test module. Stated in four sentences.

### Minor

D12. Theorem 8.5(2), punctured torus: no downstream use found. The local-nilpotence argument at 5540-5546 ("Some power of the difference takes any given class down one step in the first filtration") is terse.

D13. Line 5689: "The fixed modules for squared shears about two independent axes": "squared" is unexplained (perhaps because an unoriented axis determines the shear only up to inverse, or because T_x acts on the (-1)-eigenspace; neither needs squaring). Harmless.

D14. Theorem 8.5(1) in odd characteristic: "Increasing s recovers every coefficient, without division by factorials" (5559). Fine; OFF.

D15. Lemma 10.5: "Its coefficient is nonzero. Indeed, the highest Temperley-Lieb summand has multiplicity one, and the closing transport is an isomorphism on that summand." (6333-6335) Sketch only. OFF.

D16. Lemma 10.8, (10.3): the claim that relations drop at most one weight is argued in three sentences (6678-6681). I reconstructed it: if m has top weight k and B_k(top) = 0 then top lies in M_k^{G_0} (x) L and the weight k-1 symbol of Bm is K_{k-1}(top) modulo im B_{k-1}; injectivity of K_{k-1} forces top = 0 if that vanishes. Correct. OFF.

D17. Theorem 10.6 paragraph 2: "By boundary centrality b_i commutes with d b_i already before scalar extension. Differentiating v_i^2 = 1 thus gives 2 v_i d v_i = 0" (6480-6481). Needs d to be a derivation for the algebra structure on H^{0}(V_0), which exists only at length zero. OFF.

D18. Undefined or late-defined terms in this range: "pin" (defined in F Section 5.3 and main Section 3), "cleaving" and localization d (earlier sections), "separated lattice", "ray", "sorted matchings" (6344), "liftability", "seam volume". "Section 13.1 proves centrality" is a forward reference used to define the positive sector.

D19. Grading/sign convention: delta = h+q is the cohomological degree but Koszul signs use h (4959-4960, 5739, 5937, 5952). All arguments that use t-structures, truncations and "discrete mapping spaces" are in the delta-grading on categories whose symmetric structure uses h-signs. On even quantum shifts the two agree; after "adjoining odd shifts" (5738-5739) the symmetry is twisted by (-1)^{qq'} (Thm 7.1). Section 9 "allow[s] all internal shifts in the perfect hulls". I found no place where this breaks, but a formalization must fix one convention; the paper switches silently.

### Computations I checked
- All Fricke-type identities in 8.6 and 10.1 (numerically, exact rational arithmetic): correct.
- Reducible-pants locus (x+y+w-4)^2 = xyw and constant term 16: correct.
- c_{i+j} = c_i + c_j: correct.
- Spectral sequence positions in Lemma 8.2: correct.
- Braid relation, W = 0, idempotents -U_0V_0, -V_0U_0: correct.
- Bar-shift arithmetic for strict maps and in Thm 10.6 (bound s, shift -s): correct.
- Lemma 10.3 pole removal; Lemma 10.4; Lemma 10.7; intersection identity in 10.8: correct.
- Dimension count 3+3+3+4 = 13, nine equations, fourfold: consistent.
- Label count in Lemma 10.5: consistent.
- Match/slot count 9 + 2 = 11: consistent with 11 slots.
- (8.2): n >= 2p, b' <= p, delta >= n - p >= p: correct given square-zero structure.

## E. Dependency edges

```
Prop 8.1        <- Thm 7.1, Lemma 6.7, Prop 7.2, [stable hull, uncited]
Lemma 8.2       <- Prop 8.1, Thm 7.1, Lemma 7.9, Prop 7.2
Sec 8.2 (t_W)   <- Thm 7.1, Lemma 6.7                                  [OFF]
Sec 8.3 / (8.1) <- Sec 8.2, Thm 7.1, Lemma 6.7, [Tannaka, uncited]     [OFF]
Prop 8.3        <- Lemma 6.7, Prop 8.1, Lemma 8.2, (Sec 8.3 for translation clause only)
Graph calculus / (8.2) <- Prop 8.3, Lemma 8.2, [57 (cf.)], [factorization homology, monadicity]
Cor 8.4         <- Thm 6.8, Prop 8.3, (8.2)
Thm 8.5(1)      <- (8.2), Prop 8.3, Thm 7.1 (formal family), Prop 8.1, [58]
Thm 8.5(2)      <- (8.2), Prop 8.3, Fricke identities, F:5.3 (punctured torus only)
Thm 8.5(3)      <- Thm 8.5(1), Thm 8.5(2), Lemma 8.2 (M^P = 0), Prop 8.1, Prop 8.3, [58]
Lemma 9.1       <- Prop 7.2, Prop 7.3
Prop 9.2        <- Lemma 9.1, Prop 7.3
Prop 9.3        <- Lemma 9.1, Prop 7.2, Prop 7.3, Thm 8.5(1), Prop 8.1, Prop 8.3, F:1.1(3,4), F:5.3
Lemma 10.1      <- Prop 3.2, (3.6), (3.7), Sec 8.6 charts
Def 10.2        <- Lemma 10.1 (ring A)                                 [OFF]
Lemma 10.3      <- Def 10.2, Lemma 10.1                                [OFF]
Lemma 10.4      <- (none)                                              [OFF]
b^2 = prod t    <- Sec 4 oriented traces, F Sec 1.5 (lift decomposition), polarization identity
Lemma 10.5 (bounds)        <- Prop 9.3
Lemma 10.5 (ray bounds)    <- Lemma 10.4, Prop 7.2                     [OFF]
Lemma 10.5 (presentation)  <- Prop 7.2, b^2 = prod t                   [OFF]
(10.1) u_j      <- b^2 = prod t
Thm 10.6 para 1 <- Thm 6.8 + Part II (form of N), F:5.3, Cor 8.4, Thm 8.5(1), Lemma 10.1, Lemma 10.5 (bounds), Prop 9.3, (10.1), b^2 = prod t
Thm 10.6 para 2 <- Thm 10.6 para 1, Lemma 10.3, Lemma 10.5 (presentation), Lemma 10.1   [OFF]
Lemma 10.7      <- Lemma 8.2 (M^P = 0, H^1 = 0), (8.1)                 [OFF]
Lemma 10.8      <- Thm 8.5, Lemma 10.3, Lemma 10.7, (8.2), Lemma 8.2 (weights)          [OFF]

Consumers outside the range:
Lemma 11.2 / Thm 11.1 <- Lemma 9.1, Prop 9.2, Prop 9.3, Thm 8.5(1) (retract clause)
Sec 13 strictness / Thm 13.1 <- Thm 8.5(2 pants),(3), Thm 10.6 para 1, (10.1), b^2 = prod t
Thm 1.2         <- Thm 10.6 para 1, Thm 13.1, Lemma 10.1
Sec 12, 14 ([M]) <- Def 10.2, Lemma 10.3, Lemma 10.4, Lemma 10.8, Thm 10.6 para 2
```

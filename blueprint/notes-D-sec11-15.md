# Notes D: Part IV, Sections 11-15 (main paper lines 6700-8575)

Source: /tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt. "F" = /tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt. Line numbers are for the main paper unless prefixed "F l.".

## 0. Headline answers

### 0.1 Where Theorem 1.2 is proved

Theorem 1.2 (stated l.269-272) is proved at **l.8156-8180**, the paragraph "Proof of torus detection (Theorem 1.2)" at the end of Section 13.2, immediately after the proof of Theorem 13.1 (l.8132-8155). Line 8181: "This completes the proof of Theorem 1.1. The remaining sections compute the horizontal classes used in [M]".

### 0.2 The chain from Theorem 13.1 to Theorem 1.2 (reconstructed)

Setting: one color, weight zero, characteristic zero, scalars extended to contain the pin.

1. Classes. c_j in H^{0,0} V(X_i) = class of j parallel pairs of the core torus of the polygon-0 cap, c_0 = empty filling (l.8157-8158). t = "ordinary squared trace on this polygon", an element of (A_f)_{00}.
2. Left map L: H^{0,0}V(X_i) -> H^{0,0}W^fin. It is the composite (l.1678-1681, l.8162-8164, l.8540-8542)
   V -> W^ini <-(equiv, inverted)- width-zero sewing -> W -(pi_0)-> W^e -> W^clv -> W^fin.
   Ingredients: Lemma F:5.3 localization (l.2023-2024); Theorem 5.A (l.2032-2036, the inverted arrow); Proposition 5.4 (l.3025, pi_0 onto the neutral summand W^e); Lemma 6.1 (l.3147, W^e = W^red with individual denominators); Theorem 6.8 (l.3742-3745, W^red -> W^clv = N (x)_R K, vacuum preserving); "final localization" W^clv -> W^fin = N_f (x)_{R_f} K_f (universal property; l.8545 "functoriality of localization").
3. Right map Rt: (A_f)_{00} -> H^{0,0}W^fin, the composite A_f -> H^0_delta N_f^+ (Theorem 10.6, l.6380-6383: injective, at bar length zero, 1 -> vacuum, powers of polygon squared traces -> their insertion on the vacuum, image in the + sector) followed by (-) (x) k_O : H^0_delta N_f^+ -> H^0_delta W^fin (Theorem 13.1, injective).
4. **Claim (l.8159-8161): L(c_j) = Rt(t^j).** This is the equality asserted in the introduction at l.316-322 ("The two constructions agree"). **It is proved only at l.8162-8173** (12 lines), nowhere else. Argument given:
   - (l.8164-8168) put the parallels inside the cap T^2 x D^2; products of T^2 with arcs in D^2 joining the two points of each opposite pair give bounding chains, so the lift is supported in the cap; "every cut sees the vacuum, with empty arrows on the interfaces", so the coend term is already in width zero and in the vacuum summand. Hence the class is in the image of the width-zero sewing and is fixed by pi_0.
   - (l.8169-8170) "On this term the product-cap cylinder and the ordinary filling map of Theorem F:1.1 give the j-th power of the paired torus insertion." (Uses F:1.1(4): "A transverse filling maps to the length-zero pairing at its actual cut tangle", F l.280-281.)
   - (l.8170-8171) "The vertical comparisons act away from the cap, and both they and the localization maps preserve the units."
   - (l.8171-8172) "By Theorem 10.6 this insertion in the polygon coefficient is t^j, paired with k_O on the other side."
5. Rt is injective: Theorem 10.6 (first arrow) and Theorem 13.1 (second arrow) (l.8177).
6. 1, t, t^2, ... are linearly independent in A_f: Lemma 10.1 (l.6090-6098) gives that A is a domain, the order-zero chart is a smooth geometrically integral fourfold and the squared polygon traces "have nowhere vanishing differential"; so t is nonconstant, hence transcendental over the constants in characteristic zero; A -> A_f is injective (localization of a domain) (l.8177-8180).
7. Hence Rt(t^j) = L(c_j) are linearly independent in H^{0,0}W^fin, so the c_j are linearly independent in H^{0,0}V(X_i). No injectivity of L is used (l.323-324), but L must exist as a linear map, which needs the inverse of the Theorem 5.A equivalence (or at least injectivity of H^{0,0}(width-zero sewing) -> H^{0,0}W^ini: a relation among the c_j in HV maps to a relation among their images in HW^ini and must be pulled back to the width-zero sewing before being pushed to W^fin). So Theorem 5.A is not avoidable.

Dependency of Theorem 13.1 itself: Theorem 11.1 (page estimate, seam 3 omitted, ordinary localization) + its extension across first-jet inversion (l.7962-7964; same sentence as l.7688-7689 in Lemma 12.3 and the f-stage identification R'_f = (R_{3^})_f at l.7626-7631) + Theorem 8.5(2),(3) (strictness of the algebra changes; the full-boundary case of 8.5(3) is where the first-jet inversion is forced) + Section 13.1 sector decomposition (central involution u, k_O in K^+) + Theorem 10.6 (N_f nonnegative, image of A_f in N_f^+) + relative-bar formalism of l.3800-3812 and l.5574-5577.

### 0.3 Which of Sections 12, 14, 15 are needed for Theorem 1.2

- **Section 14 (Lemma 14.1, Prop 14.2, proof of Theorem 12.1): not needed.** Nothing in the proofs of Theorem 13.1 or Theorem 1.2 refers to it. It refines the bar argument of Theorem 13.1 with translation (uses Def 10.2, Lemma 10.3, Lemma 10.8, none of which are used for 1.2).
- **Section 15 (Cor 15.1, Theorem 15.2): not needed.** It uses Theorem 13.1, not the reverse. (Theorem 15.2's proof at l.8538-8542 is however the only place where the composite map V -> W^fin is written out in one display; useful as documentation of step 2 above.)
- **Section 12: Theorem 12.1, Lemmas 12.4, 12.5, 12.6 and the translation half of Theorem 12.2 are not needed.** But two small pieces of Section 12 are silently used by the proof of Theorem 13.1:
  (a) the stage-f version of the page estimate, i.e. the first two sentences of Theorem 12.2 with l = f in one color (K_f and cofib(R'_f -> K_f) have relative bound zero over R'_f; injection x -> x (x) k_O). Theorem 13.1 works entirely "at final localization" (l.7975, l.7985 "We suppress the subscript f"), whereas Theorem 11.1 is stated at ordinary localization o only. The transfer is the one-sentence argument l.7962-7964 ("Its estimate extends across first-jet inversion by restricting the localized test module to the ordinary algebra before tensoring"), equivalently the last paragraph of the proof of Lemma 12.3 (l.7688-7689).
  (b) the identification R'_l = (R_{3^})_l for l = f and the statement that K_f restricted to R'_f is computed by fractions on K(e) (l.7624-7632, "At stage f this uses the first-jet collar identifications of Section 8"). Section 11.1 gives this only for o (l.6784-6792).
  So a blueprint should carry a node "Theorem 11.1_f" = (one-color, stage f part of Theorem 12.2), depending on Theorem 11.1 and Theorem 8.5(1); the rest of Section 12 is off the path. Note that the one-color ordinary case of Theorem 12.2 is proved twice: via Lemma 11.2 and again via the skeletal filtration (12.1) with Lemma 12.4; only the first is needed.
- All of Section 11 (Theorem 11.1, Lemmas 11.2-11.5, subsections 11.5 and 11.6) is on the critical path. In characteristic zero the modular-representation parts of Lemma 11.4 and Lemma 11.5 simplify (see item 11.4 below).

## A. Item-by-item

Notation: delta = h + q. "bound d" = relative bound d (l.3803-3805, l.6738-6740, l.7633-7634). CP = critical path to Theorem 1.2 in one color, char 0.

### Standing conventions of Section 11 (l.6731-6740, 6747)
One color, char 0 or good odd reduction; may extend scalars to algebraic closure. Y' = Y minus interior of seam Y_3, keeping collars of three exposed tori. R' = End_{C(Y')}(e), e = empty link with trivial lift. K_O(e) = vacuum value of the cap evaluation on O, as R'-module. Subscript o = ordinary localization of Section 10.1, including denominators on the three exposed slots. N = arbitrary right R'_o-module. CP.

### Theorem 11.1 (l.6741-6743)
Statement: over R'_o, both K_O(e)_o and cofib(R'_o -> K_O(e)_o) (unit -> ordinary empty filling) have relative bound zero. Consequence (l.6747-6752): for N with H^{delta<0}(N) = 0, H^0_delta(N) -> H^0_delta(N (x)_{R'_o} K_O(e)_o) is injective.
Deps: Lemma 11.2; Sections 11.2-11.6 (Lemmas 11.3, 11.4, 11.5, the two-intersection test, crossing stacks).
CP: yes (core). Size: XL in total (the proof is all of Section 11); the statement-level wrapper is S.
Proof sketch: cut O along F x I into (interval) x (mapping tori W_B, W_C); cap value = coend (11.2) over the page category D; resolve 1_D by the counit bar of the peripheral adjunction f -| r of Section 9; the block-0 summand at length zero is the free module R' with the unit map; all other cells are delta >= 0 shifts of the link modules (11.3); bound these by induction on node intersection.

### Construction 11.1 "Pasting at a thickened page" (l.6764-6792)
- Geometry: pants base = two annuli joined along an interval; over them the bundle is I x (mapping torus of half twist at B), I x (mapping torus of full twist at C, filled at q). -Y' = W_B cup W_C along three annuli at p, y, z. Orientation of W_B, W_C fixed (l.6782-6783).
- Identification R'_o = (R_{3^})_o (l.6784-6792): cutting at the internal tori with width-zero generators and Proposition 5.1. Map to the closed-boundary algebra R by placing the vacuum of seam 3.
- Categories P^c = C(W_B), Q^c = C(-W_C), D^c = C(F x I), Ind-completions P, Q, D; L^c = tensor of three annular band categories at trivially lifted empty configurations; L-linear functors i: D -> P, j: D -> Q (l.6799-6805). B = (Q^c)^op (x)_{L^c} P^c.
- (11.1) (l.6813-6821): hom_B((y,x),(y0,x0)) = coend_{a in L^c} hom_P(x, a x0) (x) hom_Q(a y0, y); sewing B -> C(-Y') is fully faithful on these pairs. Deps: (F:1.1), "transverse-cylinder comparison".
- (11.2) (l.6822-6831): cap value H(y,x) = coend_{z in D^c} hom_P(x, iz) (x) hom_Q(jz, y) = hom_P(x, i j^R y), as a functor on B^op. Deps: (F:1.2), Theorem F:1.1.
- (11.3) (l.6833-6839): V(g_B, g_C) = hom_{C(-Y')}(e, g_B cup g_C)_o for pure planar page labels g_B, g_C (weighted class zero, writhe zero in the page framing), with left R'-action by precomposition.
CP: yes. Size: L (needs C(M), band bicategory, Ind-completion, relative tensor of categories, all from F). Geometric input (decomposition of O and of -Y') is M-L on its own.

### Lemma 11.2 (l.6840-6870)
Statement: if every module (11.3) has bound zero over R'_o then Theorem 11.1 holds.
Deps: Lemma 9.1 (l.5762), Proposition 9.2 (l.5805), (11.1), (11.2), peripheral functor f: U -> D of Section 9, "ordinary transverse cap comparison" (l.6864).
CP: yes. Size: L.
Proof sketch: counit bar f(rf)^n r for f -| r inserted between i and j^R; each reduced entry contributes delta >= 1 (Lemma 9.1) against shift -n; Prop 9.2 identifies cells with nonnegative shifts of the Homs (11.3). Block f_0: L -> D (all three legs even, no other families) gives summand f_0 r_0 of fr; substituting it gives hom_B((y,x), b), which at b is the regular module = free left R'-module; the counit on this summand is the empty-filling unit map. Cofiber removes this summand; everything else keeps the cell bound; pass to skeleta and filtered colimit.

### Section 11.2 preliminaries (l.6871-6903)
- D(l) = N (x)_{R'_o} hom_{C(-Y')}(e, l)_o, exact in l (l.6873-6876).
- Reduction to H(N) bounded above in h: R'_o has a dg model in h <= 0 ("every seam term of the vacuum gluing has cohomology in h <= 0 by Section 5 and Proposition 9.3"), good truncations tau^h_{<=b} N are submodules, N = filtered colimit (l.6877-6885).
- Node of W_i = separating torus between the product over the pants and the cable region. H_1(W_i; Z) free of rank 3, rank H_2 = 2, and the boundary tori generate H_2(W_i; Z) (l.6886-6903). So all lift translations come from exterior boundary tori.
CP: yes. Size: S-M (algebraic truncation S; homology computation M because it needs the explicit manifolds).

### Lemma 11.3 (l.6904-6958)
(1) If l avoids the nodes and consists of regular fibers, straight families in leg collars, and at most one bare exceptional core per cable region, then H(D(l)) is in delta >= 0 (regular and straight framings); if some cable region contains exactly one exceptional core, D(l) = 0 for every framing.
(2) If H(N) is bounded above in h, then for each fixed pair of liftable links l, H(D(l)) is bounded above in h uniformly over lifts.
Deps: Proposition 5.1 (vacuum blocks; orthogonality of the one-core block), Theorem F:4.4 (lift cancellation of paired sweeps, bidegree (2m,-2m) of the leading coefficient, end-insertion equality, invertibility modulo smaller width, regularity at the vacuum), integral generation of H_2 above, (implicitly) Theorem 8.5(1) for unit t at width zero.
CP: yes. Size: L.
Proof sketch: (1) hom from the vacuum of an elementary link is a retract of a sum of unshifted free modules in the vacuum block, zero in a block orthogonal to the vacuum. (2) width zero: vacuum projection is in the thick subcategory generated by the vacuum; lifts are moved by invertible torus insertions. Induct on node width m > 0: s = product of the two leading sweep coefficients, bidegree (2m,-2m), zero lift displacement; s acts locally nilpotently on H(D(l)) (its action at the e-end is the w^{-m} coefficient of a regular series, i.e. zero; the two end actions differ by a filtration-lowering operator); cone(s) is of smaller width so bounded above by induction; so s is injective in high h; injective + raises h + locally nilpotent forces vanishing in high h.

### Lemma 11.4 (Through-state lemma) (l.6970-7063; negative-stack remark l.7064-7067)
Statement: W = liftable stack on the four-holed page with only positive braid crossings in the node annulus (or positive closed braid in the unlifted annulus). All-through state = r > 0 parallel essential nonperipheral circles of one family, times a product P of peripheral powers. Hypotheses: only the r circles participate in switches; each annulus between consecutive parallels has a spanning switch; every switched state has smaller width. b = shift of the through state, s = delta(b). If W has perverse degrees >= s, there is a triangle (L(r) [x] P)<b> -> W -> U with U in perverse degrees >= s and all simple factors of U of smaller width. The bottom quantum layer of W<-b> is nabla(r) [x] P in degree zero.
Deps: Propositions 7.2, 7.3 (fully faithful comparison in quantum degree zero with representations; Hom vanishing in negative quantum degree; perverse t-structure), Section F:4.1 (centered degrees), [43] Jantzen (good-filtration criterion), tilting theory for SL_2.
CP: yes (used at l.7126 in Lemma 11.5 and l.7561 in Section 11.6). In char 0, nabla(r) = L(r) and the good-filtration/tilting part (l.7049-7062) is trivial; the state count and character computation are still needed to show the map from L(r) is nonzero on bottom perverse cohomology.
Size: L (M for the combinatorial/character part given the categorical comparison).
Proof sketch: filter W<-b> by quantum shift (semiorthogonal since Homs of negative quantum degree vanish). j switches shift by (-j, j) before delooping; minimum quantum shift 0 is reached exactly by states with j switches producing j contractibles; these are indexed by sets of disjoint adjacent pairs of parallels with a nonempty subset of spanning chords each. Euler character of the layer: dim(P) sum_i (-1)^i binom(r-i, i) v^{r-2i} = ch nabla(r). Tilting resolution in nonpositive degrees gives Ext vanishing from Weyl modules, so Y has a good filtration, so Y = nabla(r) [x] Q, and Q = P by the surjection from V^{(x)r} [x] P.

### Lemma 11.5 (Exceptional-tube lemma) (l.7075-7152)
Statement: in a solid torus with longitude-meridian coordinates and regular slope X = (2,1): a pure label on longitude parallels (any fixed signed degree) is generated, with shifts delta >= 0, by regular fibers surrounding at most one bare exceptional core. Same with one extra slope (3,1) outside the label, either orientation. With arbitrary shifts the elementary systems generate every perfect input for regular slope (2, +-1). Every term has exactly one exceptional core if the longitudinal class of the input is odd, none if even. Holds after placement in a lifted exterior with fixed boundary lift.
Deps: Lemma 11.4; annular heart and perverse orthogonality (Theorem 7.1, Props 7.2, 7.3); annular adjunction/reflection (F:1.1(2)); tilting complexes for L(n).
CP: yes (used in Section 11.5 at l.7187, 7286-7288, 7404-7405, 7420). Size: L.
Proof sketch: auxiliary slope Z = (1,1): Z(A) has perverse degrees in [-1,1] by induction on n using a tilting complex for L(n), a through-state count (2n positive crossings + one positive curl gives delta = -1) and adjunction; one-crossing triangles with smoothings X and the meridian in both orders give X(V^{(x)n}) lower bound -1; Lemma 11.4 on the (2n+1)-crossing diagram gives L(n+2)<b> -> X(V^{(x)n}) -> U with delta(b) = -1; rotating yields L(n+2) from terms with shifts >= 0; induct on width. (3,1): one more positive crossing with smoothings (3,1) and Z.

### Section 11.5 "The two-intersection test" (unnumbered; l.7153-7468)
Statement proved: if both page labels are simple, unshifted, and each has node count <= 2, then D(l) is supported in delta >= 0, all lifts. Base case for 11.6.
Components:
- Separating peripheral labels (l.7159-7182): odd cuff label = unshifted retract of (single blue core) x (scalar-degree-zero pure label); degree-zero labels go to thin collars and are retracts of sums of parallel powers by Theorem 8.5(1); red corrections kept near exterior cuffs via Lemma F:4.2.
- Zero intersections (l.7184-7189): Lemma 11.5 + Lemma 11.3(1).
- Coordinates (l.7201-7216): table x' = x + y (W_C), 2x + y (W_B); angular displacement a - b, a - 2b; at the q-filling u = -q, mu = x' + 2q, x' = 2u + mu.
- Four half twists (l.7218-7234): paths A, B0, H, I on the node torus with displacements (0,1/2), (0,-1/2), (1,-1/2), (1,1/2); involution iota(x,y) = (-x, 1/2 - y); relation h_A h_B0 h_H h_I = 1 for the framed 2-strand braid on the torus.
- Shifted cone (l.7236-7279): f: l<2,-2> -> l from the all-through resolution; kernel argument reduces to delta >= 0 for D(cone(f)<-1,2>), filtered by the last switch.
- Closures and framings (l.7281-7445), with the table at l.7449-7452:
  (L_I, U_I): 1 - 1 - 1 + 0 + inf; (L_H, U_H): 1 - 1 + 0 + 0 + 0 = 0; (L_I, hoop, U_H): 1 - 1 - 1 + 1 + 0 = 0.
- Two passes (l.7457-7468): nested kernel argument.
Deps: Lemma 11.3(1),(2), Lemma 11.5, Theorem 8.5(1), Lemma F:4.2, Section F:4.1 conventions.
CP: yes. Size: XL (framing bookkeeping on explicit 3-manifold charts; needs a framed-link diagram calculus in Seifert pieces that does not exist in Mathlib).

### Section 11.6 "Crossing stacks in a mapping torus" (unnumbered; l.7469-7586)
Statement proved: for every pair l of simple page placements, D(l) is in delta >= 0, all lifts; hence every (11.3) has bound zero; hence Theorem 11.1 by Lemma 11.2.
Deps: Section 11.5 (base), Lemma 11.4, Proposition 7.3 (stacks are perverse), Lemma 11.3(2).
CP: yes. Size: L.
Proof sketch: generator of width 2m >= 4 = m returning arcs on each side, matching (m, b). Split m = m1 + m2, families (m1, b1), (m2, b - b1) on two page levels, all crossings positive, 2d = 2|m b1 - m1 b| crossings. Cycling level one around the mapping torus gives an isotopic negative stack S' with 2d' = 2|m b1 - m1 b + m2 c| crossings and through state (m, b + c). Lemma 11.4: g<d,-d> -> S with cone of smaller width; S' -> g'<-d',d'> with fiber of smaller width. For delta < 0: H^{h,q}D*(g) injects into H^{h+d+d', q-d-d'}D*(g'), which vanishes for |b1| large by the uniform h-bound on the fixed g'.

### Standing conventions of Section 12 (l.7590-7606)
k = field of constants, char 0; one color over B = k or finite color set I on a separated ray over B = k[r], |r| = (-2,2). Simultaneous translation over B[eta]/(eta^2), |eta| = (2,-2); derivative "partial" preserves delta, raises q by 2; horizontal = killed by partial. Off CP (translation not used for 1.2).

### Theorem 12.1 (l.7608-7615; proved l.8243-8286)
Statement: W^fin = N_f (x)_{R_f} K_f has cohomology in delta >= 0; horizontal classes in bidegree (0,0) = (x)_{i in I} k[v_i]/(v_i^2 - 1), cable profiles of Theorem 10.6 tensored with k_O, 1 -> n (x) k_O; no nonzero horizontal vectors with q < 0 in H^0_delta.
Deps: Theorem 12.2, Lemma 14.1, Theorem 10.6 (goodness), Lemma 10.3, (13.1) and Section 13.1.
CP: no (serves [M]). Only its first sentence (nonnegativity) overlaps with Theorem 13.1. Size: L.
Sketch: induction along the stages F1^chi -> ... -> R^chi; at each stage relative bar, positive-length layers have positive H^0 (Lemma 14.1), so no horizontal classes at q <= 0; translation preserves this bar filtration, so horizontal classes come from length zero.

### Section 12.1 setup (l.7622-7639)
R'_l = (R_{3^})_l for l = o, f; all eleven slot actions defined on R'; K_l restricted to R'_l computed by fractions; map R'_l -> K_l, 1 -> k_O. Definition of relative bound j (l.7633-7634); definition of "translation on a test module" (l.7637-7639).
CP: the l = f identification is used by Theorem 13.1 (see 0.3). Size: M.

### Theorem 12.2 (Elimination at the page) (l.7640-7645; proof l.7646-7953)
Statement: for l in {o, f}, K_l and cofib(R'_l -> K_l) have relative bound zero over R'_l; for X supported in delta >= 0, H^0_delta(X) -> H^0_delta(X (x)_{R'_l} K_l), x -> x (x) k_O is injective; if X has translation the map intertwines partial and identifies horizontal subspaces in every quantum degree.
Deps: Lemma 12.3, Lemma 12.4, (12.1), Lemma 12.5, Lemma 12.6.
CP: first two sentences in one color at l = f: yes (this is "the page estimate" in the proof of Theorem 13.1, l.8141). It follows from Theorem 11.1 by l.7688-7689. Translation part and several colors: no. Size: S for the needed part given 11.1; L for the rest.

### Lemma 12.3 (l.7659-7690)
Statement: V_l(g_B, g_C) = hom_{C(-Y')}(e, g_B cup g_C)_l has relative bound zero over R'_l, for checkerboard planar page generators (or their (0,0) summands), also ordered multicolor stacks.
Deps: Section 11 (one color, o), Lemma 10.4 (reduction mod r), Theorem F:4.4 (sweeps on the ray), restriction argument for f.
CP: only the last paragraph (o => f by restricting the localized test module to R'_o), one color. Size: S for that part; M for the ray.

### Section 12.2 resolution by annular placements (l.7691-7758)
Block labels w; U = (+)_w U_w; f: U -> D, right adjoint g; d = cofib(1_U -> gf), d_00 = 0; sigma = eta[1]; extension class t_f: f -> (eta f)[1]; t: 1_U -> sigma d; b = diag(sigma^{-1} 1_w on w != 0); dbar = cofib(b -> d). Off CP. Size: L.

### Lemma 12.4 (l.7759-7805)
Statement: for each word L_1...L_n in b, d, dbar, Ev(f L_1 ... L_n g) has cohomology in delta >= n.
Deps: Prop 7.2, Section 8.2 wire calculation (Lemma 7.4 first jet of the wire), Lemma 9.1, Prop 9.2, Prop 7.3, Lemma 10.4, Lemma 12.3. Off CP. Size: L.

### (12.1) skeletal filtration (l.7806-7817)
P_n/P_{n-1} = Ev(f D^n g), D = d[1]; block-0 summand of P_0 is X with counit = empty filling. Gives a second proof of the non-translation part of Theorem 12.2. Off CP (duplicate of Lemma 11.2).

### Lemma 12.5 (l.7824-7910)
Statement: the derivative on P is induced by maps P_n -> eta P_{n+1}; on layers it is, up to a common sign, sum_{j=0}^n Ev(f D^j t D^{n-j} g) (12.2).
Deps: square-zero pullback B^+ = B x_{B^sigma} B; comonad automorphism alpha; prism homotopy. Off CP. Size: L-XL (coherent simplicial homotopy in a stable infinity-setting).

### Lemma 12.6 (l.7912-7945)
Statement: on H^0_delta, (12.2) is injective on the complement of the length-zero summand X and on every positive length; zero on X, where the derivative is that of X.
Deps: Lemma 12.4, Lemma 12.5; char 0 (coefficients c_j + 1 nonzero). Off CP. Size: M.

### Conclusion of proof of Theorem 12.2 (l.7946-7952). Off CP.

### Standing conventions and constructions of Section 13 (l.7954-8038)
- A = seam 3, H = {0,1,2} (three pants meeting seam 3); slots a (A-H), b (H to remaining seams); B = algebra of seams 4-7 sewn at internal slots. S_* classical vacuum algebras, R_* full; J_L, C_L, E_L = jet rings, classical annular algebras, full collar algebras at slots L. Final localization throughout.
- R_{3^} = B (x)_{E_b} R_H, R = R_A (x)_{E_a} R_{3^}, F' = B (x)_{C_b} S_H, F1 = S_A (x)_{J_a} F', F2 = R_A (x)_{C_a} F' (l.7978-7984).
- Diagram (13.1): F' -> F1 -> F2 -> R (upper), F' -> R_{3^} -> R (lower), commutes (l.7990-8001).
- Localization facts (l.8003-8014): F_loc (x)_F G = G_loc.
- Strictness (l.8015-8038): F' -> R_{3^} strict (Theorem 8.5 at the two b-cuffs of each H pant: proper-subset case); F1 -> F2 -> R composites of strict changes: (1) at A, S* -> S# -> R_A (Theorem 8.5(3), full boundary, needs first-jet inversion); (2) at the three H pants, E (x)_C S_H -> R_H one pant at a time (full boundary). Strictness survives sewing: X (x)_F cofib(F -> G) = X (x)_U cofib(U -> U').
Deps: Theorem 8.5(1)-(3), definition of strict (l.5411, l.3806), Prop 5.1/Section 5 vacuum sewing.
CP: yes. Size: L.

### Section 13.1 Sector decomposition (unnumbered; l.8039-8127)
- b_{i,j}: degree-zero class at seam i, color j: one boundary-oriented torus sheet on every free leg, seam core as bounding chain. b_{i,j}^2 = prod_{e incident to i} t_{e,j} (pants trace-product formula, two-leg cable formula; "calculation preceding Lemma 10.5"). u_j = prod_{i=0}^7 b_{i,j} / prod_e t_{e,j}; u_j^2 = 1 (l.8043-8058; also (10.1) l.6367-6377).
- Centrality (l.8060-8077): ad of each factor is locally nilpotent on cohomology of each algebra from F1 on; hence ad(u_j) locally nilpotent; L_u - R_u diagonalizable with eigenvalues 0, +-2; so u_j is central on cohomology.
- Splitting (l.8081-8094): p_chi = prod_j (1 + chi_j u_j)/2; algebras F1, F2, R and the maps and bimodule cofibers split; F' -> F1^chi is an equivalence for each chi (F1 free over F' on b_A^{0,1}; u_j = c_j b_{A,j}, c_j a unit from F').
- Sign of the empty filling (l.8096-8127): u_j k_O = k_O. Numerator and denominator of u give the same oriented framed cylinder filling; their bounding chains differ by [Y]; lift differences live in H^1(Y x I, Y x dI) = H^0(Y); effect on k_O is through H^0(Y) -> H^1(O, Y), zero since O and Y are connected.
Deps: (10.1), Lemma 10.5 and the calculation before it, Theorem 10.6 (N-side sector), Theorem 8.5(2) (classical pants algebra finite etale).
CP: yes. Size: L (M for the pure algebra, see C).

### Theorem 13.1 (l.8132-8155)
Statement: (one color either field, or separated ray) W^fin = N_f (x)_{R_f} K_f has nonnegative delta-cohomology; (-) (x) k_O: H^0_delta N_f^+ -> H^0_delta W^fin is injective (at bar length zero); hence A_f -> H^0_delta W^fin is injective and the vacuum is nonzero. Disjoint unions: same bound, vacuum nonzero.
Deps: Theorem 11.1 (+ stage-f transfer, see 0.3; on the ray Theorem 12.2), strictness of F' -> R_{3^} and F' -> R^chi (Theorem 8.5), sector decomposition 13.1 (k_O in K^+), commutativity of (13.1), Theorem 10.6.
CP: yes. Size: M given the inputs.
Proof sketch: Lower path: for T >= 0 over F', T (x)_{F'} R_{3^} is >= 0 with the same H^0 (strict); then (x)_{R_{3^}} K is >= 0 and the unit injects on H^0 (page estimate). This computes T (x)_{F'} K, so each K^chi has bound zero over F', and the injection lands in T (x)_{F'} K^+. Upper path in sector chi: F' = F1^chi -> R^chi is strict; bar of N_f^chi (x)_{R^chi} K^chi relative to F' has layers (M (x)_{F'} D^{(x)n} (x)_{F'} K^chi)[n] >= 0; so length zero injects on H^0; in the + sector compose with the lower-path injection.

### Proof of Theorem 1.2 (l.8156-8180). See 0.2. CP: yes. Size: L (the tracing of c_j through six comparison maps is the hard part).

### Section 14 conventions (l.8184-8193). char 0; R, N, K after final localization. Off CP.

### Lemma 14.1 (l.8194-8241)
Statement: F -> G an individual change after F1; X a right F-module with translation, H^{delta<0}X = 0, H^0_delta X good (Def 10.2). Then X (x)_F (G/F) has bound one and its H^1_delta is positive for the slot actions, with induced translation.
Deps: Def 10.2, Lemma 10.3, Lemma 10.8, Theorem 8.5(2) (S finite etale over T_i). Off CP. Size: L.

### Proposition 14.2 (l.8297-8452)
Statement: (x)_{j in J} W_j^fin has cohomology in delta >= 0; kernel of simultaneous partial in delta = 0 vanishes for q < 0 and equals k^{Omega^I} at q = 0 via profile representatives; specialization at r = 0; regularity at full collision with restriction along the diagonal Omega -> Omega^I; compatibility of collision/descent with the lattice lift; forward localization injective on horizontal (0,0) classes.
Deps: Lemma 10.1, Theorem 10.6, Lemma 10.3, Lemma 10.8, Lemma 14.1, Theorem 12.2, (13.1), Prop F:3.6, Lemma 6.1, Theorem 6.8. Off CP. Size: XL.

### Corollary 15.1 (l.8458-8496)
Statement: over the DVR V of a pin at good reduction, the one-color comparison is defined over V; H^0_delta W_V^fin is torsion-free and H^0_delta W_V^fin / pi injects into H^0_delta W_k^fin; vacuum and sign profiles have representatives over V.
Deps: Theorem 13.1 (residue field, H^{-1}_delta = 0), integral form of the theory (F Section 2.5). Off CP. Size: M-L.

### Theorem 15.2 (Profile theorem) (l.8503-8564)
Four-part summary for [M]: (1) the map V -> W^fin preserves vacuum, commutes with partial and (one color) with beta; (2) ker partial on H^{0,0}W^fin = k^Omega resp. k^{Omega^I}; (3) charge projection, collision, affine horizontality; (4) integrality at good reduction.
Deps: Prop 14.2, Cor 15.1, Theorem 13.1, Prop 5.3, Prop 5.4, Lemma 6.1, Theorem 6.8, Lemma F:3.7, Prop F:6.8 (beta). Off CP. Size: L.

## B. External results used as black boxes

### [F] citations in range, checked against the companion

1. **(F:1.1)** coend formula, used l.6817-6818 "cut along the same three annuli with the specified empty configurations and apply (F:1.1)". F l.257-261 (Theorem F:1.1(3)): hom((x,y),(x',y')) = coend_{a in A(S)(p,p')} hom(xa, x') (x) hom(y, a y'). With p = p' = empty the index category is C(S x I; empty, empty), which is the annular category L^c. Matches after the adjunction rewriting at l.6807-6809. Caveat: Theorem F:1.1 is stated "Over a field of characteristic zero" (F l.238-239), while Section 11 is announced for "characteristic zero or at good odd reduction" (l.6732). For the good-reduction case the main paper needs the integral form of F Section 2.5 (F l.1547 ff.), which is a paragraph-level sketch, not part of the theorem statement. Not an issue for the char 0 critical path.
2. **(F:1.2) and Theorem F:1.1** at l.6829-6830 ("the two opposite bends at the edge of the common page in (F:1.2), using the signed and lifted comparisons of Theorem F:1.1"). F l.270-273: pasting coend over n in C(N; p) of E1(L cup n) (x) E2(nbar cup L'){|p|/2}. Matches the shape of (11.2) with N = F x I and E1, E2 product caps (F:1.1(4) first sentence). The specific claim that (11.2) is an identification "as a functor on B^op" with the stated balancing is the main paper's own argument.
3. **Theorem F:4.4** at l.6934, 6939, 6951 and (implicitly) l.7676-7680. Used for: (i) "their lift translations cancel and their bidegrees add to (2m, -2m)"; (ii) "coefficientwise end-insertion property"; (iii) regular at the vacuum; (iv) "s invertible in the quotient by factorizations through smaller width". F l.2456-2497: (i) "The paired sweep P_g = T_g T_{g^-1} preserves a prescribed lift"; "At center i the pole order of P_g is at most m_i. For m_i > 0 the coefficient of (u - z_i)^{-m_i} has bidegree (2m_i, -2m_i)"; (ii) "On a geometric tangle in the collar with fixed configurations at its two ends, insertion at either end gives the same arrow in cohomology" and "On Hom cohomology between geometric tangles, left and right actions of each residue ... differ by a locally nilpotent operator"; (iii) "If the collar has no intersections, P_g is regular"; (iv) "is an isomorphism up to grading shift in the Verdier quotient by the thick subcategory generated by tangles factoring through configurations of smaller color-i width". All four uses match. Small mismatches: the main paper speaks of "the product of the leading sweep coefficients for the two orientations" with "each pole has order at most m/2" (l.6933, 6944-6945); F:4.4 only states the bound m for the paired sweep, the m/2 bound for a single oriented sweep is in the proof (F l.2817-2822, theta_{m/2}(d) of bidegree (m,-m)), and single sweeps T_g are defined only as unlifted operations on pages with nonempty boundary. Harmless. Hypothesis "with 2 invertible" (F l.2457) is consistent with "good odd reduction".
4. **Section F:4.1** at l.6993 (centered degrees). F l.2230-2244: w(D) = lk(D, D^+), (h,q)_cent = (h,q) + (w/2, -w/2). Matches; F l.2367 "Each uncentered positive blue curl has shift (0,-1)" matches the curl shift delta = -1 used at l.7102, 7126, 7304.
5. **Lemma F:4.2** at l.7179 ("the remaining boundary tori supply generators of H_1, and Lemma F:4.2 applies"). F l.2371-2375: for H_1(M; Z) without 2-torsion, a closed framed bare link with zero mod-2 class admits any orientations, red curves make the weighted cycle nullhomologous, all presentations isomorphic in centered degrees. Hypothesis is verified in the main paper (H_1(W_i) free, l.6888-6894). The additional claim that the red corrections can be placed near the exterior cuffs is the main paper's (follows from generation of H_1 by boundary tori). Matches.
6. **Theorem F:1.1** (ordinary filling map) at l.8169: F:1.1(4) "There is a linear map from ordinary fillings ... to its cohomology ... A transverse filling maps to the length-zero pairing at its actual cut tangle" (F l.278-281). Matches the use.
7. **Proposition F:3.6** at l.7603-7604: "The affine collision comparison in Proposition F:3.6 also uses a separate connection in each variable." F:3.6 (F l.2103-2117) is the collision expansion e_{I,J}; the connections nabla_i are introduced in Lemma F:3.7 (F l.2172-2176), not in F:3.6. Mis-citation, off CP. At l.8413 "As in Proposition F:3.6, use the complex V_{I,pi} with the lifts summed within each group": V_{I,pi} appears in the proof of F:3.6 (F l.2118-2120), not its statement. Off CP.
8. **Lemma F:3.7** at l.8521-8522, 8550: matches F l.2172-2180 (horizontal = all nabla_i vanish and uniform-translation invariant; preserved by collision; char 0). Off CP.
9. **Proposition F:6.8 / "last-ball operation beta"** (l.8509-8510, 8545-8547): F l.4205. Not checked in detail; off CP.
10. **Lemma F:5.3** (implicitly, via Section 10.1 ordinary localization and l.8003-8011): F l.3155-3158 "the cohomology of the localized morphism complex is obtained by taking ordinary fractions with the target actions, or equivalently with the source actions". Consistent with the use at l.8005-8011.

### Bibliography citations in range
11. **[43] Jantzen, Representations of Algebraic Groups, 2nd ed.** at l.7051: "By the good-filtration criterion [43], the restriction of Y has a filtration by costandards". The criterion used: a finite-dimensional G-module Y with Ext^i(Delta(lambda), Y) = 0 for all i > 0 and all lambda has a good filtration (Jantzen II.4.16; Donkin's criterion). Standard and correctly applied. Also implicit: tilting modules T(n), V^{(x)r} is tilting, dim Hom(V^{(x)r}, nabla(r)) = [V^{(x)r} : Delta(r)] = 1, Ext^{>0}(Delta, tilting) = 0. All standard (Ringel, Donkin), no citation given at l.7049-7058. In char 0 not needed.

### Internal results outside my range used as black boxes (the lead should check them in other notes)
- Proposition 5.1 (l.2719): used at l.6787 (contracts vacuum algebras over slot algebras), l.6918-6919 ("a single exceptional core puts the link in a block orthogonal to the vacuum throughout the slot coend"). The whole "+infinity" column of the table at l.7450 rests on this orthogonality.
- Propositions 7.2, 7.3 (l.3934, 4202): fully faithful comparison of the quantum-degree-zero annular category with bounded derived representations, Hom vanishing in h > 0 or negative quantum degree, stacking is perverse exact. Used at l.6965-6966, 6996-6997, 7023-7026, 7546.
- Theorem 8.5(1),(2),(3) (l.5454-5486): strictness; "weight-zero parallel label in scalar degree zero is a retract ... of a finite sum of unshifted balanced core powers" (used l.7172-7173); S finite etale over jets.
- Lemma 9.1, Proposition 9.2, Proposition 9.3 (l.5762, 5805, 5850).
- Lemma 10.1, Lemma 10.5 with the preceding calculation, Theorem 10.6.
- "Standard" facts used without citation: a dg algebra with cohomology in h <= 0 has a model concentrated in h <= 0 and good truncations of modules are submodules (l.6880-6882); central idempotents lift uniquely through square-zero ideals (l.8087); simplicial prism homotopy for comonad automorphisms in a coherent setting (l.7866-7876); "tensoring in a stable category preserves finite limits" (l.7856-7857); long exact sequence of a pair with Poincare-Lefschetz duality (l.6895-6899).

### Derived / infinity-categorical level
All of Section 11-13 manipulates Ind-completions, relative tensor products of dg/stable categories over L, continuous right adjoints, coends, counit bars of adjunctions and "coherent" simplicial diagrams (l.6799-6831, 6844-6851, 7806-7812, 7866-7876). The companion F states its framework at the level of "enriched categories up to fully faithful ..." (F l.1307) and explicitly does not claim independence of the comparison equivalences from the moves (F l.283-285). The main paper uses, on the critical path: (a) functoriality of the coend description (11.2) in (y, x) on B^op with a specific balancing; (b) commutativity of the algebra square (13.1) "identify the algebra maps with their balancing comparisons" (l.7999-8001) as a commutative square of E_1 (A-infinity) algebras, strong enough that K restricted along both paths gives equivalent F'-modules. Neither is covered by a statement of F; both are asserted in the main text.

## C. Purely algebraic or combinatorial pieces that can be formalized early

1. **Chebyshev character identity** (l.7031-7048). C_r(v) = sum_{i=0}^{floor(r/2)} (-1)^i binom(r-i, i) v^{r-2i} satisfies C_0 = 1, C_1 = v, C_r = v C_{r-1} - C_{r-2}; with v = z + z^{-1}, C_r = sum_{k=0}^r z^{r-2k} = ch Sym^r V. Mathlib: Polynomial.Chebyshev.U exists (C_r(v) = U_r(v/2)); binomial sums. S. Also: sum_{a=1}^m (-1)^a binom(m,a) = -1; number of ways to choose i disjoint adjacent pairs among r points on a line = binom(r-i, i). S.
2. **Good filtration step** (l.7049-7058): for SL_2 over an algebraically closed field: if Y has a finite resolution by tilting modules in nonpositive degrees then Ext^{>0}(Delta(n), Y) = 0, so Y has a good filtration; ch Y = dim(P) ch nabla(r) forces all factors nabla(r); Y = nabla(r) [x] Q; dim Hom(V^{(x)r}, nabla(r)) = 1. Needs highest-weight category theory for SL_2 (not in Mathlib). L in general; S in char 0 (complete reducibility of SL_2 reps, or of sl_2-modules, which Mathlib partly has).
3. **Uniform-bound lemma** (l.6955-6957, also l.7684-7685): M a bigraded module, s an endomorphism of bidegree (2m, -2m), m > 0, locally nilpotent, injective on M^{h,*} for h > h_0. Then M^{h,*} = 0 for h > h_0. S.
4. **Kernel argument** (l.7266-7277): f: M -> M' of bidegree (2,-2) (same delta), family indexed by lifts, H bounded above in h uniformly; if the shifted cone has cohomology in delta >= 0 then M has cohomology in delta >= 0. S (a long exact sequence chase). Formalized as `KernelArgument.lean` (`ExoticS4.Lib.Homological.RayReduction`: `CohHLE_bishift`, `CohGE_of_cone_of_CohHLE`, `CohGE_zero_of_cone_of_CohHLE`): given r : Hom (bidegShift C (-2) 2) C with (cone r).CohGE -1 and C.CohHLE M, C.CohGE 0. The cone/kernel bookkeeping is discharged by `CohGE_of_cone_CohGE_of_CohHLE_injective`; `bishift` vs `bidegShift` defeq fails (sign exponent differs), so the statement uses `bidegShift` directly. The family-of-lifts bookkeeping and the kernel-to-cone identification (the actual paper argument that the kernel of r inherits the bound) is NOT yet formalized.
5. **Injection from a cofiber bound** (l.6747-6752) and the **relative bar bound** (l.3800-3812, 5574-5577, 8146-8152): for dg algebras A -> A' with cofib of bound one on both sides, M (x)_{A'} L has bound d if L has bound d over A, and the length-zero term M (x)_A L -> M (x)_{A'} L is injective on lowest cohomology. Needs derived tensor products over dg algebras with an auxiliary grading and the normalized relative bar filtration. M-L; Mathlib has no derived tensor over dg algebras, so this is a "new small theory" item. It is used everywhere and should be an early blueprint node.
6. **Commutator identities and involution argument** (l.8073-8077): ad(vw) = L_v ad(w) + R_w ad(v); ad(v^{-1}) = -L_{v^{-1}} R_{v^{-1}} ad(v); if u^2 = 1, char != 2 and ad(u) is locally nilpotent then ad(u) = 0. I verified the identities by hand (see D, sanity checks). S. Formalized: `Commutator.lean` (`ad_mul`, `ad_inv`, `ad_sq_of_sq_eq_one` — see that file for the full list) and `Toolkit.lean` (`central_of_sq_eq_one_of_ad_locallyNilpotent`). The commutativity half of the 13.1 centrality step — `adEnd (u*v)` is locally nilpotent when `u*v = v*u`, `adEnd u`, `adEnd v` are — is in `AdLocallyNilpotent.lean` (`adEnd_mul_locallyNilpotent`, with `adEnd_commute`, `adFactor_commute`). Also formalized: `adEnd_list_prod_locallyNilpotent` (the pairwise-commuting finite-list form). What is not formalized: the cohomology-level statement of `ad` locally nilpotent on cohomology (the paper's actual 13.1 step happens on cohomology, not on a plain ring).
7. **Sector splitting** (l.8081-8094): for a graded algebra with central involutions u_j (char != 2), p_chi = prod (1 + chi_j u_j)/2 are orthogonal central idempotents summing to 1; F'[b]/(b^2 - tau) with u = c b, u^2 = 1, c a central unit, is F' x F' and each projection restricted to F' is an isomorphism; inverse = 2^{|I|} x (constant coefficient). S at the level of H^*; M to lift to dg algebras (splitting End of the regular module).
8. **Classical pants algebra is free of rank 2 over squared traces** (implicit at l.8088-8089, from Theorem 8.5(2)): PGL_2 character functions of F_2 over k[x^2, y^2, z^2]_loc are generated by b = xyz with b^2 = x^2 y^2 z^2. Explicit invariant theory; S-M. (My reconstruction of what "localized classical pants formula" means; consistent with b_{i,j}^2 = prod t_{e,j}.)
9. **Crossing counts** (l.7501-7533): families of classes (2m_1, b_1), (2m_2, b - b_1) on a torus have |det| = 2|m b_1 - m_1 b| intersections; after b_1 -> b_1 + c the count is 2|m b_1 - m_1 b + m_2 c|. Verified. S.
10. **Torus braid relation** (l.7218-7234): in the (framed) 2-strand braid group of T^2, the four half twists along A, B0, H, I satisfy h_A h_B0 h_H h_I = 1, via T^2/iota = pillowcase and the relation in pi_1 of the four-punctured sphere. M (needs configuration spaces of surfaces; could be stated purely group-theoretically using a presentation of B_2(T^2)).
11. **Homology of W_B, W_C** (l.6886-6903): H_1 free of rank 3, H_2 generated by boundary tori. M (Mayer-Vietoris / Wang sequence for mapping tori; Mathlib lacks these, but the statement is a finite computation with the monodromy matrix).
12. **Connectedness lemma** (l.8116-8120): for connected W with connected boundary Y, H^0(Y) -> H^1(W, Y) is zero. S.
13. **Transcendence** (l.8177-8180): A a domain containing an algebraically closed field k of char 0, t in A not in k; then 1, t, t^2, ... are k-linearly independent, also in any localization of A. S. (The geometric input "t has nonvanishing differential on a smooth geometrically integral chart" is Lemma 10.1.)
14. Off path: Lemma 12.6 combinatorics (e_c -> sum (c_j + 1) e_{c + e_j} is injective in char 0), S; DVR torsion-freeness from vanishing H^{-1} of the residue fiber (l.8489-8496), S; square-zero pullback B^+ = B x_{B^sigma} B (l.7846-7859), M.

## D. Gaps and suspicious steps, ranked

### Fatal-if-wrong, on the critical path

D1. **The equality L(c_j) = Rt(t^j) has a 12-line proof (l.8162-8173).** It must follow one geometric class through: Lemma F:5.3 localization, the inverse of the Theorem 5.A equivalence, pi_0, Lemma 6.1, the Theorem 6.8 map (which itself inverts the equivalence of Lemma 6.6, interchanges handles by Lemma 6.3 and applies the cap transformations of Lemma 6.7, l.3751-3760), and final localization. The text says only "The vertical comparisons act away from the cap, and both they and the localization maps preserve the units" (l.8170-8171). Missing: (i) a statement in Theorem 6.8 that the map is linear over, or at least compatible with, insertions in the polygon caps (Theorem 6.8 as stated at l.3742-3750 says only "vacuum-preserving" and lists commutation with scalar changes, r, partial, beta; it does not say it commutes with torus insertions on polygon 0); (ii) the identification of the geometric paired-torus insertion in N with the element t in A_f: "By Theorem 10.6 this insertion in the polygon coefficient is t^j" relies on the phrase "powers of polygon squared traces to their insertion on the vacuum" (l.6382) and on F:4.4 ("its value at u = z_i is the paired color-i torus insertion on the width-zero band"), plus E_2-multiplicativity (l.6412-6416) for the j-th power; (iii) agreement of the framing/orientation convention of Theorem 1.2 ("On reversing orientation reverse one normal by a constant reflection", l.270-271) with the "paired torus" of F:4.4. The lead should have whoever reads Sections 6 and 10 confirm (i) and (ii). This is the single place where the closed 4-manifold class is tied to the algebra; if the comparison maps do not carry c_j to t^j n (x) k_O the theorem is unproved.

D2. **Framing and shift bookkeeping in Section 11.5 (l.7289-7456).** The bound delta >= 0 for the two-intersection case depends on the integer table at l.7449-7452, whose entries are derived in prose from pictures (Figures 7, 8) with half-twist counts ("The two rotations thus add to -2 pi in the oriented normal bundle. This is one negative twist relative to the torus framing, contributing +1 to delta", l.7330-7332; "Consequently L_H has bound zero and L_I has bound -1", l.7361-7362). The paper itself says "one framing twist can change whether a term satisfies the bound" (l.7199-7200). Row 1 has finite part 1 - 1 - 1 + 0 = -1 and is rescued only by U_I containing exactly one exceptional core, which in W_C is arranged by a parity-dependent choice of which peripheral the short chord closes ("Choose the peripheral q when the number of existing q-parallels is even and the ordinary peripheral when it is odd", l.7401-7402). That choice relabels p_0, p_1 and so interchanges roles on the Q side; the text asserts the P-side bounds (L_H: 0, L_I: -1) and the hoop (+1) are unaffected, and treats both sub-cases for U_H (l.7406-7421). I could check the arithmetic of the table and the slope computations (x' = 2u + mu; x' - q = 3u + mu; a - b = 1/2, 3/2 on I, H; a - 2b = 2 - epsilon on the displaced H) and they are internally consistent, but the framing claims cannot be verified from the text alone. Any off-by-one here breaks Theorem 11.1. For formalization this is the hardest part of Part IV: it needs a rigorous calculus for framed links in explicit Seifert pieces.

D3. **Lemma 11.3(1) proof is four sentences for the base of the whole estimate (l.6912-6922).** "In every contributing block the projection of the elementary link is a retract of a finite sum of vacua with combined shift zero." This needs: regular fibers and straight collar families become, after leg localization, retracts of unshifted sums of vacua (Theorem 8.5(1) covers "weight-zero parallel label in scalar degree zero" on a torus band; regular fibers in the interior of a Seifert piece and labels of nonzero signed degree need the "insert a parallel family and its dual ... and take the identity retract" trick, l.6913-6915), with total shift exactly zero. No degree computation is shown. And "a single exceptional core puts the link in a block orthogonal to the vacuum throughout the slot coend" is attributed to Proposition 5.1. Both must be checked against Section 5.

D4. **Commutativity and coherence of (13.1) (l.7989-8001).** The proof of Theorem 13.1 computes T (x)_{F'} K via the lower path and then uses the result for K restricted along the upper path. "The diagram commutes" is justified by "place the B and S_H factors on their collars before localization. Both composites apply the inclusion S_H -> R_H, sew the b-slots to B and insert the unit of R_A." This is a statement about maps of derived (bar-constructed, localized) algebras; a homotopy-commutative square of dg algebras together with a compatible equivalence of the restricted modules is needed. Likely true, but it is asserted, not proved, and F provides no general statement that covers it.

### Serious

D5. **Stage o versus stage f.** Theorem 11.1 is at ordinary localization; Theorem 13.1 uses final localization. The transfer (l.7962-7964) needs K_f = R'_f (x)_{R'_o} K_o as left R'_f-modules, i.e. the first jets act on K through R' and inverting them on K is extension of scalars; l.7630-7631 says "At stage f this uses the first-jet collar identifications of Section 8". Not spelled out; also needs the Ore-type statement l.8005-8011 for non-central (only cohomologically central up to nilpotent commutator) denominators.

D6. **Lemma 11.3(2), width-zero case (l.6923-6930).** "Its vacuum projection belongs to the thick subcategory generated by the vacuum" for an arbitrary link disjoint from the nodes: this is a finiteness statement for arbitrary links inside Seifert pieces after leg localization. It is attributed to nothing; presumably Section 5 (Theorem 5.B / Proposition 5.1). Also "Composing with the opposite insertion in either order acts by the invertible ordinary slot class t. (At width zero, working in the leg-localized sewing, this placement on the target is a unit by construction.)" (l.6926-6928): the torus insertion acts on the link l (target), where invertibility of t requires the denominators to act at l; yet l.6839 says "The estimates do not require denominator actions at g_B cup g_C" and (11.3) localizes only at e. The parenthesis is the only justification. Possible inconsistency in what is localized where.

D7. **Lemma 11.3(2), local nilpotence over the tensor with N (l.6946-6949).** The argument filters D(l) by the bar for (x)_{R'_o}; s acts on the last factor. It needs s (acting at the l end) to commute with the left R'-action up to coherent homotopy so that it acts on the bar, and local nilpotence on H of each layer N (x)_k R'^{(x)n} (x)_k hom(e,l) (Kunneth over the field, fine). Fine in outline; the uniformity "over the lifts on the two pieces" of the induction is asserted by "Exterior torus translations preserve the construction and its shifts".

D8. **Lemma 11.2 relies on Section 9 statements proved for a different purpose.** "Proposition 9.2 identifies the resulting cells with shifts and summands of the Homs in (11.3)" (l.6849-6850): Prop 9.2 (l.5805-5811) gives representable presheaves hom_B((y,x),(y0,x0)) with x0, y0 images of pure labels, before localization; (11.3) is localized at e and is a Hom in C(-Y'), using full faithfulness of sewing "on these pairs and on the perfect subcategory they generate" (l.6820-6821). "Taking fractions at the vacuum preserves the filtration" (l.6851) needs exactness of localization on left modules (fine by F:5.3). The identification of the counit on the block-0 summand with the "ordinary vacuum map" uses "The ordinary transverse cap comparison" (l.6864), not otherwise named.

D9. **Centrality proof (l.8060-8070)** depends on "On each seam factor the boundary placements commute with the unlifted arrows. Forgetting a fixed lift is injective there". No reference; this is a statement that b_{i,j} is central in the cohomology of the seam vacuum algebra R_i. Then "On the sewing bar a commutator lowers skeletal degree once its action on each term is zero on cohomology": requires ad(b) to be defined on the bar complex compatibly (b placed "at the seam itself").

D10. **"F' -> F1^chi is an equivalence" (l.8088-8094)** needs c_j (product of the b_i for i != A divided by all t_e) to be a central unit on cohomology of F' with c_j^2 = (b_A^2)^{-1}; i.e. b_A^2 = prod of the three a-slot t's must already have a square root in H^0(F'). The text says "all the other factors in u_j are already units from F'". Consistent (c = u b_A^{-1} is central in H(F1) because u and b_A are), but centrality of c in F' alone is not addressed; fine if one argues inside F1.

D11. **Lemma 11.4 in the form used in 11.6.** The lemma's hypothesis "in every annulus between consecutive parallels there is a switch whose surgery chord spans the annulus" is verified at l.7549-7560 only "eventually" as |b_1| -> infinity (fine, a subsequence is used). The negative-stack statement (l.7064-7067, used at l.7563-7568) is a remark without proof: "Filtering the fiber by switched states in the cube of resolutions forces all factors in both degrees to have smaller width." It needs that perverse cohomology of an object filtered by smaller-width states has only smaller-width simple factors (closure of "width <= w" under subquotients in the heart), which is plausible from the block structure but not stated as a lemma.

D12. **Induction measure in 11.6.** The induction is on the sum of node intersection numbers of the two simple labels, but the cone U from Lemma 11.4 has simple factors that are arbitrary simples of smaller width, possibly with peripheral labels changed and with nontrivial perverse shifts; the induction hypothesis is applied "By finite perverse truncations and composition series" (l.7574-7575). One needs the hypothesis for all simple placements of smaller width with all peripheral decorations and all lifts, which is how the statement is phrased (l.7470-7471), so this is fine provided the peripheral "thin collar" labels restored at l.7569-7572 do not change the count. Asserted ("cannot increase the node intersection").

### Minor

D13. Proposition F:3.6 is cited for "a separate connection in each variable" (l.7603-7604); the connections are in Lemma F:3.7. Off path.

D14. Theorem F:1.1 is a characteristic zero statement; Sections 11 and 13 claim results "at good odd reduction" using it (l.6732, 7961, 8132). Off path for Theorem 1.2, on path for Corollary 15.1 and [M].

D15. Notation clashes: r is both the right adjoint of f (Section 11.1, l.6845) and the ray parameter (l.7600, acknowledged at l.7723-7724); B is a twist locus (W_B), a category (l.6806), the coefficient ring (l.7599) and the algebra of seams 4-7 (l.7969); D is a category (l.6800), the test functor D(l) (l.6873), d[1] (l.7812), and cofibers (l.8149, 8200); H is a path, a set of seams, and cohomology; I is a path, an interval, and the color set; q is a puncture, the quantum degree, and a peripheral class; P, Q are categories and sides of the node (l.7201) and P is also a product of peripheral powers (l.6974) and the realization (l.7809). A formalization must rename.

D16. l.7032-7034: the Euler-sign formula is garbled in the text extraction; intended sum_{a=1}^m (-1)^a binom(m, a) = -1.

D17. "seam 3" is written Y_3, 3^, b3, 3b (R_{b3}, R_{3b}, R_{3^}) inconsistently by the PDF extraction (l.6785, 7626, 7978, 7996); all denote the algebra with seam 3 omitted.

D18. Theorem 13.1 claims "In one color, for any finite disjoint union of such fillings over either field ... from Kunneth" (l.8137-8138, 8155) in one clause. Not needed for 1.2.

D19. The statement "Suppose both page labels are simple and unshifted, and the count on each page is at most two" (l.7155) covers L(1) on a curve meeting the node twice and any L(n) on node parallels; L(2) on the intersection-2 curve has count 4 and goes to 11.6 with m = 2. This is consistent, but "pass" (l.7195) is defined only by a picture-level description.

### Sanity checks performed

- Chebyshev recursion for C_r (l.7048): correct; C_r = U_r(v/2).
- sum_{a=1}^m (-1)^a binom(m,a) = (1-1)^m - 1 = -1: correct. Count binom(r-i, i) of i disjoint adjacent pairs on a line of r points: correct.
- dim Hom(V^{(x)r}, nabla(r)) = 1: correct (multiplicity of Delta(r) in a Weyl filtration of V^{(x)r}).
- ad identities at l.8074: vwx - xvw = v(wx - xw) + (vx - xv)w, and v^{-1}x - xv^{-1} = -v^{-1}(vx - xv)v^{-1}: both correct. Diagonalizable + locally nilpotent implies zero: correct (char != 2).
- u^2 = 1 count (l.8058): each slot is incident to two seams, so prod_i b_i^2 = prod_e t_e^2: correct given commutativity. Incidence count: seam A has 3 legs, each H pant 3 legs (1 in a, 2 in b), seams 4-7 have 6 + 2x(internal slots) legs; with 11 slots = 3 (a) + 6 (b) + 2 (internal to B), total 22 seam-ends: consistent with 8 seams = 6 pants-type minus... (3 + 9 + 10 = 22, so seams 4-7 have 10 legs, e.g. two 3-leg and two 2-leg seams). Consistent with "pants trace-product formula and the two-leg cable formula".
- Decomposition count: W_B, W_C each have 2 Seifert pieces and one node; gluing along three annuli creates three more pants-type pieces; total 7 seams = 8 minus seam 3, and 2 + 6 = 8 internal slots = 11 - 3. Consistent with l.6709, 6773-6774 and with "sum of the transverse widths at the two nodes" being the only widths that matter for links placed in W_B, W_C.
- H_1(W_B): coinvariants of the half twist on H_1(F) = Z^3 identify p and q, giving Z^2, plus the circle: Z^3. H_1(W_C): Z^3 + Z modulo one primitive relation: Z^3. chi = 0 gives b_2 = 2. Correct.
- H^0(Y) -> H^1(W, Y) is zero for connected W, Y (l.8117-8119): correct by the long exact sequence.
- Shift arithmetic: four half twists x (1/2, -1/2) = (2, -2) (l.7237-7238); shifted cone <-1, 2> adds +1 to delta (l.7276-7278); Lemma 11.5 "-1 + 1 + 1 = 1" (l.7129) correct under the stated conventions (l.6968-6969); crossing number 2n + 1 for the (2,1) fiber around n longitudes (l.7122-7123) correct; table rows at l.7450-7452 sum as stated.
- Determinants 2d, 2d' (l.7511, 7533): correct. Through shifts (d, -d), (-d', d') consistent with (1/2, -1/2) per positive crossing.
- Exact-sequence logic of the chain at l.7580: both injections need only H^{delta<0} = 0 of the tested cone/fiber: correct.
- Logic of Theorem 13.1's bar argument (l.8146-8153): correct given strictness on both sides, relative bound zero of K^chi over F', and the splitting.
- Transcendence step (l.8177-8180): correct given Lemma 10.1.

## E. Dependency edges (range items; "CP" marks edges on the critical path)

CP edges:
- Thm 1.2 <- Thm 13.1, Thm 10.6, Lemma 10.1, Thm 5.A, Prop 5.4, Lemma 6.1, Thm 6.8, Lemma F:5.3, Thm F:1.1(4), Thm F:4.4 (regular value = paired torus insertion), Thm 8.5(1) (E_2 multiplicativity on jets, via 10.6)
- Thm 1.1 <- Thm 1.2, Thm F:1.1, Thm F:6.9, Prop 2.3, Freedman [3]
- Thm 13.1 <- Thm 11.1_f, Constr 13 (algebras, (13.1), strictness), Sec 13.1 (sector decomposition), Thm 10.6, relative bar lemma (l.3800-3812, 5574-5577)
- Thm 11.1_f (= one-color, stage f, first half of Thm 12.2) <- Thm 11.1, Sec 12.1 identification R'_f = (R_{3^})_f, Thm 8.5(1), Lemma F:5.3
- Constr 13 (strictness) <- Thm 8.5(2), Thm 8.5(3), Sec 5 vacuum sewing, Prop 5.1
- Sec 13.1 <- (10.1), Lemma 10.5 (and preceding calculation), Thm 8.5(2), centrality on seam factors (unreferenced), connectedness of O and Y
- Thm 11.1 <- Lemma 11.2, Sec 11.6
- Lemma 11.2 <- Constr 11.1 ((11.1), (11.2), (11.3)), Lemma 9.1, Prop 9.2
- Constr 11.1 <- Thm F:1.1(3),(4) ((F:1.1), (F:1.2)), Prop 5.1, Sec 2 (geometry of O, the four-holed page)
- Sec 11.6 <- Sec 11.5, Lemma 11.4, Lemma 11.3(2), Prop 7.3, Sec 11.2 truncation
- Sec 11.5 <- Lemma 11.3(1), Lemma 11.3(2), Lemma 11.5, Thm 8.5(1), Lemma F:4.2, Sec F:4.1, torus braid relation
- Lemma 11.5 <- Lemma 11.4, Thm 7.1, Prop 7.2, Prop 7.3, Thm F:1.1(2) (adjunction/reflection)
- Lemma 11.4 <- Prop 7.2, Prop 7.3, Sec F:4.1, [43]
- Lemma 11.3 <- Prop 5.1, Thm F:4.4, Sec 11.2 (H_2 generation, truncation), Thm 8.5(1)
- Sec 11.2 truncation <- Sec 5, Prop 9.3

Off-path edges:
- Thm 12.1 <- Thm 12.2, Lemma 14.1, Thm 10.6, Lemma 10.3, Sec 13 ((13.1), sectors)
- Thm 12.2 <- Lemma 12.3, Lemma 12.4, (12.1), Lemma 12.5, Lemma 12.6
- Lemma 12.3 <- Sec 11 (Thm 11.1 proof), Lemma 10.4, Thm F:4.4
- Lemma 12.4 <- Prop 7.2, Lemma 7.4 / Sec 8.2, Lemma 9.1, Prop 9.2, Prop 7.3, Lemma 10.4, Lemma 12.3
- Lemma 12.5 <- Sec 12.2 construction (t_f, t), comonad prism homotopy
- Lemma 12.6 <- Lemma 12.4, Lemma 12.5
- Lemma 14.1 <- Def 10.2, Lemma 10.3, Lemma 10.8, Thm 8.5(2), Constr 13
- Prop 14.2 <- Lemma 10.1, Thm 10.6, Lemma 10.3, Lemma 10.8, Lemma 14.1, Thm 12.2, Constr 13, Prop F:3.6, Lemma 6.1, Thm 6.8
- Cor 15.1 <- Thm 13.1, F Sec 2.5 (integral form), Lemma 10.1 (good reduction)
- Thm 15.2 <- Prop 14.2, Cor 15.1, Thm 13.1, Prop 5.3, Prop 5.4, Lemma 6.1, Thm 6.8, Lemma F:3.7, Prop F:6.8

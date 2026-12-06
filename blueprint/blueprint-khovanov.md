# Formalization blueprint: "Exotic four-spheres detected by Khovanov homology"

Source: `/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt` (8680 lines; "l.N" below is a line of this file). Companion [F] = "Gluing, sweep operators and skein width in dimension four", `/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt` ("F l.N"). Detailed per-section reading notes, which this file summarizes, are in `/tmp/spc4/notes-A-sec4-5.md`, `notes-B-sec6-7.md`, `notes-C-sec8-10.md`, `notes-D-sec11-15.md`, `notes-F-companion.md`. Small verification scripts are in `/tmp/spc4/scripts/`.

Status of this document: a reading of the paper as a referee would read it, organized as a dependency DAG. No Lean is proposed. Nothing here certifies the paper's claim.

## 0. Verdict in one page

1. **The main paper depends on [F] for everything.** The invariant that detects the tori is not the Morrison-Walker-Wedrich (MWW) skein lasagna module itself but the cohomology of a derived gluing complex V(X) built in [F], which receives a linear map from the MWW module. Every step of Parts II-IV of the main paper computes with Hom complexes, bar constructions, Verdier quotients and localizations of the (infinity-)categories C(M;p) of [F]. Results of [F] used: Theorem F:1.1 (all four parts), Lemma F:1.2, Lemma F:2.2, Prop F:3.1, Lemma F:3.2, Prop F:3.5, Prop F:3.6, Lemma F:3.7, Lemma F:4.1 (mis-cited as F:4.2 at l.1855), Lemma F:4.2, Lemma F:4.3, Theorem F:4.4, Lemmas F:5.1-F:5.4, Remark F:5.5, Lemma F:5.6, Sections F:4.1, F:5.2, F:5.3, F:5.4, Prop F:6.8, Theorem F:6.9 (and through it F:6.1-F:6.7).
2. **[F] is not literature; it is a second unrefereed manuscript, and its foundation is a sketch.** Theorem F:1.1 needs a homotopy-coherent action of an operad of 3-balls with exterior tangles on Khovanov tangle categories. No cited source provides that. [F] manufactures it in Section 2 from the homotopy-category-level movie functor of Ehrig-Tubbenhauer-Wedrich by a rigidity argument (F l.1001-1575). This is the single largest risk and the single largest formalization cost: it is a new theory, and Mathlib has none of its prerequisites (enriched infinity-categories, operads, factorization homology, dg categories with Verdier quotients, foams).
3. **The critical path is long.** Even restricted to one color, characteristic zero, and the bare conclusion "X_i is not diffeomorphic to S^4", the path contains about 110 nodes, of which roughly 35 are XL. The paper says (l.359-363) that Sections 14-15 and the multi-color and residue-characteristic clauses serve the companion [M]; we confirm that, with exceptions listed in Section 2 (a second formal color is still needed; Prop 3.4 proves a characteristic-zero statement by reduction mod l).
4. **Explicit computations check out.** Every explicit computation we tested is correct: the monodromy matrices, Table 1, the character-variety identities (3.2), the conic specialization and the mod-101 Euclidean algorithm of Prop 3.2 (reproduced exactly), the torsion (Z/2)^5, trace identities, degree counts, HH of k[X]/X^2 against Ext over the arc group. The paper is not sloppy at the level of arithmetic. The risk is concentrated in (a) the coherent foundations, and (b) a small number of short, picture-level or one-paragraph steps on the critical path, listed in Section 5.
5. **A shorter end-game exists.** The deduction of "not diffeomorphic to S^4" from Theorem 1.2 can avoid Theorem F:6.9, F:6.1 and the change-of-decomposition clause of F:1.1(4) by using three published facts about the ordinary module (diffeomorphism invariance, S_0^2(S^4) = Q, Manolescu-Neithalath connected sum formula). The paper takes the derived route instead (l.281-293). The blueprint records both.

## 1. Proof architecture

### 1.1 The manifolds

There are no handle diagrams and no Kirby calculus in the construction. X is assembled from Seifert-fibred pieces times intervals and circles.

- **O** (l.467-523). F = sphere with four holes p, q, y, z. Take the F-bundle over a pair of pants with monodromy the half twist sigma_1 of (p,q) over one cuff and the full twist sigma_2^2 of (q,y) over another. Glue (S^1 x D^2) x I onto the corner torus between seams 0 and 7 with meridian x_7 + 2 x_0. The result O is a compact 4-manifold whose boundary Y is a graph manifold: eight Seifert pieces ("seams", six of the form S^1 x pants, two "cable seams" with one exceptional fibre of order two) meeting along eleven tori ("slots"). Table 1 (l.580-595) records sections, relative Euler numbers and H_1(O) = Z^3.
- **Bars** (l.610-656). Four pieces S^1 x H x I-like "bars" are attached to Y along the seam pairs 03, 12, 45, 67, leaving collars of the slots exposed. Bars 03, 12, 45 are "handle bars" S^1 x H with H a 3-manifold with genus-two boundary carrying a marking by two "self circles" and one "external circle"; the "product bar" is H = (punctured torus) x I. Bar 67 is the "cable bar" (cable seam) x I. The gluing maps are specified by integer twists k in (2.2) and Table 2.
- **Polygons and caps** (l.658-715). The exposed boundary of W = O cup bars consists of strips T^2 x I alternating between match strips on bars and slot collars; they close up into four circuits ("polygons" 0-3), each a T^2-bundle over S^1 with monodromy a product of matrices T(k) = [[k,1],[-1,0]] with signs. The identities (T(2)T(1))^2 = T(1)^3 = T(0)^2 = -I and one negative match per circuit give trivial monodromy, so dW = four copies of T^2 x S^1, capped by four copies of T^2 x D^2.
- **X = W cup caps = O cup_Y Z**, Z = bars, collars and caps. The two descriptions are the "two cuts" of Figure 1.
- **Knot bars** (l.857-888). For a knot K let H(K) be the exterior of two parallel strands of a long knot with closure K; pi_1 H(K) = F(a,b) *_{ab = mu} pi_1 E(K). X(K0,K1) uses H(K0) at bar 03 and H(K1) at bar 12, product bar at 45, cable bar at 67.
- **The knots** (l.926-963). K(p) is the satellite with companion the torus knot T(2,p) and pattern the unknot D(0) in the solid torus complementary to a crossing circle J of the double-twist family D(n) = J(4,2n). X_i = X(K(p_i1), K(p_i2)) for a sequence of prime pairs chosen in Prop 3.3.

### 1.2 Why X(K0,K1) is a homotopy sphere, and homeomorphic to S^4

Theorem 2.2 / Prop 2.3 (l.816-907): van Kampen on the graph of spaces (vertex O, four bars; eight seam edges; four independent cycles). Lemma 2.1 shows the image P of pi_1(O) in pi_1(W) is abelian using the cable bar (forces p^2 = q^2) and the product bar 45; then the section relations read in H_1 force P = 1. The bar groups die because the self circles normally generate pi_1 H(K) (killing a, b kills the meridian mu = ab). So pi_1(W) is free of rank four on the polygon meridians m_j, which the caps kill. chi(X) = 2. Poincare duality, universal coefficients, Hurewicz and Whitehead give X ~ S^4. Freedman's theorem [3] gives X homeomorphic to S^4 (l.292-293). This part is classical in style and self-contained.

### 1.3 The surfaces

In X_i take the core torus C_0 = T_0^2 x {0} of the cap on polygon 0, with the product framing (Theorem 1.2, l.269-272). The surfaces are j pairs of parallel copies of C_0, the two members of each pair oppositely oriented, j >= 0. Each such surface is null-homologous and has chi = 0, so sits in bidegree (0,0).

### 1.4 The invariant

- Ordinary invariant: the gl2 skein lasagna module S_0^2(X; Q) of MWW [16], generated by framed oriented surfaces with input balls labelled by Khovanov homology classes, modulo isotopy, linearity and substitution (l.202-210).
- Derived invariant of [F]: for each oriented collared 3-manifold M with boundary points p a stable category C(M;p) generated by tangles (on a ball: the perfect Khovanov/Bar-Natan disk category); for a 4-dimensional piece U a module ("cap") K_U over C(dU); gluing along a 3-manifold is a derived tensor product (two-sided bar construction) over C(M) (Theorem F:1.1(3),(4)). V(X) is the resulting complex for closed X; P(S) is the complex of the punctured manifold at the empty link. There is a linear map S_0^2(X) -> H^*V(X) (F:1.1(4)). "Lifts" (null-homotopies of the Thom cocycle of the surface) are carried along; on homotopy spheres they exist and are unique up to homotopy (l.274-277).
- What is actually shown: Theorem 1.2, the images of the j-pair surfaces in H^{0,0}V(X_i) are linearly independent.

### 1.5 Why it is trivial on standard S^4

Ordinary route: any filling of S^4 misses a point, so lies in a ball and evaluates to a multiple of the empty surface (l.62-64); S_0^2(S^4) = Q.
Derived route used by the paper (l.281-300): P(B^4) = End(empty) = k by F:1.1(1),(4) and Lemma F:2.2. Gluing across a 3-ball with empty ends gives P(X_i # S) = P(X_i) tensor_C P(S), so H^*P(X_i # S) is infinite-dimensional or zero, never one-dimensional. Diffeomorphism invariance of H^*P (existence clause of F:1.1(4)) finishes. For handle decompositions: Theorem F:6.9 says a homotopy sphere without 1-handles has H^*P = vacuum line.
Note: closed evaluations are not vacuum lines even for S^4: End_{C(S^3)}(empty) has a class b in bidegree (-1,-2) (Lemma F:6.7), so H^*V(S^4) is nonzero in bidegree (-2,-2). The comparison has to be made on punctures, and the paper does so.

### 1.6 Why the classes are independent on X_i

Target: a complex W^fin = N_f tensor^L_{R_f} K_f and a commutative ring A_f, with maps

    H^{0,0} V(X_i) --L--> H^{0,0} W^fin <--Rt-- (A_f)_{00}

such that L(c_j) = Rt(t^j) (c_j = class of j torus pairs, t = squared trace on polygon 0), Rt is injective, and 1, t, t^2, ... are independent in A_f (l.316-324, proof at l.8156-8180).

Step by step:

1. **Tori are squared traces** (Section 4). In S^1 x U (U a surface with boundary), the bidegree-(0,0) part of the category of fibre-parallel curves is Rep(GL_2) (unlifted) or Rep(PGL_2) (lifted, winding zero); Hom spaces over S^1 x U are (O(GL_2^g) tensor Hom)^{GL_2} (formula (4.1)); a pair of oppositely oriented tori S^1 x gamma acts as t(gamma) = tr(G) tr(G^{-1}) = tr(G)^2 / det G (formula (4.2)), a function on the PGL_2 character variety of pi_1(U).
2. **Matched characters and rigidity** (Section 3). On the three handle bars choose SL_2 representations whose squared traces agree around each polygon (equations (3.6)-(3.7)). Prop 3.2: (1) with knot characters fixed, the solutions form a smooth surface on which all four polygon traces have nonzero differential; (2) no nonconstant rational curve of external characters passes through a generic solution (the knot data live on the genus abs(n)-1 character curve of D(n), n = +-2p; the remaining matching surface is a double cover carrying a nonzero regular 2-form, proved by showing the j-invariant of a genus-one fibration has degree 36). A chosen solution is a "pin".
3. **Width reduction** (Theorem 5.A). Cut along Y and along the Heegaard pages S^1 x Sigma of the handle bars, localize at the pin. A link crossing a cutting torus with positive width forces a pole of the paired sweep operator P_g(u) of Theorem F:4.4 whose leading coefficient is invertible modulo smaller width. A pole at a support point would, after rescaling, produce a nonconstant rational family of matched external characters, contradicting rigidity. So only links disjoint from the cutting tori contribute: V -> W^ini <-(equivalence)- width-zero sewing.
4. **Charges** (Theorem 5.B, Props 5.1, 5.4). Width-zero objects on a torus are sums of invertible "charge lines" indexed by the torus lattice; distinct charges or seam offsets are orthogonal. Projecting to charge zero gives a direct summand W^e computed with only the vacuum (empty link) on all cuts, with its full endomorphism algebras.
5. **Evaluate the knot exteriors** (Section 6, Theorem 6.8). A "vertical" factorization-homology model on transverse surfaces lets one cut off the knot exteriors and evaluate them at the fixed projective local system. Result: a vacuum-preserving map W^e = W^red -> W^clv = N tensor^L_R K, with R = End(empty on Y), K from O, N from Z.
6. **PGL_2 arc group** (Section 7, Theorem 7.1). This is where the annular Khovanov tensor category enters. The vacuum has many higher endomorphisms, and a length-s bar term shifts delta = h + q by -s, so positive-degree arrows can hit degree zero. To control them the paper identifies the heart, for the grading delta, of the solid-torus (annular) link category with even shifts: it is the symmetric tensor category Rep_gr(J^g), J^g = {g in GL_2[[u]]}, winding zero part Rep_gr(PGL_2[[u]]). The variable u is the formal weight of a second color on the core; "the core with formal weight u is the standard matrix representation evaluated at u". The proof is Tannakian (Deligne-Milne for the heart; a second non-symmetric reconstruction for an Iwahori subgroup; an affine Weyl element w_c = [[0,1],[cu,0]] for surjectivity; H^2(PGL_2[[u]], k) = 0 for injectivity). The derived comparison L : D^b Rep_gr J -> (annular category) is not an equivalence; its defect D = R(1) satisfies cofib(1 -> D) in delta >= 2 and (H^2 D)^J = 0. These two facts are the only output used later.
7. **Handles and polygon module** (Sections 8-10). Jets of the squared trace along a formal arc, t(u) = t_0 + t_1 u + ..., are the functions on the arc space of the character variety; the vacuum algebras of annuli, pants and punctured tori are compared with these jet rings by "strict" maps (cofibre of relative bound one) (Prop 8.3, Cor 8.4, Theorem 8.5, Prop 9.3). Inverting the first jets t_1 on all polygons (possible by Prop 3.2(1)) gives A_f. Theorem 10.6: N_f has cohomology in delta >= 0 and A_f injects into H^0_delta(N_f^+), sending t^j to j torus pairs on the vacuum.
8. **Page estimate** (Section 11, Theorem 11.1). Cut O along its four-holed-sphere page into two mapping tori; resolve crossings of links with the twist curves; show K_O(e) and cofib(R' -> K_O(e)) have relative bound zero over R' (the boundary algebra with seam 3 omitted). So tensoring with the empty filling k_O of O creates no class in degree -1 that could kill a degree-zero class.
9. **Changing seam algebras** (Section 13, Theorem 13.1). Pass from R' to R through strict maps (Theorem 8.5(2),(3)), restrict to the + eigenspace of a central involution u; get the injection H^0_delta N_f^+ -> H^0_delta W^fin.
10. **Conclusion** (l.8156-8180): L(c_j) = Rt(t^j); t is transcendental (Lemma 10.1); hence the c_j are independent.

### 1.7 What is off the critical path

Sections 14 and 15, Theorem 12.1, Lemmas 12.4-12.6, Def 10.2, Lemmas 10.3, 10.4, 10.7, 10.8, Sections 8.2-8.3, Prop 5.2, most of Prop 5.3, Lemma 3.1's finite set of traces, Prop 3.3 (but see I.23-I.24), the surgery description of K(p), and every clause about several colors, collisions, the separated lattice k[r], horizontal classes, profiles, valuation rings and odd residue characteristic. These serve the companion [M] (connected-sum monoid).

Not removable despite "one color": a second color with formal weight u (Prop F:3.1, Lemma F:3.2, affine part of Prop F:3.5, category-level content of the proof of Prop F:3.6) is needed for every sweep operator (Theorem F:4.4) and for the map nu : Pi -> GL_2[[u]] of Section 7.

## 2. Critical-path items

Conventions: "CP" = on the critical path to "X_i is not diffeomorphic to S^4" in one color, characteristic zero. Sizes assume the listed dependencies are available; absolute cost is dominated by Layer F.

### Layer F: foundations from the companion [F]

| # | Label (F line) | Statement | Depends on | Size | CP? |
|---|---|---|---|---|---|
| F.1 | Web/foam bicategory (F l.1181-1200) | gl2 webs and foams in a disk over A = Q[T], X^2 = T; T = 0 Khovanov, T = 1 Lee. | EXT Robert-Wagner, ETW | L-XL | CP |
| F.2 | Lemma F:2.2 (F l.1201-1247) | Matching webs z_a split-generate the disk category; Hom(z_a, z_b) = q^{m - c(a,b)} (A[X]/(X^2 - T))^{tensor c(a,b)}; at T = 0 no negative q, degree zero is scalars. | F.1, EXT BHPW | M-L | CP, early target in arc-algebra form |
| F.3 | Marking i (F l.1272-1306) | Map from tangles and ordinary cylinder fillings to the cohomology bicategory, via the ETW movie functor and the MWW ball evaluation; locally fully faithful. | F.1, F.2, EXT ETW Thm 4.5, MWW, Ren-Willis Sec 2 | M-L | CP |
| F.4 | Coherent planar action (F Sec 2.3, l.1307-1454) | Action of framed little disks on the disk categories lifting geometric transport, with a coherent tangle assignment. | F.1-F.3 | XL (new theory; sketch in source) | CP |
| F.5 | Lemma F:2.1 (F l.1045-1180) | Planar data extend uniquely to spatial (3-ball) operations with knotted exterior tangles. | F.4, EXT Ayala-Francis, Galatius-Randal-Williams | XL | CP |
| F.6 | Orientation, reflection, adjunctions, disk turns (F Sec 2.4, l.1455-1546) | Homotopy fixed points for rotations; reflection gives opposite category; both adjoints. | F.4, F.5, EXT Cisinski-Moerdijk | XL | CP |
| F.7 | Def C(M;p), band bicategory A(S) (F l.313-376) | Coend of exterior modules against the disk algebra. | F.4-F.6, EXT Lurie, Gepner-Haugseng, Harpaz | XL | CP |
| F.8 | Theorem F:1.1(1)-(3) (F l.237-266; proof l.378-605) | Tangles generate; excision: C(M_1 cup_S M_2) is a relative tensor product over A(S) with Hom coend (1.1); band adjoints with shifts. | F.7 | XL | CP |
| F.9 | Theorem F:1.1(4), first paragraph (F l.267-280) | Product caps, pasting formula (1.2), and for a fixed decomposition a linear map from ordinary fillings to cohomology, with transverse fillings at bar length zero. | F.8, F.3 | L-XL | CP |
| F.10 | Lemma F:1.2 (F l.726-860) | Gluing two product caps along Q x I equals the cap of the glued 3-manifold. | F.8, F.6 | XL | CP (cited l.1997 for the cut conventions) |
| F.11 | Theorem F:1.1(4), second paragraph (F l.281-287, proof l.862-921) | Any two decompositions give equivalent caps intertwining the maps on fillings; same under diffeomorphism. Existence only. | F.9, F.10, EXT Cerf | XL | CP for the paper's derived end-game; avoidable (see G.3b) |
| F.12 | Lifts, orbit decomposition (F Sec 1.5, l.922-996) | Lifted theory; unlifted Hom = sum over H^1(M, dM) of lifted Homs when all components have boundary. | F.8 | L | CP |
| F.13 | Prop F:3.1 (F l.1614-1724) | Curved disk categories at finite weights w_i, with placements and adjunctions; one color = ordinary theory. | F.4-F.6, F.2 | XL | CP (second color) |
| F.14 | Lemma F:3.2 (F l.1734-1780) | Wires of two colors pass through each other when the weight difference is inverted; regularity of one passage. | F.13, EXT ETW | L (matrix part S) | CP |
| F.15 | Prop F:3.5, affine part (F l.2055-2086) | The weighted disk systems integrate to evaluations; changes of decomposition uniform in weights. | F.8-F.11, F.13 | L | CP |
| F.16 | Prop F:3.6 and its proof (F l.2103-2171) | Collision expansion; the proof contains finite-order category-level comparisons. | F.15 | M-L | CP only via the proof (moving wire, l.4363); statement itself off |
| F.17 | Lemma F:4.1 (F l.2245-2370) | Substitution in mixed blue/red diagrams; centered crossing and curl shifts. | F.2, F.8 | L | CP |
| F.18 | Lemma F:4.2 (F l.2371-2392) | Reorienting a bare link by adding red curves, if H_1(M) has no 2-torsion. | F.17 | M | CP |
| F.19 | Lemma F:4.3 (F l.2418-2442) | Total residue and finite principal parts. Pure algebra. | none | S-M | CP, EARLY TARGET |
| F.20 | Theorem F:4.4 (F l.2456-2499; proof to l.2977) | Sweeps T_g(u) with GL_2 trace identities; paired sweeps P_g = T_g T_{g^-1}; left/right actions differ by locally nilpotent operators; pole order at most the width m; leading coefficient invertible modulo smaller width. | F.8, F.13-F.19, F.12 | XL | CP |
| F.21 | Lemma F:5.1 (F l.3001-3048) | Support of a derived tensor product: compatible primes along a bar string. | homological algebra | M-L | CP, EARLY TARGET (algebraic core) |
| F.22 | Lemma F:5.2 (F l.3052-3079) | Sweep coefficients at tori joined by T^2 x I, or words homotopic after compression, differ by locally nilpotent operators. | F.20 | M | CP |
| F.23 | Section F:5.2 (F l.3088-3112) | Values of paired sweeps at a support prime are tr^2/det of a projective representation. | F.20, EXT Rouquier/Chenevier pseudocharacters | L | CP |
| F.24 | Section F:5.3, Lemma F:5.3 (F l.3113-3179) | Localization at bidegree-zero total-residue denominators = fractions on Hom cohomology; Kan extension of cap modules. | F.20 | M-L | CP |
| F.25 | Lemma F:5.4, Remark F:5.5, Lemma F:5.6 (F l.3235-3513) | Adjoining square roots (eigenvalue orderings) to the torus band; sign invariants recover the original. | EXT Lurie HA 5.4.3.5; separable algebras | L (algebraic core M) | CP |
| F.26 | Theorem F:6.1, Lemmas F:6.2-F:6.7, Prop F:6.8, Theorem F:6.9 (F l.3562-4267) | Determinant formula for loop surgeries; homotopy sphere without 1-handles has H^*P = vacuum line. | F.8-F.20 | L-XL | Needed only for "every handle decomposition has 1- and 3-handles"; NOT for "not diffeomorphic to S^4" |

### Part I (Sections 2-3): topology of X(K0,K1) and character varieties

Sizes: S under ~200 lines of Lean, M 200-1000, L 1000-5000, XL more or needs a new theory. "CP" = on the critical path to "some homotopy 4-sphere is not diffeomorphic to S^4" (one color, characteristic zero). "off" = only serves the multi-color / residue-characteristic / companion [M] applications.

| # | Label (line) | Statement | Depends on | Size | CP? |
|---|---|---|---|---|---|
| I.1 | Def: bundle O, seams, slots (467-523) | F = four-holed sphere (holes p,q,y,z). Bundle over pants with monodromy sigma_1 (half twist of p,q) over B and sigma_2^2 (full twist of q,y) over C. Fill the corner torus between seams 0 and 7 by (S^1 x D^2) x I with meridian x_7 + 2 x_0. Result O, Y = dO = 8 Seifert seams (6 products over pants, 2 cable seams with one order-2 exceptional fibre) meeting in 11 tori. | smooth manifolds with corners, surface bundles, Seifert fibrations (none in Mathlib) | L (geometric model) / S (combinatorial data) | CP |
| I.2 | Table 1 (580-609) | Leg sections x_r, relative Euler numbers e_i = (3,1,1,1,2,1,1,2), images of x_0..x_11 in H_1(O;Z) = Z<x,y,b>. | I.1 | S as linear algebra (I checked all eight row sums sum_r x_r = e_i x_i) ; M to justify from the geometry | CP |
| I.3 | Def: bars and matches, (2.2), Table 2 (610-656) | Bars on seam pairs 03, 12, 45 (handle bars S^1 x H, H with genus-2 boundary marked by two self circles and an external circle; product bar is H = Sigma_{1,1} x I) and 67 (cable bar = cable seam x I). Match i:r -> j:s is x_i -> eps x_j, x_r -> eps(k x_j - x_s). | I.1, I.2 | M | CP |
| I.4 | Polygon circuits (2.3), trivial monodromy (658-715) | The 11 slot collars and the match strips form four circuits (polygons 0..3); with T(k) = [[k,1],[-1,0]], (T(2)T(1))^2 = (T(1)T(2))^2 = T(1)^3 = T(0)^2 = -I and each circuit has one negative match, so each return map is I. Hence dW = four copies of T^2 x S^1; chi(W) = chi(X) = 2. | I.3 | S (matrix identities; verified) + M (isotopy class of torus diffeo determined by its matrix) | CP |
| I.5 | Def: X = W cup four T^2 x D^2 = O cup_Y Z (457-462, 711-715) | The closed 4-manifold, its two decompositions, core tori C_j parallel to every slot torus on polygon j. | I.1-I.4 | M | CP |
| I.6 | Presentation of pi_1(O) image, (2.4)-(2.5) (732-745) | b^-1 q b = p, b^-1 p b = p q p^-1, [b,y]=1, x_7 = x_5 (qy) = q^-2, [x_7,y]=1, [x_5,p]=1; P generated by p,q,y,b. | I.1; van Kampen for bundles | M | CP |
| I.7 | "Self-transport" principle (746-760) | In a handle bar, if the opposite seam has abelian image then self-transport fixes fibre and external leg and moves the first self leg by (2.2). | I.3 | M (informal in the paper) | CP |
| I.8 | Lemma 2.1 (761-815) | P = im(pi_1 O -> pi_1 W~) is abelian. | I.6, I.7 | M (pure group theory once the relations are extracted) | CP |
| I.9 | Theorem 2.2 (816-856) | If the two self circles normally generate pi_1 H at bars 03 and 12, then pi_1 W~ is free of rank 4 on the based polygon meridians m_0..m_3, and each pi_1 T_j^2 maps trivially. | I.8, I.2, I.4, van Kampen for graphs of spaces | M | CP |
| I.10 | Def: knot bar H(K), (2.6) (857-888) | H(K) = exterior of two parallel strands of a long knot with closure K; pi_1 H(K) = F(a,b) *_{ab = mu} pi_1 E(K); external circle is [a, lambda^{+-1}]. | knot exteriors, long knots | M | CP |
| I.11 | Proposition 2.3 (889-907) | For all knots K0, K1: pi_1 W(K0,K1) free on the polygon meridians, X(K0,K1) is a closed smooth oriented simply connected 4-manifold with chi = 2, hence a homotopy 4-sphere. | I.9, I.10, Poincare duality, UCT, Hurewicz, Whitehead | M given algebraic topology of manifolds (which Mathlib lacks) | CP |
| I.12 | Def: D(n), L = D(0) cup J, satellite K(p) (926-963) | Double-twist knot D(n) = J(4,2n) from a four-plat; K(p) = satellite of T(2,p) with pattern D(0) in the solid torus S^3 - J, mu_J = lambda_T, lambda_J = mu_T. | knot theory | M | CP |
| I.13 | Surgery description of K(1) -> K(p) (964-978) | Two-circle surgery (twist m at axis, -4m at a meridian). | I.12 | M | off ([M] only) |
| I.14 | Lemma 3.1 (991-1007) | For SL_2 reps of pi_1 E(K(p)) the companion restriction is trivial or irreducible with f = -I, r of eigenvalues z^{+-1}, z^p = -1; squared trace of braid axis is 4 or 2 + xi + xi^-1. | (3.1) torus knot group | S-M (pure algebra) | off ([M]); only "active" reps used on CP |
| I.15 | Passing to the double twist knot (1009-1027) | Active rep twisted by a sign character factors through D(+-2p); conversely construct the companion rep for all but finitely many tr W. | I.12, I.14 | M | CP |
| I.16 | Identities (3.2)-(3.4) (1040-1066) | For u,v in SL_2 with tr u = tr v = c, t = tr(uv^-1), w = (vu^-1)^2 (v^-1 u)^2, s = tr w: s = 2 + t^2 (t-2)(t+2-c^2); wu - vw = (1 - t(t-1)(t+2-c^2))(u - v); relation S_{n-2}(s) = S_{n-1}(s)(1 - t(t-1)(t+2-c^2)). | 2x2 matrix algebra, Chebyshev polynomials | S (verified numerically on random rational matrices) | CP, EARLY TARGET |
| I.17 | Genus of the D(n) character curve (1068-1078) | The curve (3.4) in (s, y_t) is geometrically irreducible with smooth model of genus abs(n) - 1 [36, Thm 1.1]; no nonconstant map from an open rational curve. | I.16, EXTERNAL Macasieb-Petersen-van Luijk | S given the citation; XL to formalize the citation | CP |
| I.18 | h = ((tr lambda)^2 - 4)/(c^2 - 4) generically nonzero; c nonconstant (1079-1101) | Uses hyperbolicity of J(4,2n) [36, proof of Thm 7.2], Loop Theorem, Neumann-Zagier [37, Lemma 4.1]. | I.17, EXTERNAL hyperbolic geometry | XL if not black-boxed | CP |
| I.19 | "Varying the prime" density (1103-1116) | The union over p of the (c,h)-images is Zariski dense in the plane; any nonempty open condition on (c,h,C,H') can be met with distinct arbitrarily large primes. | I.16-I.18 | M | CP (to meet the open set of Prop 3.2 with an actual pair of knots) |
| I.20 | Matching equations (3.6)-(3.7) (1117-1152) | tr[a,lambda] = 2 + h(x^2+y^2+c^2-cxy-4); polygon table; Fricke equation Z^2 = (X^2-4)(x^2-4) + 4(Y-2). | Fricke identities | S | CP, EARLY TARGET |
| I.21 | Proposition 3.2(1) (1153-1207) | Generic matched reps exist with Zariski-dense image; with knot characters fixed the matching locus is a smooth surface on which x,y,X,Y each have nonzero differential. | I.15-I.20, algebraic subgroups of SL_2 | M | CP |
| I.22 | Proposition 3.2(2) (1208-1313) | Rigidity: any family of external characters over an open subset of P^1 through the generic pin is constant. Proof via genus-one fibration, binary quartic invariants I, J_4, degree of j equal to 36 (explicit specialization (q,Q,h,H') = (2,3,1,2) mod 101), elliptic surface with p_g > 0 hence not uniruled. | I.17, I.20, I.21, I.14, EXTERNAL Weil/Fisher [39], Miranda [38] | L (algebraic geometry of surfaces) ; the mod-101 computation is S and verified | CP |
| I.23 | Proposition 3.2(3), Proposition 3.3 (1164, 1327-1414) | Good reduction at a common odd prime l; Galois orbit sizes. | Dirichlet, Gauss valuations | L | off ([M] and residue-characteristic arguments). CAVEAT: Prop 3.4 proves its char-0 statement via reduction mod l, so part of this is on CP; see I.24. |
| I.24 | Proposition 3.4 (1456-1629) | Narrow Heegaard markings: after stabilization, a pants decomposition of a Heegaard surface of H whose cuffs each lie in one vertex group and whose three eigenvalue ratios in each pants are multiplicatively independent modulo algebraic constants (char 0 and at the reduction). Proof uses finite-field specialization: Lang-Weil [40], Dickson [41], Goursat, Steinberg [42]. | I.21-I.23, EXTERNAL | L-XL | CP (used by Theorem 5.A) |

### Part II (Sections 4-6): reduction to vacuum sewing

| # | Label (line) | Statement | Depends on | Size | CP? |
|---|---|---|---|---|---|
| II.1 | Claim 4.0, unnumbered (1742-1816) | Solid torus, one color, unlifted: parallel cores generate; Hom(x^P, x^Q) = Hochschild chains of the (P,Q) disk category; H^{h,*} = 0 for h > 0, q >= 0 at h = 0, H^{0,0} has a basis of noncrossing matchings; the (0,0) category of powers of V = x^+ is the tensor-power subcategory of Rep(GL_2), red core = det; lifted winding zero gives Rep(PGL_2) in char 0. | F.8, F.2, F.18, F.12; FFT for GL_2; Temperley-Lieb at loop value 2 | M-L algebra + XL topology | CP |
| II.2 | Formula (4.1) (1818-1832) | For U connected with boundary, g = b_1(U): H^{0,0}Hom(A,B) on S^1 x U = (O(GL_2^g) tensor Hom_k(A,B))^{GL_2}; Hom in h <= 0, q >= 0. | II.1, F.8; algebraic Peter-Weyl | M + XL | CP |
| II.3 | Formula (4.2) (1836-1847) | Lifted version with PGL_2; the oppositely oriented torus pair S^1 x gamma acts as t = tr(M) tr(M^-1) = tr(M)^2/det M. | II.2, F.20 | S + XL | CP |
| II.4 | Lemma 4.1 (1856-1961) | After localizing free-leg traces at the pin: in a product seam and in a cable seam every even power of the fibre is a (0,0) summand of a sum of vacua; in a cable seam so is one regular fibre plus a red exceptional core. | II.2, II.3, F.17, F.2 | S-M algebra (torsor descent L) + XL topology | CP |
| II.5 | Defs: cuts, external words, denominator test, W^ini, width (1984-2028) | Cut along Y and the Heegaard pages; localize page categories at the pinned values of paired sweeps of external words; width = number of strands through each cutting torus. No formula for W^ini or G_- is displayed. | F.9, F.10, F.20, F.24, I.24 | XL (definitions) | CP |
| II.6 | Theorem 5.A (2032-2253) | The inclusion of the width-zero sewing into W^ini is an equivalence, preserving the empty tuple and insertions away from the cuts. | II.5, F.20-F.24, I.22 (rigidity), I.24 (markings), pseudocharacters, Artin-Tate, valuation rings, Verdier quotients | XL | CP (cannot be bypassed: a relation among the c_j must be pulled back through it) |
| II.7 | Defs: G, U, A, B, cap modules K, F, H, G; W; rooted W^o; comparison V -> W (2254-2362) | Balanced tensor of seam categories over torus bands; W = G tensor_{U tensor A} (K tensor F). | II.6, F.24, F.25 | XL | CP |
| II.8 | Theorem 5.B (2397-2691) | Torus band generated by invertible lines indexed by charges in 2 Lambda, distinct charges orthogonal in all bidegrees, stacking adds charges; on a seam offsets are orthogonal and even-offset summands are generated by line placements on the vacuum; zero-offset summand generated by the vacuum. | II.2-II.4, F.17, F.18, F.24, F.25, I.24(2) | XL | CP |
| II.9 | Charge groups B_Y, B_Sigma, B_YM, Gamma (2692-2794) | Quotients of offset lattices by junction relations. | II.8 | S | CP (light) |
| II.10 | Prop 5.1 (2719-2762) | Degree-zero subcategory on the rooted interfaces is generated by the vacuum; vacuum algebra on Y is the derived graph tensor of seam vacuum algebras R_i over slot algebras E_e. | II.8, II.9, F.25 | L | CP |
| II.11 | Prop 5.2 (2795-2844) | Torsion of Gamma is (Z/2)^5. | II.9, I.4 | S-M | off; arithmetic verified |
| II.12 | Prop 5.3 (2851-3015) | Gamma^I-grading of the rooted sewing, additivity at collisions. | II.8-II.10, F.16 | XL | off, except "Descent at the slots" (2874-2909) used by the char-0 clause of II.13 |
| II.13 | Def W^e, Prop 5.4 (3016-3082) | W^e (vacuum on all cuts and matches, full endomorphism algebras) is a direct summand of W; pi_0 is the projection. | II.10, II.8 | L | CP |
| II.14 | Lemma 6.1(i) (3147-3193) | With individual denominators W^e = W^red. | II.13, F.20, F.24 | S | CP ((ii),(iii) off) |
| II.15 | Def V(U), j_U; Lemma 6.2 (3194-3242) | Vertical model: factorization homology of the transverse-disk category over a surface U; j_U fully faithful if every component of U has boundary; excision coends. | F.8, EXT Ayala-Francis excision | L-XL | CP |
| II.16 | Compression caps; Lemma 6.3 (3244-3272) | Vertical caps for 3-dimensional 1-handles; disjoint handle systems commute. | II.15, F.9, F.10 | M-L | CP |
| II.17 | Word values on two boundaries (3274-3309); Lemma 6.4 (3353-3375) | Leg-localized comparison on closed surfaces is fully faithful onto the vacuum-generated factor. | II.8, II.15, F.20 | L | CP |
| II.18 | Prop 6.5 (3376-3420) | In W^red the handle coefficient may be computed by vertical compression caps. | II.14-II.17 | L | CP |
| II.19 | Lemma 6.6 (3464-3530) | Localizing the middle Heegaard surface from A to A^a is an equivalence on the composite of the two compression modules, after extending the outer surfaces to the d-localization. Proof reruns "the descent argument in the proof of Theorem 5.A". | II.6 (proof), II.18, F.21, F.23 | L-XL | CP (hinge of Section 6) |
| II.20 | Lemma 6.7 (3549-3718) | Evaluation functors eps_{U,rho} : V(U) -> Perf(B) at a fixed rank-two projective local system; vacuum to unit; paired sweep of g acts by tr(G) tr(G^-1); lax compatibility with caps. | II.15, II.3, F.20 | L (one color) | CP |
| II.20a | Marked pre-handle compression comparison (3613–3619, 3755–3763) | Compare one framed and lifted filling across the placed meridional strip, identify both signed appending actions including reflected foot actions, and descend with the exterior cuff still variable. [Precise repair](spikes/S3-18c-pre-handle-comparison.md) | II.15, II.16, II.20, F.8 | L | CP |
| II.21 | Defs R, K, N (3719-3741); Theorem 6.8 (3742-3788) | Vacuum-preserving map W^red -> W^clv = N tensor^L_R K. | II.16, II.18-II.20 | M | CP |

### Part III (Sections 7-10): annular category, handles, polygon module

| # | Label (line) | Statement | Depends on | Size | CP? |
|---|---|---|---|---|---|
| III.1 | Def: relative bound, strict map (3800-3812) | L has relative bound d over A if H^{delta<d}(M tensor^L_A L) = 0 for all M with H^{delta<0} M = 0; A -> A' strict if the cofibre has bound one on both sides; bar-shift lemma. | dg algebra, derived tensor | M | CP, EARLY TARGET |
| III.2 | Prop 7.2 (3934-4201) | Planar Hom bounds: for pure labels on the annulus and on spheres with 2-4 holes, Hom cohomology is in h <= 0, delta >= 0, with delta = 0 part the GL_2-equivariant maps; quantum-weight-zero projection is braided with a braided section. Uses identification of the foam matching algebra with a corner of the Brundan-Stroppel extended arc algebra K^m_m. | II.1, F.2, F.8, F.17, F.18, EXT Brundan-Stroppel I | XL (L for the annulus in char 0) | CP |
| III.3 | Prop 7.3 (4202-4293) | Shifted irreducible labels are the simples of a bounded finite-length heart for delta; stacking is exact; collar block decomposition. | III.2; simple-minded collections | L-XL | CP |
| III.4 | Fiber functor, Pi = GL_2 semidirect U (4294-4398) | Quantum-weight-zero projection then forgetting GL_2 and grading is an exact faithful symmetric fiber functor on the rigid abelian heart with End(1) = k; reconstruction gives Pi; moving-wire homomorphism nu : Pi -> GL_2[[u]]; realization L : D^b(heart) -> B^unl. | III.2, III.3, F.13, F.16, EXT Deligne-Milne Thm 2.11; D^b as stable hull | XL | CP |
| III.5 | Lemma 7.4 (4399-4470) | nu^* : Ad^* -> O(U)_2 is an isomorphism; H^2(Pi, Ad)_{q=2} = 0. | III.4, F.13 | L | CP |
| III.6 | Lemma 7.5, radial fiber, Lemma 7.6 (4471-4635) | Radial-strand category T generated by planar U_{d,n}; Hom bounds; its fiber agrees with restriction to the diagonal torus. | F.2, F.17, F.18, III.2 | M-L | CP |
| III.7 | Prop 7.7 (4641-4745) | Rep_gr(I^g) = heart of T for I^g the preimage of the Borel (Iwahori type), for both placements; gives an automorphism sigma of I. | III.4-III.6, EXT EGNO reconstruction | XL | CP |
| III.8 | Lemma 7.8 (4755-4794) | nu(sigma(x)) = w_c nu(x) w_c^-1, w_c = [[0,1],[cu,0]], in PGL_2 over Laurent series. | III.7, F.14 | L | CP |
| III.9 | Surjectivity and kernel of nu (4796-4826) | nu surjective at each jet order (root groups moved by w_c and the Weyl element; Takeuchi); kernel K has trivial J-action on H^1(K,k), which injects into H^2(J,k). | III.5, III.8, EXT Takeuchi, Hochschild-Serre | M-L | CP |
| III.10 | Lemma 7.9 (4830-4913) | H^*(SL_2[[u]], k) = k = H^*(PGL_2[[u]], k) (rational cohomology, char not 2). Degrees 1-4 are used. In char 0 equivalent to Garland-Lepowsky. | none (pure algebra / algebraic geometry) | XL as written; citeable in char 0 | CP, EARLY TARGET (independent of topology) |
| III.11 | Theorem 7.1 (3883-3901, conclusion 4915-4926) | Heart = Rep_gr(J^g), winding zero = Rep_gr(PGL_2[[u]]); RL(X) = D tensor X, cofib(1 -> D) in delta >= 2, (H^2_delta D)^J = 0. | III.2-III.10 | XL | CP |
| III.12 | Prop 8.1, Lemma 8.2 (4971-5073) | Exact realization on transverse disks; coefficient object D = tensor of D_i; H^*(D_+) vanishes below degree 2, M = H^2(D_+) has no invariants. | III.11, II.20 | L | CP |
| III.13 | Prop 8.3 (5155-5249) | Double filtration (by occurrences of D_+, then coefficient degree) of vertical vacuum complexes; classical level p = 0 is the symmetric disk category; square-zero extension Q. | III.12, II.15 | XL (sketch in source) | CP |
| III.14 | Graph estimate (8.2), transport of coefficients (5250-5387); Cor 8.4 (5388-5405) | For the three handles at exterior vacuum: classical term is the arc ring S_H of the free-pair character variety; (p,n) terms have relative bound n - p over S_H. | III.13, I.21; EXT Ben-Zvi-Francis-Nadler; density lemma for PGL_2(K[u]/u^{d+1}) | L-XL | CP |
| III.15 | Theorem 8.5(1) (5454-5470) | For a torus band: J_i -> C_i -> E_i strict, H^0_delta E_i = J_i (jet ring of the squared trace), weight-zero parallel labels are retracts of sums of core powers. | III.11-III.14 | L | CP |
| III.16 | Theorem 8.5(2),(3) (5471-5721) | Classical page algebra S finite etale over the localized ring of three squared-trace jets; S -> R_U strict for pants; full-boundary strictness after inverting first jets t_1 (SL_2(Z) shear argument). | III.15; SL_2(Z) lemma | L-XL | CP (used in Section 13) |
| III.17 | Lemma 9.1, Prop 9.2 (5762-5839) | Collar-placement resolution; sewing complex as a presheaf with a counit filtration by representables shifted to delta >= 0. | III.2, III.3 | L | CP |
| III.18 | Prop 9.3 (5840-6010) | Cable space (mapping torus of the half turn on pants): R_cab and cofib(J_legs -> R_cab) have relative bound zero over J_legs after localization. | III.17, III.15, F.8 self-gluing | L-XL | CP |
| III.19 | Lemma 10.1 (6090-6177) | A = J_pol tensor^L_{J_m} (S_H tensor_B J_c) is discrete, a domain; its order-zero chart is a smooth geometrically integral fourfold; squared polygon traces have nowhere vanishing differential; first jets nonzero. | I.21, I.20; jet schemes; Koszul regularity | L | CP |
| III.20 | Class b, b^2 = prod t (6281-6313); Lemma 10.5 first sentence (6314-6355) | Seam class b_i with b_i^2 = product of incident slot traces; R_c in h <= 0 with relative bound zero over J_c. | III.18, II.3, F.12 | M-L | CP |
| III.21 | Def N, involution u_j (10.1) (6359-6379) | u_j = prod_i b_{i,j} / prod_e t_{e,j}, u_j^2 = 1; N^+ = +1 eigenspace. | III.20 | S-M | CP |
| III.22 | Theorem 10.6, first paragraph (6380-6453, 6498-6523) | N, N_f have cohomology in delta >= 0; A_f injects into H^0_delta N_f at bar length zero, 1 to vacuum, t^j to j torus pairs; image in N_f^+. Starts from N = P tensor_{E_m} (Q_H tensor_B R_c) ("The cleaved description gives", l.6401). | III.14, III.15, III.18-III.21, III.1, F.24 | L | CP |

### Part IV (Sections 11-13): page estimate and final sewing

| # | Label (line) | Statement | Depends on | Size | CP? |
|---|---|---|---|---|---|
| IV.1 | Pasting at a thickened page (6764-6839) | O cut along the four-holed page into mapping tori W_B, W_C; R'_o = boundary algebra with seam 3 omitted; test modules (11.3). | II.10, II.21, III.17 | L | CP |
| IV.2 | Lemma 11.2 (6840-6870) | If every module (11.3) has bound zero over R'_o then Theorem 11.1 holds. | IV.1, III.17 | M | CP |
| IV.3 | Lemma 11.3 (6904-6958) | (1) Links disjoint from the nodes: elementary links project to retracts of unshifted vacua. (2) Uniform upper bound on h via an invertible torus insertion that is locally nilpotent. | II.10, III.15, F.20 | L | CP |
| IV.4 | Lemma 11.4 (6970-7067) | Through-state lemma: for a positive stack whose switched states have smaller width, the through state controls the bottom perverse layer. | III.2, III.3, III.11; Chebyshev/Sym^r characters | L | CP |
| IV.5 | Lemma 11.5 (7075-7152) | Exceptional-tube lemma: pure labels on longitude parallels in a solid torus with regular slope (2,1) are generated with shifts delta >= 0 by regular fibres around at most one exceptional core. | III.2, II.4 | L | CP |
| IV.6 | Section 11.5 two-intersection test (7153-7468) | If both simple page labels meet the node at most twice, D(l) is in delta >= 0 for all lifts. Uses an integer framing/shift table (l.7449-7452) derived from Figures 7, 8. | IV.3-IV.5, F.17 | L-XL | CP |
| IV.7 | Section 11.6 crossing stacks (7469-7586) | Induction on node intersection numbers: D(l) in delta >= 0 for all pairs of simple page placements. | IV.4, IV.6 | L | CP |
| IV.8 | Theorem 11.1 (6741-6752) | K_O(e)_o and cofib(R'_o -> K_O(e)_o) have relative bound zero over R'_o. | IV.2, IV.7 | S given inputs | CP |
| IV.9 | "Theorem 11.1_f" (7624-7632, 7688-7689, 7962-7964; unnumbered) | Same at final (first-jet) localization: R'_f = (R with seam 3 omitted)_f, K_f = fractions on K(e). One-sentence transfer. | IV.8, III.15, F.24 | M (needs writing) | CP |
| IV.10 | Diagram (13.1), strictness (7954-8038) | F' -> F1 -> F2 -> R and F' -> R_{3^} -> R commute; each arrow strict. | III.16, III.15, III.1 | L | CP |
| IV.11 | Sector decomposition (8039-8127) | u_j central on cohomology; algebras and cofibres split by sectors; F' -> F1^chi is an equivalence; u_j k_O = k_O. | III.21, III.16 | L (algebra M) | CP |
| IV.12 | Theorem 13.1 (8132-8155) | W^fin = N_f tensor_{R_f} K_f has cohomology in delta >= 0 and tensoring with k_O injects H^0_delta N_f^+ into H^0_delta W^fin. | IV.9-IV.11, III.22 | M | CP |

### End-game

| # | Label (line) | Statement | Depends on | Size | CP? |
|---|---|---|---|---|---|
| G.1 | Equality of images (8156-8173) | Under V -> W^ini <- width zero -> W -> W^e -> W^clv -> W^fin, the class c_j of j torus pairs goes to the image of t^j. | II.6, II.13, II.14, II.21, III.22, F.9 | L (12 lines in the source) | CP |
| G.2 | Theorem 1.2 (269-272; proof 8156-8180) | c_j, j >= 0, are linearly independent in H^{0,0}V(X_i). | G.1, IV.12, III.19 | S | CP |
| G.3a | Theorem 1.1(1) (273-280) | Torus pairs are independent in S_0^2(X_i; Q). | G.2, F.9, I.11 | S | CP |
| G.3b | Theorem 1.1(2), "not diffeomorphic" (281-293) | Paper's route: H^*P(X_i # S) = H^*P(X_i) tensor H^*P(S) is infinite-dimensional or zero; H^*P(B^4) = C; invariance. Alternative route: G.3a + EXT (MWW invariance, S_0^2(S^4) = Q, Manolescu-Neithalath connected sum formula). | G.2, F.8, F.9, F.11, F.2 (paper) or G.3a + EXT (alternative) | S | CP |
| G.3c | Theorem 1.1(2), "homeomorphic to S^4" (292-293) | Freedman. | I.11, EXT Freedman | S given EXT | CP |
| G.4 | Theorem 1.1(2), handles (297-300) | Every handle decomposition of X_i # S has a 1-handle and a 3-handle. | G.3b, F.26 | S | not needed for the headline |
| G.5 | Theorem 1.1(3) (301-306) | The punctured sphere does not embed smoothly in S^4. | G.3b, EXT Brown (topological Schoenflies) | S | not needed for the headline |

## 3. External results used as black boxes

"Form used" is what the argument needs. Flags mark places where that appears to exceed what the cited source proves. Statements about what a source proves, and theorem numbers in sources, are from memory unless stated; they need checking against the sources before being relied on.

### 3.1 Topology

- **Freedman [3]** (l.292-293: "It is a homotopy sphere and is homeomorphic to S^4 by Freedman's theorem [3]"). Form: a closed smooth 4-manifold homotopy equivalent to S^4 is homeomorphic to S^4. Standard. Formalizing it is out of reach; it should be an axiom-level black box, and it is not needed for "exotic" unless one insists on the word homeomorphic.
- **Brown, topological Schoenflies [35]** (l.301-302). Form: a locally flat (here smooth) S^3 in S^4 bounds topological balls on both sides. Only for Theorem 1.1(3).
- **Whitehead, Hurewicz, Poincare duality, UCT, van Kampen for graphs of spaces** (l.724, 844, 905-907). Standard, uncited. None in Mathlib for manifolds.
- **Isotopy classes of torus diffeomorphisms are determined by their matrices** (l.703-704). Standard.
- **Loop Theorem** (l.1094-1095), **Neumann-Zagier [37, Lemma 4.1]** (l.1096-1098: derivative of log-longitude by log-meridian at the complete structure is nonreal), **hyperbolicity of J(4,2n) [36, proof of Thm 7.2]** (l.1091-1092). Form as stated. These bring hyperbolic geometry (Thurston's hyperbolic Dehn surgery) onto the critical path of Prop 3.2(1) only to show h is not identically zero. An algebraic proof of "the longitude trace is nonconstant on the character curve of J(4,2n)" would remove this dependency and is a possible early target.
- **Kirby calculus, Laudenbach-Poenaru [28], Gabai [29]**: background only (l.152-161). Not used in any proof. No handle diagram of X_i appears in the paper.
- **Cerf** (F l.870-871, 880): pi_0 Diff^+(S^3) = 0; generic paths of Morse functions have births, deaths and exchanges. FLAG (minor): F cites [28] (Cerf's Gamma_4 = 0 volume) for one-parameter Morse theory, which is Cerf 1970; the relative version for pasted pieces with corners is asserted (F l.909-915).
- **Handle theory for Theorem F:6.9** (F l.4240-4250): cancelling extra 4-handles, turning upside down, boundary of P x I is the double. Uncited, standard.

### 3.2 Khovanov homology and functoriality

- **Form used.** (a) At the level of homology: Khovanov homology of framed oriented links in S^3, gl2 conventions, functorial under link cobordisms with no sign ambiguity, and invariant under isotopies in S^3 (not only R^3), over a field of characteristic zero. This is what makes the MWW lasagna module well defined; it enters [F] through "The bent map is the ball evaluation of [6]" (F l.1300). (b) At chain level: a fully homotopy-coherent structure, namely an algebra over an operad of 3-balls with exterior tangles valued in stable categories, such that tangles act by exact functors, with reflection, adjunctions and rotations. This is what Theorem F:1.1 is.
- **What is cited.** F l.1189-1190: "We use the gl2 foam relations [30, 31] and functoriality for framed web movies [32, 19]." F l.1272-1275: "Apply the signed equivariant tangle movie functor [31, Theorem 4.5 and Remark 4.21] to the mirrored diagrams and movies as in [6, Equation (2.3)]. It takes values in the homotopy category of complexes of foams and commutes with planar substitution and specialization." Here [30] = Robert-Wagner, [31] = Ehrig-Tubbenhauer-Wedrich, [32] = Queffelec arXiv:2209.08794, [19] = a 2025 arXiv preprint, [6] = MWW. Bar-Natan [33 in the main paper] is cited for the planar cobordism formalism (l.222-223).
- **FLAG 1 (most important).** The cited functoriality is in the homotopy category. The theory needs (b). No cited source provides (b). [F] obtains it by an in-house argument (F Sections 2.3-2.4, l.1307-1546): Hom complexes between planar web generators are concentrated in h = 0, so spaces of natural transformations are discrete; equations are checked in the Lee fibre T = 1. Representative lines: F l.1337-1340 "When these tensor products of inputs are free in h = 0 and outputs have cohomology only in h = 0, the terms are discrete"; F l.1372-1383 "the only further boundary condition is equality of the two pastings at s = 2. Once it holds, extension over each higher simplex is contractible, since the relevant components are 1-truncated." This is a strategy written as a sketch. We know of no published E_3-type or fully coherent structure on Khovanov homology of this strength. Morrison-Walker blob homology [34] and Ayala-Francis [45] are cited as precedent or inspiration only (main l.257 "This bar form of gluing has its precedent in the blob complex [34, Theorem 7.2.1]"; F l.166).
- **FLAG 2.** S^3 versus R^3 at the coherent level (the "sweep-around" property) is never discussed. Rotations of charts are handled by "Descent along rotations" (F l.1499-1513), an in-house argument.
- **FLAG 3.** Lee theory: F l.1302-1303 "The same test applies to the unfiltered Lee theory by [8, Section 2]" (Ren-Willis). Asserted that this gives exactly the Lee lasagna statement needed in the signed gl2 convention.
- **FLAG 4.** The forms taken from the preprints [32] and [19] are not specified.
- **Sign conventions** (F l.205, 1276-1283; main l.211-217): bidegree (h,q), differential (1,0), Koszul sign (-1)^{hh'}, a sheet contributes (0, -chi), a dot (0,2), delta = h + q; positive crossing has oriented smoothing at h = 0; framing shift = minus writhe. Two steps of Prop 7.7 are sensitive to the direction of the internal shift (l.4690-4691, 4734-4737); see gap 14.

### 3.3 MWW skein lasagna modules and handle formulas

- **MWW [16]**: definition and relations (l.202-210); S_0^2(B^4; L) = Kh(L) (F l.1300). The paper does not use diffeomorphism invariance of S_0^2 or S_0^2(S^4) = Q as a black box; it re-derives the S^4 comparison on the derived side (l.290-292). The introduction's sentence "On standard S^4 ... Evaluating it there leaves a scalar multiple of the empty surface" (l.62-64) is the standard fact.
- **MWW [17]** (surfaces in 4-manifolds, arXiv v3 2026): cited in the introduction only.
- **Manolescu-Neithalath [18, 19], Manolescu-Walker-Wedrich [20]**: cited as context (l.135). Not used in any proof in the main paper. In [F], Manolescu-Neithalath [11, Theorem 1.2] is quoted for comparison only (F l.3938-3939). So no handle formula is a black box. Consequence for formalization: none of the existing handle-formula literature shortens the work; conversely the alternative end-game (G.3b) would use the Manolescu-Neithalath connected sum formula as a new black box.
- **Blackwell-Krushkal-Luo [22], Martin-Stelow-Wattal [23]** (2025-2026 preprints): context only.
- **FLAG 5.** [F] states (F l.169-170): "We do not identify the resulting complex with other derived versions of the skein lasagna module." Only a map S_0^2(X) -> H^*V(X) is claimed, so Theorem 1.1(1) (a statement about the ordinary rational module) rests on that map being well defined on the ordinary module, i.e. respecting isotopy, linearity and substitution. The proof of this in [F] (F l.578-605, 692-713) is short: "Here is why these local rules suffice for isotopies of the whole filling" followed by one paragraph.

### 3.4 Higher algebra

- **Lurie, Higher Algebra [58]** (l.5415; F l.300, 3286-3287 [HA 5.4.3.5]); Gepner-Haugseng, Heine, Haugseng (F l.300): enriched infinity-categories. Framework.
- **Ayala-Francis [45]** (l.3215: "Use ordinary oriented factorization homology in perfect categories [45]. Excision presents the category on a glued surface as a relative tensor product."; F l.1062). FLAG 6: Ayala-Francis is for E_n-algebras on topological manifolds; in F l.1062 it is applied to algebroid-valued planar data with a tangle assignment, by analogy.
- **Harpaz** (F l.348: "extends by the unitality theorem for semi-Segal spaces"). FLAG 7: the source is about quasi-unital infinity-categories; here it is applied to a coloured operad action.
- **Galatius-Randal-Williams** microfibration lemma (F l.405-409); **Cisinski-Moerdijk** dendroidal Segal spaces (F l.1503).
- **Ben-Zvi-Francis-Nadler [57]** (l.5295): integral transforms, used in the graph estimate.
- **Universal property of D^b of an abelian category as a stable hull, in a multi-variable braided form** (l.4317-4329), uncited. FLAG 8: the one-variable statement is in the literature; the E_2-monoidal multi-variable version is used without source. Also used in Prop 8.3.
- **Verdier/Drinfeld quotients of dg categories and their compatibility with coends** (l.2224-2227), uncited.

### 3.5 Representation theory and Tannakian formalism

- **Deligne-Milne [54]** (l.4300-4306, no theorem number; it is Theorem 2.11): a rigid abelian k-linear tensor category with End(1) = k and an exact faithful k-linear symmetric tensor functor to Vect is Rep of an affine group scheme. Hypotheses are addressed in the text. Form used equals form proved.
- **EGNO [55]** (l.4656-4657): reconstruction of a Hopf algebra from a non-symmetric fiber functor. Fine.
- **Takeuchi [56]** (l.4807-4808): a commutative Hopf algebra is faithfully flat over a Hopf subalgebra. Fine.
- **Brundan-Stroppel I [51, Eq. (6.7)-(6.8), Cor. 5.4]** (l.3984-3997: "This algebra is the matching corner of the positively graded Brundan-Stroppel extended arc algebra (the block K^m_m at 2m feet)"; "The extended algebra is split quasihereditary"). FLAG 9: Brundan-Stroppel treat Khovanov's original arc algebra. The paper needs the gl2-foam matching algebra of Lemma F:2.2, with its signs, to be that corner. The identification is asserted in two sentences (l.3987-3996, by neck cutting). Over a field the algebras are presumably isomorphic (BHPW-type results), but no comparison is cited.
- **Jantzen [43]** (l.1802-1803, 3972): tilting theory for SL_2. Characteristic p only; off the char-0 path.
- **Grigsby-Licata-Wehrli [49], Queffelec-Wedrich [47], Hogancamp-Rose-Wedrich [46], Sutton-Tubbenhauer-Wedrich-Zhu [53], Khovanov [50], Brundan-Stroppel III [52]**: cited as precedents and related work only (l.3814-3820). None is used as an input. In particular Theorem 7.1 is not derived from annular Khovanov homology results in the literature. Grigsby-Licata-Wehrli have an exterior current algebra acting on annular Khovanov homology of a link; Theorem 7.1 has the polynomial arc group acting on the heart. The two are plausibly Koszul dual pictures, which is a useful plausibility check and a possible independent test, but not a proof. Queffelec [48] is used as a proof template (l.4234).
- **First fundamental theorem for GL_2, Clebsch-Gordan, algebraic Peter-Weyl, complete reducibility in char 0** (l.1786-1806, 1826-1830): uncited, standard, not in Mathlib.
- **Garland-Lepowsky**: not cited; in char 0 Lemma 7.9 is equivalent to H^*(sl_2[t]) = H^*(sl_2). The paper gives its own proof through the geometry of a variety Q_d (l.4841-4865).
- **Pseudocharacters: Chenevier [44] (and Rouquier in [F])** (l.2100-2101: "Lift the point by integrality and apply the trace realization for determinant-one characters [F, 44]"). Form: a function on a group with values in an algebraically closed field, 2 invertible, satisfying the SL_2 trace identities, is the trace of a representation. Covered.

### 3.6 Algebraic geometry, number theory, group theory (Part I)

- **Macasieb-Petersen-van Luijk [36, Thm 1.1, Sec 2.3 eqs (4)-(5), proof of Thm 7.2]** (l.1068-1076, 1091-1092): the character curve of J(4,2n) is geometrically irreducible of genus abs(n) - 1; hyperbolicity. Form used equals form cited; needs checking against the source for the exact knot family conventions (J(4,2n) versus J(2m,2n)) and the genus formula.
- **Fisher [39, Sec 2]** (Weil's formula for the Jacobian of a binary quartic, l.1248-1250); **Miranda [38, (II.5.2), (III.4.3)]** (l.1253-1256): degree of the fundamental line bundle of an elliptic surface is chi(O); p_g >= chi(O) - 1. Standard.
- **Lang-Weil [40], Dickson [41, Sec 260], Steinberg via Carter [42, Thm 12.5.1], Goursat** (l.1537-1557): used in Prop 3.4. Standard.
- **Dirichlet's theorem** (l.1362): off the path if a single pair of knots is used, but see I.19.
- **Artin-Tate, valuation rings dominating local rings** (l.2125, 2155-2157): in Mathlib.

### 3.7 Internal use of [F] beyond its statements

- FLAG 10. **Characteristic.** Theorem F:1.1 is stated "Over a field of characteristic zero" (F l.238-239). The main paper uses it over Z_(l), F_l and "our localization of Z" (l.1796, 2019-2021, 2367, 6732, 7961, 8132), relying on the one-page Section F:2.5. Off the char-0 critical path except through Prop 3.4-type reductions, which are character-variety statements and do not use F.
- FLAG 11. **Lemma F:5.3** is about localizing page categories at bidegree-zero total-residue denominators. The main paper cites it (l.5545, 5938, 6060, 6420) as a general fraction lemma for dg algebras and for inverting the first jet t_1, which has bidegree (-2,2) and does not pass F's denominator test.
- FLAG 12. **Prop F:3.6** is stated for cohomology of closed evaluations; l.3636 and l.4363 use a category-level finite-order equivalence that appears only inside its proof.
- FLAG 13. **Lemma F:3.2** does not state naturality of the two-colour passage with respect to cups and caps, which Lemma 7.8 needs (l.4775).
- FLAG 14. **Lemma F:4.2** needs H_1(M;Z) without 2-torsion; the main paper never checks it (true in the cases used). **l.1855** cites F:4.2 for shifts that are in F:4.1.
- FLAG 15. **Theorem F:6.9** is used for X_i # S with S arbitrary (l.297-300). Its proof needs the second paragraph of F:1.1(4) (decomposition and diffeomorphism invariance) and Theorem F:6.1, whose proof has picture-level steps (Lemmas F:6.3, F:6.4) and one unexplained claim (Lemma F:6.2: values in H^*End(l)((w)), F l.3686 versus F l.3702-3703).

## 4. Early targets: algebraic and computational pieces that can be formalized first

Ordered roughly by usefulness per unit effort. "V" marks items we machine-checked or hand-checked numerically.

### 4.1 Finite computations and identities (S each)

1. **Monodromy matrices** (l.672-700): T(k) = [[k,1],[-1,0]]; (T(2)T(1))^2 = (T(1)T(2))^2 = T(1)^3 = T(0)^2 = -I. V.
2. **Table 1 consistency** (l.580-609): sum of leg sections = e_i x_i in Z<x,y,b> for all eight seams; twist sums 4, 2, 3, 3 = e_i + e_j per bar. V.
3. **SL_2 trace identities**: Fricke tr[A,B] = a^2 + b^2 + c^2 - abc - 2; tr[a,B] - 2 = -det(aB - Ba); (3.8) 2 a_0 b_0 z = a_0^2 b_0^2 + z^2 - z'^2; (4.2); squared Cayley-Hamilton; (t_1+t_2+t_3-4)^2 - t_1 t_2 t_3 factorization and its value (t_1-t_2)^2 at t_3 = 4; elimination identity u^2 + v^2 - (c + 1/c)uv + (c - 1/c)^2 = 0 (l.1944-1949); tr Ad(M) = tr(M)tr(M^-1) - 1; the unipotent test 2 b_21^2 = 0 (l.2107-2110); pants and punctured-torus relations of Section 8 (l.5505-5519). V (all).
4. **Double-twist identities (3.2)-(3.4)** (l.1040-1066): s = 2 + t^2 (t-2)(t+2-c^2), wu - vw = (1 - t(t-1)(t+2-c^2))(u - v), w^n = S_{n-1}(s) w - S_{n-2}(s). V on random rational matrices (`/tmp/spc4/scripts/check1.py`). Mathlib has Chebyshev polynomials and `Matrix.SpecialLinearGroup`.
5. **Prop 3.2 specialization** (l.1234-1247): at (q,Q,h,H') = (2,3,1,2) the formulas for x, y, B; the invariants i = T^6 I, j_4 = T^9 J_4 have degrees 12 and 18; their coefficients mod 101 and the Euclidean remainder sequence with leading coefficients 85, 57, 17, 70, 26, 75, 64, 5, 31, 58, 93, 49, 75; gcd = 1. V, reproduced exactly. A `decide`-style or certificate-based Lean proof is feasible.
6. **Torsion (Z/2)^5** (Prop 5.2, l.2795-2844). V. Off path.
7. **Lemma F:4.3** total residues; **crossing matrices** of Lemma F:3.2 (d_+^2 = d_-^2 = W, c d_+ = d_- c); **Remark F:5.5**; **square-root lemma** in Lemma F:5.4.
8. **Affine Weyl element** (l.4755-4808): w_c = [[0,1],[cu,0]] conjugates 1 + a u^j E_12 to 1 + c a u^{j+1} E_21 and normalizes the Iwahori; SL_2(k[u]/u^N) is generated by elementary matrices. V.
9. **Bead supertrace computation** of Lemma 7.4 (l.4406-4429), finite and explicit.
10. **Involution and sector algebra** (l.8073-8094): commutator identities; if u^2 = 1 and ad(u) is locally nilpotent then u is central (char not 2); orthogonal idempotents p_chi. V.
11. **Local nilpotence toolkit** (F l.2770-2787, 3161-3176; main l.6955-6957): an operator that is both invertible and locally nilpotent forces the module to vanish; commuting sums; uniform-bound lemma.
12. **Transcendence** (l.8177-8180): in a domain over an algebraically closed field of char 0, a nonconstant t has linearly independent powers, also after localization.

### 4.2 Group theory (M)

13. **Lemma 2.1 and Theorem 2.2 as pure group theory.** Extract the finite presentation of pi_1 of the graph of groups (relations (2.4)-(2.5), the match identifications (2.2) with Table 2, the knot-bar amalgam (2.6)) and prove: the image of pi_1(O) is trivial and the quotient is free of rank four on m_0..m_3; after killing m_j the group is trivial for every knot group with meridian normally generating. This is the cheapest high-value check of the claim "X(K0,K1) is a homotopy sphere" and is independent of all Khovanov theory. It can also be cross-checked by coset enumeration for specific knots before formalizing. The extraction of the presentation from the geometry (self-transport, l.746-760) is the informal part.
14. **Lemma 3.1** (l.991-1007): SL_2 representations of the torus knot group restricted from the satellite.

### 4.3 Algebraic geometry of the matching equations (M-L)

15. **Prop 3.2(1)**: the two conics, their parametrization by M(q), smoothness, nonzero differentials of x, y, X, Y.
16. **Prop 3.2(2), algebraic core**: the genus-one fibration (UZ)^2 = F(U), its invariants I, J_4, deg j = 36, hence the Jacobian elliptic surface has chi(O) >= 3 and p_g > 0, hence not uniruled. Needs elliptic surfaces (not in Mathlib); can be isolated as "this explicit surface has no nonconstant rational curve through a generic point".
17. **Pole-exclusion lemma for one centre** (l.2187-2209): pure valuation theory.

### 4.4 Representation theory independent of topology (M-XL)

18. **Temperley-Lieb at loop value 2 versus GL_2** (l.1786-1806): linear independence of noncrossing matchings, FFT for GL_2 in char 0, Rep(GL_2) and Rep(PGL_2) as the idempotent completion.
19. **Khovanov arc algebra H^m** and Lemma F:2.2 in arc-algebra form; **HH of k[X]/X^2** with its bigrading (classes at (delta,q) = (0,0), (1,2), (2,2), (3,6), (4,6), ...) and HH of arc algebras in low weight (l.3982-4007). This is the natural meeting point with existing Khovanov homology in Lean.
20. **The arc group**: define J = PGL_2[[u]] as a pro-algebraic group (or its Hopf algebra / the Lie algebra sl_2[[u]] with G_0-action); graded representations; **Lemma 7.9 in degrees 1-4 in char 0**, e.g. via H^i(u sl_2[u])^{SL_2} = 0 for i = 1..4 (Garland-Lepowsky); the one-strand check Ext^*_{J^g}(V,V) = k at (0,0) plus k at (1,2), to be compared with item 19. This comparison (iso in delta = 0, 1; cofibre starting with the dot at (2,2), an Ad-vector that is not J-invariant) is exactly the shape of Theorem 7.1 for one strand and is the best small test of that theorem.
21. **Tannakian reconstruction (Deligne-Milne 2.11)**: not in Mathlib; reusable; XL.
22. **Relative bounds and strict maps** (III.1) and the bar-shift lemma; **Lemma F:5.1**'s commutative-algebra core; **Hopf-algebra and Tor computation of Theorem F:6.1** (Smith normal form, power maps on a conilpotent Hopf algebra).
23. **SL_2(Z) shear lemma** (l.5675-5691) and the **density lemma** for subgroups of PGL_2(K[u]/u^{d+1}) (l.5615-5624).

### 4.5 Explicit Khovanov complexes

There are essentially none. The paper never computes the Khovanov homology of a specific link beyond: the unknot and Hopf-type closures of a 2-strand half twist with a curl in the solid torus (Lemma 4.1, l.1903-1934, a three-term complex), 2-strand crossing complexes, and annular closures governed by HH(k[X]/X^2). All "computation" is structural (degree bounds, t-structures). So existing Lean Khovanov homology helps only as a model for the disk category of Lemma F:2.2.

## 5. Gaps, unjustified steps, suspicious claims

Ranked. "Fatal" means: on the critical path, and the argument does not go through if the step fails.

### Fatal if wrong

1. **Coherent disk algebra (F Sections 2.3-2.4, F l.1307-1546; Theorem F:1.1 is "conditional on the disk data constructed next", F l.997).** See FLAG 1. Specific soft spots: F l.1372-1383 (coherence reduced to one equation by 1-truncatedness, with no statement of which mapping spaces); F l.1395-1411 (homotopy pullback of an operad acting on an infinity-category with one acting on its homotopy category, not defined); F l.1420-1447 (coherent functor on the space of all tangles via "elementary rows"). Also Lemma F:2.1 (planar to spatial, F l.1045-1180), excision and disk descent (F l.378-530). Everything in the main paper is conditional on this.
2. **The map from the ordinary module (F l.578-605, 692-713, 1287-1306).** Needed for Theorem 1.1(1) and for the meaning of Theorem 1.2. Requires matching the ETW movie functor with the MWW evaluation (signs, gradings, mirror) and MWW's S^3 invariance; F l.1300-1302: "The bent map is the ball evaluation of [6]. This proves independence of the bending and of choices of the input ball presentations, as well as the isomorphism on the Hom spaces."
3. **Equality L(c_j) = Rt(t^j) (l.8162-8173).** Twelve lines. The class of j torus pairs must be followed through six comparison maps, one of which is the inverse of the Theorem 5.A equivalence and one of which (Theorem 6.8) itself inverts Lemma 6.6, interchanges handles and evaluates the knot exteriors. The only justification is l.8170-8171: "The vertical comparisons act away from the cap, and both they and the localization maps preserve the units." Theorem 6.8 is stated only as vacuum-preserving (l.3742-3745); no statement says these maps are linear over insertions in the polygon cap. Theorem 5.A has such a clause ("preserves ... all insertions away from the cuts", proved in one sentence at l.2251-2252). A formalization needs a new lemma: each comparison map is a map of modules over the endomorphism algebra of the vacuum in the cap T^2 x D^2.
4. **Theorem 5.A, passage from support to width zero (l.2221-2245).** Three sentences claim that the whole support/representation/rigidity argument persists for Verdier quotients by smaller width and for Kan-extended coefficients: "Thus the Hom comparisons persist in Q. Applying the lemma to the strings defining the Kan extensions likewise preserves the exterior equations on the coefficient supports."
5. **Theorem 5.A, realization step (l.2130-2138).** "A field point of Spec A_ext where both gluing meridians on each knot bar have distinct eigenvalues comes from matched representations after algebraic extension." A point of the spectrum of a subalgebra of functions on a representation variety need not come from a point of the variety; reducible vertex characters and relations not implied by vertex relations plus peripheral matching are not addressed. The rigidity theorem (Prop 3.2(2)) is only about families whose generic point comes from matched representations (l.1160-1163), so this step is what connects the skein theory to Part I.
6. **Lemma 6.6 (l.3464-3530).** The hinge of Section 6; its hypotheses are denominator systems a, b, d defined in prose (l.3431-3446), and its proof says "We can now use the descent argument in the proof of Theorem 5.A" (l.3503). The final step (l.3519-3524) needs every a-test word to have a representative among the d-test words: "Since the tests are joint over the indicated surfaces, the entire a-polynomial has the value of a d-denominator at this point."
7. **N = P tensor_{E_m} (Q_H tensor_B R_c) (l.6401, "The cleaved description gives").** The starting formula of Theorem 10.6. Section 6.6 (l.3737-3741) defines N by coends over match categories; replacing these by tensors over vacuum endomorphism algebras is not proved where it is used.
8. **Prop 8.3 (l.5155-5249).** A filtered, lax symmetric monoidal refinement of the disk comparison compatible with all placements, duality and sewing, made coherent by "Orthogonality for the cohomological t-structure gives a contractible space of lifts" (l.5211-5212). A sketch of a hard coherence statement; relies on the uncited multi-variable universal property of D^b (FLAG 8).
9. **Section 11.5 framing table (l.7289-7456, table at l.7449-7452).** The bound delta >= 0 in the two-intersection case depends on integer shifts read off Figures 7 and 8 in prose ("The two rotations thus add to -2 pi in the oriented normal bundle. This is one negative twist relative to the torus framing, contributing +1 to delta", l.7330-7332). One entry is -1 ("Consequently L_H has bound zero and L_I has bound -1", l.7361-7362) and is rescued by a parity-dependent choice. An off-by-one here breaks Theorem 11.1. The arithmetic is internally consistent, but the framing claims cannot be verified from the text.
10. **Lemma 11.3(1) (l.6912-6922).** Base case of the page estimate, four sentences: "In every contributing block the projection of the elementary link is a retract of a finite sum of vacua with combined shift zero."
11. **Diagram (13.1) (l.7989-8001).** Commutativity of a square of derived, localized algebras is asserted: "Both composites apply the inclusion S_H -> R_H, sew the b-slots to B and insert the unit of R_A." Theorem 13.1 computes along one path and uses the result along the other.
12. **Brundan-Stroppel identification (l.3984-3996).** FLAG 9. The delta = 0 part of Prop 7.2 is the base of the heart.

### Serious

13. **Theorem 5.B, product rule for independent slopes (l.2521-2541)** and **repeated-parameter orthogonality (l.2657-2690)**: sketches; the first is circular as written unless reorganized (orthogonality "to the desired product" before the product line is identified); the second asserts in six lines a uniform upper bound on h and that all transverse placements avoid a common pants page.
14. **Sign-sensitive steps in Prop 7.7.** l.4690-4691 ("Its quantum shift is +1, since the adjunction unit creates an unknot by an undotted disk of degree -1 before the shift (Theorem F:1.1)") and l.4734-4737 ("Its unshifted Hom would need (delta, q) = (2, 1), hence h = 1, excluded by Lemma 7.5"). With the opposite shift convention the excluded degree becomes h = -1, which Lemma 7.5 does not exclude, and the delta >= 2 estimate of Theorem 7.1 would fail. Our reader found the conventions internally consistent, but this is exactly the kind of step a formalization must pin down.
15. **Positive-sector computation in Theorem 10.6 (l.6498-6523).** Pointwise heuristic: "This pointwise calculation determines the scalar on the reduced match variety" (l.6514-6515). The sign u = +1 on the image of A_f matters because Theorem 13.1 only injects N_f^+.
16. **Theorem 8.5(3) (l.5652-5674).** "It therefore acts trivially on the classical and (1,2) terms by Proposition 8.3", but Prop 8.3 does not state compatibility with fibre rotation; the -1 sign of -I on gauge classes rests on a second Tannakian reconstruction.
17. **Stage o versus stage f (l.7962-7964, 7624-7632).** Theorem 11.1 is at ordinary localization; Theorem 13.1 at final localization. The transfer is one sentence: "Its estimate extends across first-jet inversion by restricting the localized test module to the ordinary algebra before tensoring." Combined with FLAG 11 (F:5.3 does not cover first-jet inversion).
18. **Extension of relative bounds from discrete modules to all nonnegative modules (l.5378, 5583-5584)** "by truncations and filtered colimits": a nonnegative complex is a limit, not a colimit, of its truncations tau^{<=n}; convergence needs an argument.
19. **Change of decomposition (F l.862-921).** Needed for the paper's own end-game and for F:6.9. The reduction of arbitrary pastes to handle presentations is three sentences (F l.909-915). Avoidable for the headline via the alternative route in G.3b.
20. **W^ini, G_-, and the module structure of G over U are never given by formulas** (l.1992-1995, 2023-2024, 2306-2313: "Thus the action includes the comparisons needed on strings of arbitrary length"). Theorem 5.A is a statement about objects defined in two sentences of prose.
21. **Coherence by discreteness (l.3584-3598, 4325-4329, 4625-4630).** Repeated pattern "the transformation space is discrete ... It suffices to check compatibility of the specified ordinary maps", each needing chain-level Hom bounds for all strings of generators.
22. **Section 11.6 induction (l.7549-7575).** Hypothesis of Lemma 11.4 verified only "eventually"; the negative-stack variant is a remark without proof (l.7064-7067); the induction hypothesis must cover all peripheral decorations and lifts of smaller width ("By finite perverse truncations and composition series").
23. **Lemma 2.1 / Theorem 2.2 (l.746-856).** We found no error and the homology bookkeeping checks, but the "self-transport" argument (l.746-760) is informal, basepoint and conjugation conventions are easy to get wrong, and the final step uses relations such as "the self-match takes x_0 to 2x_5 - x_7 = 2z" that depend on exact reading of (2.2) and Table 2. This is cheap to verify independently (early target 13) and should be done before any other investment, since everything else is moot if X(K0,K1) is not simply connected. Note also that no independent evidence is offered that the simplest member X_* = X(unknot, unknot) is standard, which would be a useful consistency check of the construction.
24. **Prop 3.2(2), "From projective traces to the matching equations" (l.1266-1313).** Recovering x, y, X, Y, Z as regular functions on the parameter curve with fixed signs uses normality and sign choices at the pin; the logic is delicate (avoiding ramified base change) and written tersely. **Prop 3.4** proves a characteristic-zero multiplicative-independence statement by reduction to a finite field with Lang-Weil and Dickson (l.1595-1618); correct in outline, heavy to formalize, and it puts Prop 3.3-type good reduction on the critical path.
25. **Hyperbolic geometry input for h not identically zero (l.1091-1101).** "It takes our longitude to a nonzero power of the preferred longitude of J(4, 2n)" uses the Loop Theorem and an identification of groups; then Neumann-Zagier. Plausible; replaceable by an algebraic argument.

### Minor

26. Mis-citations: l.1855 (F:4.2 for F:4.1); l.7603-7604 (F:3.6 for F:3.7); F l.880 (Cerf reference).
27. Notation overload: r, B, D, H, I, q, P, Q each have three or more meanings (list in notes-D, item D15). W is both the exterior (l.457) and a sewing complex (l.2254) and the image of lambda_J (l.1016). P is both a pair of pants (l.860) and the image of pi_1(O) (l.761) and the polygon algebra.
28. Terms defined only in running prose: page, pin, slot, match, seam, cap, marking, carrier, cleaving, liftability, seam volume, external word, offset, charge.
29. The date "December 4, 2026" and references to an ICM 2026 proceedings volume, a 2026 "K3" problem list, and 2025-2026 arXiv numbers ([22], [23], [21], [7]) could not be checked here.
30. The abstract says "Every handle decomposition requires both one- and three-handles"; this rests on Theorem F:6.9, whose chain is separate from and additional to the torus detection.

## 6. Dependency DAG (edge list)

`X <- Y, Z` means X depends directly on Y and Z. EXT:name is an external black box.

```
# Layer F
F.2  <- F.1, EXT:BHPW, EXT:RobertWagner
F.3  <- F.1, F.2, EXT:ETW, EXT:MWW, EXT:RenWillis
F.4  <- F.1, F.2, F.3
F.5  <- F.4, EXT:AyalaFrancis, EXT:GRW
F.6  <- F.4, F.5
F.7  <- F.4, F.5, F.6, EXT:HigherAlgebra
F.8  <- F.7
F.9  <- F.8, F.3
F.10 <- F.8, F.6
F.11 <- F.9, F.10, EXT:Cerf
F.12 <- F.8
F.13 <- F.4, F.5, F.6, F.2
F.14 <- F.13
F.15 <- F.8, F.9, F.11, F.13
F.16 <- F.15
F.17 <- F.2, F.8
F.18 <- F.17
F.20 <- F.8, F.12, F.13, F.14, F.15, F.16, F.17, F.18, F.19
F.22 <- F.20
F.23 <- F.20, EXT:Pseudocharacters
F.24 <- F.20
F.26 <- F.8, F.9, F.11, F.12, F.14, F.17, F.20

# Part I
I.2 <- I.1 ; I.3 <- I.1, I.2 ; I.4 <- I.3 ; I.5 <- I.1, I.3, I.4
I.6 <- I.1 ; I.7 <- I.3 ; I.8 <- I.6, I.7 ; I.9 <- I.8, I.2, I.4
I.11 <- I.9, I.10, I.5
I.15 <- I.12, I.14 ; I.17 <- I.16, EXT:MPvL ; I.18 <- I.17, EXT:NeumannZagier, EXT:LoopTheorem
I.19 <- I.16, I.17, I.18 ; I.20 <- I.10
I.21 <- I.15, I.16, I.17, I.18, I.19, I.20
I.22 <- I.14, I.17, I.20, I.21, EXT:EllipticSurfaces
I.23 <- I.21, I.22, EXT:Dirichlet
I.24 <- I.21, I.22, I.23, EXT:LangWeil, EXT:Dickson, EXT:Steinberg

# Part II
II.1 <- F.8, F.2, F.12, F.18, EXT:FFT_GL2
II.2 <- II.1 ; II.3 <- II.2, F.20 ; II.4 <- II.2, II.3, F.17
II.5 <- F.9, F.10, F.20, F.24, I.24, I.5
II.6 <- II.5, F.20, F.21, F.22, F.23, F.24, I.22, I.24
II.7 <- II.6, F.24, F.25
II.8 <- II.2, II.3, II.4, F.17, F.18, F.24, F.25, I.24
II.9 <- II.8 ; II.10 <- II.8, II.9, F.25 ; II.13 <- II.7, II.8, II.10
II.14 <- II.13, F.20, F.24
II.15 <- F.8, EXT:AyalaFrancis ; II.16 <- II.15, F.9, F.10 ; II.17 <- II.8, II.15, F.20
II.18 <- II.14, II.15, II.16, II.17
II.19 <- II.6, II.18, F.21, F.23
II.20 <- II.15, II.3, F.20
II.21 <- II.16, II.18, II.19, II.20

# Part III
III.2 <- II.1, F.2, F.8, F.17, F.18, EXT:BrundanStroppel
III.3 <- III.2
III.4 <- III.2, III.3, F.13, F.16, EXT:DeligneMilne
III.5 <- III.4, F.13 ; III.6 <- III.2, F.2, F.17, F.18
III.7 <- III.4, III.5, III.6, EXT:EGNO
III.8 <- III.7, F.14 ; III.9 <- III.5, III.8, III.10, EXT:Takeuchi
III.11 <- III.2, III.3, III.4, III.7, III.9, III.10
III.12 <- III.11, II.20 ; III.13 <- III.12, II.15 ; III.14 <- III.13, I.21, EXT:BZFN
III.15 <- III.11, III.12, III.13, III.14 ; III.16 <- III.15
III.17 <- III.2, III.3 ; III.18 <- III.17, III.15, F.8
III.19 <- I.20, I.21 ; III.20 <- III.18, II.3, F.12 ; III.21 <- III.20
III.22 <- II.21, III.1, III.14, III.15, III.18, III.19, III.20, III.21, F.24

# Part IV
IV.1 <- II.10, II.21, III.17 ; IV.2 <- IV.1, III.17
IV.3 <- II.10, III.15, F.20 ; IV.4 <- III.2, III.3, III.11 ; IV.5 <- III.2, II.4
IV.6 <- IV.3, IV.4, IV.5, F.17 ; IV.7 <- IV.4, IV.6 ; IV.8 <- IV.2, IV.7
IV.9 <- IV.8, III.15, F.24
IV.10 <- III.1, III.15, III.16 ; IV.11 <- III.16, III.21
IV.12 <- IV.9, IV.10, IV.11, III.22

# End-game
G.1  <- II.6, II.13, II.14, II.21, III.22, F.9
G.2  <- G.1, IV.12, III.19
G.3a <- G.2, F.9, I.11
G.3b <- G.2, F.2, F.8, F.9, F.11, I.11        (paper's route)
G.3b <- G.3a, EXT:MWW_invariance, EXT:MWW_S4, EXT:ManolescuNeithalath_connected_sum   (alternative)
G.3c <- I.11, EXT:Freedman
G.4  <- G.3b, F.26
G.5  <- G.3b, EXT:Brown
HEADLINE "some homotopy 4-sphere is not diffeomorphic to S^4" <- G.3b, I.11
```

Suggested order of attack, cheapest decisive checks first: (1) early target 13 (pi_1 computation); (2) items 3-5 of 4.1 and targets 15-16 (Part I algebra, already numerically confirmed); (3) targets 19-20 (one-strand test of Theorem 7.1); (4) a precise statement, not proof, of Theorem F:1.1 as an axiomatized interface, followed by a careful human reading of gaps 3-7, which are where a hole in the argument is most likely to be found without first building Layer F.

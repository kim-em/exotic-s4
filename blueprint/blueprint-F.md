# Node-level blueprint for paper F: "Gluing, sweep operators and skein width in dimension four"

Source: `/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt` (4495 lines). "F l.N" is a line of that file, "X l.N" a line of `/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt`. Node numbers F.1 to F.26 are those of `blueprint-khovanov.md`, Layer F; this file refines each into sub-nodes. Coarser reading notes are in `notes-F-companion.md`; Astra's review is `astra-final.md` (its section 3A is the subject of sections 2 to 5 below).

Sizes: S under 200 lines of Lean, M 200 to 1000, L 1000 to 5000, XL more, or needs a theory that does not exist in Lean.

Status: a plan and a critical reading. Nothing here certifies F. Sections of F that I re-read line by line for this file: 1 (l.196-999), 2 (l.1001-1575), 3.1 (l.1589-1780), Proposition 3.5 (l.2055-2086), the statement and first half of the proof of Theorem 4.4 (l.2456-2605, 2700-2787), Lemma 5.3 (l.3113-3179). For the other nodes the statements and line ranges are taken from `notes-F-companion.md` and spot-checked against the section headers; where a coherence assessment rests on the notes and not on a re-read, the table says "(notes)".

## 0. Verdict

1. **What F proves and how.** Theorem F:1.1 (F l.237-283) is proved in Section 1 "conditional on the disk data constructed next" (F l.997), assuming "a coherent system of operations on three-balls, together with reflection, adjunctions and a marking by ordinary fillings" (F l.288-290). Section 2 constructs that system from the homotopy-category-level movie functor of Ehrig-Tubbenhauer-Wedrich (F l.1272-1275) by a rigidity argument. No external source supplies the coherent structure.
2. **The rigidity mechanism is sound; the write-up around it is not a proof.** The core homological claim (F l.1337-1340: discrete terms give a discrete end whose points are ordinary natural transformations) is correct, and it is used in the correct direction everywhere I checked: only vanishing in negative homological degree is needed, and that survives limits. I found no step of F l.1307-1546 or l.1686-1723 that is false as stated. What is missing is everything that turns the mechanism into a theorem about an operad of three-balls: the operad, its endomorphism target, the homotopy pullback at F l.1395-1411, the recovery lemma (Lemma F:2.1, F l.1045-1180) and rotation descent (F l.1499-1513) are stated in two or three paragraphs each, with no objects defined at a level one can check. Section 2 is in the state of a research announcement.
3. **Most of the infinity-categorical content is avoidable for the application.** The application takes cohomology of specific complexes and compares classes in them. That is a statement in the homotopy category of complexes, and it can be reached from a strict dg model built on fixed decompositions: Bar-Natan's planar algebra of complexes (or Khovanov's arc algebras with bimodules) is a strict dg object, excision can be a definition instead of a theorem, and each remaining coherence statement becomes "a specified class in H^0 of an explicit Hom complex exists and is unique", which is a property and not extra structure. Section 5 proposes this as Route S.
4. **What Route S does not remove.** (a) Sign-correct functoriality of Khovanov homology at the level of the homotopy category (the 15 movie moves, and the sweep-around move for S^3). This is in the literature but is a large formalization in its own right, and TauCeti has only Reidemeister I so far. (b) Smooth-to-combinatorial topology: every smooth surface in a decomposed four-manifold must be presented by movies, and every isotopy by movie moves and moves across cuts. (c) A slide of an exterior strand over a variable input, and the two-colour passage, must still be natural at the A-infinity level; rigidity gives this, but the Hom bounds must be proved for every pair of generators involved. (d) The work of restating Theorem F:4.4 and the Section 5 lemmas in the strict model; I have not done that restatement, and it is the main unverified part of the proposal.
5. **For the headline, seven of the 26 nodes drop or become definitions.** With the ordinary end-game (blueprint-khovanov G.3b alternative; the `skeleton` branch's `LasagnaTheory.isEmpty_diffeo_of_linearIndependent`), F.11 and F.26 are not needed, F.5, F.6 (rotations) and F.7 (operad, units) are replaced by definitions, and F.8, F.10 become statements about iterated bar constructions. See the table in 6.0.

## 1. What the application consumes

Every use of F in X, by label (X line numbers of the citations, collected by `grep -n 'F:[0-9]'`):

| F result | X lines | What is consumed |
|---|---|---|
| Thm 1.1 (unqualified) | 86, 230, 273, 1754, 1997, 3930, 4161, 4276, 4691, 6818, 6830, 8169 | (a) the map from ordinary fillings respects the relations of the lasagna module (273); (b) the Hom coend (1.1), e.g. solid torus Hom = Hochschild chains of the disk category (1754), three-annulus cut (6818); (c) the pasting formula (1.2) and cap conventions (1997, 6830); (d) the adjunction shifts (4691) |
| Thm 1.1(1), (4) | 261, 292 | P(B^4) = k; change of decomposition for the derived end-game |
| Lemma 1.2 | 1997, 3265, 6830 | Not the Cerf role. Used for the collar bar, for a co-Yoneda reassociation "as in the reassociation preceding Lemma F:1.2" (3265), and for "the two opposite bends at the edge of the common page" (6830) |
| Lemma 2.2 | 1761, 4528 | Hom between matching generators in h = 0, q >= 0 |
| Prop 3.1, Lemma 3.2 | 4414, 2421, 4775 | curved two-colour model; passage of colours |
| Prop 3.5, 3.6, Lemma 3.7 | 405; 2924, 3636, 4363, 7604, 8413; 387, 3193, 8522, 8550 | affine gluing; collision at finite order (only the proof content of 3.6 at 3636, 4363 is on the one-colour path) |
| Lemmas 4.1, 4.2, Section 4.1 | 3930, 4511, 6993; 1750, 1855, 2432, 3930, 4511, 7179 | mixed diagrams, centered shifts, reorientation |
| Thm 4.4 | 1690, 1847, 2003, 2050, 2235, 3127, 3282, 6934, 6939 | paired sweeps, end comparison, leading pole |
| Lemmas 5.1-5.4, Rem 5.5, Sections 5.3, 5.4 | 2062, 2239, 3473; 2077, 2083; 2015, 2024, 2469, 3128, 5545, 5938, 6060, 6420; 2317, 2323, 3058; 2390, 2560 | supports, transport, localization, roots |
| Prop 6.8, Thm 6.9 | 3032; 91, 160, 289, 297 | beta-compatibility; handle statement |

Three structural facts about this list decide what can be weakened.

- **(U1) All cutting three-manifolds are products.** X cuts "at Y = dO and at the union x × Sigma of the three Heegaard pages" (X l.1991). The pieces of Y are S^1 × pants and cable spaces; the pages are S^1 × Sigma; the caps are T^2 × D^2; O is cut "along the four-holed page into mapping tori" (blueprint-khovanov IV.1). No hyperbolic piece is ever a cutting face: the knot exteriors are evaluated through transverse-surface models (X Section 6). So every C(M; p) that occurs is a band category of a surface or an (iterated, possibly twisted) trace of one.
- **(U2) Only cohomology classes and maps between cohomology groups are output.** The final statement (X l.8156-8180) is an equality L(c_j) = Rt(t^j) in H^{0,0} of one complex and an injectivity statement. No space of choices is ever an output.
- **(U3) F itself argues by cutting hierarchies downstream of Theorem 1.1.** For example F l.2074-2077: "Cutting a band along proper disks now proves the assertion for surfaces with boundary. Gluing a disk back along an annulus gives it for closed surfaces. Attaching three-dimensional handles extends the comparison to the remaining pieces by the same excision formula."

## 2. Anatomy of the coherence argument

The argument is F l.1307-1546 (planar action, orientation, reflection) with F l.1045-1180 (recovery of spatial operations) and F l.1686-1723 (the same mechanism for the weight deformation). I split it into sixteen claims. "Kind": HA = homological algebra in dg categories; H = a statement in the homotopy category or on cohomology; TOP = homotopy type of a geometric space; INF = needs infinity-operads or (infinity,2)-categories as stated.

| # | Lines | Claim | Kind | Assessment |
|---|---|---|---|---|
| C1 | 1317-1322 | The oriented (framed) little disks operad is modelled by parenthesized ribbon-braid groupoids; configuration spaces are aspherical | TOP | Standard, uncited. In Route S replaced by a presentation (braiding, twist, relations), so the homotopy type of configuration spaces is never needed |
| C2 | 1328-1330 | Natural transformations between exact functors out of perfect categories can be computed on split-generating full subcategories | HA | True (Morita invariance of bimodule Hom). Stated in one sentence "by the universal property of perfect closure". Needs the multilinear version (F l.307) |
| C3 | 1330-1340 | The end computing transformations is a totalization over strings; if inputs are free in h = 0 and outputs have cohomology only in h = 0 the terms are discrete and "the end then gives precisely ordinary natural transformations of degree (0,0)" | HA | True. The hypothesis is stronger than needed: vanishing of H^{<0} of the outputs suffices (see 3.2). Unstated: the input Hom complexes are concentrated in h = 0 only cohomologically, so one must first replace the generator subcategory by its cohomology (formality of a dg category with cohomology in one degree) |
| C4 | 1341-1345 | A homogeneous element of a graded-free A-module, A = k[T], is detected at T = 1 | HA | True, two lines. Size S |
| C5 | 1346-1354 | The slide (2.1), F(-) beta_Q = beta_P G(-), exists over A: defined on tuples of tangle generators by the motion movie, natural because the naturality defect is homogeneous in a graded-free module and vanishes at T = 1 "by naturality on actual tangles with the Lee marking" | HA + H | The HA part is fine. The H part rests on F l.1302-1306: local full faithfulness of the Lee marking "by [8, Section 2]", one sentence, and "carry the whole filling, including its input balls, along the motion" |
| C6 | 1355-1371 | Slide of a composite equals the composite of slides: checked on web generators, where after moving braids outside the transformation space is discrete; equality at T = 1 from geometric isotopy on tangles, since in the Lee fibre every tangle and every web is a retract of shifted tangle generators (F l.1263-1270) | HA + H | Correct as far as I can check. Two generating systems are needed because stacks of tangle generators do not have Hom in h = 0 (F l.1356) and webs with red edges are not tangles; the Lee fibre is the only link between them |
| C7 | 1372-1383 | The bicategorical transformation is an end whose stage-s terms are cores of functor categories; near the relevant functors these are 1-truncated, so "the only further boundary condition is equality of the two pastings at s = 2" | INF | Correct in principle (a totalization of 1-truncated spaces is determined in stages 0, 1, 2). The end itself, "enriched transformations between the bicategorical functors F, G", is not defined. In a strict model this becomes the axiom list of a braided monoidal bicategory |
| C8 | 1384-1394 | At T = 0 the slide agrees with the motion movie on all blue tangles: check on elementary tangles (crossings, cups, caps), whose juxtapositions have End in h = 0, then subdivide | HA + H | Fine given the movie relations of ETW |
| C9 | 1395-1411 | Pairs (U on L(D), V on B_b, equivalence i U = H(V) i^{tensor n}) "form an operad by pasting"; over each geometric motion the fibre of its path space is contractible; "its operadic inverse gives the marked action" | INF | The weakest written step. V lives in an endomorphism operad of B_b in an (infinity,2)-categorical sense, H(V) in the endomorphism operad of the cohomology bicategory; neither operad, nor the map H between them, nor the pullback is defined. The idea is right: an operad map that is an equivalence of groupoids in each arity can be inverted, and full faithfulness makes all braid relations automatic |
| C10 | 1413-1419 | The lift from the full configuration space: "after canceling braids the spaces of comparisons reduce to the discrete spaces of isomorphisms of identity wires" | HA + TOP | Fine |
| C11 | 1420-1447 | A coherent map from the space of all band tangles to the core of the Hom category, by resolving the tangle space by flags of subdivisions into elementary rows, on which "the component of that equivalence is contractible by vanishing in negative h" | TOP + HA | The HA input (no negative End for a circle-free matching up to braids, F l.1421-1422) is right, and it is necessary: for a general tangle End has negative h, so the homotopy-level movie functor does not determine the map from the tangle space. The TOP input (the resolution is an equivalence; subdivisions exist locally in families) is asserted by reference to disk descent, with a finite-order-of-contact argument at F l.1425-1438 |
| C12 | 1045-1180 | Lemma F:2.1: planar data extend uniquely to tangent-framed spatial operations | INF + TOP | An additivity theorem for a non-standard coloured operad, proved by a grid picture. Not checkable as written. Route S never needs it |
| C13 | 1460-1497 | The space of automorphisms of the marked algebra is contractible: the ratio u_x of two identifications is unipotent (F l.1467-1471); on planar matching generators it is determined by a scalar on the undotted copy, and "a unipotent scalar is the identity" (F l.1484-1491) | HA | The algebra is correct and attractive. It proves pi_0; the higher homotopy of the automorphism space is covered by "the end on these planar generators is discrete" (F l.1492) plus Lemma 2.1 |
| C14 | 1499-1513 | Oriented algebras are homotopy fixed points of rotations on tangent-framed algebras; a connected group acting on a contractible component has contractible fixed points | INF | Formally fine given C12, C13 and a definition of the space of marked algebras. Route S replaces rotation invariance by fixed charts |
| C15 | 1515-1546 | Reflection is identified with both normalized adjoints; disk turns of Lemma 1.2 hold because "on each actual tangle the comparison is the identity by the marking" | HA + H | Seven lines for disk turns (F l.1539-1546). The H-level fact being used is invariance of the closed-up Hom under moving endpoints around the back of the boundary sphere, which is the sweep-around property of MWW; F never names it |
| C16 | 1686-1723 | Prop F:3.1: comparisons lift order by order in J = (w_i) because the j-th layer of every relevant Hom or end has cohomology starting in h = 2j | HA | Correct, and here F does use obstruction groups properly: the obstruction in h = 1 and the choices in h <= 0 of layer j vanish for j > 0 because w_i has bidegree (2,-2). Convergence (F l.1708-1710) holds because in each bidegree only finitely many powers of J occur |

Summary: C2, C3, C4, C13, C16 and the algebraic halves of C5, C6, C8, C10, C11, C15 are ordinary dg homological algebra and can be formalized. The H-level halves need sign-correct functoriality in the homotopy category. C7, C9, C12, C14 are the claims that need infinity-operads as stated, and C1, C11, C12 need homotopy types of spaces of embeddings. Those are the ones to avoid.

## 3. Astra's four questions

### 3.1 "Are the specified generators sufficient for the relevant functor categories, including variable inputs and compositions?"

Yes, provided three statements are proved. None is in F beyond a sentence.

- **Q1a (generator reduction).** For small dg categories C_1, ..., C_n with full subcategories G_i that split-generate, and D pretriangulated and idempotent complete, restriction of A-infinity natural transformations from exact multilinear functors on the perfect hulls to their restrictions on the G_i is a quasi-isomorphism of transformation complexes. F l.1328-1330. This is Morita invariance; size M once transformation complexes exist.
- **Q1b (the right generators for each test).** For a single slide the generators are tuples of tangle generators (F l.1346-1350); for pasting they are tuples of webs (F l.1356-1359). Both are split-generators of the same Hom categories by Lemma F:2.2 and F l.1257-1262, so Q1a applies to both. The functors compared in the pasting test are functors of two or more variables (stack, then slide; slide each, then stack); on tuples of webs their values are webs times a common outside braid, so the Hom bound of Q2 holds. I checked this case and it is consistent.
- **Q1c (the two systems agree).** Equality on tangle tuples must imply equality on web tuples. F does this only in the Lee fibre (F l.1362-1370), where both are retracts of each other up to shift. This makes the Lee lasagna statement of F l.1302-1303 a hard dependency of the coherence argument as F writes it. It is not needed at T = 0: the unipotence and dot-algebra argument that F itself gives at F l.1466-1491 transfers the equality with no deformation. See 5.7, decision S5.

### 3.2 "Do the asserted Hom bounds survive the ends and totalizations computing transformations?"

Yes, and for a simple reason that F does not state. Write Nat(U, V) for the totalization over strings a_0, ..., a_s of the complexes Hom(C(a_{s-1}, a_s) ⊗ ... ⊗ C(a_0, a_1), C'(U a_0, V a_s)), in total degree (internal degree) + s.

**Rigidity lemma (node K.2).** Let C be a k-linear category (Hom in degree 0, or a dg category with cohomology in degrees <= 0 and K-projective Homs), and U, V dg functors to C' with H^t C'(U a, V b) = 0 for all t < 0 and all a, b. Then H^n Nat(U, V) = 0 for n < 0 and H^0 Nat(U, V) is the group of natural transformations H^0 U → H^0 V of functors to H^* C', of the given quantum degree.

Proof sketch: filter by s. Column s contributes to total degree n only through internal degree n - s; the hypothesis kills internal degrees < 0, so nothing contributes for n < 0, and for n = 0 only the kernel of the first coface on column 0 survives. The filtration is complete because the totalization is a product. Limits preserve coconnectivity, which is why the bound survives ends. Positive-degree groups (Hochschild-type cohomology, Ext over A when a tensor product is not free) do not vanish in general, and they do not need to: they are obstruction groups for deforming functors, not homotopy groups of the transformation space.

Consequences for reading F:

- F l.1337-1340 is correct. Its hypothesis "outputs have cohomology only in h = 0" can be weakened to "no cohomology in h < 0", which is what F l.1697-1700 and l.1421-1422 use.
- Over A = k[T] the terms need the input tensor products to be graded-free, as F says; otherwise Ext groups appear, again only in positive degrees. So freeness is needed for the identification of H^0 but not for discreteness.
- The places where positive-degree groups do matter are the existence statements in Prop F:3.1 (F l.1689-1707), and there the degree shift 2j of the layer J^j / J^{j+1} moves every obstruction group into negative degrees of the reduced end, where it vanishes. Checked.
- Where the bound genuinely fails is for general tangles: End of a tangle with crossings has negative h. F knows this (F l.1004-1005, 1356) and routes around it with webs and elementary rows. Any formalization must keep the generator hypotheses explicit in every use of K.2; "by discreteness" without naming the generators is the pattern to refuse (compare blueprint-khovanov gap 21 for the same pattern in X).

### 3.3 "Does agreement on the geometric marking determine all comparison data?"

On the planar side, yes, by C13: an automorphism that preserves the marking is the identity on generators, hence a natural unipotent ratio elsewhere, hence a scalar on the undotted summand of a web, hence 1. I checked the degree argument at F l.1487-1491: for a web with matching a and j circles the copies of z_a form the regular module of the dot algebra, and a degree-zero map from the lowest copy to a higher copy would be an endomorphism of z_a of negative quantum degree, which Lemma F:2.2 excludes.

Three caveats.

- The argument uses local full faithfulness of the marking in every bidegree (F l.1464-1465). That is F.3c-d below and depends on the comparison with the MWW ball evaluation (F l.1295-1302).
- The marking is defined only on the fibres T = 0 and T = 1 (F l.1287, 1302-1303), not over A. The construction over A is pinned down by detection at T = 1 (C4). So "the marking determines the comparison data" is true over A only through the Lee fibre.
- On the spatial side the claim is Lemma F:2.1 plus C11. There the marking determines the data only after the tangle space has been resolved by elementary rows. For Route S this question disappears, because no map from a space of tangles is ever constructed.

### 3.4 "Are the rotation and reflection structures compatible with the same marking and disk turns?"

As written, compatibility is forced by contractibility (F l.1509-1513, 1532-1536): rotations and reflection act on a contractible component of the space of marked algebras, so all equivariant structures exist and agree. That argument is only as good as the definition of the space of marked algebras and the proof that the component is contractible in all degrees, which needs Lemma F:2.1.

The mathematical content hiding under it is finite and at H level:

- a full rotation of a disk acts on a tangle complex by conjugation with the full twist and by framing rotations, and the induced map is the ETW movie map (no extra sign); F l.1759-1762 uses the same fact for one normal frame;
- reflection composed with bending equals the other bending (pivotality of the foam category, with the shifts of F l.1248-1253);
- the disk turn: moving endpoints of a ball tangle from one face to an adjacent one around a corner is the identity on Hom after closing up (sweep-around, MWW).

In Route S the first is a relation in K.6, the second is strict in the canopolis model, and the third is the single H-level theorem K.7. The 2-sphere braid relation is not optional: a ball whose endpoints are spread over several faces has no preferred planar projection, and two projections differ by a braid on S^2.

## 4. Can the coherence theorem be avoided or weakened?

Five options, from most to least faithful to F.

**Option A: formalize F as written.** Needs enriched infinity-categories, infinity-operads with units (F l.326-352), dendroidal Segal spaces (F l.1503), homotopy types of embedding spaces, the microfibration lemma (F l.405-426). None exists in Lean or Mathlib. Not a route to a finished proof on any realistic schedule.

**Option B: keep Theorem F:1.1 as a structure parameter.** This is what the `skeleton` branch does (`DerivedGluingTheory`, `CoherentDiskAlgebra` in `ExoticS4/Lib/Gluing/Theory.lean`; on `main` since #1596). It is the right intermediate state and it already has the right shape: it is stated in dg language, not infinity language. It cannot be the final state because the target is an axiom-free proof, and its `sorry` (`exists_derivedGluingTheory`) is exactly Option C or D.

**Option C: strict dg model, excision as a definition, fixed decompositions (Route S, section 5).** Recommended.

**Option D: weaken what is consumed.** Independent of the choice of model, the following reductions are available and should be taken.

- D1. Use the ordinary end-game. X_i is not diffeomorphic to S^4 because the lasagna module is a diffeomorphism invariant by construction and is one-dimensional for S^4. Then the second paragraph of F:1.1(4) (F l.281-283), the Cerf argument (F l.862-921), Theorem F:6.9 and all of Section 6 are not needed. This removes the only place where arbitrary decompositions are compared.
- D2. One decomposition. V(X_i) is needed for the one decomposition of X l.1991. Decomposition independence is replaced by a finite list of specific comparisons that X performs (the citations of Lemma F:1.2 at X l.1997, 3265, 6830 and the handle interchange of X Lemma 6.3).
- D3. Characteristic zero, one primary colour plus one auxiliary colour. Removes Section 2.5 (F l.1547-1575), Lemmas F:3.3, F:3.4, the lattice clauses of F:3.5 and F:4.4, and Lemma F:3.7.
- D4. Unlifted where possible. On a homotopy sphere lifts exist and are connected (X l.274-279); lifts are still needed on pieces (X uses PGL_2 versus GL_2), so F.12 stays, but only its orbit decomposition (F l.964-993) and only for pieces with boundary.
- D5. Truncate at the output. By (U2) every "contractible space of choices" in F can be replaced by "unique up to chain homotopy", and every "coherent comparison" by an isomorphism in a derived category of bimodules. Section 5.2 makes this precise.

**Option E: an underived proof.** The ordinary lasagna module satisfies underived gluing over the cohomology categories (cornered skein theory), which needs no coherence at all. But X's detection argument uses Verdier quotients, localizations and relative bounds that are derived statements, and the map from the underived to the derived tensor product is an edge map that need not be injective. An underived argument would be a different proof of Theorem X:1.2. Not pursued.

## 5. Route S: a strict model

### 5.1 The idea

F defines C(M; p) invariantly, as a coend over an operad of balls in M (F l.358-363), and then proves excision (F l.378-438) and disk descent (F l.440-530) by general position in families. Route S turns this around: fix a cutting hierarchy of every three-manifold that occurs, define C(M; p) by the excision formula (1.1) (F l.254-266), and prove only the comparisons between hierarchies that X uses. By (U1) the hierarchies are products of a cut of a surface along arcs and a cut of a circle at a point.

The input is the planar algebra of gl2 web and foam complexes, which is strict at dg level:

- for each cyclic boundary word P of total sign zero a k-linear graded category Web(P) (webs and foams, F l.1191-1195), equivalently finitely generated graded projective modules over the arc algebra H(P) = ⊕ Hom(z_a, z_b) of Lemma F:2.2;
- for each planar arc diagram with input disks, and more generally each tangle diagram with crossings in the exterior of the input disks, a dg multifunctor on categories of complexes (the cube of resolutions of the exterior tensored with the inputs). Substitution of diagrams is associative up to the canonical associativity of tensor products;
- a morphism of exterior diagrams supported away from the input disks (a Reidemeister move, a saddle) is a strictly natural transformation of these multifunctors, because the planar operation is a multifunctor;
- reflection of diagrams is a strict contravariant involution, and bending is the identity on the closed-up Hom, up to the shift q^{(|Q| - |P|)/2} of F l.1250-1253.

The second and third points are the content of Bar-Natan's observation that the Khovanov bracket is a morphism of planar algebras. They give, with no homotopy coherence at all: stacking of band tangles, juxtaposition, action of bands on a ball category at any arc of its boundary circle, adjunctions, and naturality of every local move in the exterior.

What is not strict is exactly one kind of move: an exterior strand passing over an input disk (the slide (2.1), F l.1325-1327), and its relatives (rotation of an input disk; the sweep-around; the two-colour passage through a variable disk, F l.2590-2595). For a fixed crossingless input the slide is a composite of Reidemeister II maps on strands that run through the input disk, so its support meets the input and naturality in the input is a movie-move statement, true up to homotopy. This is where rigidity is needed, and it is the whole of the coherence kernel.

### 5.2 The truncation principle

Work in the bicategory **Bim**: objects are small dg categories over k (bigraded); the category of 1-morphisms from C to D is the derived category of C-D-bimodules; composition is the derived tensor product, computed by the two-sided bar construction with direct sums (F l.216-217; `DGCat.barTensor` on the `skeleton` branch). A dg functor gives a bimodule; a chain map of bimodules that is natural on the nose, or an A-infinity natural transformation, gives a 2-morphism; chain homotopic ones give the same 2-morphism.

Every construction in F Section 1.3 (caps as kernels, F l.616-632; composition, F l.634-662; reassociation, F l.664-690) is a statement in Bim: a cap is a 1-morphism to k, pasting is composition, "the balance expresses module linearity" (F l.613-614). The cohomology of V(X) and all maps between such cohomologies are invariants of 1-morphisms and 2-morphisms of Bim. So:

**Principle.** It suffices to construct every functor as a dg functor or bimodule, every comparison as a 2-morphism of Bim, and to prove every equation between comparisons as an equality of 2-morphisms. No higher cells are needed, because nothing in the application takes a limit or colimit over a diagram of comparisons whose shape has higher cells. The one exception is the bar construction itself, which is over a dg category, and there the dg structure is strict.

The rigidity lemma K.2 is what makes 2-morphisms computable: under its hypothesis, a 2-morphism between two functors is the same as a natural transformation between their restrictions to generators at the level of cohomology, so it can be defined by H-level data and equations between such 2-morphisms can be checked at H level on generators.

This is the precise sense in which the infinity-categorical coherence can be weakened: from "an algebra over an infinity-operad" to "a finite list of 2-morphisms in Bim satisfying a finite list of equations".

### 5.3 Kernel nodes

| # | Statement | Replaces (F lines) | Depends on | Size | Lean objects |
|---|---|---|---|---|---|
| K.0 | Bim: dg categories, bimodules, bar tensor product, its functoriality and associativity up to quasi-isomorphism; dg functors and A-infinity natural transformations give 1- and 2-morphisms | F l.299-311, 606-662 | Mathlib `CochainComplex`, `HomComplex` | L | `DGCat`, modules, bar differential, strict bimodules, functor bimodules, residual actions, strict-map interchange and natural left/right co-Yoneda unit quasi-isomorphisms are proved (#185, #193). Linear Fubini (#209) and mutually inverse dg bar-associator bimodule maps (#231, `Lib/Strict/BarReassociate.lean`) are constructed over any commutative ring. Open: associator naturality in input maps, pentagon/triangle coherence and transformation towers for arbitrary dg functors/bimodules; the linear-source tower is proved. See notes-routeS-k0.md |
| K.1 | The strict planar algebra: Web(P) or H(P), planar operations as dg multifunctors, strict interchange with Koszul signs (-1)^{h h'} (F l.205, 1283), reflection, bending | F l.1181-1200, 1248-1255 | F.1, F.2 | L (XL including closed foam evaluation) | TauCeti `KnotTheory/Foam` (`WebBoundary`, `WebWithBoundary/Composition`, `CircleAlgebra`, `NilPreFoam/Evaluation`), `Khovanov/Complex` for the cube; new: `PlanarAlgebra` of dg categories, `Gl2.disk : BoundaryWord → DGCat k` |
| K.2 | Rigidity lemma (3.2 above) | F l.1330-1340, 1697-1707 | K.0 | S-M | **Proved** for a linear source category, homological grading only: `ExoticS4/Lib/Strict/{Totalization, Cofree, Hochschild, NatTrans}.lean` (`Strict.Tower.exists_extension`, `Strict.Coeff.tower`, `Strict.rigidity_neg`, `rigidity_unique`, `rigidity_exists`). See 5.8 |
| K.3 | Generator reduction (Q1a) | F l.1328-1330 | K.0 | M | twisted complexes or module categories over `DGCat`; `DGCat.Generates` exists on `skeleton` |
| K.4 | H-level functoriality: tangle diagrams in a disk and movies between them give a functor to the homotopy bicategory of K.1, with no sign ambiguity, compatible with planar composition; statement over A = k[T] and its fibres | F l.1272-1283 (cites ETW Theorem 4.5 and Remark 4.21) | K.1 | XL | new; TauCeti has `Khovanov/ReidemeisterOne` only. Needs R2, R3, Morse moves, the 15 movie moves, in the gl2 foam model |
| K.5 | The slide: for each generating motion (one input disk passing over another; a full rotation of an input disk) an A-infinity natural equivalence between the two planar multifunctors, restricting to the K.4 movie on tangle generators | F l.1346-1354, C5 | K.2, K.3, K.4, F.2; Hom bound of F l.1347-1350 | M | `Slide : NatIso (F ⋙ postBraid) (preBraid ⋙ G)` as a class in `H^0 (NatComplex ..)` |
| K.6 | Relations among slides: pasting (slide of a stack = stack of slides), hexagons, compatibility of twist and braiding, unit; each an equality of 2-morphisms, checked on web generators | F l.1355-1383, C6, C7 | K.5, K.4, Q1c | M-L | finite list of `theorem`s; statement is "balanced braided monoidal structure on the bicategory of K.1 with 2-cells in Bim" |
| K.7 | Sweep-around: on a ball category the endofunctor induced by carrying one endpoint once around the boundary sphere is isomorphic to the identity, compatibly with K.5 | F l.1539-1546 (implicit), F l.1295-1302 | K.4, K.5 | L | new; H-level statement is MWW's S^3 functoriality |
| K.8 | Curved two-colour model: Prop F:3.1 and Lemma F:3.2 with slides lifted in J by K.2 applied to the J-adic layers | F l.1614-1780, C16 | K.1, K.2, K.5 | L | curved complexes over `S_I = k[w_i]`; crossing matrices d_+, d_-, c (F l.1646-1651, 1742) are early targets, size S |
| K.9 | Glued categories: for a dg bicategory A with strict composition and strict left and right module families, the relative tensor product is a dg category with Hom given by (1.1) and composition by shuffles; self-gluing (trace) variant; Fubini for disjoint cuts | F l.254-266 as a definition; F l.427-438, 549-576 as lemmas about it | K.0 | L | new: `DGBicat`, `DGBicat.RightFamily`, `LeftFamily`, `relTensor : DGCat k`, `trace : DGCat k` |
| K.10 | Surface and three-manifold categories by hierarchy: A(disk) from K.1; A(Sigma) for Sigma cut along arcs into a disk; C(S^1 × Sigma) as the trace of A(Sigma); twisted traces for the cable space (half turn) and the mapping tori of O | F l.354-376, 440-530 (replaced by definitions) | K.1, K.9, K.6 for monodromies that braid holes | L-XL | `SurfaceHierarchy`, `bandCat`, `pageCat`; first test: the solid torus, where Hom(x^P, x^Q) must be Hochschild chains of the disk category (X l.1752-1756) |
| K.11 | Change of hierarchy, only where X uses it: (i) cut of S^1 × Sigma along S^1 × arc versus along pt × Sigma (X l.6813-6818); (ii) page edge bends (X l.6826-6831); (iii) collar bar (X l.1997); (iv) interchange of disjoint handles (X l.3258-3270) | Lemma F:1.2 (F l.726-860), disk turns | K.9, K.10, K.7 | L | each a quasi-equivalence of `DGCat`s with a named effect on generators |
| K.12 | The map from ordinary fillings for one decomposition: a filling transverse to the cuts gives the length-zero tensor of the classes of its pieces; invariance under isotopy, linearity, substitution | F l.578-605, 692-713 | K.4, K.7, K.10, smooth movie theory (5.5) | XL | `ClosedEvaluation.fromLasagna` on `skeleton` is the target field |

### 5.4 What F's statements become in Route S

| F statement | In Route S |
|---|---|
| Operad of balls, units (F l.313-352) | Not needed |
| C(M; p) as a coend over the operad (F l.354-376) | Definition by hierarchy (K.10) |
| "Actual tangles generate" (F l.243, 369-372) | Objects are diagrams adapted to the hierarchy, by definition. The geometric content (every tangle is isotopic to an adapted one) moves into K.12 |
| "Spaces of placements act coherently" (F l.246-247) | Diagrammatic placements act strictly (K.1); isotopies of placements act through K.5-K.7 as 2-morphisms |
| Band adjoints (F:1.1(2), F l.251-253, 532-548) | Strict, from reflection in K.1 |
| Excision (F:1.1(3), F l.378-438) | Definition (K.9); independence of the order of disjoint cuts is Fubini |
| Disk descent (F l.440-530) | Not needed in general; its instances are K.11 |
| Product caps and pasting (F:1.1(4), F l.606-690) | Unchanged; these are already statements in Bim |
| Map from fillings (F l.276-280) | K.12 |
| Change of decomposition (F l.281-283, 862-921) | Dropped (D1) |
| Lemma F:1.2 | Its three uses in X, K.11 |
| Lemma F:2.1, rotation descent | Dropped; charts are fixed |
| Planar action (F Section 2.3) | K.5, K.6 |
| Disk turns (F l.714-725, 1539-1546) | K.7 |

### 5.5 What Route S costs and does not avoid

- **Movie theory for smooth surfaces.** K.12 needs: a smooth surface in a product piece M × I, M with a fixed hierarchy, is presented by a movie of adapted diagrams; two presentations of isotopic surfaces differ by a finite list of moves (Carter-Saito movie moves inside a cell, moves across a cut face, moves through a corner where two cut faces meet). F asserts this in one paragraph (F l.587-598, "Here is why these local rules suffice for isotopies of the whole filling"). It is unavoidable in any route, including Option A, because the lasagna module is defined with smooth surfaces. It is 1-categorical. Size XL; `TauCeti/KnotTheory/Cobordism` has smooth knot cobordisms in S^n × R but no movies.
- **K.4.** Sign-correct functoriality is a published theorem with a long proof. Formalizing it is likely the largest single item of Layer F after K.12.
- **Hom bounds case by case.** Every use of K.2 needs its hypothesis for the specific pair of functors. F's uses: tuples of tangle generators (F l.1347-1350), aligned webs (F l.1357-1359), elementary tangles (F l.1386-1388), identity wires (F l.1417-1418), elementary rows (F l.1421-1422), the J-layers (F l.1690-1705). In Route S only the first two, the fourth and the last occur.
- **Restating Theorem F:4.4 and Section 5.** The sweep is built from a cyclic insertion of an auxiliary link, passages through the primary tangle, and "cyclic balance" (F l.2505-2522, 2564-2576). In Route S the auxiliary link is placed diagrammatically, passages are the explicit isomorphisms c of Lemma F:3.2 at crossings (local, hence strictly natural in everything away from the crossing), and cyclic balance is the trace property of K.9. One step needs A-infinity naturality in a disk variable: "the chosen slide is a natural transformation c z(D_1) → z(D_1) c in this variable. The balanced insertion therefore gives a map out of the Hochschild coend" (F l.2593-2595). That is a K.5-type statement in the curved model, K.8. The end comparison (F l.2729-2756) is already written at H level with a length-filtration argument, and needs nothing beyond K.9. The width conclusion for Route S is stated below with the geometric cut data fixed.

#### F.20 in Route S: geometric widths at specified cuts

Fix a page with a finite family of pairwise disjoint, collared cutting tori from the hierarchy.
Fix an adapted presentation of the geometric tangle and its boundary and lift data. At a cut
$\tau$, use the actual transverse intersection set of the color-$j$ wires with $\tau$ as the
cut configuration. Write $w_{\tau,j}$ for its cardinality, counted without signs. For the
width theorem take separated weights and an identity band of plain wires at the chosen cut $t$,
with as many positive as negative feet in each color. Write $m_{\tau,j}$ for the resulting
width tuple of the input. Width is indexed by the specified collared cut and presentation.
A free homotopy class indexing a sweep is insufficient to specify these intersection sets
(F l.2485–2496; X l.2025–2028).

For a selected color $i$ with $m_{t,i}>0$, take the thick subcategory of the perfect
page category generated by actual adapted tangles admitting the following factorization.
In the collar of $t$ the tangle is the stacking of two pieces along a transverse middle
slice with the same cut configuration and matching lift on both pieces. At this slice
the color-$i$ width is strictly less than $m_{t,i}$ and the other colors have widths at
most $m_{t,j}$. At each disjoint cut $\tau$ the glued tangle has widths at most
$m_{\tau,j}$ for all $j$. The band proof uses the same exterior as the input, and exact
placement sends its lower-width generators into this thick subcategory. The factorization
of the mixed-resolution cone uses a red-free middle slice with $m_{t,i}-2$ blue feet of
color $i$. Perfect generation on either side keeps the common feet. The modification is
supported in the selected collar, so the spectator bounds are simultaneous
(F l.2864–2923, 2935–2976).

The paired operator is the cohomology class obtained from the signed cyclic insertion
into this same page object, with both original lifts restored. At center $z_i$ its
Laurent coefficients vanish in orders below $-m_{t,i}$. For $m_{t,i}>0$ its coefficient
of $(u-z_i)^{-m_{t,i}}$ has bidegree $(2m_{t,i},-2m_{t,i})$ and becomes invertible,
with that shift absorbed into the target, in the Verdier quotient by the thick
subcategory just defined. When the collar has no intersections, the operator is regular
and its value at $u=z_i$ is the paired color-$i$ torus insertion in that collar
(F l.2485–2496, 2971–2976). Use this width conclusion together with the trace,
transport and specialization clauses of F:4.4. An implementation must take the
geometric presentations as input and define width from their intersections. A width
function supplied with the sweep could assign zero to every presentation even while
preserving its vacuum values.

### 5.6 Unverified points of Route S

Each of these could force a change of design. They are listed so that they are tested first.

- S1. Strict interchange in K.1 with the sign conventions of F l.205, 1283 and the half-integral centered shifts of F l.2230-2244. Bar-Natan's planar algebra is strict for the unoriented sl2 theory; for gl2 webs and foams with the ETW signs I am relying on the structure of the construction, not on a checked source.
- S2. The stacking composition of A(Sigma) for a surface cut along arcs (K.10): the composite of two traces must be a strict dg bifunctor. I expect this from interchange (the side bands juxtapose while the main tangles stack) but have only checked it informally.
- S3. A ball with endpoints on more than two faces needs a chosen circle through all endpoints (a combing). Gluing must respect combings, and two combings differ by a spherical braid, which is where K.7 enters. Whether X's hierarchies can be arranged so that K.7 is needed only in K.11 and K.12 is not checked.
- S4. The monodromy of O (half twist and full twist of holes of the four-holed sphere, X l.467-523). Worked through in 5.7: the premise that it acts on A(F) by braiding holes is not how X uses it, and the full strength of K.6 is not consumed there.
- S5. Q1c: Lee fibre or doubling. Decided in 5.7: neither.
- S6. Literature. I recall, without having checked sources in this session, dg horizontal traces of the Bar-Natan bicategory in work of Beliakova-Putyra-Wehrli and of Hogancamp-Rose-Wedrich, and an infinity-categorical braiding on Soergel bimodules by Liu, Mazel-Gee, Reutter, Stroppel and Wedrich that uses the same rigidity mechanism. If the first exists in the form K.9-K.10 for the annulus, it is the template for the solid torus test. None of these is cited in F for this purpose (F l.166-167 cites [16, 17] as "related constructions").

### 5.7 Decisions on S4 and S5

Written after K.2 was formalized. "Decided" means I re-read the cited lines and the argument closes on paper; "open" means it does not yet.

**S5 (decided): neither the Lee fibre nor doubling. Work at T = 0 and use F.6a.**

X never uses the deformation: `grep -n -i 'Lee\|T = 1\|k\[T\]'` on X finds only the introduction (X l.124) and the bibliography, and X l.199 fixes "the undeformed theory". So the base can be a field at T = 0 throughout, and the two uses of T = 1 in F Section 2.3 are replaced as follows.

- *Construction of the slide (C5, F l.1346-1354).* F proves naturality on tuples of tangle generators over A by detection at T = 1. At T = 0 detection is not needed: the naturality defect is a class in an H^0 group, and it vanishes by naturality of the motion movie for morphisms between actual tangles at T = 0, which F asserts "in both fibers" (F l.1303-1306). The morphisms between tangle generators are, after cancelling the common endpoint braid, linear combinations of dotted cobordisms between crossingless tangles; with 2 invertible a dot is half a handle, so naturality is the family of movie moves in which a sheet passes over a saddle, cup or cap. That is part of K.4 at T = 0. F.3e (the Lee marking) and F.4b (detection) drop out.
- *Pasting and the other relations (C6, Q1c).* Let α, β be two A-infinity natural equivalences between the same two planar multifunctors (for instance "slide the stack" and "stack the slides"), whose H^0 components agree on every tuple of actual tangles (K.4). Put u = β^{-1} α, a natural automorphism of the source functor on cohomology of the perfect hulls (K.3). (i) u - 1 kills all maps from tangle tuples, so u is unipotent on every object built from them by shifts, cones and retracts, in each variable separately (F l.1466-1470, 1479-1482). Webs are such objects. (ii) On a tuple of circle-free matching webs aligned so that the output is a web up to a common braid, every circle of the output contains an input segment, so u commutes with every dot; the copies of the output matching form the regular module of the dot algebra; u is determined by its component on the copy of lowest quantum degree, and that component is a degree-zero endomorphism of z_a, a scalar by Lemma F:2.2 (F l.1483-1491). A unipotent scalar is 1. So α = β on web tuples, and K.2 on web tuples gives α = β. This is F's own argument for a different statement (compatibility of the marked identifications with stacking), reused.
- Conditions under which this applies, to be kept explicit in every use: the two comparisons are invertible; the exterior diagram has no closed component (otherwise a circle with no input segment occurs); the H-level equality is known on all tuples of actual tangles, not only on generators; the base is a field in which 2 is invertible.
- Doubling (F l.2273-2283) is still needed, for its own purpose: extending comparisons from blue words to words with red points in Lemma F:4.1 (F.17). It plays no role in Q1c, because the webs z_a of an all-blue word with repeated signs have red edges in the interior and blue boundary, and doubling only removes red boundary points.
- Consequences for the node list: K.4 is needed at T = 0 only; "F.3b (Lee)" leaves the dependencies of K.6, which become K.5, K.4, F.6a, F.2; F.6a moves from "worth formalizing independently" to a hard dependency and should be done right after K.3.

**S4 (partly decided): the monodromy of O does not use braiding of holes with variable inputs.**

- *What X does.* X does not transport objects of A(F) around a braid of the holes. "At B, C split the fiber along the boundary of the rotating disk. The stationary portions give seams 4 and 5, and the rotating portions give seams 6 and 7" (X l.505-507). The stationary portion is a product. The rotating portion over B is the mapping torus of a rigid half-turn of a pair of pants exchanging two cuffs, the order-two cable space (X l.5840-5842), evaluated as a twisted trace: "Cut the mapping torus along the pair of pants, with the empty configuration at both ends. The self-gluing formula gives R_cab ≃ Tr_D(T)" (X l.5860-5861). Over C the rotation is a full turn, so the rotating portion is a product before the corner surgery (X l.510-511). The twisting itself is recorded in the slopes on the interface tori, formula (2.1) (X l.508-509). In Part IV, O is cut along the page into two interval products of mapping tori, and only C(W_B), C(-W_C), C(F × I) and the page embeddings i, j occur (X l.6706-6708, 6764-6772, 6803-6812).
- *Decided: the transport T is strict.* Take the pants as a disk with two holes on a diameter ℓ and the half-turn as rotation by π about the centre. The cut system given by the three segments of ℓ is invariant, and the half-turn exchanges the two half-disks. On diagrams this is "view from behind": reflect the projection plane and exchange over and under. The cube of resolutions is invariant under that on the nose. So T is a strict dg automorphism of the hierarchy model with T ∘ T = id, the cable space category is the twisted self-gluing of K.9 for a strict automorphism, and no slide is involved. This puts one new requirement on K.1: the strict planar algebra must carry the flip symmetry, with whatever signs the gl2 foam conventions give it (to be checked together with S1).
- *Decided: K.5 and K.6 for a disk moving around another disk carrying a variable input are not consumed by the monodromy.* What the mapping tori consume instead is (a) the twisted trace above, (b) comparisons of two cut systems on an interface torus whose slopes differ by a shear, and (c) the consistency of the "paths of rotations on the collars" (X l.5846-5849), which is a statement about the canonical rotation automorphism of a trace.
- *Corrected: (b).* The earlier version of this item suggested that X uses each interface torus only through its vacuum part. It does not. The reduction to vacuum blocks is Proposition X:5.1 (X l.2719-2762), a theorem proved inside the full categories: its proof uses the Hom excision formula with band indices of every charge at each junction (X l.2711-2718), generation by placements (Theorem X:5.B, X l.2397), and the localization at sweep denominators, whose purpose is stated at X l.1988-1990: "a positive number of wires crossing a cutting torus forces a pole in the corresponding sweep. We shall use external rigidity to exclude the pole". Objects with wires crossing the interface tori (positive width, X l.2026-2030) are therefore in play until the localization has been carried out, and the torus band categories are needed at all endpoint configurations. The statement at X l.6787-6789 ("the cuts use the width-zero generators at the vacuum") is downstream of that. So case (v) of K.11 (two cut systems on a torus differing by a shear) is needed for band categories with endpoints, and the common-refinement argument given before covers only the link part. Open.
- *S3 is the main design risk.* See 5.9.

### 5.8 Notes from the formalization of K.2

- The statement proved is for a source category whose arrows are closed of homological degree zero (`DGCat.IsLinear`), with projective arrow modules, and any dg target. The hypothesis is exactly "no cohomology of C'(U a, V b) in negative homological degree", for the given functors and all pairs of objects of the source (`Strict.NoNegHom`). The dg source case needs the formality step of item 5 in Section 8 and is not done.
- Existence is stated with the naturality hypothesis in its weakest form: for every arrow f the difference x_{a'} ∘ U f - V f ∘ x_a is a coboundary, with no linearity of the primitive in f assumed. Projectivity of the arrow modules is what produces a linear primitive (`Fam.exists_cofree_lift`). Without projectivity Ext groups appear, as 3.2 says, and the proof shows where.
- The transformation complex cannot be an `ExoticS4.GComplex`: that structure requires the total module to be the direct sum of its bigraded parts, and a product over infinitely many strings is not. It is a `Strict.Tower` with its product totalization. Any later definition of 2-morphisms of Bim as H^0 of a transformation complex has to use this type or a completed variant of `GComplex`.
- Quantum degrees: `Strict.qRigidity_neg`, `qRigidity_unique`, `qRigidity_exists` (`Lib/Strict/QGraded.lean`) keep them, by replacing the source by the category `C.grLin` of objects with formal quantum shifts, whose arrows (a, i) → (b, j) are the arrows of bidegree (0, j - i). The hypothesis is the bigraded one, H^{t,q} C'(U a, V b) = 0 for t < 0. The cochain files now work over a light structure `LinCat` (arrow modules and an associative composition), so the same tower serves both versions.
- K.3 is proved in the form that does not need the bar construction (`Lib/Strict/Generators.lean`): for a linear category with units in which every object is a retract of a finite sum of generators (`Split`: arrows i_j, p_j with sum p_j i_j = 1), and a unital bimodule with no negative cohomology, restriction to the generators is injective and surjective on H^0 of the transformation tower (`Coeff.exists_primitive_of_generators`, `exists_cocycle_of_generators`). Cones are not covered: split generation of the additive idempotent-complete hull only. The statement of F l.1328-1330 for perfect hulls, in all degrees, is Morita invariance of the transformation complex and waits for K.0.
- The proof is one extension lemma for towers (`Strict.Tower.exists_extension`): a cocycle that is bounded in the first m columns extends column by column when the columns beyond are exact in the relevant degree. The same lemma will give the J-adic lifting of K.8 (F l.1689-1707), with columns indexed by the order in J.

### 5.9 S3: combings, the pair of pants, and what X uses

Status: analysis on paper, with the finite obstruction certificates of item 7 now checked in Lean. No geometric nonempty torus-band model, trace replacement, or rectification theorem is constructed. Items marked "checked" were verified against the cited lines; the other geometric arguments remain unformalized.

**1. What X uses (checked).** The surface categories of X are link categories, with no endpoints on the two ends of the thickened surface. "Let F be a sphere with two, three or four boundary components and D its lifted link category on F × I. Choose boundary collars and write L for the tensor product of their winding-zero annular categories" (X l.5733-5736). The cable space is cut "along the pair of pants, with the empty configuration at both ends" (X l.5860). In Part IV, L^c is "the tensor product of the three annular band categories at the trivially lifted empty configurations" and D^c = C(F × I) enters through the page embeddings i, j of links (X l.6803-6812). The local model is the category B of links in the solid torus "with the braided product obtained by placing parallel cores in a transverse disk" (X l.3861-3863), and X uses the braiding ("Use transverse braiding to make the feet alternate on the bent word", X l.3987; the symmetric structure on the heart, Theorem X:7.1).

**2. The link category of a thickened surface is strict (argument).** For links in Sigma × I, and for tangles whose endpoints lie on (boundary of Sigma) × I, project along I. The diagram lives on Sigma with endpoints on its boundary. Cut Sigma along arcs into disks. Every cut face is arc × I and projects onto its arc, so in each disk all endpoints lie on the boundary circle of the diagram: these are elements of the planar algebra K.1, and no combing is needed. Define D(Sigma) by K.9 applied to these cuts (the horizontal gluing of the canopolis along arcs; this is the construction recalled in S6). Then:
- a collar of a cuff acts by planar composition supported near that cuff; actions at different cuffs have disjoint supports and commute strictly, so D(Sigma) is a strict module over the tensor product L of the annular categories of the selected cuffs, which is what X l.5736-5739 asks for;
- a diffeomorphism of Sigma acts by relabelling the cut system followed by a change of cut system on Sigma; changes of cut system go through common refinements and need only excision of a disk along an arc (K.9b);
- the half-turn of 5.7 is strict in an invariant cut system.
So K.10 for the categories D(F) that X names is L0, given K.1 and K.9.

**3. Where a combing is forced (argument, with an example).** Endpoints on the ends Sigma × {0, 1} project to interior points of the diagram. To keep them on the boundary one must project the piece along a direction of Sigma instead, and then a side face that meets the piece at two depths appears: two cut faces, one in front of the other, land on the same edge of the diagram. Band tangles on the front face act by diagrams whose strands pass over the strands of the back face. Each of the two actions is strict. They do not commute strictly: the two orders differ by sliding the front band across the back band, which is an isotopy with variable inputs on both, that is, a slide (K.5). Example: three points u_1, d, u_2 on an edge, in this order by height, with u_1, u_2 on the front face and d on the back face; a cap on (u_1, u_2) and a continuing strand from d have alternating boundary endpoints in this chart, so they cannot both be disjoint planar arcs. A crossing can be represented by a complex in K.1; this example alone is not a no-go theorem for strict dg models (see item 7). There is no choice of cut system for the pair of pants that avoids this, because three faces must be distributed on the two ends of the projection line: a pair of pants times an interval with points on its ends is the E_2 multiplication.
Consequence: band categories A(Sigma)(p, q) with nonempty p, q in the interior of Sigma, for Sigma with at least three boundary circles, are not constructed by simply declaring these projected face actions to commute. They need the interchange slide of a front band and a back band, natural in both, and its compatibility with stacking in each variable (the pasting relation of K.6). A strict module structure over the tensor product of the two face categories would further need a rectification theorem (an action up to slides, on categories whose transformation complexes have no negative cohomology, is equivalent to a strict one). That would be a new rectification theorem, size L. It is stronger than C7: F l.1372-1383 constructs a coherent enriched transformation after checking its pasting, rather than a replacement by strictly commuting dg actions. Negative-Hom vanishing alone supplies neither the comparison nor its pasting (item 7). It should be avoided if 4 below holds.

**4. Does X need A(Sigma) at nonempty configurations? (settled in item 6: yes, at positive width).** Three places to check, in this order.
- (a) The seams S^1 × (pair of pants) and the pages S^1 × Sigma are evaluated by cutting along tori and along annuli S^1 × arc, and the categories at the cut faces are torus and annular band categories. A torus band category at a nonempty configuration is a category of tangles in T^2 × I with endpoints on both boundary tori; cutting T^2 along a circle and an arc gives a cube with endpoints on two opposite faces and four side faces glued in pairs. Projecting along the arc direction puts the two end faces and one pair of side faces on the boundary of the diagram, and the other pair of side faces at two depths. This is the same T-junction as in 3. So torus band categories at nonempty configurations already need the interchange slide. By the correction to 5.7 (b), X does use them, until Proposition X:5.1 has been applied.
- (b) The product on B. The concentric product (two annular diagrams side by side along the projection line) is a strict planar operation, strictly associative and unital. The braiding is a slide. X uses the braiding at the level of the heart, where it is symmetric (Theorem X:7.1), and to align feet (X l.3987). Both are statements about isomorphism classes of objects and about maps on cohomology, so K.4 at T = 0 suffices for them. The phrase "braided monoidal realization L on its bounded derived category" (X l.3890) is stronger; whether the proof of Theorem X:7.1 uses more than the H-level braiding has to be read off from X Sections 7.1-7.4, which I have not re-read for this purpose.
- (c) The proposal: treat every category with endpoints on a face that is not lateral as a twisted or iterated trace of a link-type category of 2, so that the non-lateral gluing is always a self-gluing of K.9 along a face carrying the empty configuration, and the objects that cross that face are supplied by generation statements (Theorem X:5.B, "retracts of finite sums of placements"), which are statements about objects and H-level maps. X's own cut of the cable space (X l.5860) is of this kind. If this can be carried through for the seams and pages, the interchange slide is needed only as an H-level natural isomorphism (K.4, K.5 on generators), its relations only on cohomology, and no rectification is needed. If it cannot, the rectification node of 3 enters the plan.

**5. Revised reading of S3 and S4.** K.6 is not consumed by any monodromy (5.7). The E_2 structure enters Route S through T-junctions: faces at two depths of the projection. The first test remains A(pair of pants), now in the precise form: compute Hom between two fibre-parallel generators of S^1 × (pair of pants) from the model of 2 and 4(c), and compare with the planar Hom computations of X Section 7 (`ExoticS4/Paper/PlanarHom`). New nodes: K.9b (excision of a disk along an arc, L0, M-L), D(Sigma) as a strict L-module (K.10a; L0, M given K.9), C(x × U; e) by four face types (K.10b; L0, M given K.1 and K.9), and, conditionally, rectification (L).

**6. Outcome of item 4 (after re-reading X l.3194-3232, 3921-3975, 4202-4340, 4947-4990, 5108-5124, 5222-5236).** Three findings: one decided in favour of Route S, one a new strict construction, one a failure of the proposal.

- *(i) Theorem X:7.1 uses the braiding at cohomology level only (decided).* The realization L is built by X itself through rigidity: "For the inclusion of our heart, connective covers of the output Homs are discrete, by the vanishing of negative-degree Homs. Thus the ordinary inclusion and its comparisons specify the enriched data. ... Applying the extension in each variable to tensor operations and their coherent comparisons gives the braided monoidal realization L" (X l.4324-4329). The other uses in Section 7 are: an isomorphism of objects ("Use transverse braiding to make the feet alternate", X l.3987); "The double braiding becomes the identity under this faithful functor" (X l.4299-4300), a statement about maps in the heart; and in Section 8 "the two braidings have the same image under the faithful fiber functor" (X l.5118-5119) and "Their discrete mapping spaces identify the comparisons along paths of placements with these same symmetric shuffles" (X l.5227-5229). So what Theorem X:7.1 consumes is: the placement product as an exact bifunctor, the braiding as an isomorphism on cohomology between heart objects with its hexagons there, and a rigidity statement. In Route S these are the concentric product (strict), K.4 with K.5 on generators, and K.2. Two things to note for the formalization. The rigidity is for the grading δ = h + q, not h: Hom between planar generators lies in h ≤ 0 and δ ≥ 0 (Proposition X:7.2(1)), so negative h occurs and only δ-rigidity is available. `Strict.Coeff` and `Strict.HomData` take an arbitrary grading for which d has degree one, so the δ-version is an instance, but the source must be a linear category: the heart, with its Hom groups in δ = 0, not the dg category of generators. X's sentence "connective covers of the output Homs are discrete" is that passage, and it is the same formality step as item 5 of Section 8.
- *(ii) Seams and pages at empty configurations use four collar charts and a signed comparison.* X's transverse excision uses coherent disk placements and derived coends (X l.3194–3214, 3215–3233). In a product chart on the transverse disk, use the real coordinate for annular projection and the imaginary coordinate for depth. The inner and outer collars give radial placements, and the front and back collars give overlays. Use the opposite types on the two banks of each cut, with the product normal frames carried through the half-turn on the reversed disk. The two hexagons for pants have cut types (inner, front, outer) and (outer, back, inner). The two octagons for the four-holed sphere have types (inner, front, outer, back) and (outer, back, inner, front).

  The affine inner compression (c(z)=(z-1)/2) moves the front parallel at (3i/4), so the two orders have different literal placements. For the local comparison, put the front input in a compact disk in ({|z|<1, operatorname{Im}z>1/2}) and put the stationary inner and outer inputs in disks below height (1/4). For example, the front disk can be centered at (3i/4) with radius (1/8). Move the front disk by
  [
    c_t(z)=(1-t/2)z-t/2,qquad 0le tle1 .
  ]
  The positive dilation makes each map injective and gives a positive real determinant on the normal frame. The inequalities (|c_t(z)|le (1-t/2)|z|+t/2<1) and (operatorname{Im}c_t(z)=(1-t/2)operatorname{Im}z>1/4) keep it inside the disk and away from both stationary inputs. This is an isotopy of the disjoint disk placements, constant in the circle coordinate. It extends relative to the stationary inputs and the outer boundary by isotopy extension on a compact front disk. Carry the product framing and the lift along this path, and use the reflected path on the other bank. In a coherent placement theory this identifies the two local readings by transport along the path and uses the inverse transport on its reversal. The point and frame inequalities are checked in [AnnularFaceCharts](../ExoticS4/Paper/Manifold/AnnularFaceCharts.lean).

  [AnnularFrontIsotopy](../ExoticS4/Paper/Manifold/AnnularFrontIsotopy.lean) extends this affine path from a smaller open patch about $3i/4$ to the whole transverse disk by increasing maps along rays from $-1$. The ambient isotopy fixes the boundary and all heights at most $1/4$, and its derivative on the marked patch is the positive dilation. The back path is the half-turn conjugate. The product motion preserves longitude, commutes with the geometric meridional cut and closure, and retains the sign of each oriented bank traversal. This gives the marked geometry for the later comparison on full Hom complexes.

  [NormalizedAdjunction](../ExoticS4/Lib/Strict/Adjunction.lean) gives inverse maps on full Hom kernels from a strictly natural normalized unit and counit. The triangle identities then cancel the turns with either exterior bar input held free and on the full normalized cyclic self-cut. The same cut object gives the marked length-zero coefficient. Geometric bends must still supply the normalized unit and counit, with their comparison to the continued disk input in F l.812–826 and 1539–1545.

  [RadialClosureDG](../ExoticS4/Lib/Annular/RadialClosureDG.lean) constructs these data in a fixed routed radial disk. The undotted birth and marked closing saddle act diagonally on every finite foam complex. Both triangles hold strictly, and both naturality equations hold on all quantum-preserving Hom chains. A change of reading across the antiparallel bigon in [TwoStrictness](../ExoticS4/Lib/Gl2/Tangle/Reidemeister/TwoStrictness.lean) gives a deformation retraction on the full endomorphism complex. The original cube has a nonzero term in degree −1, which rules out a chain isomorphism to its one-term planar model. Extending the radial adjunction to the full quantum direct sum and constructing the coherent comparison across geometric disk turns remain open.

  For two independent bars the comparison also exchanges the suspended factors. If their total homological degrees are (p) and (q), the chain exchange is (votimes wmapsto (-1)^{pq}wotimes v). This is the Koszul chain isomorphism used by the cyclic and two-sided shuffles in K.9. In the [U08 marked model](spikes/U08.md), the degree-zero dot letters give ((-1)^{mn}) on the row of lengths ((m,n)). Decreasing (m) changes this sign by ((-1)^n), and decreasing (n) changes it by ((-1)^m), exactly the changes required by the two totalization orders. At ((1,1)) the unsigned exchange fails. After contracting the inner or front row, the same cycle (e_{1,0}-e_{0,1}) gives (-[X]_f) or (+[X]_alpha), respectively, in bidegree ((-1,2)). The quantum-zero test separately retains the marked front transport (R(g_o^{-1}g_f)) in both tree coordinates and the order of its composition with the inner transport. Carrying the lift matters even in quantum degree zero, as the one-fibre transport in U08 shows.

  This corrects the literal equality asserted by the blueprint. F l.245–250 already uses coherent placement and isotopy, and F l.254–266 specifies the actual marked cut and derived coend. X l.3201–3209 and 3215–3233 work with coherent disk placements and derived coends as well. The local example is consistent with both papers. Route S has algebraic three- and four-face gluing once the joint dg actions are given. To apply it to the geometric seam still requires the oriented collar comparisons on all Hom chains, their compatibility with stacking and lifts, and a common-refinement comparison for successive mixed cuts. Strict joint actions would require a strict model that realizes this comparison.

- *(iii) The proposal 4(c) fails at torus faces with wires.* In the model of (ii) the lateral faces x × (cuff arc) of a hexagon piece sit between an inner or outer face and a front or back face. A wire ending there has its endpoint at a corner of the projection, on no boundary of the diagram, and three cuff arcs cannot all be placed at the two ends of the diameter. So objects of positive width at a cutting torus (X l.2026-2030) are not objects of the strict model. They cannot be supplied by generation statements either, because X uses them as objects with their full morphism complexes: the sweep operators of Theorem F:4.4 act on band tangles that cross the cutting tori, and the reduction to width zero is by a pole argument on those operators (X l.1988-1990), carried out inside the localized category (Lemma F:5.3). So for positive width Route S needs band categories of tori at nonempty configurations with an interchange slide that is natural in both variables, as a 2-morphism of Bim, and its pasting relation; whether a rectification theorem is also needed depends on how F.20 is restated (5.5, order of work item 6). This is the place where the strict model stops, and it coincides with the part of F that 5.5 already lists as not restated.

Summary for the plan. Theorem X:7.1 and Section 8: K.2 in the δ grading on the heart, plus K.4 and K.5 on generators. Seams and pages at width zero use the K.9 coends with four collar charts. The signed local comparison is available in K.10b, and the general geometric joint actions remain open. Positive width and the sweep argument (X Section 5, F Section 4): open, needs the interchange slide as a 2-morphism; the rectification node stays conditional.


**7. K.5b acceptance audit (torusband; finite Lean tests, geometric acceptance still open).**

The tests are in `ExoticS4/Lib/Strict/TorusBandObstruction.lean`, with no new axioms or `sorry`.
They work independently of `Lib/Gl2/Tangle`: `PlanarRouting` retains exactly the nonalternation
condition needed for the boundary test, and `OrderedLayers` retains monoidal composition without
adding a braiding. These are deliberately weaker inputs than the signed movie theory K.4.

- `not_capAndWire` rules out the local endpoint routing `(0,2), (1,3)` in a crossingless disk
  chart. `not_capAndTwoWires` rules out `(0,2), (1,4), (3,5)` as well. In the latter example the
  two through-wires have opposite signs at the input (`balancedSigns_input`), and every joined
  pair has opposite endpoint signs (`balancedSigns_pairs`). Thus the local issue persists for
  balanced positive width; it is not an artifact of an unbalanced one-wire example. These are
  finite combinatorial statements, not a formal proof about embedded arcs or torus isotopy.
- `OrderedLayers` is the discrete monoidal category of free words in front, back and wire.
  `insertLayers` is a functor, with associative stacking and a unit. Both face actions insert
  a layer on the left, retaining the wire. Their two orders give the words `back front wire`
  and `front back wire`. `no_ordered_slide_component` and `no_ordered_slide` prove that there
  is not even an arrow, hence no natural interchange, between them. This is a countermodel to
  *deriving slides from planar composition alone*. It is not claimed to model the torus, the
  gl₂ perfect category, adjunctions, or K.4. One must supply the geometric slide before it can
  be lifted or rectified.
- Pasting remains an independent obligation even once invertible natural components exist.
  In the one-object rational linear category with endomorphisms `ℚ`, take every front and back
  action to be the identity, indexed by the discrete band monoid `ℕ`. Its Hom complex is
  `GComplex.ofModule ℚ`, concentrated in `(0,0)`; `scalar_no_negative_chains` proves a stronger
  bound than negative-Hom vanishing. Set `s(m,n)=1` if either index is zero and `s(m,n)=-1`
  otherwise. `badSlide` is an actual natural isomorphism, with strict individual face actions;
  the scalar components are natural in all three arrow variables (`comparison_natural`),
  invertible, closed, degree zero and normalized at units. Nevertheless
  `s(1+1,1)=-1 ≠ 1=s(1,1)s(1,1)`, and likewise in the back variable.
  `badComparison_not_frontPasting`, `badComparison_not_backPasting`, and
  `badSlide_not_front_pasting` certify this. The face-index categories in this countermodel
  are discrete; this is a logical independence test, not the geometric slide with its marking.

**Precise outcome.** The naive proposal “use strict planar composition, declare the two face
actions commuting, and obtain their coherence from K.2” fails these tests. The stronger claim
“no equivalent strict dg model can exist” has **not** been established. In particular, the
crossing-complex observation in item 3 is not such a proof. No replacement trace with the
nonempty endpoint configurations and their Hom complexes has been constructed here, so K.5b
must remain open. Nor is the scalar countermodel a counterexample to F: its arbitrary slide
lacks the specified movie marking, while F l.1355-1371 explicitly checks equality of pastings.

**Selected plan: option (c), restricted coherent bar/trace construction.**
K.5r is **NOT the plan**. Follow [Astra’s full recommendation](astra-k5r.md): construct the
coherent kernels and direct-sum bars for the cuts and operations used by X, with the marked
slide, both stacking laws, insertion maps and smaller-width compatibility. The first algebraic
step is the bar-length cohomological nilpotence bridge; this does not complete K.5b.

**Minimum additional contract and proposed rectification theorem (K.5r, unproved).** Fix just
the finite hierarchy used by X, with all balanced endpoint configurations at its torus faces,
including nonempty ones. For configurations `p,q`, a band model `M(p,q)` must carry front
functors `F_a : M(p,q) → M(p',q)` and back functors
`B_b : M(p,q) → M(p,q')` for composable bands `a:p→p'`, `b:q→q'`. They must be exact dg
operations with the stated grading and signs. Before asking for rectification, construct
closed degree-`(0,0)` invertible comparisons

```
σ[a,b] : B_b F_a ⇒ F_a B_b
σ[a₂ a₁,b] = (F_a₂ σ[a₁,b]) ∘ (σ[a₂,b] F_a₁)
σ[a,b₂ b₁] = (σ[a,b₂] B_b₁) ∘ (B_b₂ σ[a,b₁])
σ[1,b] = id,   σ[a,1] = id.
```

The superscripts recording the other configuration are suppressed in these typed equations.
Naturality must hold in both band variables and in the argument, on every homogeneous arrow,
as a class in the **product-totalized** transformation complex; equality of two object images
or of degree-zero scalar components is insufficient. The two displayed pastings are equalities
in `H^0` with all exterior inputs retained. K.2q can lift suitable natural generator components
only after its projectivity and all-pairs negative-Hom bounds have been proved. Its uniqueness
can identify the pastings only after their components have been checked. Extension through
cones is an additional perfect-hull obligation; `Generators.Split` covers only sums/retracts.

For K.5r, restrict to the characteristic-zero field of Route S, small dg categories and
fixed two-sided bar resolutions for the tensors in this finite hierarchy. The proposed theorem
should assert: **this geometrically marked coherent system admits a replacement dg hierarchy**
with strictly commuting face actions and a specified equivalence of bimodule diagrams to the original system. The comparison must respect both stacking operations,
reflection/normalized adjoints where used, and the nonempty configurations. It must induce
quasi-isomorphisms on the relative bar tensors and ordinary/twisted traces used in this
hierarchy, preserving the empty class, the paired torus insertion, and the filtration by
factorization through smaller widths. Allow the replacement to change objects and complexes;
there is no claim of strict equality on the original projected diagrams. This is a proposed
theorem, not a consequence of negative-Hom vanishing, and no instance is assumed in Lean.
An explicit homotopy-coherent bar/trace construction with these same properties could replace
K.5r; a trace at the vacuum alone cannot.

Why these compatibility clauses are necessary: X l.1988-1990 and 2026-2030 require the full
positive-width category *before* localization; X l.2711-2713 uses band indices inside Hom
excision. F l.2591-2595 needs the chosen slide natural in a disk variable to define its map out
of a Hochschild coend. F l.2729-2756 then uses equality on band tangles and length-lowering
higher components on the self-gluing bar. F l.2491-2496 and 2797-2977 formulate the width
quotient and leading-pole test. A rectification or trace comparison that forgets this
filtration cannot justify width reduction. These are missing Route S construction/proof
obligations; this audit demonstrates no false theorem in X or F.

## 6. Node-level blueprint

### 6.0 Status of the 26 nodes under D1-D5 and Route S

"Level" is the strongest kind of statement the node needs: L0 strict dg algebra; L1 homotopy-category statements about diagrams (K.4, K.7); L2 A-infinity naturality obtained from rigidity (K.5, K.6, K.8); L3 infinity-operads or homotopy types of embedding spaces.

| Node | F's level | Route S | Route S level |
|---|---|---|---|
| F.1 web bicategory | L0 | K.1 | L0 |
| F.2 Lemma 2.2 | L0 | same | L0 |
| F.3 marking | L1 | K.4, K.7, and part of K.12 | L1 |
| F.4 planar action | L3 | K.5, K.6 | L2 |
| F.5 Lemma 2.1 | L3 | dropped | |
| F.6 rotation, reflection, turns | L3 | reflection strict; turns = K.7; rotation dropped | L1 |
| F.7 operad, C(M; p) | L3 | K.10 (definition) | L0 |
| F.8 Thm 1.1(1)-(3) | L3 | K.9 | L0 |
| F.9 Thm 1.1(4a) | L3 for the marking, L0 for pasting | pasting unchanged; marking = K.12 | L1 |
| F.10 Lemma 1.2 | L3 | K.11 | L2 |
| F.11 Thm 1.1(4b) | L3 | dropped (D1) | |
| F.12 lifts | L3 | orbit decomposition on hierarchies | L0 |
| F.13 Prop 3.1 | L3 | K.8 | L2 |
| F.14 Lemma 3.2 | L2 | K.8 | L2 |
| F.15 Prop 3.5 affine | L3 | follows from K.8-K.10 | L0 |
| F.16 Prop 3.6 proof | L0 given F.15 | same | L0 |
| F.17, F.18 Lemmas 4.1, 4.2 | L2 | same, in K.1 | L1-L2 |
| F.19 Lemma 4.3 | algebra | same | |
| F.20 Thm 4.4 | L2 | to be restated (5.5) | L2 |
| F.21 Lemma 5.1 | L0 | same | L0 |
| F.22-F.25 | L0-L2 given F.20 | same | L0-L2 |
| F.26 Section 6 | L3 | dropped (D1) | |

### 6.1 Section 2.2: the local theory

**F.1 Web and foam bicategory (F l.1181-1200).**
- Statement. Objects: words of signed points with labels 1 and 2. Hom categories: perfect closure of the quantum-graded category of disk webs and gl2 foams. Over A = k[T], deg_q T = 4, with X^2 = T; fibres T = 0, 1.
- Sub-nodes. F.1a boundary words and webs with boundary, planar composition. F.1b closed foam evaluation (Robert-Wagner) and its integrality. F.1c Hom spaces by universal construction, or generators and relations with a basis theorem. F.1d perfect closure (twisted complexes and idempotents), or module categories over arc algebras.
- Depends on: external [30, 31] (F l.1189).
- Lean objects: TauCeti `KnotTheory/Foam/{WebBoundary, WebDiagram, WebExpr, WebWithBoundary, ClosedWeb, NilPreFoam, CircleAlgebra}` cover parts of F.1a-F.1b; `ExoticS4.FunctorialGl2Theory.disk` (`skeleton`) is the target interface. New: `Gl2.Foam`, `Gl2.webCat`.
- Size: F.1a S-M, F.1b L, F.1c L, F.1d M. Total L-XL.
- Remark. "functoriality for framed web movies [32, 19]" (F l.1189-1190) is cited to two preprints with no statement. In Route S web movies are not needed: Q1c is settled at T = 0 by F.6a (5.7).

**F.2 Lemma 2.2 (F l.1201-1247).**
- Statement. For boundary of total signed label zero with 2m bare blue points and each noncrossing matching a there is a web z_a with no closed blue curve; the z_a split-generate; Hom(z_a, z_b) = q^{m - c(a,b)} (A[X]/(X^2 - T))^{⊗ c(a,b)}; a web with matching a and j bare circles is (q + q^{-1})^j copies of z_a.
- Sub-nodes. F.2a existence of z_a by shading ([33, Prop 3.4], F l.1213-1214). F.2b cup foams form a basis: pairing matrix has determinant ±1 at zero parameters, hence over A by homogeneity (F l.1217-1229). F.2c the Hom formula by bending (F l.1229-1232). F.2d delooping and split generation (F l.1233-1247).
- Depends on: F.1.
- Lean objects: `ExoticS4.Matching`, `Matching.circleCount`, `arcRank`, fields `hom_h`, `hom_rank`, `generate` of `FunctorialGl2Theory` (`skeleton`); TauCeti `CircleAlgebra/{Basis, Trace, RankTwo}`.
- Size: M-L. Early target in arc-algebra form.
- Check. The pairing argument at F l.1220-1226 evaluates one coloring of a foam whose blue sheets are spheres; it uses the two-pigment formula with denominator (X_1 - X_2)^c. Plausible; needs the evaluation formula with signs.

**F.3 The marking (F l.1257-1306).**
- Statement. i : L(D) → H B_b, a locally fully faithful map of planar bicategories from tangles and ordinary cylinder fillings to the cohomology bicategory; same at T = 1.
- Sub-nodes.
  - F.3a tangle generators: bend to one cyclic boundary, braid to alternating signs, transport crossingless matchings back; Hom cohomology graded-free over A in h = 0 (F l.1257-1262). L0 given invertibility of braid complexes.
  - F.3b Lee fibre is semisimple on tangle generators (F l.1263-1270). Algebra, S-M.
    The tensor power over all closure circles is done in
    `ExoticS4/Lib/Algebra/LeeTensorPower.lean`: the color idempotents
    `colorIdem color = ⨂ₜ i, (if color i then e₊ else e₋)` of `⨂[k] i : ι, KhFrob k 1`
    are complete and orthogonal and form a basis, and `leeTensorEquivPi` identifies the tensor
    power with `(ι → Bool) → k`, sending `colorIdem color` to `Pi.single color 1`. The
    semisimplicity of the tensor power over a semisimple `k` follows. The identification with
    colored matching summands and the module-level Hom-space statement remain open.
  - F.3c movie functor on mirrored diagrams with framed shift minus writhe (F l.1272-1283). This is K.4.
  - F.3d local full faithfulness: bend Hom(t_1, t_2) to Hom(empty, closure), which computes the link homology of the closure; "the bent map is the ball evaluation of [6]" (F l.1295-1302).
  - F.3e Lee version "by [8, Section 2]" (F l.1302-1303).
  - F.3f slide naturality for fillings (F l.1303-1306).
- Depends on: F.1, F.2, external ETW, MWW, Ren-Willis.
- Size: F.3c XL (K.4); the rest M-L.
- Gaps. F.3d: the sentence "This proves independence of the bending and of choices of the input ball presentations, as well as the isomorphism on the Hom spaces" (F l.1300-1302) compresses the comparison of the ETW functor with the MWW evaluation, including mirror and grading conventions and invariance under isotopy in S^3. F.3f is one sentence and is used in C5 as the source of naturality.

### 6.2 Sections 2.1, 2.3, 2.4: the coherent disk algebra

**F.4 Planar action (F l.1307-1454).** Statement: the framed little disks operad acts on B_b, lifting geometric transport along i, together with a coherent tangle assignment.
- F.4a discreteness of ends (F l.1328-1340): K.2, K.3. S-M and M.
- F.4b detection at T = 1 (F l.1341-1345). S.
- F.4c single slide (F l.1346-1354): K.5. M.
- F.4d pasting (F l.1355-1371): K.6 first relation. M.
- F.4e truncation (F l.1372-1383): in Route S, the remaining relations of K.6. M-L. As written, L3.
- F.4f marking at T = 0 (F l.1384-1394). M.
- F.4g operadic assembly (F l.1395-1411). As written L3, XL. In Route S absent: K.5 and K.6 are the action.
- F.4h configurations (F l.1413-1419). In Route S: standard configurations only, with transport braids kept (F l.1041-1044 says the same).
- F.4i tangle assignment on the space of tangles (F l.1420-1447). As written L3, XL. In Route S absent; its H-level shadow is K.4.
- Depends on: F.1-F.3. Lean objects: `NatComplex`, `Slide`, relations as theorems. `CoherentDiskAlgebra` on `skeleton` records only a disk turn functor and should be replaced by the K.5-K.7 package.

**F.5 Lemma 2.1 (F l.1045-1180).** Planar data extend uniquely to tangent-framed spatial operations. Depends on disk descent, open resolutions, [15]. XL as written; no Lean objects exist (operads, Kan extension over disk unions). Dropped in Route S. Reading notes: the proof's key assertions are "the diagonal realizes to the tensor product of the individual realizations, since geometric realization is sifted" (F l.1123-1125) and "All comparisons over the flag thus come from the planar operations and tangle assignment" (F l.1154-1155); "This gives the inverse comparison in families and proves the lemma" (F l.1179-1180) follows two paragraphs about reparametrizations.

**F.6 Orientation and reflection (F l.1455-1546).**
- F.6a automorphisms preserving the marking are trivial (F l.1460-1497). Formalized: the triangle and retract steps (`Lib/Strict/Unipotent.lean`) and the dot-algebra lemma on Khovanov's arc category at T = 0 (`Lib/Strict/DotAlgebra.lean`, `Gl2.Arc₀.eq_one_of_comm_dot_of_nilpotent`). The unipotence lemma (F l.1467-1471: an endomorphism that kills all maps from generators is nilpotent on any object built in finitely many steps) and the dot-algebra lemma (F l.1484-1491) are S each and worth formalizing independently: they are the uniqueness half of K.5, K.6.
- F.6b rotation descent (F l.1499-1513). L3. Dropped.
- F.6c reflected adjunctions (F l.1515-1538). Strict in K.1.
- F.6d disk turns (F l.1539-1546). K.7.

### 6.3 Section 1: integration

**F.7 Categories of three-manifolds (F l.313-376).** Operad of balls with exterior tangles; units by quasi-units ("extends by the unitality theorem for semi-Segal spaces [26]", F l.347-348, applied to an operad action); C(M; p) as a coend. XL as written. In Route S: K.10. Lean objects: `FaceTheory` on `skeleton` (a `DGCat` with a type of links and a generation hypothesis) is the interface; K.10 constructs it for S^1 × Sigma.

**F.8 Theorem 1.1(1)-(3) (F l.237-266; proofs l.378-576).**
- F.8a excision by levels (F l.378-404, 427-438). The claim "forgetting all levels after realization gives an equivalence in each arity" (F l.385) is proved by blowing up input balls to "infinitesimal inputs" (F l.386-398). L3. Route S: definition.
- F.8b open resolutions (F l.405-426), microfibration. L3. Dropped in general in Route S. Meridional open covers and the ordered Čech–singular augmentation are proved on compact strand charts. The shared-level comparison and the obstruction to using the center condition under fixed substitution are recorded in the [C9 cut action spike](spikes/C9-cut-action.md).
- F.8c disk descent (F l.440-530). L3. Route S: instances in K.11.
- F.8d normalized ambidexterity and the Hom formula (1.1) by co-Yoneda (F l.532-576). L0 given adjoints; this part is honest enriched category theory and transfers to Bim unchanged. M-L.
- Lean objects: `Excision` on `skeleton` records only the vacuum-algebra case; K.9 is the general statement.

**F.9 Theorem 1.1(4), first paragraph (F l.267-280; proofs l.578-713).**
- F.9a caps as kernels, composition, reassociation (F l.606-690). L0 in Bim. M-L. Early target after K.0.
- F.9b ordinary classes in a product piece (F l.578-605). K.12.
- F.9c marking of pasted caps (F l.692-713): parallel cuts compared by the coend relation; clearing a level; moving boundary links. K.12.
- Lean objects: `ClosedEvaluation` (`capNeg`, `capPos`, `fromLasagna`, `fromLasagna_torus`) on `skeleton`. Its `Cut` is a closed separating hypersurface with no corners; the caps of the two sides are themselves pasted from pieces with corners, so `ClosedEvaluation` needs a recursive constructor from a hierarchy.
- Gap (also notes-F G4): substitution "is checked by shrinking inside a single chart" (F l.601-602).

**F.10 Lemma 1.2 (F l.726-860).** Gluing two product caps along Q × I. As written it needs disk descent for maps of band modules (F l.755-760) and the disk turn (F l.814-826), with compatibility under refinement (F l.827-855). XL. Route S: K.11, the cases X uses. The "fixed ends" part (F l.737-754) is formula (1.3) and is L0.

**F.11 Change of decomposition (F l.862-921).** Dropped under D1. For the record: births of index (j, j+1), j <= 2, by Lemma 1.2 (F l.883-887); index (3, 4) by reassociation at a two-sphere (F l.888-908); arbitrary pastes by an induction of six lines (F l.909-915). The citation of [28] for generic paths of functions (F l.880) is to the wrong Cerf paper.

**F.12 Lifts (F l.922-996).**
- F.12a lift spaces on balls: nonempty iff signed count zero, then contractible (F l.928-934). In Route S: admissible words only; a lift on a hierarchy is a choice of component.
- F.12b orbit decomposition: hom_unlifted(x, y) = ⊕ over xi in H^1(M, dM; Z) of hom_lifted(x~, y~ + xi), when every component of M has boundary (F l.964-993). L0 once the lifted category is defined as a grading of the unlifted one by H^1(M, dM; Z), which is how Route S should define it. M.
- F.12c closed pieces retain loops of lifts (F l.994-996); only for Section 6.

### 6.4 Section 3: weights

**F.13 Proposition 3.1 (F l.1589-1724).**
- F.13a potential W = sum eps_e w_{i(e)} X_e, beads, curved complexes (F l.1594-1613). Definitions, M.
- F.13b crossing matrices d_+, d_- square to W (F l.1641-1661). S, early target (notes-F D.3 verified the identities).
- F.13c specialization and coalescence: finite planar matrices have underived scalar extension; a bead with coalesced colours is the cone of X; bare arc is a summand of Cone(X^2) (F l.1666-1685). M.
- F.13d lifting comparisons order by order (F l.1686-1723). K.8. The four numbered steps refer back to grid recovery and rotation descent "relative to the ordinary algebra" (F l.1716-1719); in Route S step (4) is absent.
- Lean objects: `CurvedComplex` over `MvPolynomial I k`, graded so that w_i has bidegree (2, -2).

**F.14 Lemma 3.2 (F l.1734-1780).** Passage c = diag((az)^{-1}, 1); normalization independent of chart because local Hom has no chains in delta < 0 and degree-zero units of the localized polynomial ring are constants (F l.1746-1755); homotopy invariance by codimension count (F l.1775-1780). Matrix part S; the rest M-L. X l.4775 needs naturality of the passage for cups and caps, which the statement does not include (blueprint-khovanov FLAG 13).

**F.15 Proposition 3.5, affine part (F l.2055-2086).** The curved disk system integrates. In Route S this is K.9-K.10 applied to K.8 and has no separate content. The proof in F (l.2066-2086) is an induction over a cutting hierarchy, as noted in (U3).

**F.16 Proposition 3.6, proof content (F l.2103-2171) (notes).** Finite-order category-level comparison used at X l.3636, 4363. M-L given F.15.

### 6.5 Section 4: sweeps

**F.17 Lemma 4.1 (F l.2245-2370) (notes for the proof beyond l.2275).** Mixed blue and red diagrams; centered shifts (∓1/2, ±1/2) at blue crossings, (1/2, -3/2) and (-1/2, 3/2) at curls. Proof presents a red segment as a summand of two blue strands and shows the projectors agree under subdivision, using "the marked disk action" (F l.2269-2270). L. In Route S the planar part is K.1; the uniqueness of comparisons "determined by its restriction to blue boundary words" (F l.2273-2274) is a K.2-type statement.

**F.18 Lemma 4.2 (F l.2371-2392) (notes).** Reorientation of a bare link by red curves when H_1(M; Z) has no 2-torsion. M.

**F.19 Lemma 4.3 (F l.2418-2442).** Total residue and principal parts. Pure algebra over a commutative ring with a monic D. S-M, early target. Lean: `Polynomial.modByMonic`, adic completion.

**F.20 Theorem 4.4 (F l.2456-2499; proof l.2500-2977).**
- F.20a cyclic insertion and clearing of poles (F l.2505-2522). L2 (passages).
- F.20b recovering coefficients in the original category via R[u]/D^b (F l.2524-2543). L0 given F.13c, F.19.
- F.20c cyclic balance and commutation (F l.2564-2586). L0 in K.9.
- F.20d trace identities from Hochschild additivity (F l.2587-2620): the cone identity and shift sign are proved in the finite equivariant and reduced foam models. The no-closed-path observation at F l.2598 applies in the directed category on $X,Y$. The dg category containing the cone has additional graded block maps, and its cyclic chains have closed words through those blocks. The length-two term of the explicit cyclic primitive cancels the contribution involving the cone arrow and proves the identity and shift sign of F l.2599–2601. See [T2](spikes/T2.md#cone-trace-in-the-disk-and-exterior). The exterior evaluation still needs the coherent disk slide of F l.2593–2595.
- F.20e lifts of paired sweeps (F l.2704-2717). M.
- Closed pages (F l.2467–2472): the statement obtains paired trace identities on punctured subsurfaces without specifying the admissible choices or the comparison with the closed page. The proof gives a geometric prescription at F l.2712–2717: omit a disk missed by the projected pictures, shrink two candidate disks to compare via their common complement, and keep the exterior lift fixed while filling the disks in either order. F l.2770–2786 uses a sewn bar for the end actions. For U08 and U05, construct the marked signed sewing into the actual closed-page category with the prescribed Thom lift, prove the two filling orders agree on the sewn operations, and show compatibility with the bar end actions. The cited passage does not identify the required comparison maps at chain level.
- F.20f end comparison: equality on band tangles in cohomology, then local nilpotence of the difference on bar complexes by the length filtration (F l.2729-2787). L1 plus homological algebra. The local nilpotence toolkit (notes-F section F, item 6) is an early target.
- F.20g pole order and leading coefficient modulo smaller width (F Section 4.3, l.2797-2977) (notes). Picture-level in places (notes-F G8).
- Size: XL in total. Lean objects: `ExoticS4/Lib/Gluing/Sweep.lean` on `skeleton` has the interface.

### 6.6 Section 5 (notes)

**F.21 Lemma 5.1 (F l.3001-3048).** Compatible primes along a bar. At F l.3014–3017
use the balanced tensor after resolving one cap by the free ground-field bar.
Both exterior actions are retained. The derived diagonal at each symbol vertex
in F l.3027–3033 can contribute higher Tor, including for a string with no arrows.
See [S3-03](spikes/S3-03-ground-bar-balancing.md).

**F.22 Lemma 5.2 (F l.3052-3079).** Transport and compression of sweeps: differences act locally nilpotently. M given F.20.

**F.23 Section 5.2 (F l.3088-3112).** Values of paired sweeps at a support prime are tr^2/det of a projective representation; uses the pseudocharacter theorem [37, 38]. L; the external theorem is XL to formalize and should be stated for free groups and dimension two only.

**F.24 Section 5.3 and Lemma 5.3 (F l.3113-3179).** Total-residue localization; fractions on Hom cohomology; Kan extension of cap modules. The proof (re-read) is a telescope argument using only that L - R is locally nilpotent and L invertible; it is L0 over K.0 given F.20f. M-L. X also cites it for inverting the first jet t_1 of bidegree (-2, 2), which is outside its hypothesis (blueprint-khovanov FLAG 11).

**F.25 Lemma 5.4, Remark 5.5, Lemma 5.6 (F l.3235-3513).** Adjoining square roots to a band category. Remark 5.5 is pure graded algebra (S-M). Lemma 5.4 cites [21, Theorem 5.4.3.5] for unital structures; in Bim the statement is about a separable extension of a commutative algebra acting centrally up to nilpotents, M-L.

### 6.7 Section 6

**F.26 (F l.3562-4267).** Not needed for the headline under D1. Needs F.11.

## 7. Dependency edges (Route S)

```
K.0  <- Mathlib CochainComplex, HomComplex
K.1  <- F.1, F.2
K.2  <- K.0
K.3  <- K.0
K.4  <- K.1, EXT:ETW (to be formalized)
K.5  <- K.2, K.3, K.4, F.2, F.3a
K.6  <- K.5, K.4, K.3, F.6a, F.2 (decision S5; no Lee fibre)
K.7  <- K.4, K.5, EXT:MWW sweep-around (to be formalized)
K.8  <- K.1, K.2, K.5, F.13a-c
K.9  <- K.0
K.10 <- K.1, K.9, K.6
K.11 <- K.9, K.10, K.7
K.12 <- K.4, K.7, K.10, smooth movie theory
F.8d, F.9a <- K.0, K.9
F.12b <- K.10
F.14 <- K.8
F.15 <- K.8, K.9, K.10
F.20 <- K.8, K.10, K.11, F.14, F.17, F.18, F.19, F.12b
F.21 <- K.0
F.22, F.23, F.24 <- F.20 (F.23 also EXT:pseudocharacters)
F.25 <- F.24, K.0
exists_derivedGluingTheory (skeleton) <- K.10, K.11, K.12, F.9a
```

## 8. Things in F that do not check out or need repair

Ranked by consequence for the formalization. None is a demonstrated error in a result.

1. **F l.1395-1411 (C9).** The operad of pairs (U, V) with i U = H(V) i^{⊗ n} is not defined: V is an operation on an (infinity, 2)-categorical object, H(V) its effect on a cohomology bicategory, and the "homotopy pullback" is taken between objects of different kinds. A reader cannot check "these homotopy pullbacks form an operad by pasting".
2. **F l.1045-1180 (C12)** and **F l.1420-1447 (C11).** Recovery of spatial operations and the tangle assignment on the whole tangle space are proved by pictures plus appeals to "the open resolution of Section 1". These carry the passage from two dimensions to three. They are also what Route S avoids.
3. **F l.1302-1306.** The Lee marking and slide naturality for fillings: two sentences, cited to [8, Section 2], and load-bearing for C5 and C6. If the Lee lasagna statement is not available in the signed gl2 convention, the construction of the slide over A has no proof.
4. **F l.1539-1546.** Disk turns in seven lines; the sweep-around property is used and not named. Lemma F:1.2 depends on it (F l.817-819).
5. **F l.1337-1340.** Correct, but the hypothesis "free in h = 0" is about chain-level tensor products while the generators have Hom concentrated in h = 0 only in cohomology (F l.1262: "Hom cohomology graded-free over A, all in h = 0"). A formality step is needed and missing. Minor.
6. **F l.347-349.** Units for the operad action by the semi-Segal unitality theorem of [26], which is about quasi-unital infinity-categories; "For this extension to be operadic it must preserve the inert projections" is followed by one sentence. Irrelevant in Route S.
7. **F l.385-398.** The replacement of input balls by "infinitesimal inputs" in the real blowup is claimed to be "an equivalence both on the original exterior space and with levels fixed". No argument that the resulting spaces of operations still form a module over the operad. Irrelevant in Route S.
8. **F l.587-602.** Isotopy invariance of the marking for a whole filling in one paragraph. This is K.12, needed by every route.
9. **F l.1189-1190.** Web-movie functoriality cited to preprints [32, 19] with no statement.
10. **F l.880.** Wrong reference for one-parameter Cerf theory. Irrelevant under D1.
11. **Statement of Theorem 1.1 versus its use.** The theorem is "over a field of characteristic zero" (F l.238-239) while Theorem 4.4 is "over the coefficient bases above, with 2 invertible" (F l.2456-2457) and X uses F over Z_(l) and F_l (X l.2019-2021). Under D3 this does not matter for the headline, with the caveat of blueprint-khovanov I.24.

Positive findings: the obstruction-theoretic bookkeeping in Prop F:3.1 (F l.1689-1707) is correct; the unipotence and dot-algebra argument (F l.1467-1491) is correct; the co-Yoneda proofs of (1.1), caps as kernels and reassociation (F l.549-576, 616-690) are complete as enriched category theory given the adjunctions; the proof of Lemma F:5.3 (F l.3161-3179) is complete given the end comparison.

## 9. Order of work

1. K.0 to completion (`D ∘ D = 0` for `barTensor`, functoriality), then K.2. Both are independent of all topology and K.2 is the single lemma on which every coherence statement rests. K.2 is done for a linear source, with and without the quantum grading, and K.3 for split generators (5.8); next is the dot-algebra half of F.6a.
2. F.2 in arc-algebra form, and the solid torus test of K.9-K.10: Hochschild chains of the arc algebras H(P), bigraded, against X l.1752-1766. This tests S1 and S2 on the smallest case and produces the first object of `FaceTheory` that is not a hypothesis.
3. F.6a (unipotence and dot-algebra lemmas), F.13b, F.19, the local nilpotence toolkit, F.9a. Small, reusable, and they pin the sign conventions.
4. S5 is decided and S4 partly (5.7). S3 is analysed in 5.9: link categories of thickened surfaces are strict, T-junctions are not. 5.9 item 6 settles item 4: width zero is strict (four face types), positive width is not. Lean for K.10a and K.10b can start once K.1 (planar composition) and K.9 exist; K.5-K.7 are needed for positive width and for the heart.
5. K.4 in the gl2 model. Long; can run in parallel with everything else once F.1 is fixed.
6. Restate F.20 in Route S (5.5), on paper first. This is the test of whether Route S carries the application.
7. K.12 last. It needs the most topology and nothing else depends on it except the final field `fromLasagna`.

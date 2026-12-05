**The final Mathlib statement is genuine, but the skeleton is not ready for “fill the sorries” work. Several statements need correction, and several interfaces permit constructions unrelated to the paper.** Most seriously, rigidity is overstated, the sewing-survival theorem has an algebraic counterexample, and the sign-sector comparison is misrepresented.

I checked the sources directly and ran Lean probes without modifying files. The empty-marking construction below is kernel-checked without `sorryAx`; the empty-sweep construction introduces no new sorry but inherits the homological definitions’ existing obligations. The larger counterexamples below are mathematical constructions, not fully implemented Lean counterexamples.

1. **`MatchedPin.rigid` is false for the intended bar representations: it forbids allowed bending deformations.**

   At [MatchedPin.lean:97](/tmp/spc4/wt-skeleton/ExoticS4/Paper/MatchedPin.lean:97), `r` ranges over **all** `g : B.H i`, and the conclusion is:

   ```lean
   ∀ i g, ∃ a : k, r i g = RatFunc.C a
   ```

   The paper deliberately defines external characters using words in the constituent link exterior, companion exterior, and free pair, together with the external circle—not arbitrary mixed words in the amalgamated bar group. It explicitly allows changing the gluing while preserving these characters. See [X:1146](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:1146) and [X:1026](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:1026).

   A concrete obstruction uses
   \[
   \pi_1H(K)=F(a,b)*_{ab=\mu}\pi_1E(K).
   \]
   Diagonalize the generic meridian. Keep the free-pair representation fixed and conjugate the knot-group representation by \(D(z)=\operatorname{diag}(z,z^{-1})\). This preserves the amalgamation, the constituent characters, and the longitude matrix. Consequently it preserves the external-circle trace and polygon matching. At \(z=1\), it specializes to the original representation, and every word trace is rational and regular there.

   But mixed traces such as
   \[
   \operatorname{tr}\!\left(\rho(a)D(z)\rho(g)D(z)^{-1}\right)^2
   \]
   generally vary with \(z\). The intended irreducible constituent representations supply such mixed words.

   **Fix:** Define the constituent groups and their inclusions, then an explicit external-word indexing type. State rigidity only for those readings. Also include the paper’s quantification over algebraically closed extensions of the pin’s field. The discrepancy acknowledged at [PLAN.md:287](/tmp/spc4/wt-skeleton/PLAN.md:287) is a mathematical obstruction, not merely imprecise terminology.

2. **`PageEstimate.thm_13_1` does not follow from its fields. There is a concrete two-object counterexample.**

   The admitted theorem at [Page.lean:147](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Page.lean:147) asserts injectivity of sewing on the positive degree-zero sector.

   Its supposed “algebras” are arbitrary `DGCat`s with a distinguished object. Neither [Polygon.lean:112](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Polygon.lean:112) nor [Page.lean:82](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Page.lean:82) requires one object or adequate coverage by the comparison functors.

   Take the \(k\)-linear category \(C\) of the quiver \(a\to b\), concentrated in degree zero. Set:

   | Data | Choice |
   |---|---|
   | `Rf`, `ptf` | \(C,a\) |
   | `R3f`, `Fp` | The one-object algebra \(k\) |
   | `omit3f`, `upper` | Inclusion of the full subcategory \(\{a\}\) |
   | `lower` | Identity |
   | `Kf` | \(K(a)=k,\ K(b)=0\), arrow action zero |
   | `Nf` | \(k[t]\otimes_k C(-,b)\) |
   | `Af`, `scal`, `u` | \(k[t]\), the identification \(k[t]\cong N(a)\), identity |

   The inclusions are quasi-fully faithful, hence satisfy the encoded strictness: their restricted representable cofibers vanish. The restricted `Kf` is the regular \(k\)-module, and its vacuum cofiber vanishes, so `thm_11_1_f` holds.

   Nevertheless,
   \[
   N\otimes_C^{\mathbf L}K
   \simeq k[t]\otimes_k K(b)=0,
   \]
   while \(N(a)=k[t]\neq0\). Thus `sewKO` kills `scal 1`.

   The other fields do not prevent this: the original sewing can have `N = 0`, regular `Kmod`, and zero comparison complexes; then `fin_torus` holds because the final target is acyclic. This counterexample can be attached to any otherwise valid geometric/pin/annular inputs.

   **Fix:** Use actual dg algebras, or require the appropriate object coverage and generation hypotheses. Notice that the abstract descent lemma already requires `Function.Surjective F.obj` at [RelativeBound.lean:120](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Homological/RelativeBound.lean:120); the page interface supplies nothing comparable. Prove the survival lemma before treating `PageEstimate` as a sufficient interface.

3. **The page interface additionally requires strictness that the paper only obtains after splitting sign sectors.**

   [Page.lean:103](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Page.lean:103) defines the full upper composite \(F'\to R_f\), then requires:

   ```lean
   upper_strict : upper.IsStrict
   ```

   at line 109. The paper instead obtains \(F'\simeq F_1^\chi\) **in each sector**, and strictness of the subsequent sectorwise maps. See [X:8080](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:8080).

   The elementary model is \(A\to A[u]/(u^2-1)\cong A\times A\), the diagonal map. Its cofiber contains an extra copy of \(A\) in degree zero, so it is not strict in the stated relative-bound-one sense. Projection to either sign factor changes the situation.

   Moreover, `u` and `uK` are merely linear involutions on individual cohomology groups; there is no common algebra action, module decomposition, or compatibility with tensor balancing. `diagram` asserts equality only on objects—vacuously little information for one-object categories.

   **Fix:** Encode the intermediate algebras, compatible sector decompositions, sectorwise comparisons, and commutativity on morphisms or through a specified coherent comparison. Do not replace this with unprojected strictness.

4. **`exists_detectionSetup` has the wrong universal specification, and zero theories expose it.**

   [Detection.lean:53](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Detection.lean:53) quantifies over every `DerivedGluingTheory k`.

   But [Theory.lean:144](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Gluing/Theory.lean:144) permits retaining any valid local `gl2` theory while choosing:

   - zero lasagna modules;
   - a one-object zero face category;
   - zero cap modules, fillings, and comparison maps;
   - the unique equivalences for invariance.

   All global conditions then hold. Every `G.torusClass` is zero.

   Such a theory cannot support the **claimed detection conclusion**. Applying the declared existence theorem and the declared downstream detection theorems would prove linear independence of a zero family, hence `False`.

   There is an important logical distinction: because `thm_13_1` is itself underspecified, this argument does **not independently refute the bare current `Nonempty (DetectionSetup G)` statement**. A defective setup can exist without genuine detection. It establishes that the advertised package of universal existence and downstream consequences is inconsistent.

   **Fix:** Construct a specified geometric theory and build detection for that theory. Alternatively require a substantive compatibility certificate with a fixed Khovanov/lasagna construction. Merely adding nonzero vacua does not supply that identification.

5. **The actual paper manifold is not constructed or characterized. Its essential topological conclusions are supplied as fields.**

   In [Construction.lean:90](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Construction.lean:90):

   - `p₁`, `p₂` do not occur in the field types.
   - `bars : BarGroups` has no relationship to the manifold or its pieces.
   - `simplyConnected` and `euler` directly provide the hypotheses needed for homotopy-sphere recognition.
   - `exterior_free` gives an unmarked abstract group isomorphism; it does not identify the four actual filling meridians with a free basis.

   Thus even proving `exterior_free` would not supply the missing geometric van Kampen argument for filling. The recognition theorem at line 112 simply consumes the separately supplied simple-connectedness and Euler characteristic.

   The group and certificate developments are not imported into the `Main` dependency chain; their proposed connection is currently descriptive prose.

   **Fix:** Define the pieces, boundary identifications, fillings, and the resulting smooth manifold. Prove a marked presentation theorem for its actual fundamental group, including peripheral maps and filling meridians. Derive simple-connectedness and Euler characteristic from that construction.

   Also, [Module.lean:33](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Lasagna/Module.lean:33) allows a smooth open embedding with singular derivative. That need not give smooth tubular coordinates or the claimed framing. Require a smooth embedding/local diffeomorphism with the appropriate inverse or derivative condition.

6. **The lasagna and gluing interfaces do not identify Khovanov skein lasagna modules.**

   [Module.lean:50](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Lasagna/Module.lean:50) provides arbitrary modules, existence of diffeomorphism-induced linear equivalences, a sphere rank bound, and arbitrary `torusPairs`.

   Missing are actual fillings, labels, isotopy, ball substitution, and the quotient defining the module. Even “zero torus pairs is the empty filling” has no defining content here.

   [Theory.lean:79](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Gluing/Theory.lean:79) adds arbitrary cap modules and a compatibility equation for arbitrary assigned vectors. It never relates these to the local `gl2` theory. `FaceTheory.Link` is an arbitrary type, not embedded links in a specified face. `Excision` is not a required field of `DerivedGluingTheory`.

   Likewise, [Theory.lean:111](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Gluing/Theory.lean:111) allows every disk turn to be the identity functor. This does not encode spatial operations or their coherence.

   **Fix:** Define the geometric invariant independently, or supply explicit comparison equivalences with such a definition. Tie face categories and cap modules to specified manifolds, product-cap normalization, actual fillings, and gluing operations.

   An arbitrary invariant would still suffice for a genuine exoticity proof if all its properties were proved. The problem is claiming that these interfaces already formalize the paper’s invariant.

7. **`FunctorialGl2Theory.end_web` is false: `finrank = 0` does not imply vanishing.**

   [Gl2Disk.lean:79](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Interfaces/Gl2Disk.lean:79) specifies dimensions with `Module.finrank`, without finite-dimensionality. The theorem at [Gl2Disk.lean:89](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Interfaces/Gl2Disk.lean:89) then asserts actual vanishing in negative quantum degrees.

   For the zero-endpoint disk, take the one-object graded square-zero algebra
   \[
   k\oplus V,\qquad V^2=0,
   \]
   with \(k\) in bidegree \((0,0)\) and an infinite-dimensional \(V\) in \((0,-1)\). Differential zero.

   It satisfies the stated rank formula: degree zero has finrank one; degree \(-1\) has finrank zero because it is infinite-dimensional. Its sole matching object generates. But its negative-degree endomorphism cohomology is nonzero. Other endpoint counts can retain any valid disk theory.

   **Fix:** Add `Module.Finite` for every graded piece, use cardinal rank equalities, or preferably give the actual graded Hom identification. The same defect affects zero-valued rank conditions in [Annular.lean:74](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Annular.lean:74).

8. **`SweepTheory` admits an empty construction; its “leading cone” is not a cone of the leading operator.**

   At [Sweep.lean:48](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Gluing/Sweep.lean:48), choose `Word := Empty`. Every remaining field follows by empty elimination. Lean accepted this construction for **every** `FaceTheory`, with no use of the paper’s sweep construction.

   Even forcing inhabited words is insufficient: choose all widths zero and all coefficients zero. The positive-width leading condition never applies.

   More seriously, at line 61:

   ```lean
   leadingCone : Word → F.Link → F.C.RightModule
   ```

   has no equation connecting it to `leadingRep`. Choosing a zero module does not prove invertibility of any leading coefficient.

   **Fix:** Use geometrically defined curves and intersection widths, define the sweep operators, and define their actual mapping cones. Encode the necessary grading and naturality of the leading operator.

9. **`NarrowMarking` is vacuous, and repairing it exposes another field-quantifier problem.**

   [MatchedPin.lean:54](/tmp/spc4/wt-skeleton/ExoticS4/Paper/MatchedPin.lean:54) permits `genus := 0`. Both cuff and pants indexing types become empty. I kernel-checked that **every representation admits such a `NarrowMarking`**, without `sorryAx`.

   There is no Heegaard surface, disk system, or pants decomposition in the structure.

   Once genuine nonempty pants are required, the intended existence cannot hold over every algebraically closed characteristic-zero field: over \(\overline{\mathbb Q}\), every eigenvalue ratio is algebraic over \(\mathbb Q\), contradicting `independent`.

   **Fix:** Tie the marking to the actual splitting and pants decomposition. Construct generic pins over a sufficiently large extension, rather than claiming that algebraic closedness alone supplies the required transcendence.

10. **The annular comparison and cohomology theorem are disconnected data.**

    [Annular.lean:123](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Annular.lean:123) takes `_G`, but its result is simply `Nonempty (AnnularTheory k)`. Contrary to the interface comment, passing an unused argument does not tie the annular theory to `G`.

    At [Annular.lean:101](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Annular.lean:101), choosing `arcCoh i := Unit` satisfies `lemma_7_9`. It proves nothing about rational group cohomology. Similarly, choosing `defect = unit` and `defectUnit = id` trivializes the defect-cofiber and degree-two-invariant conditions independently of any comparison functor.

    **Fix:** Define rational cohomology and the derived comparison whose defect is being studied. Parameterize the annular construction by the actual geometric theory, and provide the representation-category comparison. A group of points and an unrelated carrier do not encode those statements.

11. **Much of the advertised dependency chain is unused or replaced by its desired conclusion.**

    Examples:

    - `pin` does not occur in the fields specifying localization or comparison maps of [Sewing.lean:36](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Sewing.lean:36).
    - `toClv` uses `vert` directly; it does not compose the stored `prop_6_5` and `locMid` comparisons. See [Sewing.lean:158](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Sewing.lean:158).
    - `layer` and `sewingLayer` have no filtration, associated-graded, or reconstruction relationship to the modules they supposedly analyze. See [Polygon.lean:43](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Polygon.lean:43) and line 81.
    - The scalar injection is directly assumed as `thm_10_6_injective` at [Polygon.lean:138](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Polygon.lean:138).
    - The final-localization page bound is a separate field at [Page.lean:95](/tmp/spc4/wt-skeleton/ExoticS4/Paper/Page.lean:95), unrelated by a localization comparison to the assembled ordinary page theorem.

    **Fix:** Define the constructions and comparison maps first, then state their properties. For an intentionally conditional skeleton, expose the scalar injection and compatibility equations as explicit assumptions and describe the result accordingly. Numbered theorem names on structure fields do not establish the advertised dependency chain.

12. **A reusable homological lemma is false over its declared coefficient rings.**

    [RelativeBound.lean:126](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Homological/RelativeBound.lean:126) asserts invariance under objectwise quasi-isomorphism over arbitrary `CommRing k`. But the bar construction uses ordinary tensor products of complexes.

    Take \(k=\mathbb Z\), the one-object category \(\mathbb Z\), and the acyclic complex
    \[
    L=(\mathbb Z\xrightarrow{2}\mathbb Z\to\mathbb Z/2)
    \]
    in degrees \(-2,-1,0\). The map \(L\to0\) is a quasi-isomorphism. Tensoring with the nonnegative module \(\mathbb Z/2\) creates nonzero degree-\(-2\) cohomology. Thus \(L\) fails relative bound zero while the zero module satisfies it.

    **Fix:** Restrict this version to fields, or use suitable flat/cofibrant replacements and hypotheses. This particular defect is outside the characteristic-zero-field endpoint, but invalidates the library theorem as stated.

The final bridge itself deserves a precise distinction. [Manifold4.lean:31](/tmp/spc4/wt-skeleton/ExoticS4/Lib/Topology/Manifold4.lean:31) bundles actual Mathlib smooth manifolds; `Diffeo` is an actual Mathlib diffeomorphism. [Main.lean:40](/tmp/spc4/wt-skeleton/ExoticS4/Main.lean:40) negates the genuine Mathlib statement. The homology and homotopy-equivalence targets are also genuine.

**Therefore, a fully checked, axiom-audited proof of this endpoint would mean what it claims.** What is currently missing is the construction connecting the paper’s particular \(X\), its actual surfaces, and its actual invariant to those types. The immediate priorities are to correct rigidity, repair and prove the abstract survival theorem, restore sectorwise comparisons, and replace universal detection existence with a construction for a specified geometric theory.
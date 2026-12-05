codex
**The repairs remove the strongest counterexamples from the first review. I found no demonstrably false statement among the remaining sorries used by Main. However, several interfaces still admit irrelevant constructions, and most of the detection argument remains inside the admitted existence theorem.** “Resolved” in PLAN §4a should mean “the interface counterexample is excluded,” not “the underlying mathematics is proved.”

Reviewed commit `b78403e`. I used `~/spc4-work/astra-skeleton-review.md`, since the named blueprint copy is absent. I also re-elaborated the current Survival–Polygon–Page–Detection–Main assembly in memory against existing dependencies. This was not a fresh build of the entire repository.

**Status of the original twelve items**

| # | Verdict | Evidence |
|---|---|---|
| 1. Rigidity forbids bending | **Fixed at the statement level.** | `rigid` now concerns `ExternalWord`, and quantifies over algebraically closed extensions: [MatchedPin.lean:153](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:153). The old mixed-word bending counterexample no longer refutes it. Actual identification of the constituent groups remains missing. |
| 2. Two-object survival counterexample | **Fixed at the interface level; proof incomplete.** | Object coverage is now supplied at [Page.lean:93](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:93), [Page.lean:102](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:102), and [Survival.lean:455](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/Survival.lean:455). The old inclusion of just object \(a\) fails these hypotheses. `thm_13_1` is assembled at [Page.lean:191](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:191), using admitted homological lemmas. |
| 3. Unprojected strictness | **Fixed at the interface level.** | There are compatible category/module sectors, sectorwise comparisons, and equality of whole dg functors: [Polygon.lean:136](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:136), [Page.lean:119](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:119), [Page.lean:139](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:139). Constructing those strict models remains substantial work. |
| 4. Universal detection existence | **Fixed.** | The statement now existentially bundles one theory and its setup over \(\mathbb C\): [Detection.lean:65](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Detection.lean:65). It no longer promises detection for the zero theory. |
| 5. Actual manifold missing | **Not fixed in the active interface.** | `KnotBarSphere` still takes the manifold, unrelated bar groups, simple-connectedness and Euler characteristic as fields: [Construction.lean:125](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:125). Recognition is now proved, but construction of its input is not. The new open-piece work does not yet connect here. |
| 6. Lasagna/gluing not characterized | **Partially fixed.** | An actual filling quotient now exists at [Skein.lean:107](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Skein.lean:107). Main still uses the independent `LasagnaTheory` interface at [Module.lean:47](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Module.lean:47), with no comparison to that quotient. |
| 7. `finrank = 0` loophole | **Disk theorem fixed; annular loophole remains.** | `hom_finite` was added at [Gl2Disk.lean:81](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Interfaces/Gl2Disk.lean:81), and `end_web` is proved. Off-diagonal zero finranks remain unprotected at [Annular.lean:78](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:78). |
| 8. Empty sweeps/unrelated cone | **Partially fixed.** | There is a distinguished word and normalization, and `leading` concerns the actual operator: [Sweep.lean:58](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Sweep.lean:58). Nevertheless, a universal dummy sweep construction still exists; see below. |
| 9. Empty marking/wrong field | **Partially fixed.** | Genus and incidence conditions exclude empty pants: [MatchedPin.lean:85](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:85). Detection uses \(\mathbb C\). Geometry is missing, and the marking condition has a further vacuity over non-algebraically-closed fields. |
| 10. Disconnected annular data | **Partially fixed.** | Lemma 7.9 now denotes actual rational cohomology: [Annular.lean:118](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:118). The comparison defect remains independent of `Ann`: [Annular.lean:122](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:122). |
| 11. Dependency chain bypassed | **Partially fixed.** | `vert` now composes the stored comparisons: [Sewing.lean:159](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Sewing.lean:159). The scalar injection and final page estimate remain independent assumptions, not consequences of the recorded preceding analysis. |
| 12. Underived tensor over arbitrary rings | **Fixed for the identified statements.** | Both quasi-isomorphism invariance and the bar-shift lemma now require a field: [RelativeBound.lean:124](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/RelativeBound.lean:124). The original \(\mathbb Z/2\) counterexample is excluded. |

**The most concrete remaining problems are these.**

1. **The revised sweep existence theorem still has a completely formal solution.**

   I kernel-checked, without `sorryAx`, a construction of `SweepTheory k F` for **every** `FaceTheory k`:

   ```text
   Word             := Unit
   width            := 0 everywhere
   coeff at n = 0   := 4[id]
   other coeffs     := 0
   leadingRep       := 4·id
   vacValue         := 4·id
   ```

   `leading` is vacuous because its hypothesis is `0 < width g l` at [Sweep.lean:79](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Sweep.lean:79). Consequently, [exists_sweepTheory:94](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Sweep.lean:94) can be discharged without constructing any geometric sweep.

   Even requiring some positive widths would not suffice: for an additional word, assign arbitrary widths, put `[id]` at coefficient `-width`, and take `leadingRep := id`. Its action is invertible on every module. There is no field imposing the advertised bidegree \((2m,-2m)\), geometric intersection number, or sweep identities.

   The operator-action repair is real; the interface still does not characterize sweep operators.

2. **The new marking conditions admit algebraic cuffs through a vacuous eigenvalue quantifier.**

   `NarrowMarking` requires only `[CharZero k]`, and quantifies over eigenvalue ratios **in \(k\)**: [MatchedPin.lean:96](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:96).

   Take \(k=\mathbb R\), \(G=SL_2(\mathbb R)\), \(\rho=\mathrm{id}\), and
   \[
   A=\begin{pmatrix}0&-1\\1&1\end{pmatrix}.
   \]
   Set genus \(2\), all three cuffs equal to \(A\), and let both pants list the three cuff indices. Every cuff index occurs exactly twice.

   The antecedent of `independent` requires
   \[
   r+r^{-1}=(\operatorname{tr}A)^2-2=-1,
   \]
   hence \(r^2+r+1=0\), impossible over \(\mathbb R\). Thus `independent` holds vacuously although every cuff trace is the algebraic number \(1\).

   **This does not invalidate Main, which uses \(\mathbb C\).** It does invalidate the general interface’s advertised implication that its cuffs have transcendental traces. Require ratios in an algebraic closure, or require their existence explicitly.

   Over \(\mathbb C\), the incidence repair still supplies no pants boundary relation or surface map. For example, free generators with algebraically independent diagonal eigenvalues satisfy the independence condition, while their product cannot be the identity required around a pair of pants.

3. **The annular interface still permits false interpretations of its fields.**

   At [Annular.lean:78](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:78), consider a degree-zero category with
   \[
   \operatorname{End}(a)=\operatorname{End}(b)=k,\quad
   \operatorname{Hom}(a,b)=V,\quad
   \operatorname{Hom}(b,a)=0,
   \]
   where \(V\) is infinite-dimensional. Its off-diagonal `finrank` is zero, so it passes the stated orthogonality test despite having nonzero off-diagonal morphisms. The core-generation condition does not prohibit this: mixed-sign core labels can cover these objects. Add finite-dimensionality or actual vanishing.

   The repaired defect action also remains trivializable: choose
   \[
   \texttt{defect}=k,\qquad \texttt{defectUnit}=\mathrm{id},
   \]
   with trivial action. The cone is acyclic and \(H_\delta^2=0\), satisfying [Annular.lean:126](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:126) onward independently of the annular comparison.

   Finally, injectivity plus finite-jet surjectivity does not identify an arc group. The inclusion
   \[
   GL_2(k[u])\hookrightarrow
   \{g\in GL_2(k[[u]]):\det g\in k^\times\}
   \]
   is injective and surjective at every finite jet order, but misses nonpolynomial series. With `iwahori := ⊥`, the Weyl condition becomes trivial as well. These satisfy the relevant point-group conditions at [Annular.lean:92](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:92) without providing the claimed Tannakian equivalence.

4. **The pin and prime parameters remain disconnected from the constructions they supposedly control.**

   Lean accepted a function
   ```text
   KnotBarSphere p q → KnotBarSphere p' q'
   ```
   that copies every field unchanged, with no `sorryAx`. The primes do not occur in the field types at [Construction.lean:125](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:125).

   Lean also accepted replacing the pin of a `VacuumSewing` by any other pin on the same bar groups, copying every field unchanged. This introduces no new admission; it inherits the framework’s existing ones. At [Sewing.lean:36](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Sewing.lean:36), the pin is a parameter but no field uses its representation or values. There is not even a supplied identification between the pin’s external words and the sweep words.

   The new constituent fields do not fully repair this: [Construction.lean:79](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:79) supplies arbitrary groups and homomorphisms, without injectivity or an amalgamated-product universal property. Moreover, `MatchedPin.dense` still asserts density of the **whole bar image**, not every constituent as its documentation claims: [MatchedPin.lean:148](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:148).

5. **The ordinary page proof and the earlier polygon estimates still do not produce the assumptions used for detection.**

   The ordinary page theorem is assembled at [Page.lean:168](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:168). But Theorem 13.1 consumes the separate field `thm_11_1_f` at [Page.lean:111](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:111); no localization map transports the ordinary theorem to it.

   Similarly:

   - `layer` and `sewingLayer` have bounds but no reconstruction relationship to the relevant modules: [Polygon.lean:44](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:44), [Polygon.lean:82](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:82).
   - The decisive scalar injection is assumed at [Polygon.lean:146](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:146).
   - Its relationship to torus insertion is assumed at [Polygon.lean:153](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:153).

   Zero layers satisfy every displayed layer estimate. `PageLabel := Empty` trivializes the test-family statements, leaving `lemma_11_2` itself to supply the desired ordinary conclusion. These choices do **not** yield a counterfeit detection setup automatically—the substantial conclusions remain obligations—but they show that proving the advertised intermediate nodes need not advance those obligations.

6. **The new ball-chart repair does not repair the torus caps used by Main.**

   `IsBallChart` now correctly requires local diffeomorphisms: [Surface.lean:126](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Surface.lean:126). However, `TorusCap` still requires only a smooth open embedding: [Module.lean:30](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Module.lean:30).

   Precompose a genuine tubular chart with
   \[
   (\theta_1,\theta_2,u,v)\longmapsto
   (\theta_1,\theta_2,u^3,v).
   \]
   All current conditions survive, but the derivative is singular at \(u=0\). It is not a smooth tubular parametrization supplying the claimed normal framing.

**Are any currently used sorries false?**

I found **no confirmed counterexample** to the revised Main-dependent statements. In particular, I would not repeat the first review’s assertion that the current survival theorem is false.

The important remaining admissions include:

- The bar differential and structural compatibility obligations: [DGCat.lean:277](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/DGCat.lean:277).
- Strict descent and cofiber-pairing injectivity: [RelativeBound.lean:137](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/RelativeBound.lean:137), [RelativeBound.lean:169](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/RelativeBound.lean:169).
- The eight remaining homological lemmas beginning at [Survival.lean:343](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/Survival.lean:343), including sector splitting at [Survival.lean:482](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/Survival.lean:482).
- The entire construction package: [Detection.lean:65](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Detection.lean:65).

The revised relative-bar argument appears mathematically plausible: the positive relative cofiber bounds make the shifted layers nonnegative, preventing higher layers from killing degree-zero classes. The sector hypotheses now encode compatible algebra and module decompositions. This is a reason to attempt their proofs, not a substitute for them.

Axiom probes confirm that recognition and `end_web` have no `sorryAx`; Main still does. Also, “AnnularTheory is unused by Main” needs qualification: downstream detection does not inspect its fields, but `PolygonModule.annular` makes its existence an obligation inside `exists_detectionSetup`.

**My top five remaining risks, in order:**

1. **Constructing the actual closed sphere.** Define the gluings and marked peripheral maps, then derive simple-connectedness and Euler characteristic instead of supplying them.
2. **Identifying the actual invariant.** Connect the new skein quotient and a specified Khovanov lasagna algebra to `G.lasagna`, face categories, caps and ordinary-filling maps.
3. **Constructing genuine pin-dependent localizations.** Eliminate dummy sweeps and prove the torus-class compatibility equations from geometric operations.
4. **Deriving the scalar injection and localized page estimate.** Connect the annular defect, filtrations and localization maps to the modules appearing in Theorem 13.1.
5. **Completing the homological foundation and strict models.** Prove the bar lemmas and construct the sectorwise dg functors with the required commutative diagram; cohomological centrality and derived comparisons alone do not supply those fields automatically.

The endpoint at [Main.lean:39](/home/kim/spc4-work/review-snap/ExoticS4/Main.lean:39) remains the genuine Mathlib statement. An axiom-audited, sorry-free proof of that unchanged endpoint would establish the claimed disproof. The present concern is that the interfaces still conceal most of the construction and do not yet establish that the proof follows these papers’ objects and argument.
tokens used
159,522
**The repairs remove the strongest counterexamples from the first review. I found no demonstrably false statement among the remaining sorries used by Main. However, several interfaces still admit irrelevant constructions, and most of the detection argument remains inside the admitted existence theorem.** “Resolved” in PLAN §4a should mean “the interface counterexample is excluded,” not “the underlying mathematics is proved.”

Reviewed commit `b78403e`. I used `~/spc4-work/astra-skeleton-review.md`, since the named blueprint copy is absent. I also re-elaborated the current Survival–Polygon–Page–Detection–Main assembly in memory against existing dependencies. This was not a fresh build of the entire repository.

**Status of the original twelve items**

| # | Verdict | Evidence |
|---|---|---|
| 1. Rigidity forbids bending | **Fixed at the statement level.** | `rigid` now concerns `ExternalWord`, and quantifies over algebraically closed extensions: [MatchedPin.lean:153](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:153). The old mixed-word bending counterexample no longer refutes it. Actual identification of the constituent groups remains missing. |
| 2. Two-object survival counterexample | **Fixed at the interface level; proof incomplete.** | Object coverage is now supplied at [Page.lean:93](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:93), [Page.lean:102](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:102), and [Survival.lean:455](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/Survival.lean:455). The old inclusion of just object \(a\) fails these hypotheses. `thm_13_1` is assembled at [Page.lean:191](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:191), using admitted homological lemmas. |
| 3. Unprojected strictness | **Fixed at the interface level.** | There are compatible category/module sectors, sectorwise comparisons, and equality of whole dg functors: [Polygon.lean:136](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:136), [Page.lean:119](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:119), [Page.lean:139](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:139). Constructing those strict models remains substantial work. |
| 4. Universal detection existence | **Fixed.** | The statement now existentially bundles one theory and its setup over \(\mathbb C\): [Detection.lean:65](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Detection.lean:65). It no longer promises detection for the zero theory. |
| 5. Actual manifold missing | **Not fixed in the active interface.** | `KnotBarSphere` still takes the manifold, unrelated bar groups, simple-connectedness and Euler characteristic as fields: [Construction.lean:125](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:125). Recognition is now proved, but construction of its input is not. The new open-piece work does not yet connect here. |
| 6. Lasagna/gluing not characterized | **Partially fixed.** | An actual filling quotient now exists at [Skein.lean:107](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Skein.lean:107). Main still uses the independent `LasagnaTheory` interface at [Module.lean:47](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Module.lean:47), with no comparison to that quotient. |
| 7. `finrank = 0` loophole | **Disk theorem fixed; annular loophole remains.** | `hom_finite` was added at [Gl2Disk.lean:81](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Interfaces/Gl2Disk.lean:81), and `end_web` is proved. Off-diagonal zero finranks remain unprotected at [Annular.lean:78](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:78). |
| 8. Empty sweeps/unrelated cone | **Partially fixed.** | There is a distinguished word and normalization, and `leading` concerns the actual operator: [Sweep.lean:58](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Sweep.lean:58). Nevertheless, a universal dummy sweep construction still exists; see below. |
| 9. Empty marking/wrong field | **Partially fixed.** | Genus and incidence conditions exclude empty pants: [MatchedPin.lean:85](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:85). Detection uses \(\mathbb C\). Geometry is missing, and the marking condition has a further vacuity over non-algebraically-closed fields. |
| 10. Disconnected annular data | **Partially fixed.** | Lemma 7.9 now denotes actual rational cohomology: [Annular.lean:118](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:118). The comparison defect remains independent of `Ann`: [Annular.lean:122](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:122). |
| 11. Dependency chain bypassed | **Partially fixed.** | `vert` now composes the stored comparisons: [Sewing.lean:159](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Sewing.lean:159). The scalar injection and final page estimate remain independent assumptions, not consequences of the recorded preceding analysis. |
| 12. Underived tensor over arbitrary rings | **Fixed for the identified statements.** | Both quasi-isomorphism invariance and the bar-shift lemma now require a field: [RelativeBound.lean:124](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/RelativeBound.lean:124). The original \(\mathbb Z/2\) counterexample is excluded. |

**The most concrete remaining problems are these.**

1. **The revised sweep existence theorem still has a completely formal solution.**

   I kernel-checked, without `sorryAx`, a construction of `SweepTheory k F` for **every** `FaceTheory k`:

   ```text
   Word             := Unit
   width            := 0 everywhere
   coeff at n = 0   := 4[id]
   other coeffs     := 0
   leadingRep       := 4·id
   vacValue         := 4·id
   ```

   `leading` is vacuous because its hypothesis is `0 < width g l` at [Sweep.lean:79](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Sweep.lean:79). Consequently, [exists_sweepTheory:94](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Sweep.lean:94) can be discharged without constructing any geometric sweep.

   Even requiring some positive widths would not suffice: for an additional word, assign arbitrary widths, put `[id]` at coefficient `-width`, and take `leadingRep := id`. Its action is invertible on every module. There is no field imposing the advertised bidegree \((2m,-2m)\), geometric intersection number, or sweep identities.

   The operator-action repair is real; the interface still does not characterize sweep operators.

2. **The new marking conditions admit algebraic cuffs through a vacuous eigenvalue quantifier.**

   `NarrowMarking` requires only `[CharZero k]`, and quantifies over eigenvalue ratios **in \(k\)**: [MatchedPin.lean:96](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:96).

   Take \(k=\mathbb R\), \(G=SL_2(\mathbb R)\), \(\rho=\mathrm{id}\), and
   \[
   A=\begin{pmatrix}0&-1\\1&1\end{pmatrix}.
   \]
   Set genus \(2\), all three cuffs equal to \(A\), and let both pants list the three cuff indices. Every cuff index occurs exactly twice.

   The antecedent of `independent` requires
   \[
   r+r^{-1}=(\operatorname{tr}A)^2-2=-1,
   \]
   hence \(r^2+r+1=0\), impossible over \(\mathbb R\). Thus `independent` holds vacuously although every cuff trace is the algebraic number \(1\).

   **This does not invalidate Main, which uses \(\mathbb C\).** It does invalidate the general interface’s advertised implication that its cuffs have transcendental traces. Require ratios in an algebraic closure, or require their existence explicitly.

   Over \(\mathbb C\), the incidence repair still supplies no pants boundary relation or surface map. For example, free generators with algebraically independent diagonal eigenvalues satisfy the independence condition, while their product cannot be the identity required around a pair of pants.

3. **The annular interface still permits false interpretations of its fields.**

   At [Annular.lean:78](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:78), consider a degree-zero category with
   \[
   \operatorname{End}(a)=\operatorname{End}(b)=k,\quad
   \operatorname{Hom}(a,b)=V,\quad
   \operatorname{Hom}(b,a)=0,
   \]
   where \(V\) is infinite-dimensional. Its off-diagonal `finrank` is zero, so it passes the stated orthogonality test despite having nonzero off-diagonal morphisms. The core-generation condition does not prohibit this: mixed-sign core labels can cover these objects. Add finite-dimensionality or actual vanishing.

   The repaired defect action also remains trivializable: choose
   \[
   \texttt{defect}=k,\qquad \texttt{defectUnit}=\mathrm{id},
   \]
   with trivial action. The cone is acyclic and \(H_\delta^2=0\), satisfying [Annular.lean:126](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:126) onward independently of the annular comparison.

   Finally, injectivity plus finite-jet surjectivity does not identify an arc group. The inclusion
   \[
   GL_2(k[u])\hookrightarrow
   \{g\in GL_2(k[[u]]):\det g\in k^\times\}
   \]
   is injective and surjective at every finite jet order, but misses nonpolynomial series. With `iwahori := ⊥`, the Weyl condition becomes trivial as well. These satisfy the relevant point-group conditions at [Annular.lean:92](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Annular.lean:92) without providing the claimed Tannakian equivalence.

4. **The pin and prime parameters remain disconnected from the constructions they supposedly control.**

   Lean accepted a function
   ```text
   KnotBarSphere p q → KnotBarSphere p' q'
   ```
   that copies every field unchanged, with no `sorryAx`. The primes do not occur in the field types at [Construction.lean:125](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:125).

   Lean also accepted replacing the pin of a `VacuumSewing` by any other pin on the same bar groups, copying every field unchanged. This introduces no new admission; it inherits the framework’s existing ones. At [Sewing.lean:36](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Sewing.lean:36), the pin is a parameter but no field uses its representation or values. There is not even a supplied identification between the pin’s external words and the sweep words.

   The new constituent fields do not fully repair this: [Construction.lean:79](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:79) supplies arbitrary groups and homomorphisms, without injectivity or an amalgamated-product universal property. Moreover, `MatchedPin.dense` still asserts density of the **whole bar image**, not every constituent as its documentation claims: [MatchedPin.lean:148](/home/kim/spc4-work/review-snap/ExoticS4/Paper/MatchedPin.lean:148).

5. **The ordinary page proof and the earlier polygon estimates still do not produce the assumptions used for detection.**

   The ordinary page theorem is assembled at [Page.lean:168](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:168). But Theorem 13.1 consumes the separate field `thm_11_1_f` at [Page.lean:111](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:111); no localization map transports the ordinary theorem to it.

   Similarly:

   - `layer` and `sewingLayer` have bounds but no reconstruction relationship to the relevant modules: [Polygon.lean:44](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:44), [Polygon.lean:82](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:82).
   - The decisive scalar injection is assumed at [Polygon.lean:146](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:146).
   - Its relationship to torus insertion is assumed at [Polygon.lean:153](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:153).

   Zero layers satisfy every displayed layer estimate. `PageLabel := Empty` trivializes the test-family statements, leaving `lemma_11_2` itself to supply the desired ordinary conclusion. These choices do **not** yield a counterfeit detection setup automatically—the substantial conclusions remain obligations—but they show that proving the advertised intermediate nodes need not advance those obligations.

6. **The new ball-chart repair does not repair the torus caps used by Main.**

   `IsBallChart` now correctly requires local diffeomorphisms: [Surface.lean:126](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Surface.lean:126). However, `TorusCap` still requires only a smooth open embedding: [Module.lean:30](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Module.lean:30).

   Precompose a genuine tubular chart with
   \[
   (\theta_1,\theta_2,u,v)\longmapsto
   (\theta_1,\theta_2,u^3,v).
   \]
   All current conditions survive, but the derivative is singular at \(u=0\). It is not a smooth tubular parametrization supplying the claimed normal framing.

**Are any currently used sorries false?**

I found **no confirmed counterexample** to the revised Main-dependent statements. In particular, I would not repeat the first review’s assertion that the current survival theorem is false.

The important remaining admissions include:

- The bar differential and structural compatibility obligations: [DGCat.lean:277](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/DGCat.lean:277).
- Strict descent and cofiber-pairing injectivity: [RelativeBound.lean:137](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/RelativeBound.lean:137), [RelativeBound.lean:169](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/RelativeBound.lean:169).
- The eight remaining homological lemmas beginning at [Survival.lean:343](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/Survival.lean:343), including sector splitting at [Survival.lean:482](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Homological/Survival.lean:482).
- The entire construction package: [Detection.lean:65](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Detection.lean:65).

The revised relative-bar argument appears mathematically plausible: the positive relative cofiber bounds make the shifted layers nonnegative, preventing higher layers from killing degree-zero classes. The sector hypotheses now encode compatible algebra and module decompositions. This is a reason to attempt their proofs, not a substitute for them.

Axiom probes confirm that recognition and `end_web` have no `sorryAx`; Main still does. Also, “AnnularTheory is unused by Main” needs qualification: downstream detection does not inspect its fields, but `PolygonModule.annular` makes its existence an obligation inside `exists_detectionSetup`.

**My top five remaining risks, in order:**

1. **Constructing the actual closed sphere.** Define the gluings and marked peripheral maps, then derive simple-connectedness and Euler characteristic instead of supplying them.
2. **Identifying the actual invariant.** Connect the new skein quotient and a specified Khovanov lasagna algebra to `G.lasagna`, face categories, caps and ordinary-filling maps.
3. **Constructing genuine pin-dependent localizations.** Eliminate dummy sweeps and prove the torus-class compatibility equations from geometric operations.
4. **Deriving the scalar injection and localized page estimate.** Connect the annular defect, filtrations and localization maps to the modules appearing in Theorem 13.1.
5. **Completing the homological foundation and strict models.** Prove the bar lemmas and construct the sectorwise dg functors with the required commutative diagram; cohomological centrality and derived comparisons alone do not supply those fields automatically.

The endpoint at [Main.lean:39](/home/kim/spc4-work/review-snap/ExoticS4/Main.lean:39) remains the genuine Mathlib statement. An axiom-audited, sorry-free proof of that unchanged endpoint would establish the claimed disproof. The present concern is that the interfaces still conceal most of the construction and do not yet establish that the proof follows these papers’ objects and argument.

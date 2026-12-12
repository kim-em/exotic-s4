/-
Unified sweep-around nested Reidemeister II and braid-word assembly (Paper F §4; MWW §3.4–3.6,
(3.1), Lemmas 3.10–3.12, Proposition 3.13, Corollary 3.14).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Sign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Comparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Nested
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TransposeSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PairCancel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedR2
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordPeel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepAgreement
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepWord
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepIso
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepSlide
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordMove
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepMove
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BraidSweep

/-!
# Sweep-Around Nested RII & Braid-Word Assembly

Pure-library assembly unifying all fifteen sweep-around nested Reidemeister II, word-peeling,
sweep-agreement, sweep-isomorphism, and braid-word RIII leaf modules (`Paper F §4`,
Morrison–Walker–Wedrich §3.4–3.6, (3.1), Lemmas 3.10–3.12, Proposition 3.13, Corollary 3.14):

1. **R2 Sweep Signs, Comparison & Nested R2 Reduction Package**
   (`R2Sign`, `R2Comparison`, `R2Nested`, `TransposeSign`, `NestedSign`):
   - Complete evaluation and involutivity of `turnbackSign`, dual transposed forms of
     `edgeD_gamma_val` and `inclusion_val`, and exact nonvanishing equivalence between RII
     insertion and removal components.
   - Symmetric front/back placed RII comparisons, non-palindromic vanishing in matched exteriors,
     functoriality and linearity of `Diagram.Match.pullback`, reindexing invariance and iterated
     composition of `signedEntrance` / `signedExit`, and round-trip bigon pullbacks.
   - Full algebraic calculus for `TransposeSign` (identity, symmetry under sign preservation,
     linearity, bilateral unit-sign composition, mirror inversion, and triple nested cancellation)
     bundled in `R2SignNestedPackage`.

2. **Pair Cancellation, Nested R2 Equivalence & Word Peeling Package**
   (`PairCancel`, `NestedR2`, `WordPeel`):
   - Involutivity of `pairSide` and `pairArcs`, explicit support/sign evaluation and mirror
     formulas for `pairCancel`, `besideCancel`, and `Site.cancel`.
   - Quantitative bounds and sign involutivity for `turnbackPairs` and `placedPairs`, bilateral
     hom/inv vanishing equivalence (`nestedCancel_hom_eq_zero_iff_inv`), mirror-side and placed
     palindromic support, and inverted front/back placed nested comparisons.
   - Generalized suffix-splitting equivalences `frontSplit` / `backSplit` with sign-`1` transposed
     inverses, together with `SweepIso` lifts `peelSweepIso` and `splitSweepIso` bridging
     `WordPeel` directly to `SweepIso` and `SweepAgreement` (`PairNestedPeelPackage`).

3. **Sweep Agreement, Sweep Words, Sweep Isomorphisms & Sweep Slides Package**
   (`SweepAgreement`, `SweepWord`, `SweepIso`, `SweepSlide`):
   - Complete `SweepWeight` sign algebra and preadditive/monoidal calculus for `SweepAgreement`
     (`id`, `zero`, `add`, `neg`, `zsmul`, `comp_three`, `below`, `stack`, and equal-degree entry
     comparison).
   - Exact front/back external-degree balance (`wordWeight_balance : front + back = 0`), internal
     zero-weight characterization, categorical/whiskering laws for `SweepMap` including right
     appending `sweepMapAppendRight` and two-sided whiskering `sweepMapWhisker`.
   - Groupoid laws for `SweepIso` and bilateral disjoint-exchange coherence for `letterLeft`,
     `letterRight`, `reindexIso`, `distantIso`, and `exchangeBeside` (`SweepWordIsoSlidePackage`).

4. **Word Moves, Sweep Moves & Braid-Word Sweep Package**
   (`WordMove`, `SweepMove`, `BraidSweep`):
   - Full `SweepLetter.Disjoint` theory, `twoIso` / `threeIso` / `fourIso` coherence, interior
     move lifts (`twoIn`, `threeIn`, `exchangeIn`), and multi-letter word sliding
     (`slideWord` and `slideWordUp`).
   - Exact `pairWeight` degree/sign/duality identities (`pairWeight_flip_count`,
     `pairWeight_balance`, `pairWeight_count_indep_front`, `pairWeight_count_indep_back`),
     `braidIso` / `siteLetterIso` coherence, and interior upright/turned RIII moves.
   - Complete `alternatingSides` / `externalRow` / `braidBefore` / `braidAfter` combinatorics,
     generalized `throughBraidWithSuffix`, braid-concatenation composition, and external-row
     weight balance (`WordMoveBraidSweepPackage`).

5. **Master Nested R2 & Braid-Word Sweep Coherence Assembly**:
   - `nestedR2_to_wordPeel_bridge`, `sweepWord_iso_slide_braid_bridge`,
     `SweepNestedR2BraidWordCertificate`, and `sweepNestedR2BraidWord_full_assembly` unifying all
     fifteen leaf modules into a single end-to-end coherence interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.SweepAround.SweepNestedR2BraidWordAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.SweepAround
open ExoticS4.Gl2.Tangle.Diagram
open ExoticS4.Gl2.Tangle.Vertical
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.ReidemeisterDiagram
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.FoamCat.RII
open ExoticS4.Gl2.Tangle.FoamCat.RII.Parallel
open scoped Web

/-!
### Section 1: R2 Sweep Signs, Comparison & Nested R2 Reduction Package
-/

section R2SignsAndNested

/-! #### 1.1 Bigon RII sign, transpose, and palindromic support (`R2Sign`) -/

section R2SignAlgebra

variable {R : Type*} [CommRing R]

/-- Evaluation of `turnbackSign` at `(false, false)`. -/
theorem turnbackSign_ff : (turnbackSign (R := R) (false, false)) = 1 := by
  simp [turnbackSign]

/-- Evaluation of `turnbackSign` at `(false, true)` (the two turnbacks). -/
theorem turnbackSign_ft : (turnbackSign (R := R) (false, true)) = -1 := by
  simp [turnbackSign]

/-- Evaluation of `turnbackSign` at `(true, false)` (the parallel resolution). -/
theorem turnbackSign_tf : (turnbackSign (R := R) (true, false)) = 1 := by
  simp [turnbackSign]

/-- Evaluation of `turnbackSign` at `(true, true)`. -/
theorem turnbackSign_tt : (turnbackSign (R := R) (true, true)) = 1 := by
  simp [turnbackSign]

/-- `turnbackSign p` squares to `1` at every resolution `p`. -/
theorem turnbackSign_mul_self (p : Bool × Bool) :
    (turnbackSign (R := R) p) * turnbackSign p = 1 := by
  unfold turnbackSign
  split_ifs <;> ring

/-- `turnbackSign p` is always a unit in `R`. -/
theorem isUnit_turnbackSign (p : Bool × Bool) : IsUnit (turnbackSign (R := R) p) :=
  ⟨⟨turnbackSign p, turnbackSign p, turnbackSign_mul_self p, turnbackSign_mul_self p⟩, rfl⟩

/-- Multiplying by `turnbackSign p` twice recovers any element of `R`. -/
theorem turnbackSign_mul_cancel_left (p : Bool × Bool) (x : R) :
    turnbackSign p * (turnbackSign p * x) = x := by
  rw [← mul_assoc, turnbackSign_mul_self, one_mul]

/-- Symmetric inversion of a `turnbackSign`-scaled scalar equation. -/
theorem eq_turnbackSign_mul_iff (p : Bool × Bool) (x y : R) :
    x = turnbackSign p * y ↔ y = turnbackSign p * x := by
  constructor <;> intro h
  · rw [h, turnbackSign_mul_cancel_left]
  · rw [h, turnbackSign_mul_cancel_left]

/-- Exact formula relating `turnbackSign p` to `riiSign` of the indicator bit. -/
theorem turnbackSign_eq_riiSign (p : Bool × Bool) :
    (turnbackSign p : R) =
      riiSign (halfTurnbackCount fun _ : Fin 1 => decide (p = (false, true))) := by
  by_cases h : p = (false, true) <;> simp [turnbackSign, halfTurnbackCount, riiSign, h]

variable {P : Pigments R} {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Transposed form of `edgeD_gamma_val`: the cap-saddle composite into the survivor is minus the
transposed saddle-cup composite out of it. -/
theorem beta_edgeB_val :
    (beta (P := P) (k := k)).val ⬝ edgeB.val =
      -((edgeD (P := P) (k := k)).val ⬝ gamma.val).transpose := by
  rw [edgeD_gamma_val, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

/-- Transposed form of `inclusion_val`: the RII removal matrix is `turnbackSign p` times the
transposed RII insertion matrix. -/
theorem projection_val (p : Bool × Bool) :
    ((projection (P := P) (k := k)).f p ()).val =
      (turnbackSign p : R) • ((inclusion (P := P) (k := k)).f () p).val.transpose := by
  rw [inclusion_val (P := P) (k := k) p, Matrix.transpose_smul, Matrix.transpose_transpose,
    smul_smul, turnbackSign_mul_self, one_smul]

/-- Entrywise comparison of RII insertion and transposed RII removal. -/
theorem inclusion_val_apply (p : Bool × Bool) (σ τ) :
    ((inclusion (P := P) (k := k)).f () p).val σ τ =
      turnbackSign p * ((projection (P := P) (k := k)).f p ()).val τ σ := by
  have h := congrFun₂ (inclusion_val (P := P) (k := k) p) σ τ
  simpa only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] using h

/-- Entrywise comparison of RII removal and transposed RII insertion. -/
theorem projection_val_apply (p : Bool × Bool) (τ σ) :
    ((projection (P := P) (k := k)).f p ()).val τ σ =
      turnbackSign p * ((inclusion (P := P) (k := k)).f () p).val σ τ := by
  have h := congrFun₂ (projection_val (P := P) (k := k) p) τ σ
  simpa only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] using h

/-- The RII insertion component vanishes if and only if the RII removal component vanishes. -/
theorem inclusion_eq_zero_iff_projection (p : Bool × Bool) :
    (inclusion (P := P) (k := k)).f () p = 0 ↔ (projection (P := P) (k := k)).f p () = 0 := by
  constructor <;> intro h
  · refine FoamCat.hom_ext ?_
    rw [projection_val p, h]
    simp
  · refine FoamCat.hom_ext ?_
    rw [inclusion_val p, h]
    simp

/-- Contrapositive of `eq_zero_of_not_palindromic`: any nonzero RII insertion or removal component
lies at a palindromic resolution `p.1 ≠ p.2`. -/
theorem palindromic_of_ne_zero {p : Bool × Bool}
    (h : (inclusion (P := P) (k := k)).f () p ≠ 0 ∨ (projection (P := P) (k := k)).f p () ≠ 0) :
    p.1 ≠ p.2 := fun heq =>
  h.elim (fun hi => hi (eq_zero_of_not_palindromic heq).1)
    (fun hp => hp (eq_zero_of_not_palindromic heq).2)

/-- Every nonzero RII resolution is either `(false, true)` or `(true, false)`. -/
theorem palindromic_cases {p : Bool × Bool} (h : p.1 ≠ p.2) :
    p = (false, true) ∨ p = (true, false) := by
  rcases p with ⟨_ | _, _ | _⟩
  · exact absurd rfl h
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd rfl h

end R2SignAlgebra

/-! #### 1.2 Placed RII comparison, pullback functoriality & consecutive RII moves
(`R2Comparison`, `R2Nested`) -/

section R2ComparisonAndNested

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Inverted form of `placed_removal`: the back removal entry is `turnbackSign` times the front
removal entry at matched arcs. -/
theorem placed_removal_back {D : Type} {H H' : DiagramContext P k Bool D} (h : H.Match H')
    (i : (H.plug (parallelBigon (P := P) (k := k))).complex.X.ι)
    (j : (H.plug r2Strands).complex.X.ι) (σ τ) :
    ((H'.map backBigonEquiv.hom).f
        ((h.plug parallelBigon.mirrorMatch).index i)
        ((h.plug r2Strands.mirrorMatch).index j)).val σ τ =
      turnbackSign (bigonState H i) *
        ((H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f i j).val
          (σ ∘ ((h.plug parallelBigon.mirrorMatch).web i).arc)
          (τ ∘ ((h.plug r2Strands.mirrorMatch).web j).arc) :=
  (eq_turnbackSign_mul_iff (bigonState H i) _ _).mp (placed_removal h i j σ τ)

/-- Inverted form of `placed_insertion`: the back insertion entry is `turnbackSign` times the
front insertion entry at matched arcs. -/
theorem placed_insertion_back {D : Type} {H H' : DiagramContext P k Bool D} (h : H.Match H')
    (i : (H.plug (r2Strands (P := P) (k := k))).complex.X.ι)
    (j : (H.plug parallelBigon).complex.X.ι) (σ τ) :
    ((H'.map backBigonEquiv.inv).f
        ((h.plug r2Strands.mirrorMatch).index i)
        ((h.plug parallelBigon.mirrorMatch).index j)).val σ τ =
      turnbackSign (bigonState H j) *
        ((H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f i j).val
          (σ ∘ ((h.plug r2Strands.mirrorMatch).web i).arc)
          (τ ∘ ((h.plug parallelBigon.mirrorMatch).web j).arc) :=
  (eq_turnbackSign_mul_iff (bigonState H j) _ _).mp (placed_insertion h i j σ τ)

/-- In any matched exteriors, a placed RII removal vanishes on both front and back whenever the
bigon resolution is not palindromic. -/
theorem placed_removal_eq_zero_of_not_palindromic {D : Type} {H H' : DiagramContext P k Bool D}
    (h : H.Match H') (i : (H.plug (parallelBigon (P := P) (k := k))).complex.X.ι)
    (j : (H.plug r2Strands).complex.X.ι) (hp : (bigonState H i).1 = (bigonState H i).2) :
    (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f i j = 0 ∧
      (H'.map backBigonEquiv.hom).f
        ((h.plug parallelBigon.mirrorMatch).index i)
        ((h.plug r2Strands.mirrorMatch).index j) = 0 := by
  have hfront : (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands)
      bigonEquiv.hom).f i j = 0 := by
    by_contra hne
    have hloc := H.map_local_ne_zero (bigonEquiv (P := P) (k := k)).hom i j hne
    exact hloc (eq_zero_of_not_palindromic hp).2
  refine ⟨hfront, FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)⟩
  rw [placed_removal_back h i j σ τ, hfront]
  simp

/-- In any matched exteriors, a placed RII insertion vanishes on both front and back whenever the
bigon resolution is not palindromic. -/
theorem placed_insertion_eq_zero_of_not_palindromic {D : Type} {H H' : DiagramContext P k Bool D}
    (h : H.Match H') (i : (H.plug (r2Strands (P := P) (k := k))).complex.X.ι)
    (j : (H.plug parallelBigon).complex.X.ι) (hp : (bigonState H j).1 = (bigonState H j).2) :
    (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f i j = 0 ∧
      (H'.map backBigonEquiv.inv).f
        ((h.plug r2Strands.mirrorMatch).index i)
        ((h.plug parallelBigon.mirrorMatch).index j) = 0 := by
  have hfront : (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon)
      bigonEquiv.inv).f i j = 0 := by
    by_contra hne
    have hloc := H.map_local_ne_zero (bigonEquiv (P := P) (k := k)).inv i j hne
    exact hloc (eq_zero_of_not_palindromic hp).1
  refine ⟨hfront, FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)⟩
  rw [placed_insertion_back h i j σ τ, hfront]
  simp

/-- The pullback of the zero morphism along matched diagrams is zero. -/
theorem pullback_zero {C : Type} {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y') :
    m.pullback l (0 : X'.complex.X ⟶ Y'.complex.X) = 0 := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  rfl

/-- The pullback along matched diagrams preserves addition. -/
theorem pullback_add {C : Type} {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (f g : X'.complex.X ⟶ Y'.complex.X) :
    m.pullback l (f + g) = m.pullback l f + m.pullback l g := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  rfl

/-- The pullback along matched diagrams preserves negation. -/
theorem pullback_neg {C : Type} {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (f : X'.complex.X ⟶ Y'.complex.X) :
    m.pullback l (-f) = -m.pullback l f := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  rfl

/-- The pullback along matched diagrams preserves integer scalar multiplication. -/
theorem pullback_zsmul {C : Type} {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (n : ℤ) (f : X'.complex.X ⟶ Y'.complex.X) :
    m.pullback l (n • f) = n • m.pullback l f := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  change (n • (f (m.index i) (l.index j)).val) _ _ =
    n • (f (m.index i) (l.index j)).val _ _
  simp

/-- The pullback of the identity along a single diagram match is the identity. -/
theorem pullback_id {C : Type} {X X' : Diagram P k C} (m : X.Match X') :
    m.pullback m (𝟙 X'.complex.X) = 𝟙 (webs X) :=
  (SameEntries.id m).trans (FoamCat.forgetDegree.mapMat_.map_id X.complex.X)

/-- Threefold composition law for `Diagram.Match.pullback`. -/
theorem pullback_comp_three {C : Type} {W W' X X' Y Y' Z Z' : Diagram P k C}
    (m : W.Match W') (l : X.Match X') (q : Y.Match Y') (r : Z.Match Z')
    (f : W'.complex.X ⟶ X'.complex.X) (g : X'.complex.X ⟶ Y'.complex.X)
    (h : Y'.complex.X ⟶ Z'.complex.X) :
    m.pullback l f ≫ l.pullback q g ≫ q.pullback r h = m.pullback r (f ≫ g ≫ h) := by
  rw [l.pullback_comp q r g h, m.pullback_comp l r f (g ≫ h)]

/-- `signedEntrance` with empty `Fin 0` state equals the original morphism. -/
theorem signedEntrance_finZero {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    (a : V ⟶ M) (s : M.ι → Fin 0 → Bool) :
    signedEntrance a s = a := by
  funext i j
  simp [signedEntrance, halfTurnbackCount, riiSign]

/-- `signedExit` with empty `Fin 0` state equals the original morphism. -/
theorem signedExit_finZero {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    (a : V ⟶ M) (s : V.ι → Fin 0 → Bool) :
    signedExit a s = a := by
  funext i j
  simp [signedExit, halfTurnbackCount, riiSign]

/-- `signedEntrance` is invariant under permuting the `Fin m` indices of the half-state. -/
theorem signedEntrance_reindex {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    {m m' : ℕ} (e : Fin m' ≃ Fin m) (a : V ⟶ M) (s : M.ι → Fin m → Bool) :
    signedEntrance a (fun i k => s i (e k)) = signedEntrance a s := by
  funext i j
  simp only [signedEntrance, halfTurnbackCount]
  congr 2
  exact Equiv.sum_comp e (fun k => (s j k).toNat)

/-- `signedExit` is invariant under permuting the `Fin m` indices of the half-state. -/
theorem signedExit_reindex {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    {m m' : ℕ} (e : Fin m' ≃ Fin m) (a : V ⟶ M) (s : V.ι → Fin m → Bool) :
    signedExit a (fun i k => s i (e k)) = signedExit a s := by
  funext i j
  simp only [signedExit, halfTurnbackCount]
  congr 2
  exact Equiv.sum_comp e (fun k => (s i k).toNat)

/-- `signedEntrance` vanishes on the zero morphism. -/
theorem signedEntrance_zero {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    {m : ℕ} (s : M.ι → Fin m → Bool) :
    signedEntrance (0 : V ⟶ M) s = 0 := by
  funext i j
  change (riiSign (halfTurnbackCount (s j)) : ℤ) • (0 : V.X i ⟶ M.X j) = 0
  exact smul_zero _

/-- `signedExit` vanishes on the zero morphism. -/
theorem signedExit_zero {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    {m : ℕ} (s : V.ι → Fin m → Bool) :
    signedExit (0 : V ⟶ M) s = 0 := by
  funext i j
  change (riiSign (halfTurnbackCount (s i)) : ℤ) • (0 : V.X i ⟶ M.X j) = 0
  exact smul_zero _

/-- `signedEntrance` distributes over addition of morphisms. -/
theorem signedEntrance_add {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    {m : ℕ} (a b : V ⟶ M) (s : M.ι → Fin m → Bool) :
    signedEntrance (a + b) s = signedEntrance a s + signedEntrance b s := by
  funext i j
  simp [signedEntrance, smul_add]

/-- `signedExit` distributes over addition of morphisms. -/
theorem signedExit_add {A : Type*} [Category A] [Preadditive A] {V M : Mat_ A}
    {m : ℕ} (a b : V ⟶ M) (s : V.ι → Fin m → Bool) :
    signedExit (a + b) s = signedExit a s + signedExit b s := by
  funext i j
  simp [signedExit, smul_add]

/-- Three consecutive RII insertions multiply all three half-state signs. -/
theorem signedEntrance_comp_three {A : Type*} [Category A] [Preadditive A] {V M N K : Mat_ A}
    {m n l : ℕ} (a : V ⟶ M) (b : M ⟶ N) (c : N ⟶ K)
    (s : M.ι → Fin m → Bool) (t : N.ι → Fin m → Bool) (t' : K.ι → Fin m → Bool)
    (u : N.ι → Fin n → Bool) (u' : K.ι → Fin n → Bool) (v : K.ι → Fin l → Bool)
    (h₁ : Preserves s t b) (h₂ : Preserves t t' c) (h₃ : Preserves u u' c) :
    (signedEntrance a s ≫ signedEntrance b u) ≫ signedEntrance c v =
      signedEntrance ((a ≫ b) ≫ c)
        (fun i => Fin.append (Fin.append (t' i) (u' i)) (v i)) := by
  rw [signedEntrance_comp a b s t u h₁]
  refine signedEntrance_comp (a ≫ b) c (fun i => Fin.append (t i) (u i))
    (fun i => Fin.append (t' i) (u' i)) v ?_
  intro i j hij
  dsimp only
  rw [h₂ i j hij, h₃ i j hij]

/-- Three consecutive RII removals multiply all three half-state signs. -/
theorem signedExit_comp_three {A : Type*} [Category A] [Preadditive A] {V M N K : Mat_ A}
    {m n l : ℕ} (a : V ⟶ M) (b : M ⟶ N) (c : N ⟶ K)
    (s : V.ι → Fin m → Bool) (t : V.ι → Fin n → Bool) (t' : M.ι → Fin n → Bool)
    (u : V.ι → Fin l → Bool) (u' : M.ι → Fin l → Bool) (u'' : N.ι → Fin l → Bool)
    (h₁ : Preserves t t' a) (h₂ : Preserves u u' a) (h₃ : Preserves u' u'' b) :
    (signedExit a s ≫ signedExit b t') ≫ signedExit c u'' =
      signedExit ((a ≫ b) ≫ c)
        (fun i => Fin.append (Fin.append (s i) (t i)) (u i)) := by
  rw [signedExit_comp a b s t t' h₁]
  exact signedExit_comp (a ≫ b) c (fun i => Fin.append (s i) (t i)) u u'' (h₂.comp h₃)

/-- Round-trip cancellation of a signed entrance followed by a signed exit with the same state:
since `riiSign κ * riiSign κ = 1`, the intermediate bigon signs cancel identically. -/
theorem signedEntrance_comp_signedExit {A : Type*} [Category A] [Preadditive A]
    {V M N : Mat_ A} {m : ℕ} (a : V ⟶ M) (b : M ⟶ N) (s : M.ι → Fin m → Bool) :
    signedEntrance a s ≫ signedExit b s = a ≫ b := by
  funext i l
  simp only [signedEntrance, signedExit, Mat_.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, riiSign_sq, one_smul]

/-- For one placed bigon in matched exteriors `h : H.Match H'`, the pullback of the back round-trip
`backBigonEquiv.inv ≫ backBigonEquiv.hom` equals the front round-trip
`bigonEquiv.inv ≫ bigonEquiv.hom` on the underlying web matrices. -/
theorem back_insertion_comp_removal {D : Type} {H H' : DiagramContext P k Bool D} (h : H.Match H') :
    (h.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback
        (h.plug (r2Strands (P := P) (k := k)).mirrorMatch)
        ((H'.map backBigonEquiv.inv).f ≫ (H'.map backBigonEquiv.hom).f) =
      FoamCat.forgetDegree.mapMat_.map
        ((H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f ≫
          (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f) := by
  rw [← (h.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback_comp
    (h.plug (parallelBigon (P := P) (k := k)).mirrorMatch)
    (h.plug (r2Strands (P := P) (k := k)).mirrorMatch),
    back_insertion h, back_removal h, signedEntrance_comp_signedExit,
    FoamCat.forgetDegree.mapMat_.map_comp]

/-- Exact evaluation of `halfTurnbackCount (bigonHalf H i)` as `0` or `1`. -/
theorem halfTurnbackCount_bigonHalf {D : Type} (H : DiagramContext P k Bool D)
    (i : (FoamCat.forgetDegree.mapMat_.obj
      (H.plug (parallelBigon (P := P) (k := k))).complex.X).ι) :
    halfTurnbackCount (bigonHalf H i) = if bigonState H i = (false, true) then 1 else 0 := by
  by_cases hp : bigonState H i = (false, true) <;> simp [halfTurnbackCount, bigonHalf, hp]

/-- The `riiSign` of `bigonHalf H i` coincides with `turnbackSign (bigonState H i)` in `R`. -/
theorem riiSign_bigonHalf_eq_turnbackSign {D : Type} (H : DiagramContext P k Bool D)
    (i : (FoamCat.forgetDegree.mapMat_.obj
      (H.plug (parallelBigon (P := P) (k := k))).complex.X).ι) :
    (riiSign (R := R) (halfTurnbackCount (bigonHalf H i))) = turnbackSign (bigonState H i) := by
  rw [halfTurnbackCount_bigonHalf]
  by_cases hp : bigonState H i = (false, true) <;> simp [turnbackSign, riiSign, hp]

end R2ComparisonAndNested

/-! #### 1.3 `TransposeSign` algebraic calculus & nested sign cancellation
(`TransposeSign`, `NestedSign`) -/

section TransposeSignCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- The identity morphism is its own transpose with sign `1`. -/
theorem transposeSign_id (X : Mat_ (FoamCat P k C)) :
    TransposeSign (𝟙 X : X ⟶ X) (𝟙 X) (fun _ => (1 : R)) := fun i j σ τ =>
  (TransposeSign.id_val X i j σ τ).trans (one_mul _).symm

/-- The zero morphism satisfies `TransposeSign` for any sign function. -/
theorem transposeSign_zero {M N : Mat_ (FoamCat P k C)} (s : M.ι → R) :
    TransposeSign (0 : M ⟶ N) (0 : N ⟶ M) s := fun _ _ _ _ =>
  (mul_zero _).symm

/-- `TransposeSign` is closed under addition with the same sign function. -/
theorem transposeSign_add {M N : Mat_ (FoamCat P k C)} {f₁ f₂ : M ⟶ N} {g₁ g₂ : N ⟶ M}
    {s : M.ι → R} (h₁ : TransposeSign f₁ g₁ s) (h₂ : TransposeSign f₂ g₂ s) :
    TransposeSign (f₁ + f₂) (g₁ + g₂) s := fun i j σ τ => by
  change (g₁ j i).val τ σ + (g₂ j i).val τ σ = s i * ((f₁ i j).val σ τ + (f₂ i j).val σ τ)
  rw [h₁ i j σ τ, h₂ i j σ τ, mul_add]

/-- Negating both morphisms preserves `TransposeSign` with the same sign function. -/
theorem transposeSign_neg {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M} {s : M.ι → R}
    (h : TransposeSign f g s) : TransposeSign (-f) (-g) s := fun i j σ τ => by
  change -(g j i).val τ σ = s i * -(f i j).val σ τ
  rw [h i j σ τ, mul_neg]

/-- Negating only the transposed partner negates the sign function. -/
theorem transposeSign_neg_right {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M} {s : M.ι → R}
    (h : TransposeSign f g s) : TransposeSign f (-g) (fun i => -s i) := fun i j σ τ => by
  change -(g j i).val τ σ = -s i * (f i j).val σ τ
  rw [h i j σ τ, neg_mul]

/-- Scaling both morphisms by an integer `n` preserves `TransposeSign`. -/
theorem transposeSign_zsmul {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M} {s : M.ι → R}
    (n : ℤ) (h : TransposeSign f g s) : TransposeSign (n • f) (n • g) s := fun i j σ τ => by
  change (n • (g j i).val) τ σ = s i * (n • (f i j).val) σ τ
  simp only [Matrix.smul_apply, zsmul_eq_mul, h i j σ τ]
  ring

/-- Symmetry of `TransposeSign` when the sign is involutive and preserved by `f`. -/
theorem transposeSign_symm_of_preserves {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M}
    {s : M.ι → R} {t : N.ι → R} (h : TransposeSign f g s) (hsq : ∀ i, s i * s i = 1)
    (hp : Preserves s t f) : TransposeSign g f t := fun j i τ σ => by
  by_cases hz : f i j = 0
  · have h₀ : (f i j).val σ τ = 0 := congrArg (fun a => a.val σ τ) hz
    rw [h i j σ τ, h₀, mul_zero, mul_zero]
  · rw [h i j σ τ, ← hp i j hz, ← mul_assoc, hsq i, one_mul]

/-- Symmetry of `TransposeSign` for constant sign `1`. -/
theorem transposeSign_symm_one {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M}
    (h : TransposeSign f g (fun _ => (1 : R))) : TransposeSign g f (fun _ => 1) :=
  transposeSign_symm_of_preserves h (fun _ => one_mul 1) (fun _ _ _ => rfl)

/-- Composing a sign-`1` `TransposeSign` on the left preserves the right sign function. -/
theorem transposeSign_comp_one_left {M N K : Mat_ (FoamCat P k C)} {f : M ⟶ N} {f' : N ⟶ M}
    {g : N ⟶ K} {g' : K ⟶ N} {t : M.ι → R} {u : N.ι → R}
    (hf : TransposeSign f f' (fun _ => 1)) (hg : TransposeSign g g' u) (hp : Preserves t u f) :
    TransposeSign (f ≫ g) (g' ≫ f') t :=
  (hf.comp hg hp).congr fun _ => one_mul _

/-- Composing a sign-`1` `TransposeSign` on the right preserves the left sign function. -/
theorem transposeSign_comp_one_right {M N K : Mat_ (FoamCat P k C)} {f : M ⟶ N} {f' : N ⟶ M}
    {g : N ⟶ K} {g' : K ⟶ N} {s : M.ι → R}
    (hf : TransposeSign f f' s) (hg : TransposeSign g g' (fun _ => 1)) :
    TransposeSign (f ≫ g) (g' ≫ f') s :=
  (hf.comp hg (t := fun _ => 1) (fun _ _ _ => rfl)).congr fun _ => mul_one _

/-- If `TransposeSign f g s` holds with involutive signs `s i * s i = 1`, then `f i j = 0` if and
only if `g j i = 0`. -/
theorem transposeSign_eq_zero_iff {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M}
    {s : M.ι → R} (h : TransposeSign f g s) (hsq : ∀ i, s i * s i = 1) (i : M.ι) (j : N.ι) :
    f i j = 0 ↔ g j i = 0 := by
  constructor <;> intro hz
  · refine FoamCat.hom_ext (funext fun τ => funext fun σ => ?_)
    rw [h i j σ τ, hz]
    exact mul_zero _
  · refine FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)
    have hg : (g j i).val τ σ = 0 := congrArg (fun a => a.val τ σ) hz
    have hmul : s i * (g j i).val τ σ = (f i j).val σ τ := by
      rw [h i j σ τ, ← mul_assoc, hsq i, one_mul]
    rw [← hmul, hg, mul_zero]
    rfl

/-- Mirror inverse comparison: for any `Cx.HEquiv` with involutive `TransposeSign` `s`, the inverse
of `mirrorEquiv e` matches `e.inv` with the exact same sign `s i`. -/
theorem transposeSign_mirror_inv {X Y : Diagram P k C} {e : Cx.HEquiv X.complex Y.complex}
    {s : X.complex.X.ι → R} (h : TransposeSign e.hom.f e.inv.f s) (hsq : ∀ i, s i * s i = 1)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) (σ τ) :
    ((mirrorEquiv e).inv.f (Y.mirrorMatch.index j) (X.mirrorMatch.index i)).val τ σ =
      s i * (e.inv.f j i).val (τ ∘ (Y.mirrorMatch.web j).arc) (σ ∘ (X.mirrorMatch.web i).arc) := by
  have hs : (mirrorEquiv e.symm).hom = (mirrorEquiv e).inv := (Category.assoc _ _ _).symm
  have hm := mirrorEquiv_match e.symm j i τ σ
  rw [hs] at hm
  refine hm.trans ?_
  rw [h i j, ← mul_assoc, hsq i, one_mul]
  rfl

/-- Placed mirror comparison for any `Cx.HEquiv` with involutive `TransposeSign`, extending
`TransposeSign.mirror` to arbitrary matched exteriors `h : H.Match H'`. -/
theorem transposeSign_placed_mirror_hom {B : Type} {X Y : Diagram P k C}
    {e : Cx.HEquiv X.complex Y.complex} {s : X.complex.X.ι → R}
    (hs : TransposeSign e.hom.f e.inv.f s) (hsq : ∀ i, s i * s i = 1)
    {H H' : DiagramContext P k C B} (h : H.Match H')
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι) (σ τ) :
    ((H.map e.hom).f i j).val (σ ∘ ((h.plug X.mirrorMatch).web i).arc)
        (τ ∘ ((h.plug Y.mirrorMatch).web j).arc) =
      s (H.localState X i) * ((H'.map (mirrorEquiv e).hom).f
        ((h.plug X.mirrorMatch).index i) ((h.plug Y.mirrorMatch).index j)).val σ τ :=
  h.map_entry _ _ _ _ _ i j (fun σ τ => by
    rw [hs.mirror _ _ σ τ, ← mul_assoc, hsq _, one_mul]) σ τ

/-- Placed mirror inverse comparison for any `Cx.HEquiv` with involutive `TransposeSign` in
matched exteriors `h : H.Match H'`. -/
theorem transposeSign_placed_mirror_inv {B : Type} {X Y : Diagram P k C}
    {e : Cx.HEquiv X.complex Y.complex} {s : X.complex.X.ι → R}
    (hs : TransposeSign e.hom.f e.inv.f s) (hsq : ∀ i, s i * s i = 1)
    {H H' : DiagramContext P k C B} (h : H.Match H')
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι) (σ τ) :
    ((H.map e.inv).f j i).val (τ ∘ ((h.plug Y.mirrorMatch).web j).arc)
        (σ ∘ ((h.plug X.mirrorMatch).web i).arc) =
      s (H.localState X i) * ((H'.map (mirrorEquiv e).inv).f
        ((h.plug Y.mirrorMatch).index j) ((h.plug X.mirrorMatch).index i)).val τ σ :=
  h.map_entry _ _ _ _ _ j i (fun τ σ => by
    rw [transposeSign_mirror_inv hs hsq _ _ σ τ, ← mul_assoc, hsq _, one_mul]) τ σ

/-- Reversing `preserves_recut`: if `s i = t (r.vertex i)`, then `r.matrix` preserves `s` to `t`
and `r.inverse` preserves `t` to `s`. -/
theorem preserves_recut_both {S : Type*} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L)
    {s : K.X.ι → S} {t : L.X.ι → S} (h : ∀ i, s i = t (r.vertex i)) :
    Preserves s t r.matrix ∧ Preserves t s r.inverse :=
  ⟨preserves_recut r h, preserves_recut_inverse r h⟩

/-- Threefold nested cancellation multiplies all three sign functions (`NestedSign`). -/
theorem transposeSign_cancel_three [Fintype C] [DecidableEq C] (s : C → Bool)
    {D₁ E₁ D₂ E₂ D₃ E₃ : Diagram P k C}
    {u₁ : Cx.HEquiv (stack s D₁ E₁).complex (strandsDiagram (P := P) (k := k)).complex}
    {u₂ : Cx.HEquiv (stack s D₂ E₂).complex (strandsDiagram (P := P) (k := k)).complex}
    {u₃ : Cx.HEquiv (stack s D₃ E₃).complex (strandsDiagram (P := P) (k := k)).complex}
    {a₁ : D₁.complex.X.ι × E₁.complex.X.ι → R}
    {a₂ : D₂.complex.X.ι × E₂.complex.X.ι → R}
    {a₃ : D₃.complex.X.ι × E₃.complex.X.ι → R}
    (h₁ : TransposeSign u₁.hom.f u₁.inv.f a₁)
    (h₂ : TransposeSign u₂.hom.f u₂.inv.f a₂)
    (h₃ : TransposeSign u₃.hom.f u₃.inv.f a₃) :
    TransposeSign
      (StackInverse.cancel s u₁ (StackInverse.cancel s u₂ u₃)).hom.f
      (StackInverse.cancel s u₁ (StackInverse.cancel s u₂ u₃)).inv.f
      (fun i : (D₁.complex.X.ι × D₂.complex.X.ι × D₃.complex.X.ι) ×
          (E₃.complex.X.ι × E₂.complex.X.ι) × E₁.complex.X.ι =>
        a₃ (i.1.2.2, i.2.1.1) * a₂ (i.1.2.1, i.2.1.2) * a₁ (i.1.1, i.2.2)) :=
  TransposeSign.cancel s h₁ (TransposeSign.cancel s h₂ h₃)

/-- Threefold nested cancellation conjoins all three support predicates (`NestedSign`). -/
theorem preserves_cancel_three [Fintype C] [DecidableEq C] (s : C → Bool)
    {D₁ E₁ D₂ E₂ D₃ E₃ : Diagram P k C}
    {u₁ : Cx.HEquiv (stack s D₁ E₁).complex (strandsDiagram (P := P) (k := k)).complex}
    {u₂ : Cx.HEquiv (stack s D₂ E₂).complex (strandsDiagram (P := P) (k := k)).complex}
    {u₃ : Cx.HEquiv (stack s D₃ E₃).complex (strandsDiagram (P := P) (k := k)).complex}
    {p₁ : D₁.complex.X.ι × E₁.complex.X.ι → Prop}
    {p₂ : D₂.complex.X.ι × E₂.complex.X.ι → Prop}
    {p₃ : D₃.complex.X.ι × E₃.complex.X.ι → Prop}
    (h₁ : Preserves p₁ (fun _ => True) u₁.hom.f)
    (h₂ : Preserves p₂ (fun _ => True) u₂.hom.f)
    (h₃ : Preserves p₃ (fun _ => True) u₃.hom.f) :
    Preserves
      (fun i : (D₁.complex.X.ι × D₂.complex.X.ι × D₃.complex.X.ι) ×
          (E₃.complex.X.ι × E₂.complex.X.ι) × E₁.complex.X.ι =>
        (p₃ (i.1.2.2, i.2.1.1) ∧ p₂ (i.1.2.1, i.2.1.2)) ∧ p₁ (i.1.1, i.2.2))
      (fun _ => True)
      (StackInverse.cancel s u₁ (StackInverse.cancel s u₂ u₃)).hom.f :=
  preserves_cancel s h₁ (preserves_cancel s h₂ h₃)

/-- **Section 1 Bundled Package (`R2SignNestedPackage`)**:
Unifies `R2Sign`, `R2Comparison`, `R2Nested`, `TransposeSign`, and `NestedSign` for any pair of
matched exteriors `h : H.Match H'` surrounding a parallel bigon. -/
structure R2SignNestedPackage {D : Type} (H H' : DiagramContext P k Bool D) (h : H.Match H') where
  /-- The placed front bigon homotopy equivalence. -/
  frontEquiv : Cx.HEquiv (H.plug (parallelBigon (P := P) (k := k))).complex
    (H.plug r2Strands).complex
  /-- The placed back bigon homotopy equivalence. -/
  backEquiv : Cx.HEquiv (H'.plug (parallelBigon (P := P) (k := k)).mirror).complex
    (H'.plug r2Strands.mirror).complex
  /-- Exact `edgeD_gamma_val` saddle/cup transpose law. -/
  edgeD_gamma : (edgeD (P := P) (k := k)).val ⬝ gamma.val =
    -((beta (P := P) (k := k)).val ⬝ edgeB.val).transpose
  /-- RII insertion is `turnbackSign`-scaled transposed removal. -/
  bigon_transpose : TransposeSign (bigonEquiv (P := P) (k := k)).hom.f bigonEquiv.inv.f
    turnbackSign
  /-- Nonvanishing equivalence between RII insertion and removal. -/
  inclusion_iff_projection : ∀ p : Bool × Bool,
    (inclusion (P := P) (k := k)).f () p = 0 ↔ (projection (P := P) (k := k)).f p () = 0
  /-- Front/back placed RII removal comparison in `(H, H')`. -/
  removal_match : ∀ (i : (H.plug (parallelBigon (P := P) (k := k))).complex.X.ι)
      (j : (H.plug r2Strands).complex.X.ι) σ τ,
    ((H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f i j).val
        (σ ∘ ((h.plug parallelBigon.mirrorMatch).web i).arc)
        (τ ∘ ((h.plug r2Strands.mirrorMatch).web j).arc) =
      turnbackSign (bigonState H i) * ((H'.map backBigonEquiv.hom).f
        ((h.plug parallelBigon.mirrorMatch).index i)
        ((h.plug r2Strands.mirrorMatch).index j)).val σ τ
  /-- Front/back placed RII insertion comparison in `(H, H')`. -/
  insertion_match : ∀ (i : (H.plug (r2Strands (P := P) (k := k))).complex.X.ι)
      (j : (H.plug parallelBigon).complex.X.ι) σ τ,
    ((H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f i j).val
        (σ ∘ ((h.plug r2Strands.mirrorMatch).web i).arc)
        (τ ∘ ((h.plug parallelBigon.mirrorMatch).web j).arc) =
      turnbackSign (bigonState H j) * ((H'.map backBigonEquiv.inv).f
        ((h.plug r2Strands.mirrorMatch).index i)
        ((h.plug parallelBigon.mirrorMatch).index j)).val σ τ
  /-- Back bigon insertion pullback equals `signedEntrance` of front insertion. -/
  back_entrance :
    (h.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback
        (h.plug parallelBigon.mirrorMatch) (H'.map backBigonEquiv.inv).f =
      signedEntrance (FoamCat.forgetDegree.mapMat_.map
        (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f)
        (bigonHalf H)
  /-- Back bigon removal pullback equals `signedExit` of front removal. -/
  back_exit :
    (h.plug (parallelBigon (P := P) (k := k)).mirrorMatch).pullback
        (h.plug r2Strands.mirrorMatch) (H'.map backBigonEquiv.hom).f =
      signedExit (FoamCat.forgetDegree.mapMat_.map
        (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f)
        (bigonHalf H)
  /-- Round-trip bigon insertion-then-removal pullback agrees identically with front. -/
  roundtrip :
    (h.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback
        (h.plug (r2Strands (P := P) (k := k)).mirrorMatch)
        ((H'.map backBigonEquiv.inv).f ≫ (H'.map backBigonEquiv.hom).f) =
      FoamCat.forgetDegree.mapMat_.map
        ((H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f ≫
          (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f)
  /-- Placed `TransposeSign` of the bigon equivalence in exterior `H`. -/
  placed_transpose :
    TransposeSign
      (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f
      (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f
      (fun i => turnbackSign (bigonState H i))

/-- Canonical constructor for `R2SignNestedPackage` from matched exteriors `h : H.Match H'`. -/
def r2SignNestedPackage {D : Type} {H H' : DiagramContext P k Bool D} (h : H.Match H') :
    R2SignNestedPackage (P := P) (k := k) H H' h where
  frontEquiv := H.mapHEquiv (X := parallelBigon) (Y := r2Strands) bigonEquiv
  backEquiv := H'.mapHEquiv (X := parallelBigon.mirror) (Y := r2Strands.mirror) backBigonEquiv
  edgeD_gamma := edgeD_gamma_val
  bigon_transpose := TransposeSign.bigon
  inclusion_iff_projection := inclusion_eq_zero_iff_projection
  removal_match := placed_removal h
  insertion_match := placed_insertion h
  back_entrance := back_insertion h
  back_exit := back_removal h
  roundtrip := back_insertion_comp_removal h
  placed_transpose := (TransposeSign.bigon (P := P) (k := k)).map H

end TransposeSignCalculus

end R2SignsAndNested

/-!
### Section 2: Pair Cancellation, Nested R2 Equivalence & Word Peeling Package
-/

section PairNestedAndPeel

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-! #### 2.1 Pair cancellation and site-level RII moves (`PairCancel`) -/

section PairCancelBridge

/-- `pairSide` is an involution on `Bool`. -/
theorem pairSide_pairSide (b : Bool) : pairSide (pairSide b) = b := by
  cases b <;> rfl

/-- `pairArcs` is an involutive equivalence on `Bool ⊕ Bool`. -/
theorem pairArcs_pairArcs (x : Bool ⊕ Bool) : pairArcs (pairArcs x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

/-- `pairArcs.symm` equals `pairArcs`. -/
theorem pairArcs_symm_eq : pairArcs.symm = pairArcs :=
  Equiv.ext fun x => (Equiv.symm_apply_eq _).mpr (pairArcs_pairArcs x).symm

/-- Explicit evaluation of `pairCancel`'s sign at `(false, true)` (`-1`) and `(true, false)` (`1`).
-/
theorem pairCancel_sign_eval (a b : Bool) :
    turnbackSign (R := R) (pairState (P := P) (k := k) (a, b)) =
      if (a, b) = (false, true) then -1 else 1 := by
  rw [pairState_eq]
  rfl

/-- Both directions of `pairCancel` vanish identically on non-palindromic resolutions `a = b`. -/
theorem pairCancel_vanish_of_eq {a b : Bool} (h : a = b) (j : Unit) :
    (pairCancel (P := P) (k := k)).hom.f (a, b) j = 0 ∧
      (pairCancel (P := P) (k := k)).inv.f j (a, b) = 0 := by
  have hhom : (pairCancel (P := P) (k := k)).hom.f (a, b) j = 0 := by
    by_contra hne
    have hp := of_eq_true (pairCancel_support (P := P) (k := k) (a, b) j hne)
    dsimp only at hp
    rw [pairState_eq] at hp
    exact hp h
  refine ⟨hhom, (transposeSign_eq_zero_iff (pairCancel_sign (P := P) (k := k))
    (fun _ => turnbackSign_mul_self _) (a, b) j).mp hhom⟩

/-- Exact nonvanishing equivalence between `pairCancel.hom` and `pairCancel.inv`. -/
theorem pairCancel_hom_eq_zero_iff_inv (i : Bool × Bool) (j : Unit) :
    (pairCancel (P := P) (k := k)).hom.f i j = 0 ↔
      (pairCancel (P := P) (k := k)).inv.f j i = 0 :=
  transposeSign_eq_zero_iff (pairCancel_sign (P := P) (k := k))
    (fun _ => turnbackSign_mul_self _) i j

/-- Mirror removal comparison for `pairCancel` (`PairCancel` × `TransposeSign`). -/
theorem pairCancel_mirror_removal
    (i : (stack pairSide (twoCrossing (P := P) (k := k) true) (twoCrossing false)).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := Bool)).complex.X.ι) (σ τ) :
    ((mirrorEquiv (pairCancel (P := P) (k := k))).hom.f
        ((stack pairSide (twoCrossing true) (twoCrossing false)).mirrorMatch.index i)
        (strandsDiagram.mirrorMatch.index j)).val σ τ =
      turnbackSign (pairState (P := P) (k := k) i) *
        ((pairCancel (P := P) (k := k)).hom.f i j).val
          (σ ∘ ((stack pairSide (twoCrossing true) (twoCrossing false)).mirrorMatch.web i).arc)
          (τ ∘ (strandsDiagram.mirrorMatch.web j).arc) :=
  (pairCancel_sign (P := P) (k := k)).mirror i j σ τ

/-- Mirror insertion comparison for `pairCancel` (`PairCancel` × `TransposeSign`). -/
theorem pairCancel_mirror_insertion
    (i : (stack pairSide (twoCrossing (P := P) (k := k) true) (twoCrossing false)).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := Bool)).complex.X.ι) (σ τ) :
    ((mirrorEquiv (pairCancel (P := P) (k := k))).inv.f
        (strandsDiagram.mirrorMatch.index j)
        ((stack pairSide (twoCrossing true) (twoCrossing false)).mirrorMatch.index i)).val τ σ =
      turnbackSign (pairState (P := P) (k := k) i) *
        ((pairCancel (P := P) (k := k)).inv.f j i).val
          (τ ∘ (strandsDiagram.mirrorMatch.web j).arc)
          (σ ∘ ((stack pairSide (twoCrossing true) (twoCrossing false)).mirrorMatch.web i).arc) :=
  transposeSign_mirror_inv (pairCancel_sign (P := P) (k := k))
    (fun _ => turnbackSign_mul_self _) i j σ τ

/-- `siteStrands` has sign-`1` transposed inverse. -/
theorem siteStrands_sign {C S : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (e : C ≃ Bool ⊕ S) :
    TransposeSign (siteStrands (P := P) (k := k) e).matrix (siteStrands e).inverse (fun _ => 1) :=
  TransposeSign.recut (siteStrands e)

/-- The inverse of `interchange` also satisfies `TransposeSign` with sign `1`. -/
theorem interchange_sign_inv {C S : Type} (q : C → Bool) (t : S → Bool)
    (A A' : Diagram P k C) (F F' : Diagram P k S) :
    TransposeSign (interchange q t A F A' F').inv.f (interchange q t A F A' F').hom.f
      (fun _ => 1) :=
  transposeSign_symm_one (interchange_sign t q A A' F F')

/-- When `u` has involutive `TransposeSign g` and support `p`, `besideCancel.inv` vanishes off the
support `p`. -/
theorem besideCancel_inv_zero_of_not_support {C S : Type} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] (e : C ≃ Bool ⊕ S) (t : S → Bool)
    {A A' : Diagram P k Bool} (q : Bool → Bool)
    {u : Cx.HEquiv (stack q A A').complex (strandsDiagram (C := Bool)).complex}
    {g : A.complex.X.ι × A'.complex.X.ι → R} {p : A.complex.X.ι × A'.complex.X.ι → Prop}
    (hu : TransposeSign u.hom.f u.inv.f g) (hsq : ∀ x, g x * g x = 1)
    (hsupp : Preserves p (fun _ => True) u.hom.f)
    (i : (stack (Sum.elim q t ∘ e) (.close e.toEmbedding (.tensor A strandsDiagram))
      (.close e.toEmbedding (.tensor A' strandsDiagram))).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι)
    (hnp : ¬ p (i.1.1, i.2.1)) :
    (besideCancel e t q u).hom.f i j = 0 ∧ (besideCancel e t q u).inv.f j i = 0 := by
  have hhom : (besideCancel e t q u).hom.f i j = 0 := by
    by_contra hne
    exact hnp (of_eq_true (besideCancel_support e t q hsupp i j hne))
  exact ⟨hhom, (transposeSign_eq_zero_iff (besideCancel_sign e t q hu)
    (fun (x : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit)) =>
      hsq (x.1.1, x.2.1)) i j).mp hhom⟩

end PairCancelBridge

/-! #### 2.2 Nested R2 words, turnback counting & palindromic support (`NestedR2`) -/

section NestedR2Bridge

variable {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}

/-- Both directions of `Site.cancel` vanish whenever the two crossing states agree. -/
theorem site_cancel_vanish_of_eq (a : Site s)
    (i : (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).complex.X.ι)
    (l : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι)
    (h : (a.state i.1 i.2).1 = (a.state i.1 i.2).2) :
    (a.cancel (P := P) (k := k)).hom.f i l = 0 ∧
      (a.cancel (P := P) (k := k)).inv.f l i = 0 := by
  have hhom : (a.cancel (P := P) (k := k)).hom.f i l = 0 := by
    by_contra hne
    exact (of_eq_true (a.cancel_support i l hne)) h
  exact ⟨hhom, (transposeSign_eq_zero_iff a.cancel_sign
    (fun (x : (a.crossing (P := P) (k := k) true).complex.X.ι ×
      (a.crossing (P := P) (k := k) false).complex.X.ι) =>
      turnbackSign_mul_self (a.state x.1 x.2)) i l).mp hhom⟩

/-- Mirror removal formula for a single site cancellation `a.cancel`. -/
theorem site_cancel_mirror_removal (a : Site s)
    (i : (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι) (σ τ) :
    ((mirrorEquiv (a.cancel (P := P) (k := k))).hom.f
        ((stack s (a.crossing true) (a.crossing false)).mirrorMatch.index i)
        (strandsDiagram.mirrorMatch.index j)).val σ τ =
      turnbackSign (a.state i.1 i.2) *
        ((a.cancel (P := P) (k := k)).hom.f i j).val
          (σ ∘ ((stack s (a.crossing true) (a.crossing false)).mirrorMatch.web i).arc)
          (τ ∘ (strandsDiagram.mirrorMatch.web j).arc) :=
  a.cancel_sign.mirror i j σ τ

/-- Mirror insertion formula for a single site cancellation `a.cancel`. -/
theorem site_cancel_mirror_insertion (a : Site s)
    (i : (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι) (σ τ) :
    ((mirrorEquiv (a.cancel (P := P) (k := k))).inv.f
        (strandsDiagram.mirrorMatch.index j)
        ((stack s (a.crossing true) (a.crossing false)).mirrorMatch.index i)).val τ σ =
      turnbackSign (a.state i.1 i.2) *
        ((a.cancel (P := P) (k := k)).inv.f j i).val
          (τ ∘ (strandsDiagram.mirrorMatch.web j).arc)
          (σ ∘ ((stack s (a.crossing true) (a.crossing false)).mirrorMatch.web i).arc) :=
  transposeSign_mirror_inv a.cancel_sign
    (fun (x : (a.crossing (P := P) (k := k) true).complex.X.ι ×
      (a.crossing (P := P) (k := k) false).complex.X.ι) =>
      turnbackSign_mul_self (a.state x.1 x.2)) i j σ τ

/-- `turnbackPairs` on the empty word is `0`. -/
theorem turnbackPairs_nil (i : (outward (P := P) (k := k) (s := s) []).complex.X.ι)
    (j : (inward (P := P) (k := k) (s := s) []).complex.X.ι) :
    turnbackPairs (P := P) (k := k) (s := s) [] i j = 0 := rfl

/-- `turnbackPairs` is bounded above by the length of the site list `w`. -/
theorem turnbackPairs_le_length : (w : List (Site s)) →
    (i : (outward (P := P) (k := k) w).complex.X.ι) →
    (j : (inward (P := P) (k := k) w).complex.X.ι) →
    turnbackPairs w i j ≤ w.length
  | [], _, _ => le_rfl
  | a :: w, i, j => by
    have ih := turnbackPairs_le_length w i.2 j.1
    change turnbackPairs w i.2 j.1 + (if a.state i.1 j.2 = (false, true) then 1 else 0) ≤
      w.length + 1
    split_ifs <;> omega

/-- The nested RII sign `(-1) ^ turnbackPairs w i j` is involutive in `R`. -/
theorem turnbackPairs_sign_sq (w : List (Site s))
    (i : (outward (P := P) (k := k) w).complex.X.ι)
    (j : (inward (P := P) (k := k) w).complex.X.ι) :
    ((-1 : R) ^ turnbackPairs w i j) * ((-1 : R) ^ turnbackPairs w i j) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Exact vanishing equivalence between `nestedCancel.hom` and `nestedCancel.inv`. -/
theorem nestedCancel_hom_eq_zero_iff_inv (w : List (Site s))
    (i : (nested (P := P) (k := k) w).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι) :
    (nestedCancel w).hom.f i j = 0 ↔ (nestedCancel w).inv.f j i = 0 :=
  transposeSign_eq_zero_iff (nestedCancel_sign w)
    (fun (x : (outward (P := P) (k := k) w).complex.X.ι ×
      (inward (P := P) (k := k) w).complex.X.ι) =>
      turnbackPairs_sign_sq w x.1 x.2) i j

/-- Contrapositive of `nested_palindromic`: on any non-palindromic resolution, both directions of
`nestedCancel` vanish. -/
theorem nestedCancel_vanish_of_not_palindromic (w : List (Site s))
    (i : (nested (P := P) (k := k) w).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι)
    (hp : ¬ IsPalindromic w i.1 i.2) :
    (nestedCancel w).hom.f i j = 0 ∧ (nestedCancel w).inv.f j i = 0 := by
  constructor
  · by_contra hne
    exact hp (nested_palindromic w i j (.inl hne))
  · by_contra hne
    exact hp (nested_palindromic w i j (.inr hne))

/-- Mirror-side palindromic vanishing for `nestedCancel`: on any non-palindromic resolution, both
the mirror removal and mirror insertion vanish. -/
theorem mirror_nestedCancel_vanish_of_not_palindromic (w : List (Site s))
    (i : (nested (P := P) (k := k) w).complex.X.ι)
    (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι)
    (hp : ¬ IsPalindromic w i.1 i.2) :
    (mirrorEquiv (nestedCancel w)).hom.f
        ((nested w).mirrorMatch.index i) (strandsDiagram.mirrorMatch.index j) = 0 ∧
      (mirrorEquiv (nestedCancel w)).inv.f
        (strandsDiagram.mirrorMatch.index j) ((nested w).mirrorMatch.index i) = 0 := by
  obtain ⟨hh, hi⟩ := nestedCancel_vanish_of_not_palindromic w i j hp
  constructor
  · refine FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)
    rw [nested_removal w i j σ τ, hh]
    exact mul_zero _
  · refine FoamCat.hom_ext (funext fun τ => funext fun σ => ?_)
    rw [nested_insertion w i j σ τ, hi]
    exact mul_zero _

/-- `placedPairs` is bounded by `w.length`. -/
theorem placedPairs_le_length {B : Type} (H : DiagramContext P k C B) (w : List (Site s))
    (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι) :
    placedPairs H w i ≤ w.length :=
  turnbackPairs_le_length w _ _

/-- `placedPairs` on the empty site list is `0`. -/
theorem placedPairs_nil {B : Type} (H : DiagramContext P k C B)
    (i : (H.plug (nested (P := P) (k := k) (s := s) [])).complex.X.ι) :
    placedPairs H [] i = 0 := rfl

/-- Inverted form of `placed_nested_removal`: the back placed removal entry is `(-1)^k` times the
front placed removal entry. -/
theorem placed_nested_removal_back {B : Type} {H H' : DiagramContext P k C B} (h : H.Match H')
    (w : List (Site s)) (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι)
    (j : (H.plug strandsDiagram).complex.X.ι) (σ τ) :
    ((H'.map (mirrorEquiv (nestedCancel w)).hom).f
        ((h.plug (nested w).mirrorMatch).index i)
        ((h.plug strandsDiagram.mirrorMatch).index j)).val σ τ =
      (-1) ^ placedPairs H w i *
        ((H.map (nestedCancel w).hom).f i j).val
          (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc)
          (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc) := by
  rw [placed_nested_removal h w i j σ τ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- Inverted form of `placed_nested_insertion`: the back placed insertion entry is `(-1)^k` times
the front placed insertion entry. -/
theorem placed_nested_insertion_back {B : Type} {H H' : DiagramContext P k C B} (h : H.Match H')
    (w : List (Site s)) (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι)
    (j : (H.plug strandsDiagram).complex.X.ι) (σ τ) :
    ((H'.map (mirrorEquiv (nestedCancel w)).inv).f
        ((h.plug strandsDiagram.mirrorMatch).index j)
        ((h.plug (nested w).mirrorMatch).index i)).val τ σ =
      (-1) ^ placedPairs H w i *
        ((H.map (nestedCancel w).inv).f j i).val
          (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc)
          (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc) := by
  rw [placed_nested_insertion h w i j σ τ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- In matched exteriors, placed nested removal and insertion vanish on both front and back
whenever the local nested resolution is not palindromic. -/
theorem placed_nested_vanish_of_not_palindromic {B : Type} {H H' : DiagramContext P k C B}
    (h : H.Match H') (w : List (Site s))
    (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι)
    (j : (H.plug strandsDiagram).complex.X.ι)
    (hp : ¬ IsPalindromic w (H.localState (nested w) i).1 (H.localState (nested w) i).2) :
    (H.map (nestedCancel w).hom).f i j = 0 ∧
      (H.map (nestedCancel w).inv).f j i = 0 ∧
      (H'.map (mirrorEquiv (nestedCancel w)).hom).f
        ((h.plug (nested w).mirrorMatch).index i)
        ((h.plug strandsDiagram.mirrorMatch).index j) = 0 ∧
      (H'.map (mirrorEquiv (nestedCancel w)).inv).f
        ((h.plug strandsDiagram.mirrorMatch).index j)
        ((h.plug (nested w).mirrorMatch).index i) = 0 := by
  have hf_hom : (H.map (nestedCancel w).hom).f i j = 0 := by
    by_contra hne
    have hloc := H.map_local_ne_zero (nestedCancel w).hom i j hne
    exact hp (nested_palindromic w (H.localState (nested w) i)
      (H.localState strandsDiagram j) (.inl hloc))
  have hf_inv : (H.map (nestedCancel w).inv).f j i = 0 := by
    by_contra hne
    have hloc := H.map_local_ne_zero (nestedCancel w).inv j i hne
    exact hp (nested_palindromic w (H.localState (nested w) i)
      (H.localState strandsDiagram j) (.inr hloc))
  refine ⟨hf_hom, hf_inv, ?_, ?_⟩
  · refine FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)
    rw [placed_nested_removal_back h w i j σ τ, hf_hom]
    exact mul_zero _
  · refine FoamCat.hom_ext (funext fun τ => funext fun σ => ?_)
    rw [placed_nested_insertion_back h w i j σ τ, hf_inv]
    exact mul_zero _

/-- Front placed nested removal vanishes iff back placed nested removal vanishes. -/
theorem placed_nested_removal_eq_zero_iff {B : Type} {H H' : DiagramContext P k C B}
    (h : H.Match H') (w : List (Site s))
    (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι)
    (j : (H.plug strandsDiagram).complex.X.ι) :
    (H.map (nestedCancel w).hom).f i j = 0 ↔
      (H'.map (mirrorEquiv (nestedCancel w)).hom).f
        ((h.plug (nested w).mirrorMatch).index i)
        ((h.plug strandsDiagram.mirrorMatch).index j) = 0 := by
  constructor <;> intro hz
  · refine FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)
    rw [placed_nested_removal_back h w i j σ τ, hz]
    exact mul_zero _
  · refine FoamCat.hom_ext (funext fun σ => funext fun τ => ?_)
    have e := placed_nested_removal h w i j
      (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc.symm)
      (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc.symm)
    have c₁ : (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc.symm) ∘
        ((h.plug (nested w).mirrorMatch).web i).arc = σ :=
      funext fun x =>
        congrArg σ (((h.plug (nested w).mirrorMatch).web i).arc.symm_apply_apply x)
    have c₂ : (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc.symm) ∘
        ((h.plug strandsDiagram.mirrorMatch).web j).arc = τ :=
      funext fun x =>
        congrArg τ (((h.plug strandsDiagram.mirrorMatch).web j).arc.symm_apply_apply x)
    rw [c₁, c₂, hz] at e
    exact e.trans (mul_zero _)

end NestedR2Bridge

/-! #### 2.3 Word peeling, generalized suffix splitting & `SweepIso` lift (`WordPeel`) -/

section WordPeelBridge

variable {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)

/-- The inverse of `frontPeel` also has sign-`1` transposed inverse. -/
theorem frontPeel_inv_sign (x : SweepLetter C) (w : List (SweepLetter C)) :
    TransposeSign (frontPeel (P := P) (k := k) s x w).inv.f (frontPeel s x w).hom.f
      (fun _ => 1) :=
  transposeSign_symm_one (frontPeel_sign s x w)

/-- The inverse of `backPeel` also has sign-`1` transposed inverse. -/
theorem backPeel_inv_sign (x : SweepLetter C) (w : List (SweepLetter C)) :
    TransposeSign (backPeel (P := P) (k := k) s x w).inv.f (backPeel s x w).hom.f
      (fun _ => 1) :=
  transposeSign_symm_one (backPeel_sign s x w)

/-- Mirror entry identity for `frontPeel`: matched entries agree with sign `+1`. -/
theorem frontPeel_mirror (x : SweepLetter C) (w : List (SweepLetter C))
    (i : (frontWord (P := P) (k := k) s (w ++ [x])).complex.X.ι)
    (j : (stack s (frontWord s w) x.front).complex.X.ι) (σ τ) :
    ((mirrorEquiv (frontPeel (P := P) (k := k) s x w)).hom.f
        ((frontWord s (w ++ [x])).mirrorMatch.index i)
        ((stack s (frontWord s w) x.front).mirrorMatch.index j)).val σ τ =
      ((frontPeel (P := P) (k := k) s x w).hom.f i j).val
        (σ ∘ ((frontWord s (w ++ [x])).mirrorMatch.web i).arc)
        (τ ∘ ((stack s (frontWord s w) x.front).mirrorMatch.web j).arc) :=
  ((frontPeel_sign s x w).mirror i j σ τ).trans (one_mul _)

/-- Mirror entry identity for `backPeel`: matched entries agree with sign `+1`. -/
theorem backPeel_mirror (x : SweepLetter C) (w : List (SweepLetter C))
    (i : (backWord (P := P) (k := k) s (w ++ [x])).complex.X.ι)
    (j : (stack s (backWord s w) x.back).complex.X.ι) (σ τ) :
    ((mirrorEquiv (backPeel (P := P) (k := k) s x w)).hom.f
        ((backWord s (w ++ [x])).mirrorMatch.index i)
        ((stack s (backWord s w) x.back).mirrorMatch.index j)).val σ τ =
      ((backPeel (P := P) (k := k) s x w).hom.f i j).val
        (σ ∘ ((backWord s (w ++ [x])).mirrorMatch.web i).arc)
        (τ ∘ ((stack s (backWord s w) x.back).mirrorMatch.web j).arc) :=
  ((backPeel_sign s x w).mirror i j σ τ).trans (one_mul _)

/-- Generalized front word splitting: the front diagram of `w ++ u` is equivalent to `frontWord w`
stacked above `frontWord u`. -/
def frontSplit : (w u : List (SweepLetter C)) →
    Cx.HEquiv (frontWord (P := P) (k := k) s (w ++ u)).complex
      (stack s (frontWord s w) (frontWord s u)).complex
  | [], u => Cx.HEquiv.ofIso (unitAbove s (frontWord s u)).iso
  | y :: w, u => ((below s y.front).mapHEquiv (frontSplit w u)).trans
      (Cx.HEquiv.ofIso (assoc s y.front (frontWord s w) (frontWord s u)).iso.symm)

/-- The inverse of `frontSplit` is its transpose with sign `1`. -/
theorem frontSplit_sign : (w u : List (SweepLetter C)) →
    TransposeSign (frontSplit (P := P) (k := k) s w u).hom.f (frontSplit s w u).inv.f
      (fun _ => 1)
  | [], u => TransposeSign.recut (unitAbove s (frontWord s u))
  | y :: w, u =>
    transposeSign_comp_one_right ((frontSplit_sign w u).map (below s y.front))
      (TransposeSign.recut_inverse (assoc s y.front (frontWord s w) (frontWord s u)))

/-- Generalized back word splitting: the back diagram of `w ++ u` is equivalent to `backWord w`
stacked above `backWord u`. -/
def backSplit : (w u : List (SweepLetter C)) →
    Cx.HEquiv (backWord (P := P) (k := k) s (w ++ u)).complex
      (stack s (backWord s w) (backWord s u)).complex
  | [], u => Cx.HEquiv.ofIso (unitAbove s (backWord s u)).iso
  | y :: w, u => ((below s y.back).mapHEquiv (backSplit w u)).trans
      (Cx.HEquiv.ofIso (assoc s y.back (backWord s w) (backWord s u)).iso.symm)

/-- The inverse of `backSplit` is its transpose with sign `1`. -/
theorem backSplit_sign : (w u : List (SweepLetter C)) →
    TransposeSign (backSplit (P := P) (k := k) s w u).hom.f (backSplit s w u).inv.f
      (fun _ => 1)
  | [], u => TransposeSign.recut (unitAbove s (backWord s u))
  | y :: w, u =>
    transposeSign_comp_one_right ((backSplit_sign w u).map (below s y.back))
      (TransposeSign.recut_inverse (assoc s y.back (backWord s w) (backWord s u)))

/-- Inserting parallel strands below a diagram gives a `SweepIso` keeping weights. -/
def unitBelowSweepIso {X X' : Diagram P k C} (m : X.Match X') (g : X.complex.X.ι → SweepWeight) :
    SweepIso (P := P) (k := k) m (stackMatch s m (.refl strandsDiagram))
      g (stackWeight s g (fun _ => 0)) where
  front := (unitBelow s X).iso
  back := (unitBelow s X').iso
  same := pullback_unitBelow s m
  keeps := preserves_recut (unitBelow s X) fun i => (add_zero (g i)).symm

/-- Inserting parallel strands above a diagram gives a `SweepIso` keeping weights. -/
def unitAboveSweepIso {X X' : Diagram P k C} (m : X.Match X') (g : X.complex.X.ι → SweepWeight) :
    SweepIso (P := P) (k := k) m (stackMatch s (.refl strandsDiagram) m)
      g (stackWeight s (fun _ => 0) g) where
  front := (unitAbove s X).iso
  back := (unitAbove s X').iso
  same := pullback_unitAbove s m
  keeps := preserves_recut (unitAbove s X) fun i => (zero_add (g i)).symm

/-- Lifting `frontPeel` and `backPeel` into a single `SweepIso` keeping `wordWeight`. -/
def peelSweepIso (x : SweepLetter C) : (w : List (SweepLetter C)) →
    SweepIso (P := P) (k := k) (wordMatch s (w ++ [x]))
      (stackMatch s (wordMatch s w) x.change)
      (wordWeight s (w ++ [x])) (stackWeight s (wordWeight s w) x.weight)
  | [] => (unitBelowSweepIso s x.change x.weight).symm.trans
      (unitAboveSweepIso s x.change x.weight)
  | y :: w =>
    ((peelSweepIso x w).place
        (.close (boundary s) (.reglue (sumComm C C) (.right y.change .hole)))
        (fun i => y.weight (P := P) (k := k) i.1)).trans
      (SweepIso.assoc s y.change (wordMatch s w) x.change y.weight (wordWeight s w) x.weight).symm

/-- The front morphism of `peelSweepIso` equals `(frontPeel s x w).hom`. -/
theorem peelSweepIso_front_hom (x : SweepLetter C) : (w : List (SweepLetter C)) →
    (peelSweepIso (P := P) (k := k) s x w).front.hom = (frontPeel s x w).hom
  | [] => rfl
  | y :: w =>
    congrArg (· ≫ (assoc s y.front (frontWord s w) x.front).iso.inv)
      (congrArg ((below s y.front).map) (peelSweepIso_front_hom x w))

/-- The back morphism of `peelSweepIso` equals `(backPeel s x w).hom`. -/
theorem peelSweepIso_back_hom (x : SweepLetter C) : (w : List (SweepLetter C)) →
    (peelSweepIso (P := P) (k := k) s x w).back.hom = (backPeel s x w).hom
  | [] => rfl
  | y :: w =>
    congrArg (· ≫ (assoc s y.back (backWord s w) x.back).iso.inv)
      (congrArg ((below s y.back).map) (peelSweepIso_back_hom x w))

/-- `frontPeel` and `backPeel` satisfy `SweepAgreement` with respect to `wordWeight`
(`WordPeel` × `SweepAgreement` × `SweepWord`). -/
theorem peel_sweepAgreement (x : SweepLetter C) (w : List (SweepLetter C)) :
    SweepAgreement (wordMatch (P := P) (k := k) s (w ++ [x]))
      (stackMatch s (wordMatch s w) x.change)
      (frontPeel s x w).hom (backPeel s x w).hom
      (wordWeight s (w ++ [x])) (stackWeight s (wordWeight s w) x.weight) := by
  rw [← peelSweepIso_front_hom s x w, ← peelSweepIso_back_hom s x w]
  exact (peelSweepIso s x w).agreement

/-- Lifting `frontSplit` and `backSplit` into a `SweepIso` keeping `wordWeight`. -/
def splitSweepIso : (w u : List (SweepLetter C)) →
    SweepIso (P := P) (k := k) (wordMatch s (w ++ u))
      (stackMatch s (wordMatch s w) (wordMatch s u))
      (wordWeight s (w ++ u)) (stackWeight s (wordWeight s w) (wordWeight s u))
  | [], u => unitAboveSweepIso s (wordMatch s u) (wordWeight s u)
  | y :: w, u =>
    ((splitSweepIso w u).place
        (.close (boundary s) (.reglue (sumComm C C) (.right y.change .hole)))
        (fun i => y.weight (P := P) (k := k) i.1)).trans
      (SweepIso.assoc s y.change (wordMatch s w) (wordMatch s u)
        y.weight (wordWeight s w) (wordWeight s u)).symm

/-- The front morphism of `splitSweepIso` equals `(frontSplit s w u).hom`. -/
theorem splitSweepIso_front_hom : (w u : List (SweepLetter C)) →
    (splitSweepIso (P := P) (k := k) s w u).front.hom = (frontSplit s w u).hom
  | [], _ => rfl
  | y :: w, u =>
    congrArg (· ≫ (assoc s y.front (frontWord s w) (frontWord s u)).iso.inv)
      (congrArg ((below s y.front).map) (splitSweepIso_front_hom w u))

/-- The back morphism of `splitSweepIso` equals `(backSplit s w u).hom`. -/
theorem splitSweepIso_back_hom : (w u : List (SweepLetter C)) →
    (splitSweepIso (P := P) (k := k) s w u).back.hom = (backSplit s w u).hom
  | [], _ => rfl
  | y :: w, u =>
    congrArg (· ≫ (assoc s y.back (backWord s w) (backWord s u)).iso.inv)
      (congrArg ((below s y.back).map) (splitSweepIso_back_hom w u))

/-- `frontSplit` and `backSplit` satisfy `SweepAgreement` for arbitrary word concatenation
`w ++ u`. -/
theorem split_sweepAgreement (w u : List (SweepLetter C)) :
    SweepAgreement (wordMatch (P := P) (k := k) s (w ++ u))
      (stackMatch s (wordMatch s w) (wordMatch s u))
      (frontSplit s w u).hom (backSplit s w u).hom
      (wordWeight s (w ++ u)) (stackWeight s (wordWeight s w) (wordWeight s u)) := by
  rw [← splitSweepIso_front_hom s w u, ← splitSweepIso_back_hom s w u]
  exact (splitSweepIso s w u).agreement

/-- **Section 2 Bundled Package (`PairNestedPeelPackage`)**:
Unifies `PairCancel`, `NestedR2`, and `WordPeel` for a site list `w`, matched exteriors `h`, and
a sweep word `l` ending in `x`. -/
structure PairNestedPeelPackage {B : Type} (w : List (Site s))
    (H H' : DiagramContext P k C B) (h : H.Match H')
    (x : SweepLetter C) (l : List (SweepLetter C)) where
  /-- The nested RII homotopy equivalence. -/
  nestedEquiv : Cx.HEquiv (nested (P := P) (k := k) w).complex
    (strandsDiagram (C := C)).complex
  /-- The `SweepIso` lifting `frontPeel` and `backPeel`. -/
  peelIso : SweepIso (P := P) (k := k) (wordMatch s (l ++ [x]))
    (stackMatch s (wordMatch s l) x.change)
    (wordWeight s (l ++ [x])) (stackWeight s (wordWeight s l) x.weight)
  /-- Pair cancellation has `turnbackSign` transposed inverse. -/
  pair_sign : TransposeSign (pairCancel (P := P) (k := k)).hom.f pairCancel.inv.f
    (fun i => turnbackSign (pairState i))
  /-- Nested RII cancellation has `(-1) ^ turnbackPairs` transposed inverse. -/
  nested_sign : TransposeSign (nestedCancel (P := P) (k := k) w).hom.f (nestedCancel w).inv.f
    (fun i : (outward (P := P) (k := k) w).complex.X.ι ×
      (inward (P := P) (k := k) w).complex.X.ι => (-1) ^ turnbackPairs w i.1 i.2)
  /-- Nonzero nested RII components have palindromic resolutions. -/
  palindromic : ∀ (i : (nested (P := P) (k := k) w).complex.X.ι)
      (j : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι),
    (nestedCancel w).hom.f i j ≠ 0 ∨ (nestedCancel w).inv.f j i ≠ 0 →
      IsPalindromic w i.1 i.2
  /-- Turnback-pair count bound `turnbackPairs ≤ w.length`. -/
  pairs_bound : ∀ (i : (outward (P := P) (k := k) w).complex.X.ι)
      (j : (inward (P := P) (k := k) w).complex.X.ι),
    turnbackPairs w i j ≤ w.length
  /-- Placed nested removal front/back comparison in `(H, H')`. -/
  placed_removal : ∀ (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι)
      (j : (H.plug strandsDiagram).complex.X.ι) σ τ,
    ((H.map (nestedCancel w).hom).f i j).val (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc)
        (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc) =
      (-1) ^ placedPairs H w i * ((H'.map (mirrorEquiv (nestedCancel w)).hom).f
        ((h.plug (nested w).mirrorMatch).index i)
        ((h.plug strandsDiagram.mirrorMatch).index j)).val σ τ
  /-- Placed nested insertion front/back comparison in `(H, H')`. -/
  placed_insertion : ∀ (i : (H.plug (nested (P := P) (k := k) w)).complex.X.ι)
      (j : (H.plug strandsDiagram).complex.X.ι) σ τ,
    ((H.map (nestedCancel w).inv).f j i).val (τ ∘ ((h.plug strandsDiagram.mirrorMatch).web j).arc)
        (σ ∘ ((h.plug (nested w).mirrorMatch).web i).arc) =
      (-1) ^ placedPairs H w i * ((H'.map (mirrorEquiv (nestedCancel w)).inv).f
        ((h.plug strandsDiagram.mirrorMatch).index j)
        ((h.plug (nested w).mirrorMatch).index i)).val τ σ
  /-- Front peeling has sign-`1` transposed inverse. -/
  front_peel_sign : TransposeSign (frontPeel (P := P) (k := k) s x l).hom.f
    (frontPeel s x l).inv.f (fun _ => 1)
  /-- Back peeling has sign-`1` transposed inverse. -/
  back_peel_sign : TransposeSign (backPeel (P := P) (k := k) s x l).hom.f
    (backPeel s x l).inv.f (fun _ => 1)
  /-- Front and back peeling satisfy `SweepAgreement`. -/
  peel_agree : SweepAgreement (wordMatch (P := P) (k := k) s (l ++ [x]))
    (stackMatch s (wordMatch s l) x.change)
    (frontPeel s x l).hom (backPeel s x l).hom
    (wordWeight s (l ++ [x])) (stackWeight s (wordWeight s l) x.weight)

/-- Canonical constructor for `PairNestedPeelPackage`. -/
def pairNestedPeelPackage {B : Type} (w : List (Site s))
    {H H' : DiagramContext P k C B} (h : H.Match H')
    (x : SweepLetter C) (l : List (SweepLetter C)) :
    PairNestedPeelPackage (P := P) (k := k) s w H H' h x l where
  nestedEquiv := nestedCancel w
  peelIso := peelSweepIso s x l
  pair_sign := pairCancel_sign
  nested_sign := nestedCancel_sign w
  palindromic := nested_palindromic w
  pairs_bound := turnbackPairs_le_length w
  placed_removal := placed_nested_removal h w
  placed_insertion := placed_nested_insertion h w
  front_peel_sign := frontPeel_sign s x l
  back_peel_sign := backPeel_sign s x l
  peel_agree := peel_sweepAgreement s x l

end WordPeelBridge

end PairNestedAndPeel

/-!
### Section 3: Sweep Agreement, Sweep Words, Sweep Isomorphisms & Sweep Slides Package
-/

section SweepWordIsoAndSlide

/-! #### 3.1 `SweepWeight` algebra and `SweepAgreement` calculus (`SweepAgreement`) -/

section SweepAgreementAlgebra

/-- The sign of the zero `SweepWeight` is `1`. -/
theorem sweepWeight_sign_zero : (0 : SweepWeight).sign = 1 := rfl

/-- Negating a `SweepWeight` preserves its sign (since units in `ℤˣ` are involutive). -/
theorem sweepWeight_sign_neg (w : SweepWeight) : (-w).sign = w.sign := by
  rcases Int.units_eq_one_or w.2.2.toMul with h | h
  · change ((w.2.2.toMul⁻¹ : ℤˣ) : ℤ) = (w.2.2.toMul : ℤ)
    simp [h]
  · change ((w.2.2.toMul⁻¹ : ℤˣ) : ℤ) = (w.2.2.toMul : ℤ)
    simp [h]

/-- The sign of a difference of `SweepWeight`s equals the product of their signs. -/
theorem sweepWeight_sign_sub (w w' : SweepWeight) : (w - w').sign = w.sign * w'.sign := by
  rw [sub_eq_add_neg, SweepWeight.sign_add, sweepWeight_sign_neg]

/-- Every `SweepWeight` sign is either `1` or `-1`. -/
theorem sweepWeight_sign_eq_one_or_neg_one (w : SweepWeight) : w.sign = 1 ∨ w.sign = -1 := by
  rcases Int.units_eq_one_or w.2.2.toMul with h | h
  · exact .inl (by simp [SweepWeight.sign, h])
  · exact .inr (by simp [SweepWeight.sign, h])

/-- Left cancellation of `SweepWeight.sign`. -/
theorem sweepWeight_sign_mul_cancel_left (w : SweepWeight) (x : ℤ) :
    w.sign * (w.sign * x) = x := by
  rw [← mul_assoc, w.sign_sq, one_mul]

/-- The sign of a finite sum of `SweepWeight`s is the product of the summands' signs. -/
theorem sweepWeight_sign_sum {ι : Type*} (s : Finset ι) (f : ι → SweepWeight) :
    (∑ i ∈ s, f i).sign = ∏ i ∈ s, (f i).sign := by
  classical
  induction s using Finset.induction with
  | empty => simp [sweepWeight_sign_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, SweepWeight.sign_add, ih]

/-- Chain-map zero morphism helper for preadditive `SweepAgreement` closure. -/
def cxHomZero {A : Type*} [Category A] [Preadditive A] (K L : Cx A) : K ⟶ L where
  f := 0
  deg := IsHomog.zero
  comm := by rw [Limits.comp_zero, Limits.zero_comp]

/-- Chain-map sum helper for preadditive `SweepAgreement` closure. -/
def cxHomAdd {A : Type*} [Category A] [Preadditive A] {K L : Cx A} (F G : K ⟶ L) : K ⟶ L where
  f := F.f + G.f
  deg := F.deg.add G.deg
  comm := by rw [Preadditive.comp_add, Preadditive.add_comp, F.comm, G.comm]

/-- Chain-map negation helper for preadditive `SweepAgreement` closure. -/
def cxHomNeg {A : Type*} [Category A] [Preadditive A] {K L : Cx A} (F : K ⟶ L) : K ⟶ L where
  f := -F.f
  deg := F.deg.neg
  comm := by rw [Preadditive.comp_neg, Preadditive.neg_comp, F.comm]

/-- Chain-map integer scalar multiple helper for preadditive `SweepAgreement` closure. -/
def cxHomZsmul {A : Type*} [Category A] [Preadditive A] {K L : Cx A} (n : ℤ) (F : K ⟶ L) :
    K ⟶ L where
  f := n • F.f
  deg := fun i j h => F.deg i j (fun hz => h (by
    change n • F.f i j = 0
    rw [hz, smul_zero]))
  comm := by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, F.comm]

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- Identity chain maps always satisfy `SweepAgreement` for any weight function. -/
theorem sweepAgreement_id {X X' : Diagram P k C} (m : X.Match X')
    (g : X.complex.X.ι → SweepWeight) :
    SweepAgreement m m (𝟙 X.complex) (𝟙 X'.complex) g g :=
  .ofSameEntries (SameEntries.id m) (Preserves.id g)

/-- Replacing weight functions by pointwise equal ones preserves `SweepAgreement`. -/
theorem sweepAgreement_congr {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g a : X.complex.X.ι → SweepWeight} {g' b : Y.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') (ha : ∀ i, a i = g i) (hb : ∀ j, b j = g' j) :
    SweepAgreement m l φ ψ a b := by
  have ea : a = g := funext ha
  have eb : b = g' := funext hb
  rw [ea, eb]
  exact h

private theorem mat_neg_apply {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A}
    (f : M ⟶ N) (i : M.ι) (j : N.ι) : (-f) i j = -(f i j) := by
  have h : (f + -f) i j = 0 := by rw [add_neg_cancel]; rfl
  rw [Mat_.add_apply] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem mat_zsmul_apply {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A}
    (n : ℤ) (f : M ⟶ N) (i : M.ι) (j : N.ι) : (n • f) i j = n • f i j :=
  map_zsmul (⟨⟨fun g : M ⟶ N => g i j, rfl⟩, fun a b => Mat_.add_apply a b i j⟩ :
    (M ⟶ N) →+ (M.X i ⟶ N.X j)) n f

/-- Zero chain maps satisfy `SweepAgreement` for arbitrary weight functions. -/
theorem sweepAgreement_zero {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (g : X.complex.X.ι → SweepWeight) (g' : Y.complex.X.ι → SweepWeight) :
    SweepAgreement m l (cxHomZero X.complex Y.complex) (cxHomZero X'.complex Y'.complex) g g' := by
  have hfront : FoamCat.forgetDegree.mapMat_.map (cxHomZero X.complex Y.complex).f = 0 := by
    funext i j
    exact FoamCat.forgetDegree.map_zero _ _
  have hback : m.pullback l (cxHomZero X'.complex Y'.complex).f = 0 := pullback_zero m l
  refine ⟨?_, ?_, ?_⟩
  · rw [hfront]
    intro i j hn
    exact absurd rfl hn
  · rw [hback]
    intro i j hn
    exact absurd rfl hn
  · rw [hfront, hback]
    funext i j
    change (if (g i).1 = (g' j).1 then (0 : _) else 0) =
      ((g i).sign * (g' j).sign) • (if (g i).2.1 = (g' j).2.1 then (0 : _) else 0)
    simp

/-- `SweepAgreement` is closed under addition of chain-map pairs with the same weights. -/
theorem sweepAgreement_add {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ₁ φ₂ : X.complex ⟶ Y.complex} {ψ₁ ψ₂ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (h₁ : SweepAgreement m l φ₁ ψ₁ g g') (h₂ : SweepAgreement m l φ₂ ψ₂ g g') :
    SweepAgreement m l (cxHomAdd φ₁ φ₂) (cxHomAdd ψ₁ ψ₂) g g' := by
  have hfront : FoamCat.forgetDegree.mapMat_.map (cxHomAdd φ₁ φ₂).f =
      FoamCat.forgetDegree.mapMat_.map φ₁.f + FoamCat.forgetDegree.mapMat_.map φ₂.f := by
    funext i j
    exact FoamCat.forgetDegree.map_add
  have hback : m.pullback l (cxHomAdd ψ₁ ψ₂).f =
      m.pullback l ψ₁.f + m.pullback l ψ₂.f := pullback_add m l ψ₁.f ψ₂.f
  refine ⟨?_, ?_, ?_⟩
  · rw [hfront]
    intro i j hn
    by_cases h0 : (FoamCat.forgetDegree.mapMat_.map φ₁.f : webs X ⟶ webs Y) i j = 0
    · apply h₂.front_filtered i j
      intro h0'
      exact hn (by rw [Mat_.add_apply, h0, h0', zero_add])
    · exact h₁.front_filtered i j h0
  · rw [hback]
    intro i j hn
    by_cases h0 : m.pullback l ψ₁.f i j = 0
    · apply h₂.back_filtered i j
      intro h0'
      exact hn (by rw [Mat_.add_apply, h0, h0', zero_add])
    · exact h₁.back_filtered i j h0
  · rw [hfront, hback]
    funext i j
    have e₁ := congrFun₂ h₁.agree i j
    have e₂ := congrFun₂ h₂.agree i j
    simp only [gradePart] at e₁ e₂ ⊢
    by_cases hf : (g i).1 = (g' j).1 <;> by_cases hb : (g i).2.1 = (g' j).2.1
    · simp only [hf, hb, ite_true] at e₁ e₂ ⊢
      rw [Mat_.add_apply, Mat_.add_apply, e₁, e₂, smul_add]
    · simp only [hf, hb, ite_true, ite_false, smul_zero] at e₁ e₂ ⊢
      rw [Mat_.add_apply, e₁, e₂, add_zero]
    · simp only [hf, hb, ite_true, ite_false] at e₁ e₂ ⊢
      rw [Mat_.add_apply, smul_add, ← e₁, ← e₂, add_zero]
    · simp [hf, hb]

/-- `SweepAgreement` is closed under negation of both chain maps. -/
theorem sweepAgreement_neg {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') :
    SweepAgreement m l (cxHomNeg φ) (cxHomNeg ψ) g g' := by
  have hfront : FoamCat.forgetDegree.mapMat_.map (cxHomNeg φ).f =
      -FoamCat.forgetDegree.mapMat_.map φ.f := by
    funext i j
    exact FoamCat.forgetDegree.map_neg
  have hback : m.pullback l (cxHomNeg ψ).f = -m.pullback l ψ.f := pullback_neg m l ψ.f
  refine ⟨?_, ?_, ?_⟩
  · rw [hfront]
    intro i j hn
    exact h.front_filtered i j fun hz => hn (by rw [mat_neg_apply, hz, neg_zero])
  · rw [hback]
    intro i j hn
    exact h.back_filtered i j fun hz => hn (by rw [mat_neg_apply, hz, neg_zero])
  · rw [hfront, hback]
    funext i j
    have e := congrFun₂ h.agree i j
    simp only [gradePart] at e ⊢
    by_cases hf : (g i).1 = (g' j).1 <;> by_cases hb : (g i).2.1 = (g' j).2.1
    · simp only [hf, hb, ite_true] at e ⊢
      rw [mat_neg_apply, mat_neg_apply, e, smul_neg]
    · simp only [hf, hb, ite_true, ite_false, smul_zero] at e ⊢
      rw [mat_neg_apply, e, neg_zero]
    · simp only [hf, hb, ite_true, ite_false] at e ⊢
      rw [mat_neg_apply, smul_neg, ← e, neg_zero]
    · simp [hf, hb]

/-- `SweepAgreement` is closed under integer scalar multiplication. -/
theorem sweepAgreement_zsmul {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (n : ℤ) (h : SweepAgreement m l φ ψ g g') :
    SweepAgreement m l (cxHomZsmul n φ) (cxHomZsmul n ψ) g g' := by
  have hfront : FoamCat.forgetDegree.mapMat_.map (cxHomZsmul n φ).f =
      n • FoamCat.forgetDegree.mapMat_.map φ.f := by
    funext i j
    rw [mat_zsmul_apply]
    exact FoamCat.forgetDegree.map_zsmul
  have hback : m.pullback l (cxHomZsmul n ψ).f = n • m.pullback l ψ.f :=
    pullback_zsmul m l n ψ.f
  refine ⟨?_, ?_, ?_⟩
  · rw [hfront]
    intro i j hn
    exact h.front_filtered i j fun hz => hn (by rw [mat_zsmul_apply, hz, smul_zero])
  · rw [hback]
    intro i j hn
    exact h.back_filtered i j fun hz => hn (by rw [mat_zsmul_apply, hz, smul_zero])
  · rw [hfront, hback]
    funext i j
    have e := congrFun₂ h.agree i j
    simp only [gradePart] at e ⊢
    by_cases hf : (g i).1 = (g' j).1 <;> by_cases hb : (g i).2.1 = (g' j).2.1
    · simp only [hf, hb, ite_true] at e ⊢
      rw [mat_zsmul_apply, mat_zsmul_apply, e, smul_comm]
    · simp only [hf, hb, ite_true, ite_false, smul_zero] at e ⊢
      rw [mat_zsmul_apply, e, smul_zero]
    · simp only [hf, hb, ite_true, ite_false] at e ⊢
      rw [mat_zsmul_apply, smul_comm, ← e, smul_zero]
    · simp [hf, hb]

/-- Threefold composition of `SweepAgreement`. -/
theorem sweepAgreement_comp_three {W W' X X' Y Y' Z Z' : Diagram P k C}
    {m : W.Match W'} {l : X.Match X'} {q : Y.Match Y'} {r : Z.Match Z'}
    {φ₁ : W.complex ⟶ X.complex} {ψ₁ : W'.complex ⟶ X'.complex}
    {φ₂ : X.complex ⟶ Y.complex} {ψ₂ : X'.complex ⟶ Y'.complex}
    {φ₃ : Y.complex ⟶ Z.complex} {ψ₃ : Y'.complex ⟶ Z'.complex}
    {g₀ : W.complex.X.ι → SweepWeight} {g₁ : X.complex.X.ι → SweepWeight}
    {g₂ : Y.complex.X.ι → SweepWeight} {g₃ : Z.complex.X.ι → SweepWeight}
    (h₁ : SweepAgreement m l φ₁ ψ₁ g₀ g₁) (h₂ : SweepAgreement l q φ₂ ψ₂ g₁ g₂)
    (h₃ : SweepAgreement q r φ₃ ψ₃ g₂ g₃) :
    SweepAgreement m r (φ₁ ≫ φ₂ ≫ φ₃) (ψ₁ ≫ ψ₂ ≫ ψ₃) g₀ g₃ :=
  h₁.comp (h₂.comp h₃)

/-- Entrywise equal-external-degree comparison extracted from `SweepAgreement`, in both front-from-
back and back-from-front directions. -/
theorem sweepAgreement_equal_grade_entry {X X' Y Y' : Diagram P k C} {m : X.Match X'}
    {l : Y.Match Y'} {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') (i : X.complex.X.ι) (j : Y.complex.X.ι)
    (hf : (g i).1 = (g' j).1) (hb : (g i).2.1 = (g' j).2.1) :
    (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j =
        ((g i).sign * (g' j).sign) • (m.pullback l ψ.f i j) ∧
      m.pullback l ψ.f i j =
        ((g i).sign * (g' j).sign) •
          ((FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j) := by
  have e := congrFun₂ h.agree i j
  simp only [gradePart, hf, hb, ite_true] at e
  refine ⟨e, ?_⟩
  rw [e, smul_smul, mul_mul_mul_comm, (g i).sign_sq, (g' j).sign_sq, one_mul, one_smul]

/-- Dual of `SweepAgreement.above`: placing an agreeing pair below a fixed matched diagram `(Z, Z')`
preserves `SweepAgreement` with `stackWeight`. -/
theorem sweepAgreement_below (s : C → Bool) {X X' Y Y' Z Z' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'} {q : Z.Match Z'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    {d : Z.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') :
    SweepAgreement (stackMatch s q m) (stackMatch s q l)
      ((Vertical.below s Z).map φ) ((Vertical.below s Z').map ψ)
      (stackWeight s d g) (stackWeight s d g') :=
  h.place (.close (boundary s) (.reglue (sumComm C C) (.right q .hole))) fun i => d i.1

/-- Stacking two agreeing pairs vertically gives an agreeing pair on the stacked diagrams. -/
theorem sweepAgreement_stack (s : C → Bool) {X X' Y Y' Z Z' W W' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'} {q : Z.Match Z'} {n : W.Match W'}
    {φ₁ : X.complex ⟶ Y.complex} {ψ₁ : X'.complex ⟶ Y'.complex}
    {φ₂ : Z.complex ⟶ W.complex} {ψ₂ : Z'.complex ⟶ W'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    {d : Z.complex.X.ι → SweepWeight} {d' : W.complex.X.ι → SweepWeight}
    (h₁ : SweepAgreement m l φ₁ ψ₁ g g') (h₂ : SweepAgreement q n φ₂ ψ₂ d d') :
    SweepAgreement (stackMatch s m q) (stackMatch s l n)
      ((Vertical.above s Z).map φ₁ ≫ (Vertical.below s Y).map φ₂)
      ((Vertical.above s Z').map ψ₁ ≫ (Vertical.below s Y').map ψ₂)
      (stackWeight s g d) (stackWeight s g' d') :=
  (h₁.above s q d).comp (sweepAgreement_below s h₂)

end SweepAgreementAlgebra

/-! #### 3.2 `SweepWord` degree balance & `SweepMap` categorical/whiskering calculus
(`SweepWord`) -/

section SweepWordCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} [Fintype C] [DecidableEq C]

/-- For every crossing kind and resolution bit, the front and back external degrees sum to `0`. -/
theorem crossingKind_weight_balance (κ : CrossingKind) (b : Bool) :
    (κ.weight b).1 + (κ.weight b).2.1 = 0 := by
  cases κ <;> cases b <;> rfl

/-- An internal crossing always has zero weight. -/
theorem crossingKind_weight_internal (r b : Bool) :
    (CrossingKind.internal r).weight b = 0 := rfl

/-- A non-turnback external resolution has zero weight. -/
theorem crossingKind_weight_external_false (c : Bool) :
    (CrossingKind.external c).weight false = 0 := rfl

/-- A single `SweepLetter`'s weight satisfies `front + back = 0`. -/
theorem sweepLetter_weight_balance (x : SweepLetter C)
    (i : (x.front (P := P) (k := k)).complex.X.ι) :
    (x.weight (P := P) (k := k) i).1 + (x.weight (P := P) (k := k) i).2.1 = 0 :=
  crossingKind_weight_balance x.kind _

/-- Every word resolution has balanced external degrees: `frontDeg + backDeg = 0`. -/
theorem wordWeight_balance (s : C → Bool) : (w : List (SweepLetter C)) →
    (i : (frontWord (P := P) (k := k) s w).complex.X.ι) →
    (wordWeight (P := P) (k := k) s w i).1 + (wordWeight (P := P) (k := k) s w i).2.1 = 0
  | [], _ => rfl
  | x :: w, i => by
    have h₁ := sweepLetter_weight_balance (P := P) (k := k) x i.1
    have h₂ := wordWeight_balance s w i.2
    change ((x.weight (P := P) (k := k) i.1).1 + (wordWeight s w i.2).1) +
      ((x.weight (P := P) (k := k) i.1).2.1 + (wordWeight s w i.2).2.1) = 0
    omega

/-- A word consisting purely of internal crossings has identically zero `wordWeight`. -/
theorem wordWeight_of_all_internal (s : C → Bool) : (w : List (SweepLetter C)) →
    (∀ x ∈ w, ∃ r, x.kind = .internal r) →
    ∀ i : (frontWord (P := P) (k := k) s w).complex.X.ι,
      wordWeight (P := P) (k := k) s w i = 0
  | [], _, _ => rfl
  | x :: w, h, i => by
    obtain ⟨r, hr⟩ := h x (List.mem_cons_self ..)
    have hx : x.weight (P := P) (k := k) i.1 = 0 := by
      simp [SweepLetter.weight, hr, CrossingKind.weight]
    have hw := wordWeight_of_all_internal s w (fun y hy => h y (List.mem_cons_of_mem x hy)) i.2
    change x.weight (P := P) (k := k) i.1 + wordWeight s w i.2 = 0
    rw [hx, hw, add_zero]

/-- `SweepMap.id` is a left identity on both front and back chain maps. -/
theorem sweepMap_id_comp {s : C → Bool} {w w' : List (SweepLetter C)}
    (f : SweepMap s P k w w') :
    (SweepMap.comp (.id w) f).front = f.front ∧
      (SweepMap.comp (.id w) f).back = f.back :=
  ⟨Category.id_comp f.front, Category.id_comp f.back⟩

/-- `SweepMap.id` is a right identity on both front and back chain maps. -/
theorem sweepMap_comp_id {s : C → Bool} {w w' : List (SweepLetter C)}
    (f : SweepMap s P k w w') :
    (SweepMap.comp f (.id w')).front = f.front ∧
      (SweepMap.comp f (.id w')).back = f.back :=
  ⟨Category.comp_id f.front, Category.comp_id f.back⟩

/-- `SweepMap.comp` is associative on both front and back chain maps. -/
theorem sweepMap_comp_assoc {s : C → Bool} {w₁ w₂ w₃ w₄ : List (SweepLetter C)}
    (f : SweepMap s P k w₁ w₂) (g : SweepMap s P k w₂ w₃) (h : SweepMap s P k w₃ w₄) :
    ((f.comp g).comp h).front = (f.comp (g.comp h)).front ∧
      ((f.comp g).comp h).back = (f.comp (g.comp h)).back :=
  ⟨Category.assoc f.front g.front h.front, Category.assoc f.back g.back h.back⟩

/-- `SweepMap.cons` preserves identities on both front and back chain maps. -/
theorem sweepMap_cons_id {s : C → Bool} (x : SweepLetter C) (w : List (SweepLetter C)) :
    ((SweepMap.id (s := s) (P := P) (k := k) w).cons x).front = 𝟙 _ ∧
      ((SweepMap.id (s := s) (P := P) (k := k) w).cons x).back = 𝟙 _ :=
  ⟨DiagramContext.map_id _ _, DiagramContext.map_id _ _⟩

/-- `SweepMap.cons` preserves composition on both front and back chain maps. -/
theorem sweepMap_cons_comp {s : C → Bool} (x : SweepLetter C) {w₁ w₂ w₃ : List (SweepLetter C)}
    (f : SweepMap s P k w₁ w₂) (g : SweepMap s P k w₂ w₃) :
    ((f.comp g).cons x).front = (f.cons x).front ≫ (g.cons x).front ∧
      ((f.comp g).cons x).back = (f.cons x).back ≫ (g.cons x).back :=
  ⟨DiagramContext.map_comp _ _ _, DiagramContext.map_comp _ _ _⟩

/-- `SweepMap.append` preserves identities on both front and back chain maps. -/
theorem sweepMap_append_id {s : C → Bool} : (u w : List (SweepLetter C)) →
    (SweepMap.append (s := s) (P := P) (k := k) u (.id w)).front = 𝟙 _ ∧
      (SweepMap.append (s := s) (P := P) (k := k) u (.id w)).back = 𝟙 _
  | [], _ => ⟨rfl, rfl⟩
  | x :: u, w => by
    obtain ⟨hf, hb⟩ := sweepMap_append_id u w
    constructor
    · change (below s x.front).map (SweepMap.append u (.id w)).front = 𝟙 _
      rw [hf]
      exact DiagramContext.map_id _ _
    · change (below s x.back).map (SweepMap.append u (.id w)).back = 𝟙 _
      rw [hb]
      exact DiagramContext.map_id _ _

/-- `SweepMap.append` preserves composition on both front and back chain maps. -/
theorem sweepMap_append_comp {s : C → Bool} : (u : List (SweepLetter C)) →
    {w₁ w₂ w₃ : List (SweepLetter C)} → (f : SweepMap s P k w₁ w₂) → (g : SweepMap s P k w₂ w₃) →
    (SweepMap.append u (f.comp g)).front =
        (SweepMap.append u f).front ≫ (SweepMap.append u g).front ∧
      (SweepMap.append u (f.comp g)).back =
        (SweepMap.append u f).back ≫ (SweepMap.append u g).back
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | x :: u, _, _, _, f, g => by
    obtain ⟨hf, hb⟩ := sweepMap_append_comp u f g
    constructor
    · change (below s x.front).map (SweepMap.append u (f.comp g)).front =
        (below s x.front).map (SweepMap.append u f).front ≫
          (below s x.front).map (SweepMap.append u g).front
      rw [hf]
      exact DiagramContext.map_comp _ _ _
    · change (below s x.back).map (SweepMap.append u (f.comp g)).back =
        (below s x.back).map (SweepMap.append u f).back ≫
          (below s x.back).map (SweepMap.append u g).back
      rw [hb]
      exact DiagramContext.map_comp _ _ _

/-- Promoting a `SweepIso` between word diagrams into a `SweepMap`. -/
def sweepMapOfIso {s : C → Bool} {w w' : List (SweepLetter C)}
    (u : SweepIso (P := P) (k := k) (wordMatch s w) (wordMatch s w')
      (wordWeight s w) (wordWeight s w')) : SweepMap s P k w w' :=
  ⟨u.front.hom, u.back.hom, u.agreement⟩

/-- **Right-appending a suffix word `u` to any `SweepMap`** (`WordPeel` × `SweepIso` × `SweepWord`):
uses `splitSweepIso` to conjugate `(f.agree.above s (wordMatch s u) (wordWeight s u))`. -/
def sweepMapAppendRight {s : C → Bool} {w w' : List (SweepLetter C)}
    (f : SweepMap s P k w w') (u : List (SweepLetter C)) :
    SweepMap s P k (w ++ u) (w' ++ u) :=
  ⟨_, _, (splitSweepIso s w u).conj (splitSweepIso s w' u)
    (f.agree.above s (wordMatch s u) (wordWeight s u))⟩

/-- **Two-sided whiskering of a `SweepMap`** inside arbitrary prefix `p` and suffix `u`. -/
def sweepMapWhisker {s : C → Bool} (p : List (SweepLetter C))
    {w w' : List (SweepLetter C)} (f : SweepMap s P k w w') (u : List (SweepLetter C)) :
    SweepMap s P k (p ++ (w ++ u)) (p ++ (w' ++ u)) :=
  SweepMap.append p (sweepMapAppendRight f u)

/-- Extracting the equal-external-degree entrywise comparison from any `SweepMap`. -/
theorem sweepMap_equal_grade_entry {s : C → Bool} {w w' : List (SweepLetter C)}
    (f : SweepMap s P k w w')
    (i : (frontWord (P := P) (k := k) s w).complex.X.ι)
    (j : (frontWord (P := P) (k := k) s w').complex.X.ι)
    (hf : (wordWeight s w i).1 = (wordWeight s w' j).1) :
    (FoamCat.forgetDegree.mapMat_.map f.front.f :
        webs (frontWord s w) ⟶ webs (frontWord s w')) i j =
      ((wordWeight s w i).sign * (wordWeight s w' j).sign) •
        ((wordMatch s w).pullback (wordMatch s w') f.back.f i j) := by
  have hb : (wordWeight s w i).2.1 = (wordWeight s w' j).2.1 := by
    have b₁ := wordWeight_balance (P := P) (k := k) s w i
    have b₂ := wordWeight_balance (P := P) (k := k) s w' j
    omega
  exact (sweepAgreement_equal_grade_entry f.agree i j hf hb).1

end SweepWordCalculus

/-! #### 3.3 `SweepIso` groupoid laws & `SweepSlide` disjoint exchange
(`SweepIso`, `SweepSlide`) -/

section SweepIsoAndSlideBridge

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Identity `SweepIso` on any matched diagram pair and weight function. -/
def sweepIsoRefl {C : Type} {X X' : Diagram P k C} (m : X.Match X')
    (g : X.complex.X.ι → SweepWeight) : SweepIso (P := P) (k := k) m m g g where
  front := .refl _
  back := .refl _
  same := SameEntries.id m
  keeps := Preserves.id g

/-- `SweepIso.trans` is associative on both `.front` and `.back`. -/
theorem sweepIso_trans_assoc {C : Type} {W W' X X' Y Y' Z Z' : Diagram P k C}
    {m : W.Match W'} {l : X.Match X'} {q : Y.Match Y'} {r : Z.Match Z'}
    {g₀ : W.complex.X.ι → SweepWeight} {g₁ : X.complex.X.ι → SweepWeight}
    {g₂ : Y.complex.X.ι → SweepWeight} {g₃ : Z.complex.X.ι → SweepWeight}
    (u : SweepIso m l g₀ g₁) (v : SweepIso l q g₁ g₂) (w : SweepIso q r g₂ g₃) :
    ((u.trans v).trans w).front = (u.trans (v.trans w)).front ∧
      ((u.trans v).trans w).back = (u.trans (v.trans w)).back :=
  ⟨Iso.trans_assoc _ _ _, Iso.trans_assoc _ _ _⟩

/-- `SweepIso.symm` is involutive on both `.front` and `.back`. -/
theorem sweepIso_symm_symm {C : Type} {X X' Y Y' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (u : SweepIso m l g g') :
    u.symm.symm.front = u.front ∧ u.symm.symm.back = u.back :=
  ⟨rfl, rfl⟩

/-- `u.trans u.symm` has identity hom on both front and back. -/
theorem sweepIso_trans_symm {C : Type} {X X' Y Y' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (u : SweepIso m l g g') :
    (u.trans u.symm).front.hom = 𝟙 X.complex ∧ (u.trans u.symm).back.hom = 𝟙 X'.complex :=
  ⟨u.front.hom_inv_id, u.back.hom_inv_id⟩

/-- `u.symm.trans u` has identity hom on both front and back. -/
theorem sweepIso_symm_trans {C : Type} {X X' Y Y' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (u : SweepIso m l g g') :
    (u.symm.trans u).front.hom = 𝟙 Y.complex ∧ (u.symm.trans u).back.hom = 𝟙 Y'.complex :=
  ⟨u.front.inv_hom_id, u.back.inv_hom_id⟩

/-- Stacking a `SweepIso` above a fixed matched diagram `(Z, Z')`. -/
def sweepIsoAbove {C : Type} (s : C → Bool) {X X' Y Y' Z Z' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'} (q : Z.Match Z')
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (d : Z.complex.X.ι → SweepWeight) (u : SweepIso m l g g') :
    SweepIso (stackMatch s m q) (stackMatch s l q) (stackWeight s g d) (stackWeight s g' d) :=
  u.stack s (sweepIsoRefl q d)

/-- Stacking a `SweepIso` below a fixed matched diagram `(Z, Z')`. -/
def sweepIsoBelow {C : Type} (s : C → Bool) {X X' Y Y' Z Z' : Diagram P k C}
    (q : Z.Match Z') {m : X.Match X'} {l : Y.Match Y'}
    (d : Z.complex.X.ι → SweepWeight)
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (u : SweepIso m l g g') :
    SweepIso (stackMatch s q m) (stackMatch s q l) (stackWeight s d g) (stackWeight s d g') :=
  (sweepIsoRefl q d).stack s u

/-- Conjugating a composite of two `SweepAgreement`s by `SweepIso`s. -/
theorem sweepIso_conj_comp {C : Type} {W W' X X' Y Y' Z Z' U U' : Diagram P k C}
    {m : W.Match W'} {l : X.Match X'} {q : Y.Match Y'} {n : Z.Match Z'} {r : U.Match U'}
    {g₀ : W.complex.X.ι → SweepWeight} {g₁ : X.complex.X.ι → SweepWeight}
    {g₂ : Y.complex.X.ι → SweepWeight} {g₃ : Z.complex.X.ι → SweepWeight}
    {g₄ : U.complex.X.ι → SweepWeight}
    (u : SweepIso m l g₀ g₁) (v : SweepIso r n g₄ g₃)
    {φ₁ : X.complex ⟶ Y.complex} {ψ₁ : X'.complex ⟶ Y'.complex}
    {φ₂ : Y.complex ⟶ Z.complex} {ψ₂ : Y'.complex ⟶ Z'.complex}
    (h₁ : SweepAgreement l q φ₁ ψ₁ g₁ g₂) (h₂ : SweepAgreement q n φ₂ ψ₂ g₂ g₃) :
    SweepAgreement m r
      (u.front.hom ≫ (φ₁ ≫ φ₂) ≫ v.front.inv)
      (u.back.hom ≫ (ψ₁ ≫ ψ₂) ≫ v.back.inv) g₀ g₄ :=
  u.conj v (h₁.comp h₂)

/-- `letterLeft` yields a `SweepAgreement` in equal external degree. -/
theorem letterLeft_agreement {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B]
    [DecidableEq B] [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    {a b : C} {c d : B} (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inl c)
    (hb : e b = .inl d) (κ : CrossingKind) :
    SweepAgreement (P := P) (k := k) (SweepLetter.change ⟨a, b, h, κ⟩)
      (besideMatch e (SweepLetter.change ⟨c, d, h', κ⟩))
      (letterLeft e h h' ha hb κ).front.hom (letterLeft e h h' ha hb κ).back.hom
      (SweepLetter.weight ⟨a, b, h, κ⟩)
      (fun i => SweepLetter.weight (P := P) (k := k) ⟨c, d, h', κ⟩ i.1) :=
  (letterLeft e h h' ha hb κ).agreement

/-- `letterRight` yields a `SweepAgreement` in equal external degree. -/
theorem letterRight_agreement {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B]
    [DecidableEq B] [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    {a b : C} {c d : S} (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inr c)
    (hb : e b = .inr d) (κ : CrossingKind) :
    SweepAgreement (P := P) (k := k) (SweepLetter.change ⟨a, b, h, κ⟩)
      ((Diagram.Match.tensor (.refl (strandsDiagram (C := B)))
        (SweepLetter.change ⟨c, d, h', κ⟩)).close e.toEmbedding)
      (letterRight e h h' ha hb κ).front.hom (letterRight e h h' ha hb κ).back.hom
      (SweepLetter.weight ⟨a, b, h, κ⟩)
      (fun i => SweepLetter.weight (P := P) (k := k) ⟨c, d, h', κ⟩ i.2) :=
  (letterRight e h h' ha hb κ).agreement

/-- `exchangeBeside` yields a `SweepAgreement` and its round-trip with `symm` is the identity on
both front and back complexes. -/
theorem exchangeBeside_coherence {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B]
    [DecidableEq B] [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    (q : B → Bool) (t : S → Bool) {a b a' b' : C} {c d : B} {c' d' : S}
    (h : a ≠ b) (h₁ : c ≠ d) (h' : a' ≠ b') (h₁' : c' ≠ d')
    (ha : e a = .inl c) (hb : e b = .inl d) (ha' : e a' = .inr c') (hb' : e b' = .inr d')
    (κ κ' : CrossingKind) :
    let u := exchangeBeside (P := P) (k := k) e q t h h₁ h' h₁' ha hb ha' hb' κ κ'
    SweepAgreement (stackMatch (Sum.elim q t ∘ e) (SweepLetter.change ⟨a, b, h, κ⟩)
        (SweepLetter.change ⟨a', b', h', κ'⟩))
      (stackMatch (Sum.elim q t ∘ e) (SweepLetter.change ⟨a', b', h', κ'⟩)
        (SweepLetter.change ⟨a, b, h, κ⟩))
      u.front.hom u.back.hom
      (stackWeight _ (SweepLetter.weight ⟨a, b, h, κ⟩) (SweepLetter.weight ⟨a', b', h', κ'⟩))
      (stackWeight _ (SweepLetter.weight ⟨a', b', h', κ'⟩) (SweepLetter.weight ⟨a, b, h, κ⟩)) ∧
      (u.trans u.symm).front.hom = 𝟙 _ ∧
      (u.trans u.symm).back.hom = 𝟙 _ := by
  intro u
  exact ⟨u.agreement, u.front.hom_inv_id, u.back.hom_inv_id⟩

/-- **Section 3 Bundled Package (`SweepWordIsoSlidePackage`)**:
Unifies `SweepAgreement`, `SweepWord`, `SweepIso`, and `SweepSlide` for a word pair `(w, w')`,
a `SweepMap` `f : SweepMap s P k w w'`, prefix `p`, suffix `u`, and disjoint crossing pair
`(x, y)` on `C`. -/
structure SweepWordIsoSlidePackage {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (p w w' u : List (SweepLetter C)) (x y : SweepLetter C) where
  /-- The split `SweepIso` factoring `w ++ u` into `stack s (word w) (word u)`. -/
  splitIso : SweepIso (P := P) (k := k) (wordMatch s (w ++ u))
    (stackMatch s (wordMatch s w) (wordMatch s u))
    (wordWeight s (w ++ u)) (stackWeight s (wordWeight s w) (wordWeight s u))
  /-- Two-sided whiskering of `f` inside prefix `p` and suffix `u`. -/
  whiskered : SweepMap s P k (p ++ (w ++ u)) (p ++ (w' ++ u))
  /-- The disjoint-crossing exchange `SweepIso` between `x` and `y`. -/
  exchange : SweepIso (P := P) (k := k) (stackMatch s x.change y.change)
    (stackMatch s y.change x.change)
    (stackWeight s x.weight y.weight) (stackWeight s y.weight x.weight)
  /-- Exact front/back external-degree balance on `p ++ (w ++ u)`. -/
  weight_balance : ∀ i : (frontWord (P := P) (k := k) s (p ++ (w ++ u))).complex.X.ι,
    (wordWeight s (p ++ (w ++ u)) i).1 + (wordWeight s (p ++ (w ++ u)) i).2.1 = 0
  /-- `SameParity` for the word match of `p ++ (w ++ u)`. -/
  same_parity : (wordMatch (P := P) (k := k) s (p ++ (w ++ u))).SameParity
  /-- Round-trip identity for `exchange.trans exchange.symm` on front and back. -/
  exchange_roundtrip : (exchange.trans exchange.symm).front.hom = 𝟙 _ ∧
    (exchange.trans exchange.symm).back.hom = 𝟙 _
  /-- Equal-degree entrywise comparison for the whiskered `SweepMap`. -/
  whiskered_equal_grade :
    ∀ (i : (frontWord (P := P) (k := k) s (p ++ (w ++ u))).complex.X.ι)
      (j : (frontWord (P := P) (k := k) s (p ++ (w' ++ u))).complex.X.ι),
      (wordWeight s (p ++ (w ++ u)) i).1 = (wordWeight s (p ++ (w' ++ u)) j).1 →
      (FoamCat.forgetDegree.mapMat_.map whiskered.front.f :
          webs (frontWord s (p ++ (w ++ u))) ⟶ webs (frontWord s (p ++ (w' ++ u)))) i j =
        ((wordWeight s (p ++ (w ++ u)) i).sign * (wordWeight s (p ++ (w' ++ u)) j).sign) •
          ((wordMatch s (p ++ (w ++ u))).pullback (wordMatch s (p ++ (w' ++ u)))
            whiskered.back.f i j)

/-- Canonical constructor for `SweepWordIsoSlidePackage`. -/
def sweepWordIsoSlidePackage {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (p : List (SweepLetter C)) {w w' : List (SweepLetter C)} (f : SweepMap s P k w w')
    (u : List (SweepLetter C)) {x y : SweepLetter C} (hxy : x.Disjoint y) :
    SweepWordIsoSlidePackage (P := P) (k := k) s p w w' u x y where
  splitIso := splitSweepIso s w u
  whiskered := sweepMapWhisker p f u
  exchange := exchangeIso s hxy
  weight_balance := wordWeight_balance s (p ++ (w ++ u))
  same_parity := wordMatch_sameParity s (p ++ (w ++ u))
  exchange_roundtrip := sweepIso_trans_symm (exchangeIso s hxy)
  whiskered_equal_grade := sweepMap_equal_grade_entry (sweepMapWhisker p f u)

end SweepIsoAndSlideBridge

end SweepWordIsoAndSlide

/-!
### Section 4: Word Moves, Sweep Moves & Braid-Word Sweep Package
-/

section WordMoveSweepMoveAndBraid

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-! #### 4.1 Disjointness, multi-letter moves & word sliding (`WordMove`) -/

section WordMoveBridge

/-- No `SweepLetter` is disjoint from itself. -/
theorem disjoint_irrefl {C : Type} (x : SweepLetter C) : ¬ x.Disjoint x := fun h =>
  h.fst_fst rfl

/-- Symmetry equivalence for `SweepLetter.Disjoint`. -/
theorem disjoint_symm_iff {C : Type} {x y : SweepLetter C} : x.Disjoint y ↔ y.Disjoint x :=
  ⟨SweepLetter.Disjoint.symm, SweepLetter.Disjoint.symm⟩

/-- Changing the `CrossingKind` of either letter preserves `SweepLetter.Disjoint`. -/
theorem disjoint_of_kind {C : Type} {a b c d : C} (hab : a ≠ b) (hcd : c ≠ d)
    {κ₁ κ₂ κ₁' κ₂' : CrossingKind}
    (h : SweepLetter.Disjoint ⟨a, b, hab, κ₁⟩ ⟨c, d, hcd, κ₂⟩) :
    SweepLetter.Disjoint ⟨a, b, hab, κ₁'⟩ ⟨c, d, hcd, κ₂'⟩ :=
  ⟨h.fst_fst, h.fst_snd, h.snd_fst, h.snd_snd⟩

/-- Flipping the left letter preserves `SweepLetter.Disjoint`. -/
theorem disjoint_flip_left {C : Type} {x y : SweepLetter C} (h : x.Disjoint y) :
    x.flip.Disjoint y :=
  ⟨h.snd_fst, h.snd_snd, h.fst_fst, h.fst_snd⟩

/-- Flipping the right letter preserves `SweepLetter.Disjoint`. -/
theorem disjoint_flip_right {C : Type} {x y : SweepLetter C} (h : x.Disjoint y) :
    x.Disjoint y.flip :=
  ⟨h.fst_snd, h.fst_fst, h.snd_snd, h.snd_fst⟩

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Four crossings grouped at the top of a word (`WordMove` extension of `twoIso` / `threeIso`). -/
def fourIso (s : C → Bool) (x y z t : SweepLetter C) (w : List (SweepLetter C)) :
    SweepIso (P := P) (k := k)
      (stackMatch s (stackMatch s (stackMatch s (stackMatch s x.change y.change) z.change)
        t.change) (wordMatch s w))
      (wordMatch s (x :: y :: z :: t :: w))
      (stackWeight s (stackWeight s (stackWeight s (stackWeight s x.weight y.weight) z.weight)
        t.weight) (wordWeight s w))
      (wordWeight s (x :: y :: z :: t :: w)) :=
  (SweepIso.assoc s (stackMatch s (stackMatch s x.change y.change) z.change) t.change
    (wordMatch s w) (stackWeight s (stackWeight s x.weight y.weight) z.weight) t.weight
    (wordWeight s w)).trans (threeIso s x y z (t :: w))

/-- Placing a 2-crossing move at an interior position after prefix `p`. -/
def sweepMapTwoIn {s : C → Bool} (p : List (SweepLetter C)) {x y x' y' : SweepLetter C}
    {φ : (stack s x.front y.front).complex ⟶ (stack s x'.front y'.front).complex}
    {ψ : (stack s x.back y.back).complex ⟶ (stack s x'.back y'.back).complex}
    (h : SweepAgreement (P := P) (k := k) (stackMatch s x.change y.change)
      (stackMatch s x'.change y'.change) φ ψ (stackWeight s x.weight y.weight)
      (stackWeight s x'.weight y'.weight)) (w : List (SweepLetter C)) :
    SweepMap s P k (p ++ x :: y :: w) (p ++ x' :: y' :: w) :=
  SweepMap.append p (SweepMap.two h w)

/-- Placing a 3-crossing move at an interior position after prefix `p`. -/
def sweepMapThreeIn {s : C → Bool} (p : List (SweepLetter C)) {x y z x' y' z' : SweepLetter C}
    {φ : (stack s (stack s x.front y.front) z.front).complex ⟶
      (stack s (stack s x'.front y'.front) z'.front).complex}
    {ψ : (stack s (stack s x.back y.back) z.back).complex ⟶
      (stack s (stack s x'.back y'.back) z'.back).complex}
    (h : SweepAgreement (P := P) (k := k) (stackMatch s (stackMatch s x.change y.change) z.change)
      (stackMatch s (stackMatch s x'.change y'.change) z'.change) φ ψ
      (stackWeight s (stackWeight s x.weight y.weight) z.weight)
      (stackWeight s (stackWeight s x'.weight y'.weight) z'.weight)) (w : List (SweepLetter C)) :
    SweepMap s P k (p ++ x :: y :: z :: w) (p ++ x' :: y' :: z' :: w) :=
  SweepMap.append p (SweepMap.three h w)

/-- Exchanging two disjoint crossings at an interior position after prefix `p`. -/
def sweepMapExchangeIn {s : C → Bool} (p : List (SweepLetter C)) {x y : SweepLetter C}
    (h : x.Disjoint y) (w : List (SweepLetter C)) :
    SweepMap s P k (p ++ x :: y :: w) (p ++ y :: x :: w) :=
  SweepMap.append p (SweepMap.exchange h w)

/-- Sliding an entire word `v` down past a mutually disjoint word `u` above suffix `w`. -/
def slideWord {s : C → Bool} : (v u : List (SweepLetter C)) →
    (∀ x ∈ v, ∀ y ∈ u, x.Disjoint y) → (w : List (SweepLetter C)) →
    SweepMap s P k (v ++ (u ++ w)) (u ++ (v ++ w))
  | [], _, _, _ => .id _
  | x :: v, u, h, w =>
    let step₁ : SweepMap s P k (x :: (v ++ (u ++ w))) (x :: (u ++ (v ++ w))) :=
      (slideWord v u (fun a ha b hb => h a (List.mem_cons_of_mem x ha) b hb) w).cons x
    let step₂ : SweepMap s P k (x :: (u ++ (v ++ w))) (u ++ x :: (v ++ w)) :=
      SweepMap.slide x u (fun b hb => h x (List.mem_cons_self ..) b hb) (v ++ w)
    step₁.comp step₂

/-- Sliding an entire word `v` up past a mutually disjoint word `u` above suffix `w`. -/
def slideWordUp {s : C → Bool} : (v u : List (SweepLetter C)) →
    (∀ x ∈ v, ∀ y ∈ u, x.Disjoint y) → (w : List (SweepLetter C)) →
    SweepMap s P k (u ++ (v ++ w)) (v ++ (u ++ w))
  | [], _, _, _ => .id _
  | x :: v, u, h, w =>
    let step₁ : SweepMap s P k (u ++ x :: (v ++ w)) (x :: (u ++ (v ++ w))) :=
      SweepMap.slideUp x u (fun b hb => h x (List.mem_cons_self ..) b hb) (v ++ w)
    let step₂ : SweepMap s P k (x :: (u ++ (v ++ w))) (x :: (v ++ (u ++ w))) :=
      (slideWordUp v u (fun a ha b hb => h a (List.mem_cons_of_mem x ha) b hb) w).cons x
    step₁.comp step₂

/-- `SweepMap.two` of the identity agreement is the identity on front and back. -/
theorem sweepMap_two_id {s : C → Bool} (x y : SweepLetter C) (w : List (SweepLetter C)) :
    (SweepMap.two (s := s) (P := P) (k := k) (x := x) (y := y) (x' := x) (y' := y)
        (sweepAgreement_id (stackMatch s x.change y.change) (stackWeight s x.weight y.weight))
        w).front = 𝟙 _ ∧
      (SweepMap.two (s := s) (P := P) (k := k) (x := x) (y := y) (x' := x) (y' := y)
        (sweepAgreement_id (stackMatch s x.change y.change) (stackWeight s x.weight y.weight))
        w).back = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · refine (congrArg ((twoIso s x y w).symm.front.hom ≫ ·)
      ((congrArg (· ≫ (twoIso s x y w).symm.front.inv)
        (DiagramContext.map_id (Vertical.above s (frontWord s w)) _)).trans
        (Category.id_comp _))).trans (twoIso s x y w).symm.front.hom_inv_id
  · refine (congrArg ((twoIso s x y w).symm.back.hom ≫ ·)
      ((congrArg (· ≫ (twoIso s x y w).symm.back.inv)
        (DiagramContext.map_id (Vertical.above s (backWord s w)) _)).trans
        (Category.id_comp _))).trans (twoIso s x y w).symm.back.hom_inv_id

/-- `SweepMap.three` of the identity agreement is the identity on front and back. -/
theorem sweepMap_three_id {s : C → Bool} (x y z : SweepLetter C) (w : List (SweepLetter C)) :
    (SweepMap.three (s := s) (P := P) (k := k)
        (x := x) (y := y) (z := z) (x' := x) (y' := y) (z' := z)
        (sweepAgreement_id (stackMatch s (stackMatch s x.change y.change) z.change)
          (stackWeight s (stackWeight s x.weight y.weight) z.weight))
        w).front = 𝟙 _ ∧
      (SweepMap.three (s := s) (P := P) (k := k)
        (x := x) (y := y) (z := z) (x' := x) (y' := y) (z' := z)
        (sweepAgreement_id (stackMatch s (stackMatch s x.change y.change) z.change)
          (stackWeight s (stackWeight s x.weight y.weight) z.weight))
        w).back = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · refine (congrArg ((threeIso s x y z w).symm.front.hom ≫ ·)
      ((congrArg (· ≫ (threeIso s x y z w).symm.front.inv)
        (DiagramContext.map_id (Vertical.above s (frontWord s w)) _)).trans
        (Category.id_comp _))).trans (threeIso s x y z w).symm.front.hom_inv_id
  · refine (congrArg ((threeIso s x y z w).symm.back.hom ≫ ·)
      ((congrArg (· ≫ (threeIso s x y z w).symm.back.inv)
        (DiagramContext.map_id (Vertical.above s (backWord s w)) _)).trans
        (Category.id_comp _))).trans (threeIso s x y z w).symm.back.hom_inv_id

end WordMoveBridge

/-! #### 4.2 `SweepMove` pair-weight duality & upright/turned RIII moves (`SweepMove`) -/

section SweepMoveBridge

/-- `pairWeight c a b` has balanced front and back external degrees (`front + back = 0`). -/
theorem pairWeight_balance (c a b : Bool) :
    (pairWeight c a b).1 + (pairWeight c a b).2.1 = 0 := by
  revert c a b
  decide

/-- `pairWeight c a b` has involutive sign. -/
theorem pairWeight_sign_sq (c a b : Bool) :
    (pairWeight c a b).sign * (pairWeight c a b).sign = 1 :=
  (pairWeight c a b).sign_sq

/-- Flipping which crossing is counted swaps the roles of the two turnback bits `a` and `b`. -/
theorem pairWeight_flip_count (c a b : Bool) :
    pairWeight (!c) b a = pairWeight c a b := by
  unfold pairWeight
  rw [Bool.not_not, add_comm]

/-- The front external degree of `pairWeight c a b` is independent of the counting bit `c`. -/
theorem pairWeight_count_indep_front (c c' a b : Bool) :
    (pairWeight c a b).1 = (pairWeight c' a b).1 := by
  revert c c' a b
  decide

/-- The back external degree of `pairWeight c a b` is independent of the counting bit `c`. -/
theorem pairWeight_count_indep_back (c c' a b : Bool) :
    (pairWeight c a b).2.1 = (pairWeight c' a b).2.1 := by
  revert c c' a b
  decide

/-- `braidStrand` maps `true ↦ 0` and `false ↦ 1`, and is injective. -/
theorem braidStrand_injective : Function.Injective braidStrand := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `braidTurnback w p` flips the resolution bit for positive crossings and preserves it for
negative crossings in both braid orientations `w = true` and `w = false`. -/
theorem braidTurnback_eval :
    (∀ i : Bool, braidTurnback (P := P) (k := k) true true i = !i) ∧
      (∀ i : Bool, braidTurnback (P := P) (k := k) true false i = i) ∧
      (∀ i : Bool, braidTurnback (P := P) (k := k) false true i = !i) ∧
      (∀ i : Bool, braidTurnback (P := P) (k := k) false false i = i) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Packaged upright RIII `SweepMap` taking an `UprightMaps` bundle directly (`SweepMove` ×
`BraidSweep`). -/
def sweepMapUprightOfMaps {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool} (U : UprightMaps P k r)
    (c : Bool) (w : List (SweepLetter C)) :
    SweepMap (Sum.elim Movie.MM10.localTop t ∘ e) P k
      (siteLetter e false (.external c) :: siteLetter e true (.external !c) ::
        siteLetter e false (.internal r) :: w)
      (siteLetter e true (.internal r) :: siteLetter e false (.external c) ::
        siteLetter e true (.external !c) :: w) :=
  SweepMap.upright e t U.front_filtered U.back_filtered U.parallel c w

/-- Packaged turned RIII `SweepMap` taking a `TurnedMaps` bundle directly (`SweepMove` ×
`BraidSweep`). -/
def sweepMapTurnedOfMaps {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool} (V : TurnedMaps P k r)
    (c : Bool) (w : List (SweepLetter C)) :
    SweepMap (turnedSides e t) P k
      (siteLetter e true (.external c) :: siteLetter e false (.external !c) ::
        siteLetter e true (.internal r) :: w)
      (siteLetter e false (.internal r) :: siteLetter e true (.external c) ::
        siteLetter e false (.external !c) :: w) :=
  SweepMap.turned e t V.front_filtered V.back_filtered V.parallel c w

/-- Placing an upright RIII `SweepMap` at an interior position after prefix `p`. -/
def sweepMapUprightIn {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool} (U : UprightMaps P k r)
    (c : Bool) (p w : List (SweepLetter C)) :
    SweepMap (Sum.elim Movie.MM10.localTop t ∘ e) P k
      (p ++ siteLetter e false (.external c) :: siteLetter e true (.external !c) ::
        siteLetter e false (.internal r) :: w)
      (p ++ siteLetter e true (.internal r) :: siteLetter e false (.external c) ::
        siteLetter e true (.external !c) :: w) :=
  SweepMap.append p (sweepMapUprightOfMaps e t U c w)

/-- Placing a turned RIII `SweepMap` at an interior position after prefix `p`. -/
def sweepMapTurnedIn {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool} (V : TurnedMaps P k r)
    (c : Bool) (p w : List (SweepLetter C)) :
    SweepMap (turnedSides e t) P k
      (p ++ siteLetter e true (.external c) :: siteLetter e false (.external !c) ::
        siteLetter e true (.internal r) :: w)
      (p ++ siteLetter e false (.internal r) :: siteLetter e true (.external c) ::
        siteLetter e false (.external !c) :: w) :=
  SweepMap.append p (sweepMapTurnedOfMaps e t V c w)

end SweepMoveBridge

/-! #### 4.3 Braid-word sweep combinatorics & suffix-generalized `throughBraid` (`BraidSweep`) -/

section BraidSweepBridge

/-- `SweepLetter.flip` is an involution. -/
theorem sweepLetter_flip_flip {C : Type} (x : SweepLetter C) : x.flip.flip = x := by
  cases x
  rfl

/-- `SweepLetter.flip` preserves the `CrossingKind`. -/
theorem sweepLetter_flip_kind {C : Type} (x : SweepLetter C) : x.flip.kind = x.kind := rfl

/-- Flipping a crossing at an interior position after prefix `p`. -/
def sweepMapFlipIn {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}
    (p : List (SweepLetter C)) (x : SweepLetter C) (w : List (SweepLetter C)) :
    SweepMap s P k (p ++ x :: w) (p ++ x.flip :: w) :=
  SweepMap.append p (SweepMap.flip x w)

/-- Explicit evaluation of `tripleStrands` on `0`, `1`, `2`. -/
theorem tripleStrands_eval {C : Type} {a b c : C} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleStrands hab hac hbc 0 = a ∧
      tripleStrands hab hac hbc 1 = b ∧
      tripleStrands hab hac hbc 2 = c :=
  ⟨rfl, rfl, rfl⟩

/-- `alternatingSides` flips at every consecutive strand index. -/
theorem alternatingSides_succ {n : ℕ} (o : Bool) (i : Fin (n + 1)) :
    alternatingSides o i.succ = !(alternatingSides o i.castSucc) := by
  simp [alternatingSides]

/-- `alternatingSides` is periodic of period `2`. -/
theorem alternatingSides_succ_succ {n : ℕ} (o : Bool) (i : Fin n) :
    alternatingSides o i.succ.succ = alternatingSides o i.castSucc.castSucc := by
  simp [alternatingSides]

/-- Negating the base parity bit `o` negates `alternatingSides` everywhere. -/
theorem alternatingSides_not {n : ℕ} (o : Bool) (i : Fin (n + 2)) :
    alternatingSides (!o) i = !(alternatingSides o i) := by
  simp [alternatingSides]

/-- The external row for an `(n + 1)`-strand braid has length `n + 1`. -/
theorem externalRow_length (n : ℕ) (c : Bool) : (externalRow n c).length = n + 1 := by
  simp [externalRow]

/-- Every letter in `externalRow n c` is an external crossing. -/
theorem externalRow_all_external (n : ℕ) (c : Bool) :
    ∀ x ∈ externalRow n c, ∃ b, x.kind = .external b := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨c ^^ i.val.bodd, rfl⟩

/-- Length preservation for `braidBefore` and `braidAfter`. -/
theorem braidBefore_after_length {n : ℕ} (β : List (Fin n × Bool)) :
    (braidBefore β).length = β.length ∧ (braidAfter β).length = β.length :=
  ⟨List.length_map .., List.length_map ..⟩

/-- `braidBefore` distributes over list concatenation. -/
theorem braidBefore_append {n : ℕ} (β₁ β₂ : List (Fin n × Bool)) :
    braidBefore (β₁ ++ β₂) = braidBefore β₁ ++ braidBefore β₂ :=
  List.map_append ..

/-- `braidAfter` distributes over list concatenation. -/
theorem braidAfter_append {n : ℕ} (β₁ β₂ : List (Fin n × Bool)) :
    braidAfter (β₁ ++ β₂) = braidAfter β₁ ++ braidAfter β₂ :=
  List.map_append ..

/-- Every letter in `braidBefore β` is an internal crossing. -/
theorem braidBefore_all_internal {n : ℕ} (β : List (Fin n × Bool)) :
    ∀ x ∈ braidBefore β, ∃ r, x.kind = .internal r := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨a.2, rfl⟩

/-- Every letter in `braidAfter β` is an internal crossing. -/
theorem braidAfter_all_internal {n : ℕ} (β : List (Fin n × Bool)) :
    ∀ x ∈ braidAfter β, ∃ r, x.kind = .internal r := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨a.2, rfl⟩

/-- Both `braidBefore β` and `braidAfter β` have identically zero `wordWeight`. -/
theorem braidBefore_after_wordWeight_zero {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    (∀ i : (frontWord (P := P) (k := k) (alternatingSides o) (braidBefore β)).complex.X.ι,
        wordWeight (alternatingSides o) (braidBefore β) i = 0) ∧
      (∀ j : (frontWord (P := P) (k := k) (alternatingSides o) (braidAfter β)).complex.X.ι,
        wordWeight (alternatingSides o) (braidAfter β) j = 0) :=
  ⟨wordWeight_of_all_internal _ _ (braidBefore_all_internal β),
   wordWeight_of_all_internal _ _ (braidAfter_all_internal β)⟩

/-- **Generalized braid sweep with arbitrary suffix `l`**: carries an entire braid word `β` through
`externalRow n c` above any trailing word `l`. -/
def throughBraidWithSuffix {n : ℕ} (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r)
    (o c : Bool) : (β : List (Fin n × Bool)) → (l : List (SweepLetter (Fin (n + 2)))) →
    SweepMap (alternatingSides o) P k
      (externalRow n c ++ (braidBefore β ++ l))
      (braidAfter β ++ (externalRow n c ++ l))
  | [], l => .id (externalRow n c ++ l)
  | a :: β, l =>
    (SweepMap.throughRow U V o c a.1 a.2 (braidBefore β ++ l)).comp
      ((throughBraidWithSuffix U V o c β l).cons (neighbours a.1.succ (.internal a.2)))

/-- **Braid-word concatenation factorization (`throughBraidWithSuffix_append`)**:
carrying a concatenated braid `β₁ ++ β₂` through `externalRow n c` above `l` agrees identically on
both `.front` and `.back` with carrying `β₁` through above `braidBefore β₂ ++ l` and then carrying
`β₂` through below `braidAfter β₁`! -/
def throughBraidConcat {n : ℕ} (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r)
    (o c : Bool) (β₁ β₂ : List (Fin n × Bool)) (l : List (SweepLetter (Fin (n + 2)))) :
    SweepMap (alternatingSides o) P k
      (externalRow n c ++ (braidBefore (β₁ ++ β₂) ++ l))
      (braidAfter (β₁ ++ β₂) ++ (externalRow n c ++ l)) :=
  have h₁ : externalRow n c ++ (braidBefore (β₁ ++ β₂) ++ l) =
      externalRow n c ++ (braidBefore β₁ ++ (braidBefore β₂ ++ l)) := by
    rw [braidBefore_append, List.append_assoc]
  have h₂ : braidAfter (β₁ ++ β₂) ++ (externalRow n c ++ l) =
      braidAfter β₁ ++ (braidAfter β₂ ++ (externalRow n c ++ l)) := by
    rw [braidAfter_append, List.append_assoc]
  h₁ ▸ h₂ ▸ (throughBraidWithSuffix U V o c β₁ (braidBefore β₂ ++ l)).comp
    (SweepMap.append (braidAfter β₁) (throughBraidWithSuffix U V o c β₂ l))

private theorem heq_eqRec_sweepMap {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}
    {w₁ w₁' w₂ w₂' : List (SweepLetter C)} (h₁ : w₁' = w₁) (h₂ : w₂' = w₂)
    (f : SweepMap s P k w₁ w₂) :
    HEq (h₁ ▸ h₂ ▸ f).front f.front ∧ HEq (h₁ ▸ h₂ ▸ f).back f.back := by
  cases h₁
  cases h₂
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem heq_comp_cx {A : Type*} [Category A] [Preadditive A]
    {X X' Y Y' Z Z' : Cx A} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  cases hX
  cases hY
  cases hZ
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem heq_map_cx {C D : Type} {X X' Y Y' : Diagram P k C}
    (H : DiagramContext P k C D) (hX : X = X') (hY : Y = Y')
    {f : X.complex ⟶ Y.complex} {f' : X'.complex ⟶ Y'.complex} (hf : HEq f f') :
    HEq (H.map f) (H.map f') := by
  cases hX
  cases hY
  rw [eq_of_heq hf]

private theorem heq_throughRow {n : ℕ} (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r)
    (o c : Bool) (a : Fin n) (r : Bool) {l l' : List (SweepLetter (Fin (n + 2)))} (hl : l = l') :
    HEq (SweepMap.throughRow U V o c a r l).front (SweepMap.throughRow U V o c a r l').front ∧
      HEq (SweepMap.throughRow U V o c a r l).back (SweepMap.throughRow U V o c a r l').back := by
  cases hl
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem throughBraidWithSuffix_append_heq {n : ℕ} (U : ∀ r, UprightMaps P k r)
    (V : ∀ r, TurnedMaps P k r) (o c : Bool) :
    (β₁ β₂ : List (Fin n × Bool)) → (l : List (SweepLetter (Fin (n + 2)))) →
    HEq ((throughBraidWithSuffix U V o c β₁ (braidBefore β₂ ++ l)).comp
          (SweepMap.append (braidAfter β₁) (throughBraidWithSuffix U V o c β₂ l))).front
        (throughBraidWithSuffix U V o c (β₁ ++ β₂) l).front ∧
      HEq ((throughBraidWithSuffix U V o c β₁ (braidBefore β₂ ++ l)).comp
          (SweepMap.append (braidAfter β₁) (throughBraidWithSuffix U V o c β₂ l))).back
        (throughBraidWithSuffix U V o c (β₁ ++ β₂) l).back
  | [], β₂, l => by
    constructor
    · exact heq_of_eq (Category.id_comp _)
    · exact heq_of_eq (Category.id_comp _)
  | a :: β₁, β₂, l => by
    have ih := throughBraidWithSuffix_append_heq U V o c β₁ β₂ l
    let x := neighbours a.1.succ (.internal a.2)
    let f₁ := throughBraidWithSuffix U V o c β₁ (braidBefore β₂ ++ l)
    let f₂ := SweepMap.append (braidAfter β₁) (throughBraidWithSuffix U V o c β₂ l)
    let g := throughBraidWithSuffix U V o c (β₁ ++ β₂) l
    have hl : braidBefore β₁ ++ (braidBefore β₂ ++ l) = braidBefore (β₁ ++ β₂) ++ l := by
      rw [braidBefore_append, List.append_assoc]
    have hcod : braidAfter β₁ ++ (braidAfter β₂ ++ (externalRow n c ++ l)) =
        braidAfter (β₁ ++ β₂) ++ (externalRow n c ++ l) := by
      rw [braidAfter_append, List.append_assoc]
    have htr := heq_throughRow U V o c a.1 a.2 hl
    constructor
    · have hassoc : ((SweepMap.throughRow U V o c a.1 a.2
            (braidBefore β₁ ++ (braidBefore β₂ ++ l))).comp (f₁.cons x)).front ≫
            (f₂.cons x).front =
          (SweepMap.throughRow U V o c a.1 a.2
            (braidBefore β₁ ++ (braidBefore β₂ ++ l))).front ≫
            ((f₁.comp f₂).cons x).front := by
        change ((SweepMap.throughRow U V o c a.1 a.2
            (braidBefore β₁ ++ (braidBefore β₂ ++ l))).front ≫ (f₁.cons x).front) ≫
            (f₂.cons x).front = _
        rw [Category.assoc, ← (sweepMap_cons_comp x f₁ f₂).1]
      exact (heq_of_eq hassoc).trans (heq_comp_cx
        (congrArg (fun u => (frontWord (alternatingSides o)
          (externalRow n c ++ neighbours a.1.castSucc (.internal a.2) :: u)).complex) hl)
        (congrArg (fun u => (frontWord (alternatingSides o)
          (x :: (externalRow n c ++ u))).complex) hl)
        (congrArg (fun u => (frontWord (alternatingSides o) (x :: u)).complex) hcod)
        htr.1
        (heq_map_cx (below (alternatingSides o) x.front)
          (congrArg (fun u => frontWord (alternatingSides o) (externalRow n c ++ u)) hl)
          (congrArg (fun u => frontWord (alternatingSides o) u) hcod) ih.1))
    · have hassoc : ((SweepMap.throughRow U V o c a.1 a.2
            (braidBefore β₁ ++ (braidBefore β₂ ++ l))).comp (f₁.cons x)).back ≫
            (f₂.cons x).back =
          (SweepMap.throughRow U V o c a.1 a.2
            (braidBefore β₁ ++ (braidBefore β₂ ++ l))).back ≫
            ((f₁.comp f₂).cons x).back := by
        change ((SweepMap.throughRow U V o c a.1 a.2
            (braidBefore β₁ ++ (braidBefore β₂ ++ l))).back ≫ (f₁.cons x).back) ≫
            (f₂.cons x).back = _
        rw [Category.assoc, ← (sweepMap_cons_comp x f₁ f₂).2]
      exact (heq_of_eq hassoc).trans (heq_comp_cx
        (congrArg (fun u => (backWord (alternatingSides o)
          (externalRow n c ++ neighbours a.1.castSucc (.internal a.2) :: u)).complex) hl)
        (congrArg (fun u => (backWord (alternatingSides o)
          (x :: (externalRow n c ++ u))).complex) hl)
        (congrArg (fun u => (backWord (alternatingSides o) (x :: u)).complex) hcod)
        htr.2
        (heq_map_cx (below (alternatingSides o) x.back)
          (congrArg (fun u => backWord (alternatingSides o) (externalRow n c ++ u)) hl)
          (congrArg (fun u => backWord (alternatingSides o) u) hcod) ih.2))

/-- Exact equality of `throughBraidConcat` and `throughBraidWithSuffix` on both `.front` and `.back`
chain maps for any two braid words `β₁ β₂`. -/
theorem throughBraidWithSuffix_append_eq {n : ℕ} (U : ∀ r, UprightMaps P k r)
    (V : ∀ r, TurnedMaps P k r) (o c : Bool) (β₁ β₂ : List (Fin n × Bool))
    (l : List (SweepLetter (Fin (n + 2)))) :
    (throughBraidConcat U V o c β₁ β₂ l).front =
        (throughBraidWithSuffix U V o c (β₁ ++ β₂) l).front ∧
      (throughBraidConcat U V o c β₁ β₂ l).back =
        (throughBraidWithSuffix U V o c (β₁ ++ β₂) l).back := by
  have hrec := heq_eqRec_sweepMap
    (by rw [braidBefore_append, List.append_assoc] :
      externalRow n c ++ (braidBefore (β₁ ++ β₂) ++ l) =
        externalRow n c ++ (braidBefore β₁ ++ (braidBefore β₂ ++ l)))
    (by rw [braidAfter_append, List.append_assoc] :
      braidAfter (β₁ ++ β₂) ++ (externalRow n c ++ l) =
        braidAfter β₁ ++ (braidAfter β₂ ++ (externalRow n c ++ l)))
    ((throughBraidWithSuffix U V o c β₁ (braidBefore β₂ ++ l)).comp
      (SweepMap.append (braidAfter β₁) (throughBraidWithSuffix U V o c β₂ l)))
  have hheq := throughBraidWithSuffix_append_heq U V o c β₁ β₂ l
  exact ⟨eq_of_heq (hrec.1.trans hheq.1), eq_of_heq (hrec.2.trans hheq.2)⟩

private theorem heq_sweepMap_of_heq {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}
    {w₁ w₁' w₂ w₂' : List (SweepLetter C)} (h₁ : w₁ = w₁') (h₂ : w₂ = w₂')
    {f : SweepMap s P k w₁ w₂} {g : SweepMap s P k w₁' w₂'} (hfg : HEq f g) :
    HEq f.front g.front ∧ HEq f.back g.back := by
  cases h₁
  cases h₂
  rw [eq_of_heq hfg]
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem throughBraidWithSuffix_nil_heq {n : ℕ} (U : ∀ r, UprightMaps P k r)
    (V : ∀ r, TurnedMaps P k r) (o c : Bool) : (β : List (Fin n × Bool)) →
    HEq (throughBraidWithSuffix U V o c β []).front (SweepMap.throughBraid U V o c β).front ∧
      HEq (throughBraidWithSuffix U V o c β []).back (SweepMap.throughBraid U V o c β).back
  | [] => by
    have h : externalRow n c ++ [] = externalRow n c := List.append_nil _
    have hfront : ∀ (w₁ w₂ : List (SweepLetter (Fin (n + 2)))) (_ : w₁ = w₂),
        HEq (SweepMap.id (s := alternatingSides (n := n) o) (P := P) (k := k) w₁).front
          (SweepMap.id (s := alternatingSides (n := n) o) (P := P) (k := k) w₂).front := by
      rintro w₁ _ rfl; exact HEq.rfl
    have hback : ∀ (w₁ w₂ : List (SweepLetter (Fin (n + 2)))) (_ : w₁ = w₂),
        HEq (SweepMap.id (s := alternatingSides (n := n) o) (P := P) (k := k) w₁).back
          (SweepMap.id (s := alternatingSides (n := n) o) (P := P) (k := k) w₂).back := by
      rintro w₁ _ rfl; exact HEq.rfl
    have hnil : HEq (SweepMap.throughBraid U V o c ([] : List (Fin n × Bool)))
        (SweepMap.id (s := alternatingSides (n := n) o) (P := P) (k := k) (externalRow n c)) := by
      unfold SweepMap.throughBraid
      simp only [eq_mpr_eq_cast, cast_cast, cast_heq]
    have hnil' := heq_sweepMap_of_heq
      (by simp [braidBefore] : externalRow n c ++ braidBefore ([] : List (Fin n × Bool)) =
        externalRow n c)
      (by simp [braidAfter] : braidAfter ([] : List (Fin n × Bool)) ++ externalRow n c =
        externalRow n c) hnil
    exact ⟨(hfront _ _ h).trans hnil'.1.symm, (hback _ _ h).trans hnil'.2.symm⟩
  | a :: β => by
    have ih := throughBraidWithSuffix_nil_heq U V o c β
    let x := neighbours a.1.succ (.internal a.2)
    have h₁ : braidBefore β ++ [] = braidBefore β := List.append_nil _
    have h₂ : braidAfter β ++ (externalRow n c ++ []) = braidAfter β ++ externalRow n c := by
      rw [List.append_nil]
    have htr := heq_throughRow U V o c a.1 a.2 h₁
    exact ⟨heq_comp_cx
        (congrArg (fun u => (frontWord (alternatingSides o)
          (externalRow n c ++ neighbours a.1.castSucc (.internal a.2) :: u)).complex) h₁)
        (congrArg (fun u => (frontWord (alternatingSides o)
          (x :: (externalRow n c ++ u))).complex) h₁)
        (congrArg (fun u => (frontWord (alternatingSides o) (x :: u)).complex) h₂)
        htr.1
        (heq_map_cx (below (alternatingSides o) x.front)
          (congrArg (fun u => frontWord (alternatingSides o) (externalRow n c ++ u)) h₁)
          (congrArg (fun u => frontWord (alternatingSides o) u) h₂) ih.1),
      heq_comp_cx
        (congrArg (fun u => (backWord (alternatingSides o)
          (externalRow n c ++ neighbours a.1.castSucc (.internal a.2) :: u)).complex) h₁)
        (congrArg (fun u => (backWord (alternatingSides o)
          (x :: (externalRow n c ++ u))).complex) h₁)
        (congrArg (fun u => (backWord (alternatingSides o) (x :: u)).complex) h₂)
        htr.2
        (heq_map_cx (below (alternatingSides o) x.back)
          (congrArg (fun u => backWord (alternatingSides o) (externalRow n c ++ u)) h₁)
          (congrArg (fun u => backWord (alternatingSides o) u) h₂) ih.2)⟩

/-- For `l = []`, `throughBraidWithSuffix` recovers `SweepMap.throughBraid` on front and back. -/
theorem throughBraidWithSuffix_nil_eq {n : ℕ} (U : ∀ r, UprightMaps P k r)
    (V : ∀ r, TurnedMaps P k r) (o c : Bool) (β : List (Fin n × Bool))
    (h₁ : externalRow n c ++ braidBefore β = externalRow n c ++ (braidBefore β ++ []))
    (h₂ : braidAfter β ++ externalRow n c = braidAfter β ++ (externalRow n c ++ [])) :
    (h₁ ▸ h₂ ▸ throughBraidWithSuffix U V o c β []).front =
        (SweepMap.throughBraid U V o c β).front ∧
      (h₁ ▸ h₂ ▸ throughBraidWithSuffix U V o c β []).back =
        (SweepMap.throughBraid U V o c β).back := by
  have hrec := heq_eqRec_sweepMap h₁ h₂ (throughBraidWithSuffix U V o c β [])
  have hheq := throughBraidWithSuffix_nil_heq U V o c β
  exact ⟨eq_of_heq (hrec.1.trans hheq.1), eq_of_heq (hrec.2.trans hheq.2)⟩

/-- Equal-degree entrywise comparison for `SweepMap.throughBraid`. -/
theorem throughBraid_equal_grade_entry {n : ℕ} (U : ∀ r, UprightMaps P k r)
    (V : ∀ r, TurnedMaps P k r) (o c : Bool) (β : List (Fin n × Bool))
    (i : (frontWord (P := P) (k := k) (alternatingSides o)
      (externalRow n c ++ braidBefore β)).complex.X.ι)
    (j : (frontWord (P := P) (k := k) (alternatingSides o)
      (braidAfter β ++ externalRow n c)).complex.X.ι)
    (hf : (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).1 =
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).1) :
    (FoamCat.forgetDegree.mapMat_.map (SweepMap.throughBraid U V o c β).front.f :
        webs (frontWord (alternatingSides o) (externalRow n c ++ braidBefore β)) ⟶
          webs (frontWord (alternatingSides o) (braidAfter β ++ externalRow n c))) i j =
      ((wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).sign *
          (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).sign) •
        ((wordMatch (alternatingSides o) (externalRow n c ++ braidBefore β)).pullback
          (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
          (SweepMap.throughBraid U V o c β).back.f i j) :=
  sweepMap_equal_grade_entry (SweepMap.throughBraid U V o c β) i j hf

/-- **Section 4 Bundled Package (`WordMoveBraidSweepPackage`)**:
Unifies `WordMove`, `SweepMove`, and `BraidSweep` for an `(n + 1)`-strand braid word `β`, suffix
`l`, parity `o`, counting bit `c`, and upright/turned RIII maps `(U, V)`. -/
structure WordMoveBraidSweepPackage (n : ℕ) (o c : Bool) (β : List (Fin n × Bool))
    (l : List (SweepLetter (Fin (n + 2)))) where
  /-- The composite braid sweep `SweepMap` through `externalRow n c`. -/
  braidMap : SweepMap (alternatingSides o) P k
    (externalRow n c ++ braidBefore β) (braidAfter β ++ externalRow n c)
  /-- The suffix-generalized braid sweep `SweepMap` above `l`. -/
  braidSuffixMap : SweepMap (alternatingSides o) P k
    (externalRow n c ++ (braidBefore β ++ l)) (braidAfter β ++ (externalRow n c ++ l))
  /-- Exact `pairWeight` count-flip duality. -/
  pair_flip : ∀ c' a b : Bool, pairWeight (!c') b a = pairWeight c' a b
  /-- Exact `moveSign` and `reverseSign` factorizations in equal external degree. -/
  r3_signs : ∀ c' a b d a' b' d' : Bool,
    (pairWeight c' a b).2.1 = (pairWeight c' a' b').2.1 →
      moveSign ((a, b), d) ((d', a'), b') = (pairWeight c' a b).sign * (pairWeight c' a' b').sign ∧
      reverseSign ((d, b), a) ((b', a'), d') =
        (pairWeight c' a b).sign * (pairWeight c' a' b').sign
  /-- Length identities for `externalRow`, `braidBefore`, and `braidAfter`. -/
  lengths : (externalRow n c).length = n + 1 ∧
    (braidBefore β).length = β.length ∧ (braidAfter β).length = β.length
  /-- Both `braidBefore β` and `braidAfter β` have zero external weight. -/
  internal_zero_weight :
    (∀ i : (frontWord (P := P) (k := k) (alternatingSides o) (braidBefore β)).complex.X.ι,
        wordWeight (alternatingSides o) (braidBefore β) i = 0) ∧
      (∀ j : (frontWord (P := P) (k := k) (alternatingSides o) (braidAfter β)).complex.X.ι,
        wordWeight (alternatingSides o) (braidAfter β) j = 0)
  /-- Balanced external degrees on the source of `braidMap`. -/
  source_balance :
    ∀ i : (frontWord (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β)).complex.X.ι,
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).1 +
        (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).2.1 = 0
  /-- `SameParity` for both source and target word matches of `braidMap`. -/
  same_parity :
    (wordMatch (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β)).SameParity ∧
      (wordMatch (P := P) (k := k) (alternatingSides o)
        (braidAfter β ++ externalRow n c)).SameParity
  /-- Equal-degree entrywise agreement of `braidMap`. -/
  equal_grade :
    ∀ (i : (frontWord (P := P) (k := k) (alternatingSides o)
          (externalRow n c ++ braidBefore β)).complex.X.ι)
      (j : (frontWord (P := P) (k := k) (alternatingSides o)
          (braidAfter β ++ externalRow n c)).complex.X.ι),
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).1 =
        (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).1 →
      (FoamCat.forgetDegree.mapMat_.map braidMap.front.f :
          webs (frontWord (alternatingSides o) (externalRow n c ++ braidBefore β)) ⟶
            webs (frontWord (alternatingSides o) (braidAfter β ++ externalRow n c))) i j =
        ((wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).sign *
            (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).sign) •
          ((wordMatch (alternatingSides o) (externalRow n c ++ braidBefore β)).pullback
            (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
            braidMap.back.f i j)

/-- Canonical constructor for `WordMoveBraidSweepPackage`. -/
def wordMoveBraidSweepPackage {n : ℕ} (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r)
    (o c : Bool) (β : List (Fin n × Bool)) (l : List (SweepLetter (Fin (n + 2)))) :
    WordMoveBraidSweepPackage (P := P) (k := k) n o c β l where
  braidMap := SweepMap.throughBraid U V o c β
  braidSuffixMap := throughBraidWithSuffix U V o c β l
  pair_flip := pairWeight_flip_count
  r3_signs := fun c' a b d a' b' d' h =>
    ⟨moveSign_eq c' a b d a' b' d' h, reverseSign_eq c' a b d a' b' d' h⟩
  lengths := ⟨externalRow_length n c, (braidBefore_after_length β).1,
    (braidBefore_after_length β).2⟩
  internal_zero_weight := braidBefore_after_wordWeight_zero o β
  source_balance := wordWeight_balance (alternatingSides o) (externalRow n c ++ braidBefore β)
  same_parity := ⟨wordMatch_sameParity _ _, wordMatch_sameParity _ _⟩
  equal_grade := throughBraid_equal_grade_entry U V o c β

end BraidSweepBridge

end WordMoveSweepMoveAndBraid

/-!
### Section 5: Master Nested R2 & Braid-Word Sweep Coherence Assembly
-/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- **Master Bridge Theorem 1 (`nestedR2_to_wordPeel_bridge`)**:
Unifies all eight nested-RII and peeling leaves (`R2Sign`, `R2Comparison`, `R2Nested`,
`TransposeSign`, `NestedSign`, `PairCancel`, `NestedR2`, `WordPeel`), delivering simultaneously:
1. Single-bigon `edgeD_gamma_val` and round-trip front/back pullback agreement in matched
   exteriors `(H₁, H₁')`,
2. `TransposeSign` and palindromic support for arbitrary nested words `w : List (Site s)` with
   `turnbackPairs ≤ w.length`,
3. Matched-exterior front/back nested removal comparison in `(H₂, H₂')`, and
4. Sign-`1` transposed inverses AND `SweepAgreement` for both `frontPeel`/`backPeel` and
   generalized `frontSplit`/`backSplit`. -/
theorem nestedR2_to_wordPeel_bridge {D B C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    {H₁ H₁' : DiagramContext P k Bool D} (h₁ : H₁.Match H₁')
    (w : List (Site s)) {H₂ H₂' : DiagramContext P k C B} (h₂ : H₂.Match H₂')
    (x : SweepLetter C) (l u : List (SweepLetter C)) :
    ((edgeD (P := P) (k := k)).val ⬝ gamma.val =
        -((beta (P := P) (k := k)).val ⬝ edgeB.val).transpose ∧
      (h₁.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback
          (h₁.plug (r2Strands (P := P) (k := k)).mirrorMatch)
          ((H₁'.map backBigonEquiv.inv).f ≫ (H₁'.map backBigonEquiv.hom).f) =
        FoamCat.forgetDegree.mapMat_.map
          ((H₁.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f ≫
            (H₁.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands)
              bigonEquiv.hom).f)) ∧
    (TransposeSign (nestedCancel (P := P) (k := k) w).hom.f (nestedCancel w).inv.f
        (fun i : (outward (P := P) (k := k) w).complex.X.ι ×
          (inward (P := P) (k := k) w).complex.X.ι => (-1) ^ turnbackPairs w i.1 i.2) ∧
      (∀ i j, (nestedCancel (P := P) (k := k) w).hom.f i j ≠ 0 ∨
          (nestedCancel w).inv.f j i ≠ 0 → IsPalindromic w i.1 i.2) ∧
      (∀ i j, turnbackPairs (P := P) (k := k) w i j ≤ w.length)) ∧
    (∀ (i : (H₂.plug (nested (P := P) (k := k) w)).complex.X.ι)
        (j : (H₂.plug strandsDiagram).complex.X.ι) σ τ,
      ((H₂.map (nestedCancel w).hom).f i j).val
          (σ ∘ ((h₂.plug (nested w).mirrorMatch).web i).arc)
          (τ ∘ ((h₂.plug strandsDiagram.mirrorMatch).web j).arc) =
        (-1) ^ placedPairs H₂ w i * ((H₂'.map (mirrorEquiv (nestedCancel w)).hom).f
          ((h₂.plug (nested w).mirrorMatch).index i)
          ((h₂.plug strandsDiagram.mirrorMatch).index j)).val σ τ) ∧
    (TransposeSign (frontPeel (P := P) (k := k) s x l).hom.f (frontPeel s x l).inv.f (fun _ => 1) ∧
      TransposeSign (backPeel (P := P) (k := k) s x l).hom.f (backPeel s x l).inv.f (fun _ => 1) ∧
      SweepAgreement (wordMatch (P := P) (k := k) s (l ++ [x]))
        (stackMatch s (wordMatch s l) x.change)
        (frontPeel s x l).hom (backPeel s x l).hom
        (wordWeight s (l ++ [x])) (stackWeight s (wordWeight s l) x.weight) ∧
      SweepAgreement (wordMatch (P := P) (k := k) s (l ++ u))
        (stackMatch s (wordMatch s l) (wordMatch s u))
        (frontSplit s l u).hom (backSplit s l u).hom
        (wordWeight s (l ++ u)) (stackWeight s (wordWeight s l) (wordWeight s u))) := by
  let P₁ := r2SignNestedPackage (P := P) (k := k) h₁
  let P₂ := pairNestedPeelPackage (P := P) (k := k) s w h₂ x l
  exact ⟨⟨P₁.edgeD_gamma, P₁.roundtrip⟩,
    ⟨P₂.nested_sign, P₂.palindromic, P₂.pairs_bound⟩,
    P₂.placed_removal,
    ⟨P₂.front_peel_sign, P₂.back_peel_sign, P₂.peel_agree, split_sweepAgreement s l u⟩⟩

/-- **Master Bridge Theorem 2 (`sweepWord_iso_slide_braid_bridge`)**:
Unifies all seven sweep-word, isomorphism, sliding, and braid-RIII leaves (`SweepAgreement`,
`SweepWord`, `SweepIso`, `SweepSlide`, `WordMove`, `SweepMove`, `BraidSweep`), delivering
simultaneously:
1. Exact `wordWeight_balance` (`front + back = 0`) and `wordMatch_sameParity`,
2. Round-trip invertibility of disjoint crossing exchange `exchangeIso`,
3. `pairWeight` count-flip duality and equal-degree `moveSign`/`reverseSign` factorizations,
4. Full braid-word `SweepAgreement` for `throughBraid`, zero internal braid weight, and exact
   concatenation factorization `throughBraidWithSuffix_append_eq`. -/
theorem sweepWord_iso_slide_braid_bridge {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (p : List (SweepLetter C)) {w w' : List (SweepLetter C)} (f : SweepMap s P k w w')
    (u : List (SweepLetter C)) {x y : SweepLetter C} (hxy : x.Disjoint y)
    {n : ℕ} (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r)
    (o c : Bool) (β₁ β₂ : List (Fin n × Bool)) (l : List (SweepLetter (Fin (n + 2)))) :
    ((∀ i : (frontWord (P := P) (k := k) s (p ++ (w ++ u))).complex.X.ι,
        (wordWeight s (p ++ (w ++ u)) i).1 + (wordWeight s (p ++ (w ++ u)) i).2.1 = 0) ∧
      ((exchangeIso (P := P) (k := k) s hxy).trans (exchangeIso s hxy).symm).front.hom = 𝟙 _ ∧
      ((exchangeIso (P := P) (k := k) s hxy).trans (exchangeIso s hxy).symm).back.hom = 𝟙 _) ∧
    (∀ c' a b : Bool, pairWeight (!c') b a = pairWeight c' a b) ∧
    (SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore (β₁ ++ β₂)))
      (wordMatch (alternatingSides o) (braidAfter (β₁ ++ β₂) ++ externalRow n c))
      (SweepMap.throughBraid U V o c (β₁ ++ β₂)).front
      (SweepMap.throughBraid U V o c (β₁ ++ β₂)).back
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore (β₁ ++ β₂)))
      (wordWeight (alternatingSides o) (braidAfter (β₁ ++ β₂) ++ externalRow n c))) ∧
    ((throughBraidConcat U V o c β₁ β₂ l).front =
        (throughBraidWithSuffix U V o c (β₁ ++ β₂) l).front ∧
      (throughBraidConcat U V o c β₁ β₂ l).back =
        (throughBraidWithSuffix U V o c (β₁ ++ β₂) l).back) ∧
    (∀ i : (frontWord (P := P) (k := k) (alternatingSides o) (braidBefore (β₁ ++ β₂))).complex.X.ι,
      wordWeight (alternatingSides o) (braidBefore (β₁ ++ β₂)) i = 0) := by
  let P₃ := sweepWordIsoSlidePackage (P := P) (k := k) s p f u hxy
  let P₄ := wordMoveBraidSweepPackage (P := P) (k := k) U V o c (β₁ ++ β₂) l
  exact ⟨⟨P₃.weight_balance, P₃.exchange_roundtrip.1, P₃.exchange_roundtrip.2⟩,
    P₄.pair_flip,
    P₄.braidMap.agree,
    throughBraidWithSuffix_append_eq U V o c β₁ β₂ l,
    P₄.internal_zero_weight.1⟩

/-- **Top-Level Master Certificate (`SweepNestedR2BraidWordCertificate`)**:
Assembles all four section packages spanning all fifteen `SweepAround` RII, word-peeling,
sweep-agreement, sweep-isomorphism, and braid-word RIII leaf modules into a single typed record. -/
structure SweepNestedR2BraidWordCertificate
    {D B C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (H₁ H₁' : DiagramContext P k Bool D) (h₁ : H₁.Match H₁')
    (wSite : List (Site s))
    (H₂ H₂' : DiagramContext P k C B) (h₂ : H₂.Match H₂')
    (xPeel : SweepLetter C) (lPeel : List (SweepLetter C))
    (p w w' u : List (SweepLetter C)) (x y : SweepLetter C)
    (n : ℕ) (o c : Bool) (β : List (Fin n × Bool))
    (lBraid : List (SweepLetter (Fin (n + 2)))) where
  /-- Pillar 1: R2 signs, comparison, consecutive pullbacks, `TransposeSign`, `NestedSign`. -/
  r2SignNested : R2SignNestedPackage (P := P) (k := k) H₁ H₁' h₁
  /-- Pillar 2: Pair cancellation, nested R2 equivalence, and word peeling. -/
  pairNestedPeel : PairNestedPeelPackage (P := P) (k := k) s wSite H₂ H₂' h₂ xPeel lPeel
  /-- Pillar 3: Sweep agreement, sweep words, sweep isomorphisms, and disjoint slides. -/
  wordIsoSlide : SweepWordIsoSlidePackage (P := P) (k := k) s p w w' u x y
  /-- Pillar 4: Word moves, upright/turned RIII sweep moves, and braid-word sweep. -/
  wordMoveBraidSweep : WordMoveBraidSweepPackage (P := P) (k := k) n o c β lBraid

/-- Canonical constructor for `SweepNestedR2BraidWordCertificate`. -/
def sweepNestedR2BraidWordCertificate
    {D B C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    {H₁ H₁' : DiagramContext P k Bool D} (h₁ : H₁.Match H₁')
    (wSite : List (Site s))
    {H₂ H₂' : DiagramContext P k C B} (h₂ : H₂.Match H₂')
    (xPeel : SweepLetter C) (lPeel : List (SweepLetter C))
    (p : List (SweepLetter C)) {w w' : List (SweepLetter C)} (f : SweepMap s P k w w')
    (u : List (SweepLetter C)) {x y : SweepLetter C} (hxy : x.Disjoint y)
    {n : ℕ} (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r)
    (o c : Bool) (β : List (Fin n × Bool))
    (lBraid : List (SweepLetter (Fin (n + 2)))) :
    SweepNestedR2BraidWordCertificate (P := P) (k := k) s H₁ H₁' h₁ wSite H₂ H₂' h₂
      xPeel lPeel p w w' u x y n o c β lBraid where
  r2SignNested := r2SignNestedPackage h₁
  pairNestedPeel := pairNestedPeelPackage s wSite h₂ xPeel lPeel
  wordIsoSlide := sweepWordIsoSlidePackage s p f u hxy
  wordMoveBraidSweep := wordMoveBraidSweepPackage U V o c β lBraid

/-- **Top-Level Master Theorem (`sweepNestedR2BraidWord_full_assembly`)**:
Every `SweepNestedR2BraidWordCertificate` simultaneously delivers:
1. Single-bigon `edgeD_gamma_val` and round-trip front/back pullback agreement,
2. Nested RII `TransposeSign`, palindromic support, and `turnbackPairs ≤ wSite.length`,
3. Front/back peeling `TransposeSign` and `SweepAgreement`,
4. Whiskered word `wordWeight_balance` and round-trip disjoint crossing exchange,
5. Upright/turned RIII `pairWeight` count-flip duality and equal-degree sign factorizations, and
6. Full braid-word `SweepAgreement`, zero internal weight, and equal-degree entry comparison. -/
theorem sweepNestedR2BraidWord_full_assembly
    {D B C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}
    {H₁ H₁' : DiagramContext P k Bool D} {h₁ : H₁.Match H₁'}
    {wSite : List (Site s)}
    {H₂ H₂' : DiagramContext P k C B} {h₂ : H₂.Match H₂'}
    {xPeel : SweepLetter C} {lPeel : List (SweepLetter C)}
    {p w w' u : List (SweepLetter C)} {x y : SweepLetter C}
    {n : ℕ} {o c : Bool} {β : List (Fin n × Bool)}
    {lBraid : List (SweepLetter (Fin (n + 2)))}
    (cert : SweepNestedR2BraidWordCertificate (P := P) (k := k) s H₁ H₁' h₁ wSite H₂ H₂' h₂
      xPeel lPeel p w w' u x y n o c β lBraid) :
    ((edgeD (P := P) (k := k)).val ⬝ gamma.val =
        -((beta (P := P) (k := k)).val ⬝ edgeB.val).transpose ∧
      (h₁.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback
          (h₁.plug (r2Strands (P := P) (k := k)).mirrorMatch)
          ((H₁'.map backBigonEquiv.inv).f ≫ (H₁'.map backBigonEquiv.hom).f) =
        FoamCat.forgetDegree.mapMat_.map
          ((H₁.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f ≫
            (H₁.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands)
              bigonEquiv.hom).f)) ∧
    (TransposeSign (nestedCancel (P := P) (k := k) wSite).hom.f (nestedCancel wSite).inv.f
        (fun i : (outward (P := P) (k := k) wSite).complex.X.ι ×
          (inward (P := P) (k := k) wSite).complex.X.ι =>
          (-1) ^ turnbackPairs wSite i.1 i.2) ∧
      (∀ i j, (nestedCancel (P := P) (k := k) wSite).hom.f i j ≠ 0 ∨
          (nestedCancel wSite).inv.f j i ≠ 0 → IsPalindromic wSite i.1 i.2) ∧
      (∀ i j, turnbackPairs (P := P) (k := k) wSite i j ≤ wSite.length)) ∧
    (TransposeSign (frontPeel (P := P) (k := k) s xPeel lPeel).hom.f
        (frontPeel s xPeel lPeel).inv.f (fun _ => 1) ∧
      SweepAgreement (wordMatch (P := P) (k := k) s (lPeel ++ [xPeel]))
        (stackMatch s (wordMatch s lPeel) xPeel.change)
        (frontPeel s xPeel lPeel).hom (backPeel s xPeel lPeel).hom
        (wordWeight s (lPeel ++ [xPeel])) (stackWeight s (wordWeight s lPeel) xPeel.weight)) ∧
    ((∀ i : (frontWord (P := P) (k := k) s (p ++ (w ++ u))).complex.X.ι,
        (wordWeight s (p ++ (w ++ u)) i).1 + (wordWeight s (p ++ (w ++ u)) i).2.1 = 0) ∧
      (cert.wordIsoSlide.exchange.trans cert.wordIsoSlide.exchange.symm).front.hom = 𝟙 _ ∧
      (cert.wordIsoSlide.exchange.trans cert.wordIsoSlide.exchange.symm).back.hom = 𝟙 _) ∧
    ((∀ c' a b : Bool, pairWeight (!c') b a = pairWeight c' a b) ∧
      (∀ c' a b d a' b' d' : Bool,
        (pairWeight c' a b).2.1 = (pairWeight c' a' b').2.1 →
          moveSign ((a, b), d) ((d', a'), b') =
            (pairWeight c' a b).sign * (pairWeight c' a' b').sign ∧
          reverseSign ((d, b), a) ((b', a'), d') =
            (pairWeight c' a b).sign * (pairWeight c' a' b').sign)) ∧
    (SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β))
      (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
      cert.wordMoveBraidSweep.braidMap.front cert.wordMoveBraidSweep.braidMap.back
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β))
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c)) ∧
      (∀ i : (frontWord (P := P) (k := k) (alternatingSides o) (braidBefore β)).complex.X.ι,
        wordWeight (alternatingSides o) (braidBefore β) i = 0)) :=
  ⟨⟨cert.r2SignNested.edgeD_gamma, cert.r2SignNested.roundtrip⟩,
   ⟨cert.pairNestedPeel.nested_sign, cert.pairNestedPeel.palindromic,
     cert.pairNestedPeel.pairs_bound⟩,
   ⟨cert.pairNestedPeel.front_peel_sign, cert.pairNestedPeel.peel_agree⟩,
   ⟨cert.wordIsoSlide.weight_balance, cert.wordIsoSlide.exchange_roundtrip.1,
     cert.wordIsoSlide.exchange_roundtrip.2⟩,
   ⟨cert.wordMoveBraidSweep.pair_flip, cert.wordMoveBraidSweep.r3_signs⟩,
   ⟨cert.wordMoveBraidSweep.braidMap.agree,
     cert.wordMoveBraidSweep.internal_zero_weight.1⟩⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.SweepAround.SweepNestedR2BraidWordAssembly

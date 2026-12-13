/-
Paper F, Section 7 (Theorem F:7.1 & Corollary F:7.2): conditional skein-width upper bound over
`Gl2DiskTheory`, growth-exponent asymptotics, packed-copy bound, and distinctness of
connected-sum powers.
-/
module

public import ExoticS4.Paper.SkeinWidth.IntersectionData
public import ExoticS4.Paper.SkeinWidth.IteratedCopies
public import ExoticS4.Paper.SkeinWidth.RematchingCount

/-!
# Conditional assembly for Paper F, Section 7 (Theorem F:7.1 & Corollary F:7.2)

This file assembles the components of `ExoticS4/Paper/SkeinWidth/` into four conditional results
for Paper F, Section 7 (`F l.≈4283–4438`):

1. **Unified Theorem F:7.1 upper bound over `Gl2DiskTheory`** (`SkeinWidthUpperData`,
   `SkeinWidthUpperData.prefactor_le_exp`, `SkeinWidthUpperData.arrowCount_le_pow`,
   `SkeinWidthUpperData.log_one_add_widthDim_le`,
   `SkeinWidthUpperData.exists_log_one_add_widthDim_le`):
   packages the triangulation (`T` triangles, `B` gluing bars, `κ` interfaces of at most
   `2 e n` ends), the `exp (K₀ n²)` four-ball rank factor, the quadratic total arrow degree bound
   `N ≤ a n²`, and per-arrow `Gl2DiskTheory` Hom-rank counts (`Gl2DiskTheory.sum_finrank_hom_le`);
   combines `natCard_generatorTuples_le_exp` with the prefactor `F ≤ exp (K n²)` of
   `log_one_add_le_of_rematching` to obtain `log (1 + D n) ≤ C * n ^ 2 * log (2 + n)` with an
   explicit constant `C` for all `n ≥ 1`.

2. **Upper growth-exponent theorem & polynomial/sub-exponential vanishing**
   (`limsup_log_log_div_log_le_two`, `SkeinWidthUpperData.limsup_log_log_div_log_le_two`,
   `limsup_log_log_div_log_le_zero_of_subexp`, `limsup_log_log_div_log_le_zero_of_poly`,
   `zero_le_limsup_log_log_div_log`, `limsup_log_log_div_log_eq_zero_of_poly`):
   any nonnegative `D : ℕ → ℝ` obeying `log (1 + D n) ≤ C * n ^ 2 * log (2 + n)` for `n ≥ 1`
   has growth exponent `limsup (log (log (2 + D m)) / log m) ≤ 2` in `EReal`; sub-exponential
   or polynomial growth `D n ≤ A * (n + 1) ^ d` forces `limsup ≤ 0`, and `= 0` when `D n ≥ 1`.

3. **Conditional packed-copy bound from `Gl2DiskTheory` + `PackingTensors`**
   (`card_filter_add_one_le_exp_of_gl2DiskTheory`,
   `card_filter_add_one_le_exp_of_gl2DiskTheory_family`):
   combines `SkeinWidthUpperData`, `card_filter_sum_le_finrank` (via
   `linearIndependent_subsetTensor`), and `card_filter_add_one_le_exp` to deduce
   `#{i | A i ≤ a} + 1 ≤ exp (C * ⌊C' * a⌋₊ ^ 2 * log (2 + ⌊C' * a⌋₊))` directly from excision
   injectivity and `Gl2DiskTheory`.

4. **Conditional Lipschitz self-embedding obstruction & Corollary F:7.2 connected-sum distinctness**
   (`LipschitzSelfEmbeddingData`, `LipschitzSelfEmbeddingData.le_limsup_log_log_div_log`,
   `LipschitzSelfEmbeddingData.pos_lt_limsup_log_log_div_log`, `growth_exponent_sandwich`,
   `not_lipschitzSelfEmbedding_of_poly`, `HasLipschitzSelfEmbedding`,
   `nsmul_injective_of_lipschitzSelfEmbedding`,
   `nsmul_injective_of_poly_and_lipschitzSelfEmbedding`):
   combines `pairwise_disjoint_range_iterEmb`, `card_filter_sum_le_finrank`,
   `le_limsup_log_log_div_log_of_lipschitzWith`, and `nsmul_injective_of_add_self_ne` to prove
   `0 < log b / log (b * K ^ 2) ≤ limsup ...` and deduce `Function.Injective (fun m : ℕ => m • x)`
   in any additive connected-sum monoid satisfying the Corollary F:7.2 hypotheses.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SkeinWidth

open Filter Finset Real
open scoped ENNReal NNReal MeasureTheory TensorProduct

/-! ### Section 1: Unified Theorem F:7.1 upper bound over `Gl2DiskTheory` -/

section UpperBound

/-- Input data for the Theorem F:7.1 skein-width dimension upper bound over a `Gl2DiskTheory`:
a triangulation with `triangles` triangles, `bars` gluing bars, `κ` interfaces carrying at most
`2 * endSlope * n` total ends, a four-ball rank factor bounded by `exp (fourBallExp * n ^ 2)`,
total arrow degree bounded by `degreeSlope * n ^ 2`, and per-arrow multiplicity counts controlled
by the `Gl2DiskTheory` Hom-space ranks (Paper F, Theorem 7.1, F l.≈4283–4354). -/
structure SkeinWidthUpperData {k : Type} [Field k] (theory : Gl2DiskTheory k)
    (κ : Type*) [Fintype κ] where
  /-- Number `T` of triangles in the triangulation. -/
  triangles : ℕ
  /-- Number `B` of gluing bars. -/
  bars : ℕ
  /-- Linear slope `e` bounding half the total number of link ends across all interfaces. -/
  endSlope : ℕ
  /-- Quadratic slope `a` bounding the total arrow quantum degree across all bars. -/
  degreeSlope : ℕ
  /-- Exponential constant `K₀ ≥ 0` in the four-ball rank bound `≤ exp (K₀ * n ^ 2)`. -/
  fourBallExp : ℝ
  /-- Nonnegativity of `fourBallExp`. -/
  fourBallExpNonneg : 0 ≤ fourBallExp
  /-- Half the number of link ends on interface `i : κ` for intersection data `c` at width `n`. -/
  endCount : ℕ → (Fin triangles × Bool → ℕ) → κ → ℕ
  /-- Linear bound `∑ i, endCount n c i ≤ endSlope * n` on the total number of interface ends. -/
  sumEndCountLe : ∀ n c, c ∈ intersectionData triangles n → ∑ i, endCount n c i ≤ endSlope * n
  /-- The four-ball rank prefactor at width `n`. -/
  fourBallFactor : ℕ → ℝ
  /-- Nonnegativity of the four-ball rank prefactor. -/
  fourBallFactorNonneg : ∀ n, 0 ≤ fourBallFactor n
  /-- Exponential bound `fourBallFactor n ≤ exp (fourBallExp * n ^ 2)` for `n ≥ 1`. -/
  fourBallFactorLe : ∀ n, 1 ≤ n → fourBallFactor n ≤ Real.exp (fourBallExp * (n : ℝ) ^ 2)
  /-- Upper bound `N(n)` on the total arrow quantum degree at width `n`. -/
  totalDegree : ℕ → ℕ
  /-- Quadratic bound `totalDegree n ≤ degreeSlope * n ^ 2` for `n ≥ 1`. -/
  totalDegreeLe : ∀ n, 1 ≤ n → totalDegree n ≤ degreeSlope * n ^ 2
  /-- Per-arrow multiplicity bound `A_n(d)` for an arrow of quantum degree `d` at width `n`. -/
  arrowCount : ℕ → ℕ → ℝ
  /-- Nonnegativity of the per-arrow multiplicity bound. -/
  arrowCountNonneg : ∀ n d, 0 ≤ arrowCount n d
  /-- Control of each per-arrow multiplicity by a `Gl2DiskTheory` Hom-space rank sum over target
  matchings on an interface of at most `2 * endSlope * n` ends. -/
  arrowCountLeHomSum : ∀ n d, 1 ≤ n →
    ∃ (m : ℕ) (_ : m ≤ endSlope * n) (a : Matching m) (S : Finset (Matching m)),
      arrowCount n d ≤
        (∑ b ∈ S, Module.finrank k
          ↥(((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 d) : ℝ)
  /-- The skein-width dimension function `D(n)`. -/
  widthDim : ℕ → ℝ
  /-- Nonnegativity of `widthDim`. -/
  widthDimNonneg : ∀ n, 0 ≤ widthDim n
  /-- Counting bound on `widthDim n` from intersection data, matching generator tuples,
  four-ball ranks, and bar compositions. -/
  widthDimLe : ∀ n, 1 ≤ n →
    widthDim n ≤
      (Nat.card (Σ c : intersectionData triangles n, ∀ i : κ, Matching (endCount n c i)) : ℝ) *
        fourBallFactor n *
        ∑ c ∈ barCompositions bars (totalDegree n),
          ∏ i, ((c i).2.blocks.map (arrowCount n)).prod

variable {k : Type} [Field k] {theory : Gl2DiskTheory k} {κ : Type*} [Fintype κ]

/-- The combined exponential constant `K = K₀ + (1 + 2 e + 2 T) log 2` for the prefactor
combining intersection data, generator tuples, and four-ball ranks. -/
def SkeinWidthUpperData.prefactorExp (data : SkeinWidthUpperData theory κ) : ℝ :=
  data.fourBallExp + (1 + 2 * (data.endSlope : ℝ) + 2 * (data.triangles : ℝ)) * Real.log 2

/-- The explicit constant `C` in Theorem F:7.1,
`log (1 + D n) ≤ C * n ^ 2 * log (2 + n)` for `n ≥ 1`. -/
def SkeinWidthUpperData.upperConst (data : SkeinWidthUpperData theory κ) : ℝ :=
  1 + data.prefactorExp + 2 * (data.degreeSlope : ℝ) + (data.bars : ℝ) +
    9 * ((data.endSlope : ℝ) + 1) * (data.degreeSlope : ℝ)

/-- The combined prefactor exponent `prefactorExp` is nonnegative. -/
theorem SkeinWidthUpperData.prefactorExp_nonneg (data : SkeinWidthUpperData theory κ) :
    0 ≤ data.prefactorExp := by
  unfold SkeinWidthUpperData.prefactorExp
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 := data.fourBallExpNonneg
  positivity

/-- The explicit Theorem F:7.1 constant `upperConst` is nonnegative. -/
theorem SkeinWidthUpperData.upperConst_nonneg (data : SkeinWidthUpperData theory κ) :
    0 ≤ data.upperConst := by
  unfold SkeinWidthUpperData.upperConst
  have hK := data.prefactorExp_nonneg
  positivity

/-- Combining `IntersectionData.natCard_generatorTuples_le_exp` with the four-ball rank factor gives
the combined prefactor bound `F n ≤ exp (prefactorExp * n ^ 2)` for all `n ≥ 1`. -/
theorem SkeinWidthUpperData.prefactor_le_exp (data : SkeinWidthUpperData theory κ)
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (Σ c : intersectionData data.triangles n,
        ∀ i : κ, Matching (data.endCount n c i)) : ℝ) * data.fourBallFactor n ≤
      Real.exp (data.prefactorExp * (n : ℝ) ^ 2) := by
  have hgen := natCard_generatorTuples_le_exp (data.endCount n) (data.sumEndCountLe n)
  have h4 := data.fourBallFactorLe n hn
  have hmul :
      (Nat.card (Σ c : intersectionData data.triangles n,
          ∀ i : κ, Matching (data.endCount n c i)) : ℝ) * data.fourBallFactor n ≤
        Real.exp ((Real.log 2 + 2 * (data.endSlope : ℝ) * Real.log 2) * (n : ℝ) +
          2 * (data.triangles : ℝ) * Real.log 2) *
        Real.exp (data.fourBallExp * (n : ℝ) ^ 2) :=
    mul_le_mul hgen h4 (data.fourBallFactorNonneg n) (Real.exp_pos _).le
  refine hmul.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  unfold SkeinWidthUpperData.prefactorExp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1le : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcoeff1 : 0 ≤ Real.log 2 + 2 * (data.endSlope : ℝ) * Real.log 2 := by positivity
  have hcoeff2 : 0 ≤ 2 * (data.triangles : ℝ) * Real.log 2 := by positivity
  have hlin : (Real.log 2 + 2 * (data.endSlope : ℝ) * Real.log 2) * (n : ℝ) ≤
      (Real.log 2 + 2 * (data.endSlope : ℝ) * Real.log 2) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hnle hcoeff1
  have hconst : 2 * (data.triangles : ℝ) * Real.log 2 ≤
      (2 * (data.triangles : ℝ) * Real.log 2) * (n : ℝ) ^ 2 :=
    le_mul_of_one_le_right hcoeff2 h1le
  linarith

/-- Combining `Gl2DiskTheory.sum_finrank_hom_le` with the per-arrow bound gives
`arrowCount n d ≤ (2 * (endSlope * n) + 2) ^ (9 * d)` for all `n ≥ 1` and `d : ℕ`. -/
theorem SkeinWidthUpperData.arrowCount_le_pow (data : SkeinWidthUpperData theory κ)
    {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    data.arrowCount n d ≤ ((2 * (data.endSlope * n) + 2 : ℕ) : ℝ) ^ (9 * d) := by
  obtain ⟨m, hm, a, S, hle⟩ := data.arrowCountLeHomSum n d hn
  have hhom := theory.sum_finrank_hom_le a d S
  have hhomR :
      (∑ b ∈ S, Module.finrank k
        ↥(((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 d) : ℝ) ≤
      ((2 * m + 2 : ℕ) : ℝ) ^ (9 * d) := by
    exact_mod_cast hhom
  have hpow : ((2 * m + 2 : ℕ) : ℝ) ^ (9 * d) ≤
      ((2 * (data.endSlope * n) + 2 : ℕ) : ℝ) ^ (9 * d) := by
    gcongr
  exact hle.trans (hhomR.trans hpow)

/-- **Unified Theorem F:7.1 upper bound over `Gl2DiskTheory`** (Paper F, Theorem 7.1,
F l.≈4283–4354), with explicit constant `data.upperConst`:
for all `n ≥ 1`, `log (1 + D n) ≤ data.upperConst * n ^ 2 * log (2 + n)`. -/
theorem SkeinWidthUpperData.log_one_add_widthDim_le (data : SkeinWidthUpperData theory κ)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (1 + data.widthDim n) ≤
      data.upperConst * (n : ℝ) ^ 2 * Real.log (2 + (n : ℝ)) := by
  have hlist : ∀ l : List ℕ,
      (l.map (data.arrowCount n)).prod ≤
        (l.map fun d => ((2 * (data.endSlope * n) + 2 : ℕ) : ℝ) ^ (9 * d)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons, List.prod_cons]
      refine mul_le_mul (data.arrowCount_le_pow hn d) ih ?_ (by positivity)
      refine List.prod_nonneg fun x hx => ?_
      obtain ⟨d', -, rfl⟩ := List.mem_map.1 hx
      exact data.arrowCountNonneg n d'
  have hsum :
      ∑ c ∈ barCompositions data.bars (data.totalDegree n),
          ∏ i, ((c i).2.blocks.map (data.arrowCount n)).prod ≤
        ∑ c ∈ barCompositions data.bars (data.totalDegree n),
          ∏ i, ((c i).2.blocks.map fun d =>
            ((2 * (data.endSlope * n) + 2 : ℕ) : ℝ) ^ (9 * d)).prod := by
    refine Finset.sum_le_sum fun c _ => ?_
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => hlist (c i).2.blocks)
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
    exact data.arrowCountNonneg n d
  have hD :
      data.widthDim n ≤
        ((Nat.card (Σ c : intersectionData data.triangles n,
            ∀ i : κ, Matching (data.endCount n c i)) : ℝ) * data.fourBallFactor n) *
          ∑ c ∈ barCompositions data.bars (data.totalDegree n),
            ∏ i, ((c i).2.blocks.map fun d =>
              ((2 * (data.endSlope * n) + 2 : ℕ) : ℝ) ^ (9 * d)).prod :=
    (data.widthDimLe n hn).trans
      (mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (Nat.cast_nonneg _) (data.fourBallFactorNonneg n)))
  simpa [SkeinWidthUpperData.upperConst] using
    log_one_add_le_of_rematching (M := data.endSlope * n) hn data.prefactorExp_nonneg le_rfl
      (data.totalDegreeLe n hn) (data.prefactor_le_exp hn) (data.widthDimNonneg n) hD

/-- Existential-constant form of Theorem F:7.1 over `Gl2DiskTheory`: there exists `C ≥ 0` such
that `log (1 + D n) ≤ C * n ^ 2 * log (2 + n)` for all `n ≥ 1`. -/
theorem SkeinWidthUpperData.exists_log_one_add_widthDim_le
    (data : SkeinWidthUpperData theory κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (1 + data.widthDim n) ≤ C * (n : ℝ) ^ 2 * Real.log (2 + (n : ℝ)) :=
  ⟨data.upperConst, data.upperConst_nonneg, fun _ hn => data.log_one_add_widthDim_le hn⟩

end UpperBound

/-! ### Section 2: Upper growth-exponent theorem and polynomial/sub-exponential vanishing -/

section GrowthExponent

/-- The growth exponent `limsup_{m → ∞} log (log (2 + D m)) / log m` in `EReal`. -/
abbrev growthExponent (D : ℕ → ℝ) : EReal :=
  Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
    Filter.atTop

/-- If a real sequence satisfies `f m ≤ L + ε` eventually for every `ε > 0`, then its `EReal`
limsup is at most `L`. -/
theorem limsup_coe_le_of_forall_pos_eventually_le {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in Filter.atTop, f m ≤ L + ε) :
    Filter.limsup (fun m : ℕ => (f m : EReal)) Filter.atTop ≤ (L : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hLr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hLr' : L < r := EReal.coe_lt_coe_iff.1 hLr
  have hle : Filter.limsup (fun m : ℕ => (f m : EReal)) Filter.atTop ≤ (r : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h (r - L) (sub_pos.2 hLr')] with m hm
    exact EReal.coe_le_coe_iff.2 (by linarith)
  exact hr.not_ge hle

/-- For any constant `c : ℝ` and any `ε > 0`, eventually `c + log (log m) ≤ ε * log m`. -/
theorem eventually_add_log_log_le_mul_log (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, c + Real.log (Real.log (m : ℝ)) ≤ ε * Real.log (m : ℝ) := by
  have htend : Tendsto (fun m : ℕ => Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM := htend.eventually_ge_atTop (2 * (c - Real.log (ε / 2)) / ε)
  filter_upwards [Filter.eventually_ge_atTop 2, hM] with m hm2 hmM
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hε2 : 0 < ε / 2 := half_pos hε
  have hprod : 0 < (ε / 2) * Real.log (m : ℝ) := mul_pos hε2 hu
  have hlog : Real.log ((ε / 2) * Real.log (m : ℝ)) ≤ (ε / 2) * Real.log (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hprod
  rw [Real.log_mul hε2.ne' hu.ne'] at hlog
  have htail : c - Real.log (ε / 2) ≤ (ε / 2) * Real.log (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hmM hε2.le
    have hsimp : ε / 2 * (2 * (c - Real.log (ε / 2)) / ε) = c - Real.log (ε / 2) := by
      field_simp [hε.ne']
    linarith
  linarith

/-- **Upper growth-exponent theorem** (Paper F, Theorem 7.1 consequence): any nonnegative function
`D : ℕ → ℝ` obeying `log (1 + D n) ≤ C * n ^ 2 * log (2 + n)` for `n ≥ 1` has growth exponent
at most `2`:
`limsup_{m → ∞} log (log (2 + D m)) / log m ≤ 2` in `EReal`. -/
theorem limsup_log_log_div_log_le_two {D : ℕ → ℝ} {C : ℝ} (hD0 : ∀ n, 0 ≤ D n)
    (hlog : ∀ n, 1 ≤ n → Real.log (1 + D n) ≤ C * (n : ℝ) ^ 2 * Real.log (2 + (n : ℝ))) :
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
      Filter.atTop ≤ 2 := by
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  rw [h2]
  refine limsup_coe_le_of_forall_pos_eventually_le fun ε hε => ?_
  set C' : ℝ := max C 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have hCC' : C ≤ C' := le_max_left _ _
  filter_upwards [Filter.eventually_ge_atTop 2,
    eventually_add_log_log_le_mul_log (Real.log (2 * (C' + 1))) hε] with m hm2 haux
  have hm1 : 1 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hDpos : 0 < 1 + D m := by linarith [hD0 m]
  have h2Dpos : 0 < Real.log (2 + D m) := Real.log_pos (by linarith [hD0 m])
  have hlog2D : Real.log (2 + D m) ≤ Real.log 2 + Real.log (1 + D m) := by
    rw [← Real.log_mul (by norm_num) hDpos.ne']
    exact Real.log_le_log (by linarith [hD0 m]) (by linarith [hD0 m])
  have hlog2m : Real.log (2 + (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
    have hsq : 2 + (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 + (m : ℝ)) ≤ Real.log ((m : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog2le : Real.log 2 ≤ (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) := by
    have h1 : Real.log 2 ≤ Real.log (2 + (m : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2' : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact h1.trans (le_mul_of_one_le_left (Real.log_nonneg (by linarith)) h2')
  have hCbound : Real.log (1 + D m) ≤ C' * (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) :=
    (hlog m hm1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _)) (Real.log_nonneg (by linarith)))
  have hstep : Real.log (2 + D m) ≤ (2 * (C' + 1)) * (m : ℝ) ^ 2 * Real.log (m : ℝ) := by
    have h1 : Real.log (2 + D m) ≤ (C' + 1) * (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) := by
      linarith
    have h2' : (C' + 1) * (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) ≤
        (C' + 1) * (m : ℝ) ^ 2 * (2 * Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog2m (by positivity)
    linarith
  have hloglog : Real.log (Real.log (2 + D m)) ≤
      Real.log (2 * (C' + 1)) + 2 * Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
    have hpos1 : (0 : ℝ) < 2 * (C' + 1) := by positivity
    have hpos2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    calc Real.log (Real.log (2 + D m))
        ≤ Real.log ((2 * (C' + 1)) * (m : ℝ) ^ 2 * Real.log (m : ℝ)) :=
          Real.log_le_log h2Dpos hstep
      _ = Real.log (2 * (C' + 1)) + 2 * Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hu.ne',
            Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow]
          norm_num
  exact (div_le_iff₀ hu).2 (by linarith)

/-- Every `SkeinWidthUpperData` over `Gl2DiskTheory` has growth exponent at most `2`. -/
theorem SkeinWidthUpperData.limsup_log_log_div_log_le_two {k : Type} [Field k]
    {theory : Gl2DiskTheory k} {κ : Type*} [Fintype κ]
    (data : SkeinWidthUpperData theory κ) :
    Filter.limsup (fun m : ℕ =>
        ((Real.log (Real.log (2 + data.widthDim m)) / Real.log m : ℝ) : EReal))
      Filter.atTop ≤ 2 :=
  SkeinWidth.limsup_log_log_div_log_le_two data.widthDimNonneg fun _ hn =>
    data.log_one_add_widthDim_le hn

/-- **Sub-exponential growth forces nonpositive growth exponent**: if `0 ≤ D n` and for every
`α > 0`, eventually `log (2 + D n) ≤ n ^ α`, then
`limsup_{m → ∞} log (log (2 + D m)) / log m ≤ 0` in `EReal`. -/
theorem limsup_log_log_div_log_le_zero_of_subexp {D : ℕ → ℝ} (hD0 : ∀ n, 0 ≤ D n)
    (hsub : ∀ α : ℝ, 0 < α → ∀ᶠ m : ℕ in Filter.atTop, Real.log (2 + D m) ≤ (m : ℝ) ^ α) :
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
      Filter.atTop ≤ 0 := by
  have h0 : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [h0]
  refine limsup_coe_le_of_forall_pos_eventually_le fun ε hε => ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hsub ε hε] with m hm2 hmle
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have h2Dpos : 0 < Real.log (2 + D m) := Real.log_pos (by linarith [hD0 m])
  have hloglog : Real.log (Real.log (2 + D m)) ≤ ε * Real.log (m : ℝ) := by
    calc Real.log (Real.log (2 + D m))
        ≤ Real.log ((m : ℝ) ^ ε) := Real.log_le_log h2Dpos hmle
      _ = ε * Real.log (m : ℝ) := by rw [Real.log_rpow hmpos]
  simpa using (div_le_iff₀ hu).2 hloglog

/-- **Polynomial growth forces nonpositive growth exponent**: if `0 ≤ D n` and
`D n ≤ A * (n + 1) ^ d`, then `limsup_{m → ∞} log (log (2 + D m)) / log m ≤ 0` in `EReal`. -/
theorem limsup_log_log_div_log_le_zero_of_poly {D : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (hD0 : ∀ n, 0 ≤ D n) (hpoly : ∀ n, D n ≤ A * ((n : ℝ) + 1) ^ d) :
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
      Filter.atTop ≤ 0 := by
  have h0 : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [h0]
  refine limsup_coe_le_of_forall_pos_eventually_le fun ε hε => ?_
  set A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right _ _
  have hAA' : A ≤ A' := le_max_left _ _
  set B : ℝ := Real.log (2 + A') + (d : ℝ) * Real.log 2 + (d : ℝ) + 1
  have hBpos : 0 < B := by
    have h1 : 0 ≤ Real.log (2 + A') := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_add_log_log_le_mul_log (Real.log B) hε] with m hm3 haux
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1le_u : 1 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hmpos]
    linarith [Real.exp_one_lt_d9]
  have hu : 0 < Real.log (m : ℝ) := by linarith
  have h2Dpos : 0 < Real.log (2 + D m) := Real.log_pos (by linarith [hD0 m])
  have hstep1 : 2 + D m ≤ (2 + A') * (2 * (m : ℝ)) ^ d := by
    have hpow1 : (1 : ℝ) ≤ (2 * (m : ℝ)) ^ d := one_le_pow₀ (by linarith)
    have hpow2 : ((m : ℝ) + 1) ^ d ≤ (2 * (m : ℝ)) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have hDle : D m ≤ A' * (2 * (m : ℝ)) ^ d :=
      (hpoly m).trans ((mul_le_mul_of_nonneg_right hAA' (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow2 (by linarith)))
    nlinarith
  have hstep2 : Real.log (2 + D m) ≤ B * Real.log (m : ℝ) := by
    have h1 : Real.log (2 + D m) ≤
        Real.log (2 + A') + (d : ℝ) * Real.log 2 + (d : ℝ) * Real.log (m : ℝ) := by
      calc Real.log (2 + D m)
          ≤ Real.log ((2 + A') * (2 * (m : ℝ)) ^ d) :=
            Real.log_le_log (by linarith [hD0 m]) hstep1
        _ = Real.log (2 + A') + (d : ℝ) * Real.log 2 + (d : ℝ) * Real.log (m : ℝ) := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
              Real.log_mul (by norm_num) hmpos.ne']
            ring
    have hc : 0 ≤ Real.log (2 + A') + (d : ℝ) * Real.log 2 := by
      have h1' : 0 ≤ Real.log (2 + A') := Real.log_nonneg (by linarith)
      have h2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hc_mul : Real.log (2 + A') + (d : ℝ) * Real.log 2 ≤
        (Real.log (2 + A') + (d : ℝ) * Real.log 2) * Real.log (m : ℝ) :=
      le_mul_of_one_le_right hc h1le_u
    nlinarith
  have hloglog : Real.log (Real.log (2 + D m)) ≤ Real.log B + Real.log (Real.log (m : ℝ)) := by
    calc Real.log (Real.log (2 + D m))
        ≤ Real.log (B * Real.log (m : ℝ)) := Real.log_le_log h2Dpos hstep2
      _ = Real.log B + Real.log (Real.log (m : ℝ)) := Real.log_mul hBpos.ne' hu.ne'
  simpa using (div_le_iff₀ hu).2 (by linarith)

/-- If eventually `1 ≤ D m`, then the growth exponent is at least `0`. -/
theorem zero_le_limsup_log_log_div_log {D : ℕ → ℝ}
    (hD1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ D m) :
    (0 : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop := by
  refine Filter.le_limsup_of_frequently_le ?_
  refine Filter.Eventually.frequently ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hD1] with m hm2 hm1
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log (2 + D m) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hloglog0 : 0 ≤ Real.log (Real.log (2 + D m)) := Real.log_nonneg hlog1
  exact EReal.coe_le_coe_iff.2 (div_nonneg hloglog0 hu.le)

/-- **Exact vanishing of the growth exponent under polynomial growth**: if `1 ≤ D n` and
`D n ≤ A * (n + 1) ^ d` for all `n`, then
`limsup_{m → ∞} log (log (2 + D m)) / log m = 0` in `EReal`. -/
theorem limsup_log_log_div_log_eq_zero_of_poly {D : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (hD1 : ∀ n, 1 ≤ D n) (hpoly : ∀ n, D n ≤ A * ((n : ℝ) + 1) ^ d) :
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
      Filter.atTop = 0 :=
  le_antisymm
    (limsup_log_log_div_log_le_zero_of_poly (fun n => by linarith [hD1 n]) hpoly)
    (zero_le_limsup_log_log_div_log (Filter.Eventually.of_forall hD1))

end GrowthExponent

/-! ### Section 3: Conditional packed-copy bound from `Gl2DiskTheory` + `PackingTensors` -/

section PackedCopyBound

/-- Conditional packed-copy bound (Paper F, Theorem 7.1 + Corollary 7.2, F l.≈4374–4387,
4411–4420): combining `SkeinWidthUpperData` over a `Gl2DiskTheory` with `PackingTensors`
(`card_filter_sum_le_finrank`, via `linearIndependent_subsetTensor`) and
`card_filter_add_one_le_exp` yields the explicit exponential bound
`#{i | A i ≤ a} + 1 ≤ exp (C * ⌊C' * a⌋₊ ^ 2 * log (2 + ⌊C' * a⌋₊))` directly from excision
injectivity and `Gl2DiskTheory`. -/
theorem card_filter_add_one_le_exp_of_gl2DiskTheory {k : Type} [Field k]
    {theory : Gl2DiskTheory k} {κ : Type*} [Fintype κ]
    (data : SkeinWidthUpperData theory κ) (hD0 : data.widthDim 0 ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U W : Type*} {V : ι → Type*}
    [AddCommGroup U] [Module k U] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [AddCommGroup W] [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i])
    (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W) (hf : Function.Injective f)
    (S : Submodule k W) [FiniteDimensional k S] (A : ι → ℝ) {C' a : ℝ} (ha : 0 ≤ a)
    (hS : ∀ I : Finset ι, ∑ i ∈ I, A i ≤ a → f (subsetTensor k u v w I) ∈ S)
    (hdim : (Module.finrank k S : ℝ) ≤ data.widthDim ⌊C' * a⌋₊) :
    (#{i | A i ≤ a} : ℝ) + 1 ≤
      Real.exp (data.upperConst * (⌊C' * a⌋₊ : ℝ) ^ 2 * Real.log (2 + (⌊C' * a⌋₊ : ℝ))) := by
  have hpack : (#{I : Finset ι | ∑ i ∈ I, A i ≤ a} : ℝ) ≤ data.widthDim ⌊C' * a⌋₊ :=
    (Nat.cast_le.2 (card_filter_sum_le_finrank hu hvw f hf S A a hS)).trans hdim
  exact card_filter_add_one_le_exp A ha hpack hD0 fun m hm => data.log_one_add_widthDim_le hm

/-- Uniform-in-area family form of `card_filter_add_one_le_exp_of_gl2DiskTheory`: given a family
of finite-dimensional width subspaces `S n` with `dim (S n) ≤ data.widthDim n` and excision
membership at every area bound `a ≥ 0`, both the dimension bound
`#{i | A i ≤ a} + 1 ≤ dim (S ⌊C' * a⌋₊)` and the exponential `Gl2DiskTheory` bound hold for all
`a ≥ 0`. -/
theorem card_filter_add_one_le_exp_of_gl2DiskTheory_family {k : Type} [Field k]
    {theory : Gl2DiskTheory k} {κ : Type*} [Fintype κ]
    (data : SkeinWidthUpperData theory κ) (hD0 : data.widthDim 0 ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U W : Type*} {V : ι → Type*}
    [AddCommGroup U] [Module k U] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [AddCommGroup W] [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i])
    (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W) (hf : Function.Injective f)
    (S : ℕ → Submodule k W) [∀ n, FiniteDimensional k (S n)] (A : ι → ℝ) (C' : ℝ)
    (hS : ∀ a : ℝ, 0 ≤ a → ∀ I : Finset ι, ∑ i ∈ I, A i ≤ a →
      f (subsetTensor k u v w I) ∈ S ⌊C' * a⌋₊)
    (hdim : ∀ n, (Module.finrank k (S n) : ℝ) ≤ data.widthDim n) {a : ℝ} (ha : 0 ≤ a) :
    #{i | A i ≤ a} + 1 ≤ Module.finrank k (S ⌊C' * a⌋₊) ∧
      (#{i | A i ≤ a} : ℝ) + 1 ≤
        Real.exp (data.upperConst * (⌊C' * a⌋₊ : ℝ) ^ 2 * Real.log (2 + (⌊C' * a⌋₊ : ℝ))) :=
  ⟨card_filter_add_one_le_finrank hu hvw f hf (S ⌊C' * a⌋₊) A ha (hS a ha),
    card_filter_add_one_le_exp_of_gl2DiskTheory data hD0 hu hvw f hf (S ⌊C' * a⌋₊) A ha
      (hS a ha) (hdim ⌊C' * a⌋₊)⟩

end PackedCopyBound

/-! ### Section 4: Lipschitz self-embedding obstruction & Corollary F:7.2 connected-sum powers -/

section SelfEmbeddingAndPowers

universe u v w

/-- Data for a space `X` admitting `branching > 1` pairwise disjoint `lipConst`-Lipschitz
self-embeddings (`lipConst > 1`) together with excision packing of any finite pairwise-disjoint
family of embeddings into finite-dimensional width subspaces of `W` whose dimensions are bounded
by `widthDim` (Paper F, Corollary 7.2, F l.≈4388–4438). -/
structure LipschitzSelfEmbeddingData (k : Type) [Field k] (X : Type v) [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (W : Type w) [AddCommGroup W] [Module k W]
    (widthDim : ℕ → ℝ) where
  /-- Branching number `b > 1` of disjoint self-embeddings. -/
  branching : ℕ
  /-- Proof that `1 < branching`. -/
  oneLtBranching : 1 < branching
  /-- Common Lipschitz constant `K > 1` of the self-embeddings. -/
  lipConst : ℝ≥0
  /-- Proof that `1 < lipConst`. -/
  oneLtLipConst : 1 < lipConst
  /-- The `b` self-embeddings `eᵢ : X → X`. -/
  emb : Fin branching → X → X
  /-- Each self-embedding is injective. -/
  embInjective : ∀ i, Function.Injective (emb i)
  /-- The self-embeddings have pairwise disjoint ranges. -/
  embDisjoint : Pairwise fun i j => Disjoint (Set.range (emb i)) (Set.range (emb j))
  /-- Each self-embedding is `K`-Lipschitz. -/
  embLipschitz : ∀ i, LipschitzWith lipConst (emb i)
  /-- The fixed surface `S ⊆ X` whose copies carry independent skein classes. -/
  surface : Set X
  /-- The surface has finite two-dimensional Hausdorff measure. -/
  surfaceFiniteArea : μH[2] surface ≠ ∞
  /-- Area-to-width slope `C' ≥ 0`. -/
  areaSlope : ℝ
  /-- Nonnegativity of the area-to-width slope. -/
  areaSlopeNonneg : 0 ≤ areaSlope
  /-- Width subspaces of the skein module `W`. -/
  widthSubspace : ℕ → Submodule k W
  /-- Each width subspace is finite-dimensional. -/
  widthSubspaceFinite : ∀ n, FiniteDimensional k (widthSubspace n)
  /-- Dimension bound `dim (widthSubspace n) ≤ widthDim n`. -/
  finrankLeWidthDim : ∀ n, (Module.finrank k (widthSubspace n) : ℝ) ≤ widthDim n
  /-- Excision packing for any finite pairwise-disjoint family of embeddings `g : Fin r → X → X`:
  produces piece modules `U`, `V`, nonzero vacuum `u`, independent pairs `(vᵢ, wᵢ)`, and an
  injective linear map sending every subset tensor of total area `≤ a` into
  `widthSubspace ⌊areaSlope * a⌋₊`. -/
  excision : ∀ (r : ℕ) (g : Fin r → X → X),
    (Pairwise fun i j => Disjoint (Set.range (g i)) (Set.range (g j))) →
    ∀ a : ℝ,
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module k U)
      (V : Fin r → Type u) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module k (V i))
      (u : U) (v w : ∀ i, V i)
      (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W),
      u ≠ 0 ∧ (∀ i, LinearIndependent k ![v i, w i]) ∧ Function.Injective f ∧
      (∀ I : Finset (Fin r),
        ∑ i ∈ I, (μH[2] (g i '' surface)).toReal ≤ a →
        f (subsetTensor k u v w I) ∈ widthSubspace ⌊areaSlope * a⌋₊)

/-- For `b > 1` and `K > 1`, the Lipschitz packing growth exponent `log b / log (b * K ^ 2)` is
strictly positive. -/
theorem log_div_log_mul_sq_pos {b : ℕ} {K : ℝ≥0} (hb : 1 < b) (hK : 1 < K) :
    0 < Real.log (b : ℝ) / Real.log ((b : ℝ) * (K : ℝ) ^ 2) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hKR : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK2 : (1 : ℝ) < (K : ℝ) ^ 2 := one_lt_pow₀ hKR two_ne_zero
  exact div_pos (Real.log_pos hbR) (Real.log_pos (by nlinarith))

/-- At iteration step `kStep`, combining `pairwise_disjoint_range_iterEmb` with excision and
`card_filter_sum_le_finrank` gives the packing inequality for the `b ^ kStep` iterated copies. -/
theorem LipschitzSelfEmbeddingData.packing_iterEmb {k : Type} [Field k] {X : Type v}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type w} [AddCommGroup W]
    [Module k W] {D : ℕ → ℝ} (E : LipschitzSelfEmbeddingData.{u} k X W D) (kStep : ℕ) :
    (#{I : Finset (Fin (E.branching ^ kStep)) |
        ∑ i ∈ I, (μH[2] (iterEmb E.emb (finFunctionFinEquiv.symm i) '' E.surface)).toReal ≤
          (μH[2] E.surface).toReal * ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) ^ kStep} : ℝ) ≤
      D ⌊E.areaSlope *
        ((μH[2] E.surface).toReal * ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) ^ kStep)⌋₊ := by
  have hdisj := pairwise_disjoint_range_iterEmb E.embInjective E.embDisjoint kStep
  obtain ⟨U, _, _, V, _, _, u, v, w, f, hu, hvw, hf, hS⟩ :=
    E.excision (E.branching ^ kStep)
      (fun i => iterEmb E.emb (finFunctionFinEquiv.symm i)) hdisj
      ((μH[2] E.surface).toReal * ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) ^ kStep)
  have := E.widthSubspaceFinite
    ⌊E.areaSlope *
      ((μH[2] E.surface).toReal * ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) ^ kStep)⌋₊
  have hcard := card_filter_sum_le_finrank hu hvw f hf (E.widthSubspace _) _ _ hS
  exact (Nat.cast_le.2 hcard).trans (E.finrankLeWidthDim _)

/-- Conditional Lipschitz self-embedding lower bound (Paper F, Corollary 7.2, F l.≈4388–4430):
iterating the `b` disjoint `K`-Lipschitz self-embeddings and applying `PackingTensors` excision
gives `log b / log (b * K ^ 2) ≤ limsup_{m → ∞} log (log (2 + D m)) / log m`. -/
theorem LipschitzSelfEmbeddingData.le_limsup_log_log_div_log {k : Type} [Field k] {X : Type v}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type w} [AddCommGroup W]
    [Module k W] {D : ℕ → ℝ} (E : LipschitzSelfEmbeddingData.{u} k X W D) :
    ((Real.log (E.branching : ℝ) /
        Real.log ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop :=
  le_limsup_log_log_div_log_of_lipschitzWith E.oneLtBranching E.oneLtLipConst
    E.areaSlopeNonneg E.embLipschitz E.surfaceFiniteArea E.packing_iterEmb

/-- Strictly positive growth-exponent bound from `LipschitzSelfEmbeddingData`:
`0 < log b / log (b * K ^ 2) ≤ limsup_{m → ∞} log (log (2 + D m)) / log m`. -/
theorem LipschitzSelfEmbeddingData.pos_lt_limsup_log_log_div_log {k : Type} [Field k]
    {X : Type v} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type w}
    [AddCommGroup W] [Module k W] {D : ℕ → ℝ} (E : LipschitzSelfEmbeddingData.{u} k X W D) :
    (0 : EReal) < ((Real.log (E.branching : ℝ) /
        Real.log ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) : ℝ) : EReal) ∧
      ((Real.log (E.branching : ℝ) /
        Real.log ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) : ℝ) : EReal) ≤
        Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
          Filter.atTop :=
  ⟨EReal.coe_lt_coe_iff.2 (log_div_log_mul_sq_pos E.oneLtBranching E.oneLtLipConst),
    E.le_limsup_log_log_div_log⟩

/-- Strict positivity `0 < limsup_{m → ∞} log (log (2 + D m)) / log m` from
`LipschitzSelfEmbeddingData`. -/
theorem LipschitzSelfEmbeddingData.zero_lt_limsup_log_log_div_log {k : Type} [Field k]
    {X : Type v} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type w}
    [AddCommGroup W] [Module k W] {D : ℕ → ℝ} (E : LipschitzSelfEmbeddingData.{u} k X W D) :
    (0 : EReal) <
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop :=
  lt_of_lt_of_le (E.pos_lt_limsup_log_log_div_log).1 (E.pos_lt_limsup_log_log_div_log).2

/-- **Two-sided growth-exponent sandwich** combining Theorem F:7.1 (`SkeinWidthUpperData`) and
Corollary F:7.2 (`LipschitzSelfEmbeddingData`):
`0 < log b / log (b * K ^ 2) ≤ limsup_{m → ∞} log (log (2 + D m)) / log m ≤ 2`. -/
theorem growth_exponent_sandwich {k k' : Type} [Field k] [Field k']
    {theory : Gl2DiskTheory k} {κ : Type*} [Fintype κ]
    {X : Type v} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : Type w} [AddCommGroup W] [Module k' W]
    (data : SkeinWidthUpperData theory κ)
    (E : LipschitzSelfEmbeddingData.{u} k' X W data.widthDim) :
    (0 : EReal) < ((Real.log (E.branching : ℝ) /
        Real.log ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) : ℝ) : EReal) ∧
      ((Real.log (E.branching : ℝ) /
        Real.log ((E.branching : ℝ) * (E.lipConst : ℝ) ^ 2) : ℝ) : EReal) ≤
        Filter.limsup (fun m : ℕ =>
            ((Real.log (Real.log (2 + data.widthDim m)) / Real.log m : ℝ) : EReal))
          Filter.atTop ∧
      Filter.limsup (fun m : ℕ =>
          ((Real.log (Real.log (2 + data.widthDim m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ≤ 2 :=
  ⟨(E.pos_lt_limsup_log_log_div_log).1, E.le_limsup_log_log_div_log,
    data.limsup_log_log_div_log_le_two⟩

/-- **Lipschitz self-embedding obstruction**: if `limsup_{m → ∞} log (log (2 + D m)) / log m ≤ 0`,
no `LipschitzSelfEmbeddingData` can exist for `D`. -/
theorem not_lipschitzSelfEmbedding_of_limsup_le_zero {k : Type} [Field k] {X : Type v}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type w} [AddCommGroup W]
    [Module k W] {D : ℕ → ℝ}
    (hlim : Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
      Filter.atTop ≤ 0) :
    IsEmpty (LipschitzSelfEmbeddingData.{u} k X W D) :=
  ⟨fun E => E.zero_lt_limsup_log_log_div_log.not_ge hlim⟩

/-- **Polynomial-growth obstruction to Lipschitz self-embeddings**: if `0 ≤ D n` and
`D n ≤ A * (n + 1) ^ d`, then no `LipschitzSelfEmbeddingData` can exist for `D`. -/
theorem not_lipschitzSelfEmbedding_of_poly {k : Type} [Field k] {X : Type v}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type w} [AddCommGroup W]
    [Module k W] {D : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (hD0 : ∀ n, 0 ≤ D n) (hpoly : ∀ n, D n ≤ A * ((n : ℝ) + 1) ^ d) :
    IsEmpty (LipschitzSelfEmbeddingData.{u} k X W D) :=
  not_lipschitzSelfEmbedding_of_limsup_le_zero (limsup_log_log_div_log_le_zero_of_poly hD0 hpoly)

/-- Existence of a `LipschitzSelfEmbeddingData` packing system for a dimension function `D`. -/
def HasLipschitzSelfEmbedding (D : ℕ → ℝ) : Prop :=
  ∃ (k : Type) (_ : Field k) (X : Type v) (_ : EMetricSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X) (W : Type w) (_ : AddCommGroup W) (_ : Module k W),
    Nonempty (LipschitzSelfEmbeddingData.{u} k X W D)

/-- Any dimension function admitting a `LipschitzSelfEmbeddingData` has strictly positive growth
exponent `0 < limsup_{m → ∞} log (log (2 + D m)) / log m`. -/
theorem HasLipschitzSelfEmbedding.zero_lt_limsup_log_log_div_log {D : ℕ → ℝ}
    (h : HasLipschitzSelfEmbedding.{u, v, w} D) :
    (0 : EReal) <
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨E⟩⟩ := h
  exact E.zero_lt_limsup_log_log_div_log

/-- **Corollary F:7.2 connected-sum distinctness** (Paper F, Corollary 7.2, F l.≈4401–4404,
4431–4438): in an additive connected-sum monoid `M`, suppose every positive power `m • x` has
growth exponent `≤ 0`, every idempotent `y + y = y` admits a `LipschitzSelfEmbeddingData` for its
dimension function `widthDim y` (as a boundary connected sum of `b = 2` copies of its puncture),
and no positive power is the identity `0`. Then the powers `m • x` are pairwise distinct. -/
theorem nsmul_injective_of_lipschitzSelfEmbedding {M : Type*} [AddMonoid M] {x : M}
    (widthDim : M → ℕ → ℝ)
    (hlim : ∀ m : ℕ, 0 < m →
      Filter.limsup (fun n : ℕ =>
          ((Real.log (Real.log (2 + widthDim (m • x) n)) / Real.log n : ℝ) : EReal))
        Filter.atTop ≤ 0)
    (hidem : ∀ y : M, y + y = y → HasLipschitzSelfEmbedding.{u, v, w} (widthDim y))
    (hzero : ∀ m : ℕ, 0 < m → m • x ≠ 0) :
    Function.Injective fun m : ℕ => m • x :=
  nsmul_injective_of_add_self_ne
    (fun y =>
      Filter.limsup (fun n : ℕ =>
          ((Real.log (Real.log (2 + widthDim y n)) / Real.log n : ℝ) : EReal))
        Filter.atTop ≤ 0)
    hlim
    (fun y hy hyy => (hidem y hyy).zero_lt_limsup_log_log_div_log.not_ge hy)
    hzero

/-- **Corollary F:7.2 connected-sum distinctness from polynomial skein-width growth**: if every
positive power `m • x` has nonnegative polynomially bounded skein-width dimensions
`widthDim (m • x) n ≤ A * (n + 1) ^ d`, every idempotent `y + y = y` admits a
`LipschitzSelfEmbeddingData`, and no positive power is `0`, then `m ↦ m • x` is injective. -/
theorem nsmul_injective_of_poly_and_lipschitzSelfEmbedding {M : Type*} [AddMonoid M] {x : M}
    (widthDim : M → ℕ → ℝ)
    (hnonneg : ∀ m : ℕ, 0 < m → ∀ n, 0 ≤ widthDim (m • x) n)
    (hpoly : ∀ m : ℕ, 0 < m → ∃ (A : ℝ) (d : ℕ), ∀ n, widthDim (m • x) n ≤ A * ((n : ℝ) + 1) ^ d)
    (hidem : ∀ y : M, y + y = y → HasLipschitzSelfEmbedding.{u, v, w} (widthDim y))
    (hzero : ∀ m : ℕ, 0 < m → m • x ≠ 0) :
    Function.Injective fun m : ℕ => m • x :=
  nsmul_injective_of_lipschitzSelfEmbedding widthDim
    (fun m hm => by
      obtain ⟨A, d, hAd⟩ := hpoly m hm
      exact limsup_log_log_div_log_le_zero_of_poly (hnonneg m hm) hAd)
    hidem hzero

end SelfEmbeddingAndPowers

end ExoticS4.SkeinWidth

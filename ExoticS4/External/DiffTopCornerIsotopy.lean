module

public import ExoticS4.External.DiffTopCurveRounding
import all ExoticS4.External.DiffTopCurveRounding

/-! # The planar corner-rounding family

Elementary facts about the model profile `cornerModel` from
`ExoticS4.External.DiffTopCurveRounding`, toward steps (3) and (4) of the REMAINING WORK
comment on `exists_round_fourCornerCircle`. Step (4) asks for the planar graphs
`x ↦ cornerModel (t * ε) x` as a family interpolating between `|x|` and `cornerModel ε`.
Here that family is a homotopy of graph maps `ℝ → ℝ × ℝ`: every time slice is a topological
embedding, the slice at time `0` is the graph of `|·|`, the slice at time `1` is the graph of
`cornerModel ε`, and for `0 ≤ ε` every slice equals the graph of `|·|` wherever `ε ≤ |x|`.
For `0 < ε` each slice at a positive time is `C^∞`.

Everything here is planar real analysis. Nothing in this file discharges an admission. -/

public noncomputable section

open Set Filter Topology
open scoped ContDiff unitInterval

namespace ExoticS4.External.DiffTop

/-- At scale zero the corner model is the corner itself: `cornerModel 0 x = |x|`. This is the
time-zero end of the rounding family of step (4). -/
theorem cornerModel_zero (x : ℝ) : cornerModel 0 x = |x| := by
  simp [cornerModel, Real.sqrt_sq_eq_abs]

/-- The corner model depends only on the size of the scale: `cornerModel (-ε) = cornerModel ε`.
-/
theorem cornerModel_neg (ε : ℝ) : cornerModel (-ε) = cornerModel ε := by
  funext x
  simp [cornerModel]

/-- The corner model is nonnegative, being a square root. -/
theorem cornerModel_nonneg (ε x : ℝ) : 0 ≤ cornerModel ε x :=
  Real.sqrt_nonneg _

/-- The rounded profile lies on or above the corner: `|x| ≤ cornerModel ε x`, because the
smooth cutoff in the radicand is nonnegative. Used for the squeeze in
`continuous_cornerModel`. -/
theorem abs_le_cornerModel (ε x : ℝ) : |x| ≤ cornerModel ε x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)))

/-- The rounded profile lies at most `|ε|` above the corner, because the smooth cutoff in the
radicand is at most one. So the rounded arc stays in a band of width `|ε|` around the corner,
which is what lets the rounding of step (4) be supported in a small disk. -/
theorem cornerModel_le_abs_add (ε x : ℝ) : cornerModel ε x ≤ |x| + |ε| := by
  have h : x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2) ≤ (|x| + |ε|) ^ 2 := by
    have h1 : ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2) ≤ ε ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (Real.smoothTransition.le_one _)
    have h2 : 0 ≤ 2 * |x| * |ε| := by positivity
    nlinarith [sq_abs x, sq_abs ε]
  calc cornerModel ε x ≤ Real.sqrt ((|x| + |ε|) ^ 2) := Real.sqrt_le_sqrt h
    _ = |x| + |ε| := Real.sqrt_sq (by positivity)

/-- The corner model is jointly continuous in the scale and the point. Away from scale zero
this is composition of continuous functions; at scale zero it follows by squeezing between
`|x|` and `|x| + |ε|`. This is the continuity in time of the rounding family of step (4). -/
theorem continuous_cornerModel : Continuous fun p : ℝ × ℝ => cornerModel p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨ε₀, x₀⟩
  by_cases hε : ε₀ = 0
  · subst hε
    have hlo : Tendsto (fun p : ℝ × ℝ => |p.2|) (𝓝 (0, x₀)) (𝓝 (cornerModel 0 x₀)) := by
      rw [cornerModel_zero]
      exact (continuous_abs.comp continuous_snd).tendsto' _ _ rfl
    have hhi : Tendsto (fun p : ℝ × ℝ => |p.2| + |p.1|) (𝓝 (0, x₀))
        (𝓝 (cornerModel 0 x₀)) := by
      rw [cornerModel_zero]
      exact ((continuous_abs.comp continuous_snd).add (continuous_abs.comp continuous_fst)).tendsto'
        _ _ (by simp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun p => abs_le_cornerModel p.1 p.2) (fun p => cornerModel_le_abs_add p.1 p.2)
  · have hden : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2) (ε₀, x₀) :=
      (continuous_fst.pow 2).continuousAt
    have hquot : ContinuousAt (fun p : ℝ × ℝ => 1 - p.2 ^ 2 / p.1 ^ 2) (ε₀, x₀) :=
      continuousAt_const.sub (((continuous_snd.pow 2).continuousAt).div hden (pow_ne_zero 2 hε))
    have hrad : ContinuousAt
        (fun p : ℝ × ℝ => p.2 ^ 2 + p.1 ^ 2 * Real.smoothTransition (1 - p.2 ^ 2 / p.1 ^ 2))
        (ε₀, x₀) :=
      ((continuous_snd.pow 2).continuousAt).add
        (hden.mul (Real.smoothTransition.continuous.continuousAt.comp hquot))
    exact Real.continuous_sqrt.continuousAt.comp hrad

/-- For each fixed scale the corner model is continuous in the point. -/
theorem continuous_cornerModel_right (ε : ℝ) : Continuous (cornerModel ε) :=
  continuous_cornerModel.comp (continuous_const.prodMk continuous_id)

/-- Agreement with the corner outside the rounding band, for every nonnegative scale including
zero: if `0 ≤ ε ≤ |x|` then `cornerModel ε x = |x|`. This extends `cornerModel_eq_abs` to the
time-zero end, so that every slice of the rounding family of step (4) is supported in the band.
-/
theorem cornerModel_eq_abs_of_nonneg {ε x : ℝ} (hε : 0 ≤ ε) (hx : ε ≤ |x|) :
    cornerModel ε x = |x| := by
  rcases hε.eq_or_lt with h | h
  · subst h
    exact cornerModel_zero x
  · exact cornerModel_eq_abs h hx

/-- The graph of the corner model at scale `ε`, as a continuous map `ℝ → ℝ × ℝ`. At scale zero
it is the graph of `|·|` (`cornerGraph_zero_apply`). -/
@[expose] def cornerGraph (ε : ℝ) : C(ℝ, ℝ × ℝ) :=
  ⟨fun x => (x, cornerModel ε x), continuous_id.prodMk (continuous_cornerModel_right ε)⟩

/-- The graph map sends `x` to the point `(x, cornerModel ε x)`. -/
@[simp]
theorem cornerGraph_apply (ε x : ℝ) : cornerGraph ε x = (x, cornerModel ε x) := rfl

/-- The graph at scale zero is the graph of the absolute value. -/
theorem cornerGraph_zero_apply (x : ℝ) : cornerGraph 0 x = (x, |x|) := by
  simp [cornerModel_zero]

/-- The graph of the corner model is a topological embedding of `ℝ` into `ℝ × ℝ`, as the graph
of a continuous function. -/
theorem isEmbedding_cornerGraph (ε : ℝ) : Topology.IsEmbedding (cornerGraph ε) :=
  isEmbedding_graph (continuous_cornerModel_right ε)

/-- The planar rounding family of step (4) of the REMAINING WORK comment on
`exists_round_fourCornerCircle`: the homotopy `(t, x) ↦ (x, cornerModel (t * ε) x)` from the
graph of `|·|` (time `0`) to the graph of `cornerModel ε` (time `1`). -/
@[expose] def cornerRounding (ε : ℝ) : ContinuousMap.Homotopy (cornerGraph 0) (cornerGraph ε) where
  toFun p := (p.2, cornerModel ((p.1 : ℝ) * ε) p.2)
  continuous_toFun := by
    have hg : Continuous fun p : I × ℝ => ((p.1 : ℝ) * ε, p.2) :=
      ((continuous_subtypeVal.comp continuous_fst).mul continuous_const).prodMk continuous_snd
    exact continuous_snd.prodMk (continuous_cornerModel.comp hg)
  map_zero_left x := by simp
  map_one_left x := by simp

/-- At time `t` the rounding family sends `x` to `(x, cornerModel (t * ε) x)`. -/
@[simp]
theorem cornerRounding_apply (ε : ℝ) (t : I) (x : ℝ) :
    cornerRounding ε (t, x) = (x, cornerModel ((t : ℝ) * ε) x) := rfl

/-- Each time slice of the rounding family is the graph at the scale `t * ε`. -/
theorem cornerRounding_slice (ε : ℝ) (t : I) :
    (fun x => cornerRounding ε (t, x)) = cornerGraph ((t : ℝ) * ε) := by
  funext x
  rfl

/-- Every time slice of the rounding family is a topological embedding of `ℝ` into `ℝ × ℝ`,
so the family is an isotopy of embedded arcs (step (4)). -/
theorem isEmbedding_cornerRounding_slice (ε : ℝ) (t : I) :
    Topology.IsEmbedding fun x => cornerRounding ε (t, x) := by
  rw [cornerRounding_slice]
  exact isEmbedding_cornerGraph _

/-- The time-zero slice of the rounding family is the graph of `|·|`. -/
theorem cornerRounding_zero_apply (ε x : ℝ) : cornerRounding ε (0, x) = (x, |x|) := by
  simp [cornerModel_zero]

/-- The time-one slice of the rounding family is the graph of `cornerModel ε`. -/
theorem cornerRounding_one_apply (ε x : ℝ) :
    cornerRounding ε (1, x) = (x, cornerModel ε x) := by
  simp

/-- Support in the band: for `0 ≤ ε`, every slice of the rounding family equals the graph of
`|·|` at every `x` with `ε ≤ |x|`. This is the "supported in a small disk" clause of step (4)
and of ingredient (ii) in the REMAINING WORK comment, in the planar model. -/
theorem cornerRounding_eq_of_le_abs {ε x : ℝ} (hε : 0 ≤ ε) (hx : ε ≤ |x|) (t : I) :
    cornerRounding ε (t, x) = (x, |x|) := by
  rw [cornerRounding_apply, cornerModel_eq_abs_of_nonneg (mul_nonneg t.property.1 hε)
    ((mul_le_of_le_one_left hε t.property.2).trans hx)]

/-- For a positive scale, every slice of the rounding family at a positive time is a `C^∞`
map `ℝ → ℝ × ℝ`, by `contDiff_cornerModel`. This is the regularity of the rounded arc used in
step (3); only the time-zero slice, the corner itself, is not smooth. -/
theorem contDiff_cornerRounding_slice {ε : ℝ} (hε : 0 < ε) {t : I} (ht : 0 < (t : ℝ)) :
    ContDiff ℝ ∞ fun x => cornerRounding ε (t, x) :=
  contDiff_id.prodMk (contDiff_cornerModel (mul_pos ht hε))

end ExoticS4.External.DiffTop

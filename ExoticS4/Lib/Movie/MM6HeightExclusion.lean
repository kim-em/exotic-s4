module

public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Height separation at an MM6 collision

F l.599–601 use comparisons in a ball and exchanges in disjoint balls. The
S3-01 graph calculation solves the R2 and R3 equations on one double surface
at the same outer time. This file starts with those solved branches, derives
the quadratic height gap from transverse passage and the fiber Hessian, and
proves the MM6 neighborhood bound used by diagonal excision.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter
open scoped Topology

/-- On a fixed outer-time fiber of the double surface, Taylor's theorem compares
the R2 critical value with the value at a distinct triple point (F l.599–601). -/
theorem exists_mm6_height_gap {H : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hsmooth : ContDiffOn ℝ 2 H (uIcc a b)) (hcrit : HasDerivAt H 0 a) :
    ∃ x ∈ uIoo a b, H b - H a = iteratedDeriv 2 H x * (b - a) ^ 2 / 2 :=
  let ⟨x, hx, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab hsmooth
  have hz := hcrit.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hab a left_mem_uIcc)
  ⟨x, hx, by simpa [taylorWithinEval_succ, iteratedDerivWithin_one, hz, Nat.factorial] using he⟩

/-- Solved double and triple branches in an interior MM6 chart (F l.599–601).
The time is unchanged and the height is evaluated on the fixed-time double
fiber. Smoothness is needed only on the segment between the two branches. -/
structure MM6HeightChart (s₀ : ℝ) where
  /-- Movie height on the double surface, in coordinates (outer time, fiber coordinate). -/
  height : ℝ → ℝ → ℝ
  /-- Fiber coordinate of the R2 critical point. -/
  pair : ℝ → ℝ
  /-- Fiber coordinate of the intersection with the third sheet. -/
  triple : ℝ → ℝ
  /-- At the central time the triple is the critical point of the pair. -/
  collision : triple s₀ = pair s₀
  /-- The moving R2 is differentiable in outer time. -/
  pair_diff : DifferentiableAt ℝ pair s₀
  /-- The moving triple is differentiable in outer time. -/
  triple_diff : DifferentiableAt ℝ triple s₀
  /-- The fiber slope is jointly differentiable at the collision. -/
  slope_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (height p.1) p.2) (s₀, pair s₀)
  /-- The triple traverses the zero locus of the fiber slope transversely. -/
  transverse : deriv (fun s => deriv (height s) (triple s)) s₀ ≠ 0
  /-- At each nearby time the fiber is twice continuously differentiable on the joining segment. -/
  smooth_fiber : ∀ᶠ s in 𝓝 s₀, ContDiffOn ℝ 2 (height s) (uIcc (pair s) (triple s))
  /-- The pair branch is a stationary point of the movie height on its fixed-time fiber. -/
  critical : ∀ᶠ s in 𝓝 s₀, HasDerivAt (height s) 0 (pair s)
  /-- The second fiber derivative varies continuously with both coordinates at the collision. -/
  curvature_cont : ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv 2 (height p.1) p.2) (s₀, pair s₀)
  /-- The fiber Hessian at the R2 is nonzero. -/
  morse : iteratedDeriv 2 (height s₀) (pair s₀) ≠ 0

namespace MM6HeightChart

variable {s₀ : ℝ} (c : MM6HeightChart s₀)

/-- Relative velocity in the double-curve coordinate at the collision. -/
def speed : ℝ := deriv c.triple s₀ - deriv c.pair s₀

private theorem passage : HasDerivAt (fun s => c.triple s - c.pair s) c.speed s₀ :=
  c.triple_diff.hasDerivAt.sub c.pair_diff.hasDerivAt

/-- The derivative of the slope along the triple is the fiber Hessian times
the relative velocity. The derivative along the moving R2 vanishes. -/
theorem slope_deriv_eq :
    deriv (fun s => deriv (c.height s) (c.triple s)) s₀ =
      iteratedDeriv 2 (c.height s₀) (c.pair s₀) * c.speed :=
  let F (p : ℝ × ℝ) := deriv (c.height p.1) p.2
  let D := fderiv ℝ F (s₀, c.pair s₀)
  have hD : HasFDerivAt F D (s₀, c.pair s₀) := c.slope_diff.hasFDerivAt
  have hT : HasFDerivAt F D (s₀, c.triple s₀) := c.collision.symm ▸ hD
  have ha : HasDerivAt (fun s => F (s, c.pair s)) (D (1, deriv c.pair s₀)) s₀ :=
    hD.comp_hasDerivAt (f := fun s => (s, c.pair s)) s₀
      ((hasDerivAt_id s₀).prodMk c.pair_diff.hasDerivAt)
  have hb : HasDerivAt (fun s => F (s, c.triple s)) (D (1, deriv c.triple s₀)) s₀ :=
    hT.comp_hasDerivAt (f := fun s => (s, c.triple s)) s₀
      ((hasDerivAt_id s₀).prodMk c.triple_diff.hasDerivAt)
  have hzero : HasDerivAt (fun s => F (s, c.pair s)) 0 s₀ :=
    (hasDerivAt_const s₀ 0).congr_of_eventuallyEq (c.critical.mono fun _ h => h.deriv)
  have hxx : HasDerivAt (deriv (c.height s₀)) (D (0, 1)) (c.pair s₀) :=
    hD.comp_hasDerivAt _ ((hasDerivAt_const _ s₀).prodMk (hasDerivAt_id _))
  have hessian : iteratedDeriv 2 (c.height s₀) (c.pair s₀) = D (0, 1) := by
    simpa [iteratedDeriv_succ] using hxx.deriv
  have hv : (1, deriv c.triple s₀) - (1, deriv c.pair s₀) = c.speed • ((0, 1) : ℝ × ℝ) := by
    simp [speed]
  calc
    _ = D (1, deriv c.triple s₀) - D (1, deriv c.pair s₀) := by simp [hb.deriv, ha.unique hzero, F]
    _ = D (c.speed • (0, 1)) := (D.map_sub _ _).symm.trans (congrArg D hv)
    _ = _ := by rw [hessian, map_smul, smul_eq_mul, mul_comm]

private theorem speed_ne : c.speed ≠ 0 := fun h =>
  c.transverse (by simp [c.slope_deriv_eq, h])

private theorem exists_remainder_point (s : ℝ)
    (hs : ContDiffOn ℝ 2 (c.height s) (uIcc (c.pair s) (c.triple s)))
    (hc : HasDerivAt (c.height s) 0 (c.pair s)) :
    ∃ x ∈ uIcc (c.pair s) (c.triple s), c.height s (c.triple s) - c.height s (c.pair s) =
      iteratedDeriv 2 (c.height s) x * (c.triple s - c.pair s) ^ 2 / 2 :=
  if h : c.pair s = c.triple s then ⟨_, left_mem_uIcc, by simp [h]⟩
  else
    let ⟨x, hx, he⟩ := exists_mm6_height_gap h hs hc
    ⟨x, uIoo_subset_uIcc_self hx, he⟩

/-- The first nonzero coefficient of the height difference is half the fiber
Hessian times the squared relative speed (F l.599–601, S3-01). -/
theorem tendsto_height_gap :
    Tendsto (fun s => (c.height s (c.triple s) - c.height s (c.pair s)) / (s - s₀) ^ 2)
      (𝓝[≠] s₀) (𝓝 (iteratedDeriv 2 (c.height s₀) (c.pair s₀) * c.speed ^ 2 / 2)) :=
  let witness (s x : ℝ) := x ∈ uIcc (c.pair s) (c.triple s) ∧
    c.height s (c.triple s) - c.height s (c.pair s) =
      iteratedDeriv 2 (c.height s) x * (c.triple s - c.pair s) ^ 2 / 2
  let w (s : ℝ) := Classical.epsilon (witness s)
  have hw : ∀ᶠ s in 𝓝 s₀, witness s (w s) :=
    (c.smooth_fiber.and c.critical).mono fun s ⟨hs, hc⟩ =>
      Classical.epsilon_spec (c.exists_remainder_point s hs hc)
  have ht : Tendsto c.triple (𝓝 s₀) (𝓝 (c.pair s₀)) := by
    simpa [c.collision] using c.passage.continuousAt.tendsto.add c.pair_diff.continuousAt.tendsto
  have hlow : Tendsto (fun s => min (c.pair s) (c.triple s)) (𝓝 s₀) (𝓝 (c.pair s₀)) := by
    simpa using c.pair_diff.continuousAt.tendsto.min ht
  have hhigh : Tendsto (fun s => max (c.pair s) (c.triple s)) (𝓝 s₀) (𝓝 (c.pair s₀)) := by
    simpa using c.pair_diff.continuousAt.tendsto.max ht
  have hwlim : Tendsto w (𝓝 s₀) (𝓝 (c.pair s₀)) :=
    hlow.squeeze' hhigh (hw.mono fun _ h => h.1.1) (hw.mono fun _ h => h.1.2)
  have hcurv := c.curvature_cont.tendsto.comp (tendsto_id.prodMk_nhds hwlim)
  have hslope := c.passage.tendsto_slope
  have hlim := ((hcurv.mono_left nhdsWithin_le_nhds).mul (hslope.pow 2)).div_const 2
  hlim.congr' ((hw.filter_mono nhdsWithin_le_nhds).mono fun s h => by
    simp [slope_def_field, c.collision, h.2, div_eq_mul_inv, mul_pow,
      mul_comm, mul_left_comm, mul_assoc])

/-- In either time orientation the two solved heights agree only at the
central parameter in a neighborhood of MM6 (F l.599–601). -/
theorem eventually_height_eq_imp :
    ∀ᶠ s in 𝓝 s₀, c.height s (c.triple s) = c.height s (c.pair s) → s = s₀ :=
  have hn := c.tendsto_height_gap.eventually_ne
    (div_ne_zero (mul_ne_zero c.morse (pow_ne_zero 2 c.speed_ne)) (by norm_num))
  (eventually_nhdsWithin_iff.mp hn).mono fun s hs he =>
    by_contra fun h => hs h (by simp [he])

/-- On an actual configuration core, shrink the chart so every retained event
belongs to the central time fiber. The chart reconstruction assigns a
located configuration to each time at which its two solved heights agree. -/
theorem subsingleton_near_collision {X : Type*} [TopologicalSpace X] {z : X} {E : Set X}
    {time : X → ℝ} (ht : Tendsto time (𝓝 z) (𝓝 s₀))
    (locate : ℝ → X) (hread : ∀ᶠ y in 𝓝 z, y ∈ E →
      y = locate (time y) ∧
      c.height (time y) (c.triple (time y)) = c.height (time y) (c.pair (time y))) :
    ∃ U ∈ 𝓝 z, (E ∩ U).Subsingleton :=
  let U := {y | y ∈ E → y = locate s₀}
  have hU : U ∈ 𝓝 z := ((ht.eventually c.eventually_height_eq_imp).and hread).mono
    fun _ ⟨hex, hr⟩ he => (hr he).1.trans (congrArg locate (hex (hr he).2))
  ⟨U, hU, fun _ hy _ hw => (hy.2 hy.1).trans (hw.2 hw.1).symm⟩

end MM6HeightChart

/-- Apply diagonal excision with solved MM6 branches on the indicated face.
All other diagonal faces, relative closedness, and off-diagonal isolation
remain inputs (F l.599–601, S3-01). -/
theorem finite_of_mm6_diagonal_excision {X : Type*} [TopologicalSpace X]
    {K D C E M : Set X} (time : X → ℝ) (hK : IsCompact K) (hEK : E ⊆ K)
    (hD : IsClosed D) (hC : IsClosed C) (hclosed : E \ D = C ∩ (K \ D))
    (hmm6 : ∀ z ∈ K ∩ D, z ∈ M → ∃ c : MM6HeightChart (time z), ContinuousAt time z ∧
      ∃ locate : ℝ → X, ∀ᶠ y in 𝓝 z, y ∈ E → y = locate (time y) ∧
        c.height (time y) (c.triple (time y)) = c.height (time y) (c.pair (time y)))
    (hother : ∀ z ∈ K ∩ D, z ∉ M → ∃ U ∈ 𝓝 z, (E ∩ U).Finite)
    (hisolated : ∀ z ∈ E \ D, ∃ U ∈ 𝓝 z, (E ∩ U).Subsingleton) : E.Finite :=
  finite_of_diagonal_excision hK hEK hD hC hclosed (fun z hz =>
    (Classical.em (z ∈ M)).elim (fun hm =>
      let ⟨c, ht, locate, hr⟩ := hmm6 z hz hm
      let ⟨U, hU, hsub⟩ := c.subsingleton_near_collision ht locate hr
      ⟨U, hU, hsub.finite⟩)
      (hother z hz)) hisolated

end ExoticS4.Movie

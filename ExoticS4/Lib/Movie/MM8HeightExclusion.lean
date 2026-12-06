module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# One-sided height separation at a branch passing through a sheet

In the height coordinate τ of S3-01b, the separate sheet has equation Q = 0
and its defining function on the branch patch is Q = τ + e v². Equal projected
points of the patch have signed coordinates ±v. The reduced incidence F(s,ξ)
is Q on their common projection, extended across ξ = v² = 0. F l.578–601
use one-parameter changes and exchanges in disjoint balls.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter
open scoped ContDiff Topology

/-- A centered, time-preserving MM8 half-chart (F l.578–601, S3-01b).
The four inequalities are the Morse coefficient of the mixed R2, boundary
passage, inward time unfolding, and ordinary internal branch height. -/
structure MM8HeightChart where
  /-- The separate-sheet defining equation on the resolved internal double. -/
  incidence : ℝ × ℝ → ℝ
  /-- Signed quadratic coefficient in the mixed sheet equation. -/
  e : ℝ
  smooth : ContDiffAt ℝ ∞ incidence 0
  collision : incidence 0 = 0
  morse : e ≠ 0
  boundary : fderiv ℝ incidence 0 (1, 0) ≠ 0
  inward : fderiv ℝ incidence 0 (0, 1) ≠ 0
  branch : fderiv ℝ incidence 0 (0, 1) ≠ e

namespace MM8HeightChart

variable (c : MM8HeightChart)

/-- R1 lies at zero separation. The mixed R2 is at normalized height zero. -/
def r1 (s : ℝ) : ℝ := c.incidence (s, 0)

/-- Normalized height forced by triple incidence at physical squared separation ξ. -/
def r3 (ξ : ℝ) : ℝ := -c.e * ξ

private theorem linear_coords (D : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
    D (x, y) = x * D (1, 0) + y * D (0, 1) :=
  calc
    _ = D (x • ((1, 0) : ℝ × ℝ) + y • (0, 1)) := by simp
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- The inward test makes squared separation the dependent variable of the IFT. -/
theorem invertible :
    (fderiv ℝ c.incidence 0 ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
  (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2
    (fun x y h => mul_right_cancel₀ c.inward (by
      simpa only [linear_coords _ 0 x, linear_coords _ 0 y, zero_mul, zero_add]
        using (show fderiv ℝ c.incidence 0 (0, x) = fderiv ℝ c.incidence 0 (0, y) from h)))

/-- Smooth extension of the triple's squared separation over outer time.
Only positive values correspond to distinct sources. -/
def separation : ℝ → ℝ := c.smooth.implicitFunction (by simp) c.invertible

@[simp] theorem separation_zero : c.separation 0 = 0 :=
  c.smooth.implicitFunction_apply_self (by simp) c.invertible

/-- The triple graph exhausts all nearby roots on the physical side. -/
theorem eventually_incidence_iff :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), c.incidence z = 0 ↔ c.separation z.1 = z.2 :=
  c.collision ▸ c.smooth.eventually_apply_eq_iff_implicitFunction (by simp) c.invertible

/-- The signed separation speed, in physical outer time at the central slice. -/
def speed : ℝ := -fderiv ℝ c.incidence 0 (1, 0) / fderiv ℝ c.incidence 0 (0, 1)

/-- Differentiating the solved incidence forces the inward speed. -/
theorem hasDerivAt_separation : HasDerivAt c.separation c.speed 0 :=
  let D := fderiv ℝ c.incidence 0
  have hg := (c.smooth.contDiffAt_implicitFunction (by simp) c.invertible).differentiableAt
    (by simp) |>.hasDerivAt
  have hpath : HasDerivAt (fun s => (s, c.separation s)) (1, deriv c.separation 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hg
  have hcomp : HasDerivAt (fun s => c.incidence (s, c.separation s))
      (D (1, deriv c.separation 0)) 0 :=
    (c.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath
      (by simp [Prod.mk_zero_zero])
  have hroot : (fun s => c.incidence (s, c.separation s)) =ᶠ[𝓝 0] fun _ => 0 :=
    (c.smooth.eventually_apply_implicitFunction (by simp) c.invertible).mono
      fun _ h => h.trans c.collision
  have hz := hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hroot)
  have heq : deriv c.separation 0 = c.speed := (eq_div_iff c.inward).2
    (by linarith only [hz, linear_coords D 1 (deriv c.separation 0)])
  heq ▸ hg

/-- The R1−R2 difference has derivative equal to the boundary incidence speed. -/
theorem hasDerivAt_r1 : HasDerivAt c.r1 (fderiv ℝ c.incidence 0 (1, 0)) 0 :=
  (c.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (s, (0 : ℝ))) 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))

/-- The extended R3−R2 difference has a derivative forced by the same incidence. -/
theorem hasDerivAt_r3 :
    HasDerivAt (fun s => c.r3 (c.separation s)) (-c.e * c.speed) 0 :=
  c.hasDerivAt_separation.const_mul _

private theorem speed_ne : c.speed ≠ 0 := div_ne_zero (neg_ne_zero.mpr c.boundary) c.inward

/-- The derivative of R3−R1 factors through the ordinary internal branch test. -/
theorem hasDerivAt_r3_sub_r1 :
    HasDerivAt (fun s => c.r3 (c.separation s) - c.r1 s)
      ((fderiv ℝ c.incidence 0 (0, 1) - c.e) * c.speed) 0 :=
  have h : -c.e * c.speed - fderiv ℝ c.incidence 0 (1, 0) =
      (fderiv ℝ c.incidence 0 (0, 1) - c.e) * c.speed := by
    simp only [speed]; field_simp [c.inward]; ring
  h ▸ c.hasDerivAt_r3.sub c.hasDerivAt_r1

private theorem linear_bound {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (h0 : f 0 = 0) (ha : a ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), |a| / 2 * |s| ≤ |f s| :=
  have hlim : Tendsto (fun s => |f s| / |s|) (𝓝[≠] 0) (𝓝 |a|) := by
    simpa [slope_def_field, h0, abs_div] using hf.tendsto_slope.abs
  (hlim.eventually_const_lt (half_lt_self (abs_pos.mpr ha))).and
    self_mem_nhdsWithin |>.mono fun _ ⟨hlt, hs⟩ =>
      ((lt_div_iff₀ (abs_pos.mpr hs)).mp hlt).le

/-- A single positive constant bounds all three absolute height gaps below
by elapsed time. Restrict the extended R3 comparisons to positive separation
for physical triple points (F l.578–601, S3-01b). -/
theorem exists_linear_gap :
    ∃ k > 0, ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      k * |s| ≤ |c.r1 s| ∧ k * |s| ≤ |c.r3 (c.separation s)| ∧
      k * |s| ≤ |c.r3 (c.separation s) - c.r1 s| :=
  let B := fderiv ℝ c.incidence 0 (1, 0)
  let a := -c.e * c.speed
  let b := (fderiv ℝ c.incidence 0 (0, 1) - c.e) * c.speed
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr c.morse) c.speed_ne
  have hb : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr c.branch) c.speed_ne
  have h1 : c.r1 0 = 0 := c.collision
  have h3 : c.r3 (c.separation 0) = 0 := by simp [r3]
  let k := min (|B| / 2) (min (|a| / 2) (|b| / 2))
  have hbds (s : ℝ) {v : ℝ} (h : k ≤ v) := mul_le_mul_of_nonneg_right h (abs_nonneg s)
  ⟨k, lt_min (by positivity [c.boundary]) (lt_min (by positivity [ha]) (by positivity [hb])),
    ((linear_bound c.hasDerivAt_r1 h1 c.boundary).and
      ((linear_bound c.hasDerivAt_r3 h3 ha).and
        (linear_bound c.hasDerivAt_r3_sub_r1 (by rw [h3, h1, sub_zero]) hb))).mono
      fun s ⟨h, h', h''⟩ =>
      ⟨(hbds s (min_le_left _ _)).trans h,
        (hbds s ((min_le_right _ _).trans (min_le_left _ _))).trans h',
        (hbds s ((min_le_right _ _).trans (min_le_right _ _))).trans h''⟩⟩

/-- Exactly one punctured time side has positive squared separation. -/
theorem eventually_physical_side :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < c.separation s ↔ 0 < c.speed * s :=
  have hl : Tendsto (fun s => c.separation s / s) (𝓝[≠] 0) (𝓝 c.speed) := by
    simpa [slope_def_field] using (show Tendsto (fun s => slope c.separation 0 s) _ _ from
      c.hasDerivAt_separation.tendsto_slope)
  have hp := (hl.mul_const c.speed).eventually_const_lt (mul_self_pos.mpr c.speed_ne)
  (hp.and self_mem_nhdsWithin).mono fun s ⟨h, hs⟩ =>
    have he : c.separation s / s * c.speed * s ^ 2 = c.separation s * (c.speed * s) := by
      field_simp
    have hpos := he ▸ mul_pos h (sq_pos_of_ne_zero hs)
    (mul_pos_iff.mp hpos).elim (fun ⟨a,b⟩ => iff_of_true a b)
      (fun ⟨a,b⟩ => iff_of_false a.not_gt b.not_gt)

/-- The projected branch still in the normalized planar coordinates (Q,Y).
The separate sheet is the line Q = 0 at each movie height. -/
def still (s τ v : ℝ) : ℝ × ℝ :=
  (τ + c.e * v ^ 2, v * (τ - (c.incidence (s, v ^ 2) - c.e * v ^ 2)))

/-- Two distinct points in the same projected still must use opposite signed depths. -/
theorem eq_neg_of_still_eq {s τ v w : ℝ} (hne : v ≠ w)
    (h : c.still s τ v = c.still s τ w) : v = -w :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ c.morse
    (add_left_cancel (congrArg Prod.fst h)))).resolve_left hne

/-- The actual two branch strands and the separate sheet meet exactly at the
positive-square roots of the reduced incidence, at the stated R3 height. -/
theorem triple_iff (s τ v : ℝ) :
    (v ≠ 0 ∧ c.still s τ v = c.still s τ (-v) ∧ (c.still s τ v).1 = 0) ↔
      v ≠ 0 ∧ c.incidence (s, v ^ 2) = 0 ∧ τ = c.r3 (v ^ 2) := by
  simp [still, Prod.ext_iff, r3]; grind

/-- Incidence with the separate line and tangency in its normal coordinate
force the mixed critical value zero. At the central time the source is the branch. -/
theorem mixed_critical_iff (s τ v : ℝ) :
    ((c.still s τ v).1 = 0 ∧ deriv (fun w => (c.still s τ w).1) v = 0) ↔
      v = 0 ∧ τ = 0 := by
  have hd : HasDerivAt (fun w : ℝ => τ + c.e * w ^ 2) (0 + c.e * (2 * v)) v :=
    (hasDerivAt_const v τ).add (((hasDerivAt_pow 2 v).congr_deriv (by simp)).const_mul c.e)
  simp [still, hd.deriv, c.morse]; grind

/-- At zero signed separation the remaining still tangent vanishes at exactly
the R1 height. The normal-coordinate tangent already vanishes there. -/
theorem branch_critical_iff {s τ : ℝ} (hd : DifferentiableAt ℝ c.incidence (s, 0)) :
    deriv (fun w => (c.still s τ w).2) 0 = 0 ↔ τ = c.r1 s :=
  have hi : DifferentiableAt ℝ (fun w : ℝ => c.incidence (s, w ^ 2)) 0 :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_pow 2 0)) (by simp)).differentiableAt
  have hr : DifferentiableAt ℝ (fun w : ℝ => τ - (c.incidence (s, w ^ 2) - c.e * w ^ 2)) 0 :=
    ((hasDerivAt_const (0 : ℝ) τ).differentiableAt).sub
      (hi.sub ((hasDerivAt_pow 2 0).differentiableAt.const_mul c.e))
  have ht : deriv (fun w => (c.still s τ w).2) 0 = τ - c.incidence (s, 0) := by
    simpa [still, Pi.mul_def] using ((hasDerivAt_id (0 : ℝ)).mul hr.hasDerivAt).deriv
  by rw [ht, sub_eq_zero, r1]

/-- Every actual nearby root at positive separation has three distinct heights.
The R1/R2 conclusion also holds on the side without a triple. The comparison
is made at a single outer time (F l.578–601). -/
theorem eventually_no_exchange :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z.1 ≠ 0 →
      c.r1 z.1 ≠ 0 ∧ (0 < z.2 → c.incidence z = 0 →
        c.r3 z.2 ≠ 0 ∧ c.r3 z.2 ≠ c.r1 z.1) :=
  let ⟨_, hk, he⟩ := c.exists_linear_gap
  have hg := continuous_fst.tendsto (0 : ℝ × ℝ) |>.eventually (eventually_nhdsWithin_iff.mp he)
  (hg.and c.eventually_incidence_iff).mono fun _ ⟨hb, hroot⟩ hs =>
    let ⟨h1, h3, h31⟩ := hb hs
    have hp := mul_pos hk (abs_pos.mpr hs)
    ⟨abs_pos.mp (hp.trans_le h1), fun _ hi =>
      (hroot.mp hi) ▸
        ⟨abs_pos.mp (hp.trans_le h3), sub_ne_zero.mp (abs_pos.mp (hp.trans_le h31))⟩⟩

end MM8HeightChart
/-- A mixed/horizontal collision excluded by the ordinary branch test. The
reduced incidence is (s+ξ)(1+ξ), with unit inward and boundary slopes at the
center. For every negative time there is a positive root with R3 = R1.
Both internal height slopes are nonzero off the center (F l.578–601, S3-01b). -/
theorem mm8_horizontal_coincidence (s : ℝ) (hs : s < 0) :
    let H (t ξ : ℝ) := t + ξ * (ξ + t)
    let I (t ξ : ℝ) := H t ξ + ξ
    (∀ ξ ≥ 0, I s ξ = 0 ↔ ξ = -s) ∧ 0 < -s ∧
      H s 0 = -(-s) ∧ deriv (H s) 0 = s ∧ deriv (H s) (-s) = -s ∧
      deriv (H 0) 0 = 0 ∧ deriv (fun t => I t 0) 0 = 1 ∧ deriv (I 0) 0 = 1 :=
  ⟨fun ξ hξ => by
      change (s + ξ * (ξ + s) + ξ = 0) ↔ _
      rw [show s + ξ * (ξ + s) + ξ = (ξ + s) * (1 + ξ) by ring, mul_eq_zero]
      grind,
    neg_pos.mpr hs, by simp, by simp, by simp, by simp, by simp, by simp⟩

end ExoticS4.Movie

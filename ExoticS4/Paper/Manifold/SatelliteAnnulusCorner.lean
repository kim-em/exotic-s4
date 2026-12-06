import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The endpoint corner of the satellite annulus

At either end of the outer annulus of X 861–867, let `u` point into the
exterior and `v` point into the pants height interval. The normal section is
the union of two closed half-planes. In `x = u-v, h = u+v` it has lower
boundary `h = -|x|`. We give the corner a half-space chart. Its transition
maps off the crease are smooth in the original piece coordinates.
-/

open Set
open scoped ContDiff

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusCorner

private noncomputable def root (x t : ℝ) := √(x ^ 2 + t ^ 2)

private theorem root_sq (x t : ℝ) : root x t ^ 2 = x ^ 2 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem root_ge (x t : ℝ) : |t| ≤ root x t :=
  Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs t, sq_nonneg x])

/-- Height in the glued space as a function of flat boundary height (X 861–867). -/
noncomputable def height (x t : ℝ) := 2 * t - root x t

/-- Signed half-space coordinate on the reentrant corner at the end of the
meridional annulus of (2.6). -/
noncomputable def flat (x h : ℝ) := (2 * h + √(h ^ 2 + 3 * x ^ 2)) / 3

private theorem flat_height (x t : ℝ) : flat x (height x t) = t :=
  have he : √((height x t) ^ 2 + 3 * x ^ 2) = 2 * root x t - t :=
    (Real.sqrt_eq_iff_eq_sq (by positivity)
      (by linarith [root_ge x t, le_abs_self t, abs_nonneg t])).mpr (by dsimp [height]; nlinarith only [root_sq x t])
  by unfold flat; rw [he]; unfold height; ring

private theorem height_flat (x h : ℝ) : height x (flat x h) = h :=
  let r := √(h ^ 2 + 3 * x ^ 2)
  have hs : r ^ 2 = h ^ 2 + 3 * x ^ 2 := Real.sq_sqrt (by positivity)
  have hr : |h| ≤ r := Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs h, sq_nonneg x])
  have he : root x (flat x h) = (h + 2 * r) / 3 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith [neg_abs_le h, abs_nonneg h])).mpr
      (by change x ^ 2 + ((2 * h + r) / 3) ^ 2 = _; nlinarith only [hs])
  by change 2 * ((2 * h + r) / 3) - root x (flat x h) = h; rw [he]; ring

/-- The endpoint chart in the normal two-plane, with the meridian circle
coordinate unchanged. Its inverse sends the signed half-plane to the glued corner. -/
noncomputable def chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (q.1, flat q.1 q.2)
  invFun q := (q.1, height q.1 q.2)
  left_inv q := Prod.ext rfl (height_flat _ _)
  right_inv q := Prod.ext rfl (flat_height _ _)
  continuous_toFun := by unfold flat; fun_prop
  continuous_invFun := by unfold height root; fun_prop

/-- Both sides are smooth wherever the original cross-section already has
smooth product coordinates (X 861–867). -/
theorem chart_smooth_off_corner :
    ContDiffOn ℝ ∞ chart {(0, 0)}ᶜ ∧ ContDiffOn ℝ ∞ chart.symm {(0, 0)}ᶜ :=
  have h (q : ℝ × ℝ) (hq : q ∈ ({(0, 0)} : Set (ℝ × ℝ))ᶜ) :
      q.1 ≠ 0 ∨ q.2 ≠ 0 := not_and_or.mp (fun e ↦ hq (Prod.ext e.1 e.2))
  have ha : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ √(q.2 ^ 2 + 3 * q.1 ^ 2)) {(0, 0)}ᶜ :=
    ((contDiff_snd.pow 2).add (contDiff_const.mul (contDiff_fst.pow 2))).contDiffOn.sqrt
      (fun q hq ↦ by rcases h q hq with hx | ht <;> positivity)
  have hb : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ root q.1 q.2) {(0, 0)}ᶜ :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.sqrt
      (fun q hq ↦ by rcases h q hq with hx | ht <;> positivity)
  ⟨contDiffOn_fst.prodMk (((contDiffOn_const.mul contDiffOn_snd).add ha).div_const _),
   contDiffOn_fst.prodMk ((contDiffOn_const.mul contDiffOn_snd).sub hb)⟩

private theorem height_le_iff (x t : ℝ) : -|x| ≤ height x t ↔ 0 ≤ t :=
  have hx : |x| ≤ root x t := Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs x, sq_nonneg t])
  ⟨fun h ↦ by dsimp [height] at h; linarith,
   fun ht ↦ by
    have hu : root x t ≤ |x| + t := by
      nlinarith only [root_sq x t, sq_abs x, mul_nonneg (abs_nonneg x) ht, ht, abs_nonneg x]
    dsimp [height]; linarith⟩

/-- The signed chart coordinate is nonnegative exactly on the physical union
of the exterior half-plane and the pants quadrant at an endpoint (X 861–867). -/
theorem flat_nonneg_iff (u v : ℝ) : 0 ≤ flat (u - v) (u + v) ↔ 0 ≤ u ∨ 0 ≤ v :=
  calc
    _ ↔ -|u - v| ≤ u + v := by
      simpa only [height_flat] using (height_le_iff (u - v) (flat (u - v) (u + v))).symm
    _ ↔ _ := by
      rcases le_total v u with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        grind
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        grind

private theorem flat_eq_zero_iff (x h : ℝ) : flat x h = 0 ↔ h = -|x| :=
  have hz : height x 0 = -|x| := by simp [height, root, Real.sqrt_sq_eq_abs]
  ⟨fun he ↦ (height_flat x h).symm.trans ((congrArg (height x) he).trans hz),
   fun he ↦ (congrArg (flat x) (he.trans hz.symm)).trans (flat_height x 0)⟩

/-- The zero slice of the rounded chart in the original diagonal coordinates
(X 861–867). Its two rays correspond to the two faces of the corner. -/
theorem chart_symm_boundary (x : ℝ) : chart.symm (x, 0) = (x, -|x|) :=
  Prod.ext rfl (by simp [chart, height, root, Real.sqrt_sq_eq_abs])

/-- At an inner cuff the strand side and the end pants meet in a quadrant.
Reflecting the endpoint chart gives its signed boundary height. Together these
two sign tests cover the outer and inner corner types of X 857–867. -/
theorem reflected_flat_nonneg_iff (u v : ℝ) :
    0 ≤ -flat (-u - -v) (-u + -v) ↔ 0 ≤ u ∧ 0 ≤ v :=
  have ha := flat_nonneg_iff (-u) (-v)
  have hb := flat_eq_zero_iff (-u - -v) (-u + -v)
  by rcases le_total u v with huv | hvu
     · rw [abs_of_nonneg (by linarith : 0 ≤ -u - -v)] at hb
       grind
     · rw [abs_of_nonpos (by linarith : -u - -v ≤ 0)] at hb
       grind

end ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusCorner

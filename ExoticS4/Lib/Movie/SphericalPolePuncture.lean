module

public import ExoticS4.Lib.Movie.SphericalMeridianChart
public import ExoticS4.Lib.Movie.MovingTraceRecut
public import ExoticS4.Lib.Movie.PoleMeridianProjection
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric

/-!
# A meridional sweep with a stationary exterior

In the straightened source of the spherical link, cut off the pole translation
before applying inversion. The two intervals between the straight core and
the support boundary move with this same coordinate change. Both transfers
have the same stationary exterior and the same endpoint stills.
See MWW Lemma 4.11, (3.1), l.1089–1095, and F l.590–598.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped ContDiff Manifold Topology NNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

namespace PolePlacement

/-- A cutoff translating the moving pole to the origin and vanishing before
the straightened strand reaches the arbitrary exterior (MWW Lemma 4.11). -/
structure MeridianCutoff (ρ : ℝ) where
  /-- The scalar coefficient of the pole translation. -/
  χ : E3 → ℝ
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ z, 0 ≤ χ z
  one : EqOn χ 1 (closedBall 0 (ρ / 2))
  zero : ∀ z, ρ ≤ ‖z‖ → χ z = 0
  /-- Lipschitz bound for choosing the meridian radius. -/
  bound : ℝ≥0
  lipschitz : LipschitzWith bound χ

theorem MeridianCutoff.exists_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    Nonempty (MeridianCutoff ρ) := by
  obtain ⟨χ, hs, hr, h₁, h₀, hL⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv (0 : E3)
      (r := ρ / 2) (half_pos hρ) (t := 2) one_lt_two
  exact ⟨⟨χ, hs, fun z => (hr (mem_range_self z)).1, h₁,
    fun z hz => notMem_support.mp fun h => (not_lt.mpr hz)
      (mem_ball_zero_iff.mp (by simpa only [add_halves] using h₀ h)),
    _, hL⟩⟩

private theorem norm_axis (u : ℝ) : ‖(WithLp.toLp 2 ![u, 0, 0] : E3)‖ = |u| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

namespace MeridianCutoff

variable {ρ : ℝ} (C : MeridianCutoff ρ) {r : ℝ}

/-- Move the pole to zero on the inner ball, fixing the exterior pointwise. -/
def translate (r t : ℝ) (z : E3) : E3 :=
  z + C.χ z • (-meridianPole r t)

/-- The cutoff displacement has Lipschitz bound proportional to the pole
radius (MWW Lemma 4.11). -/
theorem lipschitz_displacement (hr : 0 < r) (t : ℝ) :
    LipschitzWith (C.bound * r.toNNReal) (fun z => C.χ z • (-meridianPole r t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_neg, norm_meridianPole hr.le, NNReal.coe_mul,
    Real.coe_toNNReal _ hr.le]
  calc
    ‖C.χ x - C.χ y‖ * r ≤ ((C.bound : ℝ) * dist x y) * r :=
      mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact C.lipschitz.dist_le_mul x y) hr.le
    _ = (C.bound : ℝ) * r * dist x y := by ring

/-- The cutoff translation is a diffeomorphism for a sufficiently small pole
circle. It is defined on the entire spatial slice, including both joins. -/
def translation (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1) (t : ℝ) :
    E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
  (lipschitz_displacement C hr t).idAddDiffeomorph hsmall
    (C.smooth.smul contDiff_const) (by simp)

@[simp] theorem translation_apply (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (t : ℝ) (z : E3) : C.translation hr hsmall t z = C.translate r t z := by
  simp [translation, translate]

theorem translate_pole (hr : 0 < r) (hinner : r ≤ ρ / 2) (t : ℝ) :
    C.translate r t (meridianPole r t) = 0 := by
  have h := C.one (show meridianPole r t ∈ closedBall (0 : E3) (ρ / 2) by
    rw [mem_closedBall_zero_iff, norm_meridianPole hr.le]; exact hinner)
  simp [translate, show C.χ (meridianPole r t) = 1 from h]

theorem translate_exterior (t : ℝ) {z : E3} (hz : ρ ≤ ‖z‖) :
    C.translate r t z = z := by
  simp [translate, C.zero z hz]

/-- Applying the fixed oriented inversion after the cutoff translation gives
the moving-pole coordinates (MWW Definition 4.10). -/
def read (r t : ℝ) (z : E3) : E3 :=
  meridianRead 0 0 (C.translate r t z)

/-- Before projection, every point of the straight strand has the translated
inversion coordinates at its own cutoff radius (MWW Lemma 4.11). -/
theorem read_axis (t u : ℝ) :
    C.read r t (WithLp.toLp 2 ![u, 0, 0]) =
      meridianRead (C.χ (WithLp.toLp 2 ![u, 0, 0]) * r) t (WithLp.toLp 2 ![u, 0, 0]) := by
  have h (z : E3) :
      z + C.χ z • (-meridianPole r t) = z - meridianPole (C.χ z * r) t := by
    rw [smul_neg, ← sub_eq_add_neg]
    congr 1
    ext i
    fin_cases i <;> simp [meridianPole, mul_assoc]
  have hzero : meridianPole 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [meridianPole]
  simp only [read, translate, h, meridianRead, hzero, sub_zero]

private theorem fderiv_translate_invertible (hr : 0 < r)
    (hsmall : C.bound * r.toNNReal < 1) (t : ℝ) (z : E3) :
    (fderiv ℝ (C.translate r t) z).IsInvertible := by
  have hs : ContDiff ℝ ∞ (fun x : E3 => C.χ x • (-meridianPole r t)) :=
    C.smooth.smul contDiff_const
  have hd := (C.lipschitz_displacement hr t).hasFDerivAt_id_add hsmall
    (hs.differentiable (by simp) z)
  exact ⟨_, hd.fderiv.symm⟩

/-- The cutoff translation preserves the spatial orientation. Its Jacobian
is nonsingular everywhere and equals the identity in the open exterior
(MWW Definition 4.10). -/
theorem det_fderiv_translate_pos (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (t : ℝ) (z : E3) :
    0 < (fderiv ℝ (C.translate r t) z).det := by
  let F := fun y => (fderiv ℝ (C.translate r t) y).det
  have hs : ContDiff ℝ ∞ (C.translate r t) := contDiff_id.add (C.smooth.smul contDiff_const)
  have hF : Continuous F := ContinuousLinearMap.continuous_det.comp (hs.continuous_fderiv (by simp))
  let y : E3 := WithLp.toLp 2 ![|ρ| + 1, 0, 0]
  have hy : ρ < ‖y‖ := by
    rw [show ‖y‖ = abs (abs ρ + 1) from norm_axis _, abs_of_pos (by positivity)]
    linarith [le_abs_self ρ]
  have he : C.translate r t =ᶠ[𝓝 y] id := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hy)] with q hq
    exact C.translate_exterior t hq.le
  have hOne : F y = 1 := by simp [F, he.fderiv_eq, ContinuousLinearMap.det]
  by_contra! h
  obtain ⟨q, hq⟩ := intermediate_value_univ z y hF ⟨h, by rw [hOne]; exact zero_le_one⟩
  obtain ⟨e, heq⟩ := fderiv_translate_invertible C hr hsmall t q
  change (fderiv ℝ (C.translate r t) q).det = 0 at hq
  rw [← heq] at hq
  exact (LinearEquiv.det e.toLinearEquiv).ne_zero ((LinearEquiv.coe_det _).trans hq)

private theorem smooth_pole (r : ℝ) : ContDiff ℝ ∞ (meridianPole r) := by
  rw [contDiff_euclidean]
  have h : ContDiff ℝ ∞ (fun t : ℝ => 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul h.cos
  · exact contDiff_const.mul h.sin

/-- The cutoff translations constitute one smooth coordinate change for the
whole cylinder (MWW Definition 4.10). -/
theorem contDiff_translate : ContDiff ℝ ∞ (fun q : ℝ × E3 => C.translate r q.1 q.2) :=
  contDiff_snd.add ((C.smooth.comp contDiff_snd).smul
    (((smooth_pole r).comp contDiff_fst).neg))

/-- The cutoff translation can be undone smoothly in both time and space
(MWW Definition 4.10). -/
theorem contDiff_translation_symm (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1) :
    ContDiff ℝ ∞ (fun q : ℝ × E3 => (C.translation hr hsmall q.1).symm q.2) := by
  rw [← contDiffOn_univ]
  have hbij (t : ℝ) : Bijective (C.translate r t) := by
    have h : (fun z => C.translation hr hsmall t z) = C.translate r t :=
      funext (C.translation_apply hr hsmall t)
    rw [← h]
    exact (C.translation hr hsmall t).bijective
  have hs := (C.contDiff_translate (r := r)).contDiffOn.parametric_invFun
    (Ω := (univ : Set ℝ)) isOpen_univ (by simp) (fun t _ => hbij t)
    (fun t _ => fderiv_translate_invertible C hr hsmall t)
  rw [univ_prod_univ] at hs
  refine hs.congr fun q _ => ?_
  have hq : C.translate r q.1 ((C.translation hr hsmall q.1).symm q.2) = q.2 := by
    rw [← C.translation_apply hr hsmall]
    exact (C.translation hr hsmall q.1).apply_symm_apply q.2
  exact (leftInverse_invFun (hbij q.1).injective _).symm.trans
    (congrArg (invFun (C.translate r q.1)) hq)

private theorem pole_return (r : ℝ) : meridianPole r 1 = meridianPole r 0 := by
  ext i
  fin_cases i <;> simp [meridianPole, Real.cos_two_pi, Real.sin_two_pi]

private theorem arc_reflect (a u t : ℝ) :
    meridianArc a u (1 - t) =
      ((meridianArc a u t).1, (meridianArc a u t).2.1, -(meridianArc a u t).2.2) := by
  unfold meridianArc
  rw [show 2 * Real.pi * (1 - t) = -(2 * Real.pi * t - 2 * Real.pi) by ring]
  simp [neg_div]

/-- The core and both joining intervals are reflected in depth under
time reversal, point by point with their original parameters (MWW (3.1)). -/
theorem read_axis_reflect (t u : ℝ) :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    C.read r (1 - t) z = WithLp.toLp 2
      ![C.read r t z 0, C.read r t z 1, -C.read r t z 2] := by
  simp [read_axis, meridianRead_straight, arc_reflect]

/-- On the whole core the cutoff placement has the original translated
inversion coordinates (MWW Lemma 4.11). -/
theorem read_core {t u : ℝ} (hu : |u| ≤ ρ / 2) :
    C.read r t (WithLp.toLp 2 ![u, 0, 0]) = meridianRead r t (WithLp.toLp 2 ![u, 0, 0]) := by
  rw [read_axis]
  have hχ : C.χ (WithLp.toLp 2 ![u, 0, 0]) = 1 :=
    C.one (mem_closedBall_zero_iff.mpr ((norm_axis u).symm ▸ hu))
  rw [hχ, one_mul]

/-- The inside ends of both joins retain the exact core coordinates and
their outside ends have the coordinates of the fixed exterior (MWW (3.1)). -/
theorem read_join_ends {t u : ℝ} :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    (|u| = ρ / 2 → C.read r t z = meridianRead r t z) ∧
    (|u| = ρ → C.read r t z = meridianRead 0 0 z) := by
  let z : E3 := WithLp.toLp 2 ![u, 0, 0]
  have hz : ‖z‖ = |u| := norm_axis u
  constructor
  · exact fun h => C.read_core h.le
  · intro hu
    change C.read r t z = _
    rw [read, C.translate_exterior _ (hz.trans hu).ge]

/-- At every exterior point the two half-turns use the same stationary
coordinates. The formula holds off the link as well (MWW Lemma 4.11). -/
theorem read_exterior (t : ℝ) {z : E3} (hz : ρ ≤ ‖z‖) :
    C.read r t z = meridianRead 0 0 z := by
  rw [read, C.translate_exterior t hz]

/-- Both joining intervals are inside the source ball. Their images stay
outside the fixed exterior sphere (MWW (3.1)). -/
theorem norm_translate_lt (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (t : ℝ) {z : E3} (hz : ‖z‖ < ρ) :
    ‖C.translate r t z‖ < ρ := by
  by_contra! h
  have hfix := C.translate_exterior (r := r) t h
  have he : z = C.translate r t z := by
    apply (C.translation hr hsmall t).injective
    change C.translation hr hsmall t z = C.translation hr hsmall t (C.translate r t z)
    rw [C.translation_apply, C.translation_apply]
    exact hfix.symm
  exact h.not_gt (he ▸ hz)

private theorem zero_pole : meridianPole 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [meridianPole]

/-- The cutoff inversion is jointly smooth off the moving pole
(MWW Definition 4.10). -/
theorem contDiffAt_read {q : ℝ × E3} (hq : C.translate r q.1 q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E3 => C.read r q.1 q.2) q := by
  have hm : C.translate r q.1 q.2 ≠ meridianPole 0 0 := zero_pole.symm ▸ hq
  exact (contDiffAt_meridianRead (p := (0, C.translate r q.1 q.2)) hm).comp
    (f := fun q : ℝ × E3 => (0, C.translate r q.1 q.2)) q
    (contDiffAt_const.prodMk (C.contDiff_translate (r := r)).contDiffAt)

/-- The spatial reading in the cutoff inversion preserves the orientation
of the straightened source (MWW Definition 4.10). -/
theorem det_fderiv_read_pos (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    {t : ℝ} {z : E3} (hz : C.translate r t z ≠ 0) :
    0 < (fderiv ℝ (C.read r t) z).det := by
  have hm : C.translate r t z ≠ meridianPole 0 0 := zero_pole.symm ▸ hz
  have hs : ContDiff ℝ ∞ (C.translate r t) := contDiff_id.add (C.smooth.smul contDiff_const)
  have hf : DifferentiableAt ℝ (meridianRead 0 0) (C.translate r t z) :=
    ((contDiffAt_meridianRead (p := (0, C.translate r t z)) hm).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hd := hf.hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt
  rw [show fderiv ℝ (C.read r t) z = _ from hd.fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (det_fderiv_meridianRead_pos hm) (C.det_fderiv_translate_pos hr hsmall t z)

/-- Read a point back in the fixed source, including all its normal values
(MWW Definition 4.10). -/
def unread (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1) (t : ℝ) (z : E3) : E3 :=
  (C.translation hr hsmall t).symm (meridianUnread 0 0 z)

@[simp] theorem unread_read (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (t : ℝ) (z : E3) : C.unread hr hsmall t (C.read r t z) = z := by
  rw [unread, read, meridianUnread_read, ← C.translation_apply hr hsmall]
  exact (C.translation hr hsmall t).symm_apply_apply z

@[simp] theorem read_unread (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (t : ℝ) (z : E3) : C.read r t (C.unread hr hsmall t z) = z := by
  rw [read, unread, ← C.translation_apply hr hsmall,
    Diffeomorph.apply_symm_apply, meridianRead_unread]

theorem read_ne_zero (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (hinner : r ≤ ρ / 2) {t : ℝ} {z : E3} (hz : z ≠ meridianPole r t) :
    C.read r t z ≠ 0 := by
  apply meridianRead_ne_zero
  rw [zero_pole, ← C.translate_pole hr hinner t]
  intro h
  apply hz
  apply (C.translation hr hsmall t).injective
  change C.translation hr hsmall t z = C.translation hr hsmall t (meridianPole r t)
  simpa only [C.translation_apply] using h

/-- On the punctured space the inverse reads smoothly in time and space
(MWW Definition 4.10). -/
theorem contDiffAt_unread (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    {q : ℝ × E3} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E3 => C.unread hr hsmall q.1 q.2) q :=
  (C.contDiff_translation_symm hr hsmall).contDiffAt.comp q
    (contDiffAt_fst.prodMk ((contDiffAt_meridianUnread 0 0 hq).comp q contDiffAt_snd))

/-- Inversion sends the cutoff translation radius to its reciprocal
(MWW Lemma 4.11). -/
theorem norm_read (t : ℝ) (z : E3) :
    ‖C.read r t z‖ = 1 / ‖C.translate r t z‖ := by
  rw [read, norm_meridianRead, zero_pole, sub_zero]

private theorem axis_depth_sq_gt {t : ℝ} (hr : 0 < r)
    (hsmall : C.bound * r.toNNReal < 1) {z y : E3}
    (hzy : ‖z‖ < ρ) (hy : ρ ≤ ‖y‖) (hne : C.translate r t z ≠ 0)
    (h₀ : C.read r t y 0 = C.read r t z 0) (h₁ : C.read r t y 1 = C.read r t z 1) :
    C.read r t y 2 ^ 2 < C.read r t z 2 ^ 2 := by
  apply depth_sq_lt_of_norm_lt _ h₀ h₁
  rw [norm_read, norm_read, C.translate_exterior _ hy]
  exact one_div_lt_one_div_of_lt (norm_pos_iff.mpr hne)
    ((C.norm_translate_lt hr hsmall t hzy).trans_le hy)

private theorem axis_cut_depth {t u : ℝ} (ht : t = 0 ∨ t = 1 / 2 ∨ t = 1) :
    C.read r t (WithLp.toLp 2 ![u, 0, 0]) 2 = 0 := by
  rw [read_axis, meridianRead_straight]
  let a := C.χ (WithLp.toLp 2 ![u, 0, 0]) * r
  change (meridianArc a u t).2.2 = 0
  obtain ⟨h0, hm, h1⟩ := meridianArc_cuts a u
  rcases ht with rfl | rfl | rfl
  · rw [h0]
  · rw [hm]
  · rw [h1, h0]

/-- At a coincident projection of the moving strand or either joining
interval with the stationary exterior, the moving point is strictly above
in the front transfer and strictly below in the back transfer (MWW (3.1)).
At the three cuts there is no such coincidence. -/
theorem axis_crosses_exterior (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    {t u : ℝ} {y : E3} (hu : |u| < ρ) (hy : ρ ≤ ‖y‖)
    (hne : C.read r t (WithLp.toLp 2 ![u, 0, 0]) ≠ 0)
    (h₀ : C.read r t y 0 = C.read r t (WithLp.toLp 2 ![u, 0, 0]) 0)
    (h₁ : C.read r t y 1 = C.read r t (WithLp.toLp 2 ![u, 0, 0]) 1) :
    let arc := C.read r t (WithLp.toLp 2 ![u, 0, 0])
    (t ∈ Ioo 0 (1 / 2) → C.read r t y 2 < arc 2) ∧
    (t ∈ Ioo (1 / 2) 1 → arc 2 < C.read r t y 2) ∧
    ¬ (t = 0 ∨ t = 1 / 2 ∨ t = 1) := by
  let z : E3 := WithLp.toLp 2 ![u, 0, 0]
  have hz : ‖z‖ = |u| := norm_axis u
  have hT : C.translate r t z ≠ 0 := by
    intro h
    apply hne
    change meridianRead 0 0 (C.translate r t z) = 0
    rw [h]
    simp [meridianRead, zero_pole, sweepAxes, EuclideanGeometry.inversion]
  have hs := axis_depth_sq_gt C hr hsmall (hz.symm ▸ hu) hy hT h₀ h₁
  have hd : C.read r t z 2 = (meridianArc (C.χ z * r) u t).2.2 := by
    simp [z, read_axis, meridianRead_straight]
  have hχ : 0 < C.χ z * r := by
    refine lt_of_le_of_ne (mul_nonneg (C.nonneg z) hr.le) ?_
    intro h
    rw [hd, ← h] at hs
    exact (sq_nonneg (C.read r t y 2)).not_gt (by simpa [meridianArc] using hs)
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · exact (abs_lt.mp ((sq_lt_sq.mp hs).trans_eq (abs_of_pos
      (hd ▸ meridianArc_front hχ ht)))).2
  · simpa only [neg_neg] using (abs_lt.mp ((sq_lt_sq.mp hs).trans_eq (abs_of_neg
      (hd ▸ meridianArc_behind hχ ht)))).1
  · rw [axis_cut_depth C ht, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    exact (sq_nonneg _).not_gt hs

/-- The translated inversion returns pointwise at the outer cuts, on the
whole spatial slice (MWW (3.1)). -/
theorem read_return (z : E3) : C.read r 1 z = C.read r 0 z := by
  simp [read, translate, pole_return]

/-- The full continued cylinder in these coordinates. The omitted point
does not belong to the image of the spherical link (MWW Definition 4.10). -/
def trace (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1) (S : SurfaceData E3) :
    SurfaceData (SlabSpace E3) where
  carrier := {q | q.2 ≠ 0 ∧ C.unread hr hsmall q.1 q.2 ∈ S.carrier}
  f q := S.f (C.unread hr hsmall q.1 q.2)

/-- The read coordinates retain precisely the original material points and
ordered defining values (MWW Definition 4.10). -/
theorem trace_at_read (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (S : SurfaceData E3) {t : ℝ} {z : E3} (hz : C.read r t z ≠ 0) :
    ((t, C.read r t z) ∈ (C.trace hr hsmall S).carrier ↔ z ∈ S.carrier) ∧
      (C.trace hr hsmall S).f (t, C.read r t z) = S.f z := by
  simp [trace, hz]

/-- At the two outer cuts the complete spatial carrier and ordered normal
equation are identical (MWW (3.1)). -/
theorem trace_return (hr : 0 < r) (hsmall : C.bound * r.toNNReal < 1)
    (S : SurfaceData E3) (y : E3) :
    ((1, y) ∈ (C.trace hr hsmall S).carrier ↔ (0, y) ∈ (C.trace hr hsmall S).carrier) ∧
      (C.trace hr hsmall S).f (1, y) = (C.trace hr hsmall S).f (0, y) := by
  have h : C.unread hr hsmall 1 y = C.unread hr hsmall 0 y := by
    rw [← C.unread_read hr hsmall 0 (C.unread hr hsmall 1 y), ← C.read_return,
      C.read_unread]
  simp [trace, h]

end MeridianCutoff
end PolePlacement

open PolePlacement

namespace SphericalMeridianChart

variable {L : FramedLink} {p : LinkPole L} {x : p.support} (C : SphericalMeridianChart p x)

/-- A small transverse disk and a cutoff inside the straightened link
neighbourhood. The cutoff is one on the core and vanishes at the outside
ends of the two joining intervals (MWW Lemma 4.11, (3.1), l.1089–1095). -/
structure MeridianSweep where
  /-- The outside radius of the joining intervals. -/
  outer : ℝ
  outer_lt : outer < C.radius
  /-- Translation cutoff fixing the spherical tangle outside the straight strand. -/
  cutoff : MeridianCutoff outer
  /-- The radius of the pole's normal circle. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ outer / 4
  translation_small : cutoff.bound * radius.toNNReal < 1
  /-- The actual positively transverse meridian of the spherical link. -/
  disk : PositiveMeridianDisk L
  pole_eq : ∀ t : AllTimes,
    disk.placement.pole disk.base.point t = C.lift (meridianPole radius t)

/-- The positive transverse disk can have radius at most one sixteenth of
the support radius. Both joining intervals lie inside the straightened
link neighbourhood (MWW Lemma 4.11 and l.1089–1095). -/
theorem exists_meridianSweep_radius_le_sixteenth :
    ∃ A : C.MeridianSweep, A.radius ≤ A.outer / 16 := by
  let ρ := C.radius / 2
  have hρ : 0 < ρ := half_pos C.radius_pos
  obtain ⟨A⟩ := MeridianCutoff.exists_of_pos hρ
  let r := min (ρ / 16) (2 * ((A.bound : ℝ) + 1))⁻¹
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr₁₆ : r ≤ ρ / 16 := min_le_left _ _
  have hrρ : r ≤ ρ / 4 := by linarith
  have hρC : ρ < C.radius := half_lt_self C.radius_pos
  have hsmall : A.bound * r.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ hr.le]
    have hK : 0 ≤ (A.bound : ℝ) := A.bound.coe_nonneg
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨M, hM⟩ := C.exists_round_pole hr (hrρ.trans_lt (by linarith))
  exact ⟨⟨ρ, hρC, A, r, hr, hrρ, hsmall, M, hM⟩, hr₁₆⟩

/-- The model uses a round positive disk of sufficiently small radius and
two joining intervals inside the original link neighbourhood
(MWW Lemma 4.11 and l.1089–1095). -/
theorem exists_meridianSweep : Nonempty C.MeridianSweep :=
  ⟨C.exists_meridianSweep_radius_le_sixteenth.choose⟩

namespace MeridianSweep

variable {C} (A : C.MeridianSweep)

private theorem radius_le_half : A.radius ≤ A.outer / 2 := by
  linarith [A.radius_le, A.radius_pos]

/-- The actual spherical link in the cutoff inversion, before taking its
front and reversed-back transfers (MWW Definition 4.10 and Lemma 4.11). -/
def trace : SurfaceData (SlabSpace E3) :=
  A.cutoff.trace A.radius_pos A.translation_small C.sourceData

/-- Every point of the punctured cylinder has its material point in the
original tangle (MWW Definition 4.10). -/
theorem trace_exists_source {t : ℝ} {y : E3} (hy : (t, y) ∈ A.trace.carrier) :
    ∃ z ∈ C.sourceData.carrier, A.cutoff.read A.radius t z = y ∧
      A.trace.f (t, y) = C.sourceData.f z :=
  ⟨A.cutoff.unread A.radius_pos A.translation_small t y, hy.2,
    A.cutoff.read_unread A.radius_pos A.translation_small t y, rfl⟩

/-- Change from the cutoff inversion to the moving spherical coordinates
(MWW Definition 4.10). -/
def toSpherical (q : AllTimes × E3) : AllTimes × E3 :=
  (q.1, A.disk.placement.project A.disk.base.point
    (q.1, C.lift (A.cutoff.unread A.radius_pos A.translation_small q.1 q.2)))

private theorem unread_avoids {q : AllTimes × E3} (hq : q.2 ≠ 0) :
    C.lift (A.cutoff.unread A.radius_pos A.translation_small q.1 q.2) ≠
      A.disk.placement.pole A.disk.base.point q.1 := by
  intro h
  have hz := C.lift_injective (h.trans (A.pole_eq q.1))
  have hz' := congrArg (A.cutoff.read A.radius (q.1 : ℝ)) hz
  rw [A.cutoff.read_unread] at hz'
  apply hq
  rw [hz', MeridianCutoff.read, A.cutoff.translate_pole A.radius_pos (radius_le_half A)]
  have hzero : meridianPole 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [meridianPole]
  simp [meridianRead, hzero, sweepAxes, EuclideanGeometry.inversion]

/-- The comparison is smooth near every point in the punctured cylinder
(MWW Definition 4.10). -/
theorem contMDiffAt_toSpherical {q : AllTimes × E3} (hq : q.2 ≠ 0) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ A.toSpherical q := by
  have h := (A.cutoff.contDiffAt_unread A.radius_pos A.translation_small
    (q := ((q.1 : ℝ), q.2)) hq).contMDiffAt
  have hg : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : AllTimes × E3 => A.cutoff.unread A.radius_pos A.translation_small z.1 z.2) q :=
    h.comp (f := fun z : AllTimes × E3 => ((z.1 : ℝ), z.2)) q
      ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space contMDiff_snd).contMDiffAt
  let u (z : AllTimes × E3) : AllTimes × E3 :=
    (z.1, A.cutoff.unread A.radius_pos A.translation_small z.1 z.2)
  have hu : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ u q :=
    contMDiffAt_fst.prodMk hg
  have hp := C.contMDiffAt_project_source A.disk.placement A.disk.base (u q) (unread_avoids A hq)
  exact contMDiffAt_fst.prodMk (hp.comp (f := u) q hu)

/-- The change of coordinates gives the original carrier and the actual
ordered defining equation even off the link (MWW Definition 4.10). -/
theorem toSpherical_agrees {q : AllTimes × E3} (hq : q.2 ≠ 0) :
    (A.toSpherical q ∈ (A.disk.placement.fixedLinkTrace A.disk.base).carrier ↔
      ((q.1 : ℝ), q.2) ∈ A.trace.carrier) ∧
    (A.disk.placement.fixedLinkTrace A.disk.base).f (A.toSpherical q) =
      A.trace.f ((q.1 : ℝ), q.2) := by
  simpa [toSpherical, trace, MeridianCutoff.trace, hq] using
    C.fixedLinkTrace_at_source A.disk.placement A.disk.base q.1 (unread_avoids A hq)

/-- The comparison covers the entire spherical cylinder, including the two
joins and the stationary exterior (MWW Definition 4.10). -/
theorem toSpherical_covers :
    A.toSpherical '' {q | ((q.1 : ℝ), q.2) ∈ A.trace.carrier} =
      (A.disk.placement.fixedLinkTrace A.disk.base).carrier := by
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact (A.toSpherical_agrees (show q.2 ≠ 0 from hq.1)).1.mpr hq
  · rw [A.disk.placement.fixedLinkTrace_eq_projectedCylinder A.disk.base
      (fun t => A.disk.pole_placement t ▸ A.disk.avoids_track t)]
    rintro _ ⟨⟨t, u⟩, rfl⟩
    obtain ⟨z, hz, hLift⟩ := C.exists_sourcePoint ⟨u.val, u.property⟩
    have he : C.lift z = u.val := Subtype.ext hLift
    have hne : z ≠ meridianPole A.radius t := fun h => A.disk.avoids_track t (by
      rw [← A.disk.pole_placement t, A.pole_eq t, ← h, he]
      exact u.property)
    have hm := A.cutoff.read_ne_zero A.radius_pos A.translation_small (radius_le_half A) hne
    refine ⟨(t, A.cutoff.read A.radius t z), ⟨hm, ?_⟩, ?_⟩
    · rwa [A.cutoff.unread_read]
    · simp [toSpherical, he]

/-- Inside the stationary exterior radius, every material point lies on the
straightened axis (MWW l.916–918). -/
theorem source_axis {z : E3} (hz : z ∈ C.sourceData.carrier) (hsmall : ‖z‖ < A.outer) :
    z = WithLp.toLp 2 ![z 0, 0, 0] := by
  have h := (C.lift_mem_link_iff (mem_ball_zero_iff.mpr (hsmall.trans A.outer_lt))).mp hz
  ext i
  fin_cases i
  · rfl
  · exact congrArg (fun w : E2 => w 0) h
  · exact congrArg (fun w : E2 => w 1) h

/-- The two transfers have identical planar trajectories on the entire
original link, including both joining arcs and the fixed exterior.
The back transfer runs the second half in reverse (MWW (3.1)). -/
theorem front_back_projection (t : ℝ) {z : E3} (hz : z ∈ C.sourceData.carrier) :
    (A.cutoff.read A.radius (1 - t) z 0, A.cutoff.read A.radius (1 - t) z 1) =
      (A.cutoff.read A.radius t z 0, A.cutoff.read A.radius t z 1) := by
  by_cases h : ‖z‖ < A.outer
  · have he := source_axis A hz h
    have hxy := congrArg (fun y : E3 => (y 0, y 1))
      (A.cutoff.read_axis_reflect (r := A.radius) t (z 0))
    change (A.cutoff.read A.radius (1 - t) (WithLp.toLp 2 ![z 0, 0, 0]) 0,
        A.cutoff.read A.radius (1 - t) (WithLp.toLp 2 ![z 0, 0, 0]) 1) =
      (A.cutoff.read A.radius t (WithLp.toLp 2 ![z 0, 0, 0]) 0,
        A.cutoff.read A.radius t (WithLp.toLp 2 ![z 0, 0, 0]) 1) at hxy
    rwa [← he] at hxy
  · rw [A.cutoff.read_exterior _ (le_of_not_gt h), A.cutoff.read_exterior _ (le_of_not_gt h)]

/-- Exterior points retain their fixed coordinates and full ordered
defining equation, including off the link (MWW Lemma 4.11 and (3.1)). -/
theorem stationary_exterior (t : ℝ) {z : E3} (hz : A.outer ≤ ‖z‖) :
    let y := meridianRead 0 0 z
    ((t, y) ∈ A.trace.carrier ↔ z ∈ C.sourceData.carrier) ∧
      A.trace.f (t, y) = C.sourceData.f z := by
  have hp : z ≠ meridianPole A.radius t := by
    intro h
    rw [h, norm_meridianPole A.radius_pos.le] at hz
    linarith [A.radius_le, A.radius_pos]
  have hne := A.cutoff.read_ne_zero A.radius_pos A.translation_small (radius_le_half A) hp
  simpa only [trace, A.cutoff.read_exterior t hz] using
    A.cutoff.trace_at_read A.radius_pos A.translation_small C.sourceData hne

/-- The unperturbed front projection of this actual meridian has the
doubled interval of the straight model. A generic Reidemeister word requires
a further supported perturbation (MWW (3.1), l.433–437). -/
theorem front_quarter_doubled {u : ℝ} (hu : u ∈ Ioo A.radius (A.outer / 2)) :
    ∃ v ∈ Ioo 0 A.radius,
      let z := A.cutoff.read A.radius (1 / 4) (WithLp.toLp 2 ![u, 0, 0])
      let w := A.cutoff.read A.radius (1 / 4) (WithLp.toLp 2 ![v, 0, 0])
      (z 0, z 1) = (w 0, w 1) := by
  obtain ⟨v, hv, he⟩ := meridianProjection_doubled_core A.radius_pos hu
  refine ⟨v, hv, ?_⟩
  dsimp only
  rw [A.cutoff.read_core (by rw [abs_of_pos (A.radius_pos.trans hu.1)]; exact hu.2.le),
    A.cutoff.read_core (by rw [abs_of_pos hv.1]; exact hv.2.le.trans (radius_le_half A)),
    meridianRead_straight, meridianRead_straight]
  simpa [meridianProjection, meridianReadingShear] using he

/-- The front transfer and the time reverse of the back transfer paste
to the actual meridional trace (F l.596–598, MWW (3.1)).
In particular every normal value at the intermediate still is shared. -/
theorem pastes_front_undoBack :
    SurfaceData.Pastes (traceOn A.trace (Icc 0 1))
      (traceOn A.trace (Icc 0 (1 / 2))) (traceOn A.trace (Icc (1 / 2) 1)) :=
  pastes_traceOn A.trace (by norm_num) (by norm_num)

/-- Restricting the trace to a time interval keeps each included spatial
section and its defining equation (MWW (3.1)). -/
theorem sectionAt_traceOn_of_mem (S : SurfaceData (SlabSpace E3)) {t : ℝ}
    {I : Set ℝ} (ht : t ∈ I) : sectionAt (traceOn S I) t = sectionAt S t := by
  have hcarrier : (sectionAt (traceOn S I) t).carrier = (sectionAt S t).carrier := by
    ext y
    change ((t, y) ∈ S.carrier ∧ t ∈ I) ↔ (t, y) ∈ S.carrier
    exact and_iff_left ht
  exact congrArg (fun K => SurfaceData.mk K (sectionAt S t).f) hcarrier

/-- At the intermediate cut both halves have the same full spatial
section. At the two outer cuts they have the same section as well, including
the ordered framing off the carrier (MWW (3.1) and F l.596–598). -/
theorem shared_sections :
    sectionAt (traceOn A.trace (Icc 0 (1 / 2))) (1 / 2) =
      sectionAt (traceOn A.trace (Icc (1 / 2) 1)) (1 / 2) ∧
    sectionAt (traceOn A.trace (Icc 0 (1 / 2))) 0 =
      sectionAt (traceOn A.trace (Icc (1 / 2) 1)) 1 := by
  rw [sectionAt_traceOn_of_mem A.trace (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num),
    sectionAt_traceOn_of_mem A.trace (show (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 by norm_num),
    sectionAt_traceOn_of_mem A.trace (show (0 : ℝ) ∈ Icc 0 (1 / 2) by norm_num),
    sectionAt_traceOn_of_mem A.trace (show (1 : ℝ) ∈ Icc (1 / 2) 1 by norm_num)]
  have h (y : E3) := A.cutoff.trace_return A.radius_pos A.translation_small C.sourceData y
  exact ⟨rfl, congrArg₂ SurfaceData.mk
    (Set.ext fun y => (h y).1.symm) (funext fun y => (h y).2.symm)⟩

/-- A point of either joining interval of the actual link is present in
the spherical trace throughout the sweep (MWW Lemma 4.11).
The intervals include their common endpoints with the core and with the
stationary exterior. -/
theorem joining_point {u : ℝ} (hu : |u| ≤ A.outer) (t : AllTimes) :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    let y := A.cutoff.read A.radius t z
    ((t : ℝ), y) ∈ A.trace.carrier ∧
      A.toSpherical (t, y) =
        (t, A.disk.placement.project A.disk.base.point (t, C.lift z)) := by
  let z : E3 := WithLp.toLp 2 ![u, 0, 0]
  have hz : ‖z‖ = |u| := norm_axis u
  have hc : z ∈ C.sourceData.carrier := by
    apply (C.lift_mem_link_iff (mem_ball_zero_iff.mpr ((hz.trans_le hu).trans_lt A.outer_lt))).mpr
    ext i
    fin_cases i <;> rfl
  have hne : z ≠ meridianPole A.radius t := fun h => A.disk.avoids_track t (by
    rw [← A.disk.pole_placement t, A.pole_eq t, ← h]
    exact hc)
  exact ⟨⟨A.cutoff.read_ne_zero A.radius_pos A.translation_small (radius_le_half A) hne, by
    rwa [A.cutoff.unread_read]⟩, by simp [toSpherical]⟩

/-- At a cut the projected core and both joins have no double point with
any other point of the link. Thus the moving portion contributes no crossing
labels to either shared still (MWW (3.1)). -/
theorem cut_projection_eq {t : AllTimes} (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1 / 2 ∨ (t : ℝ) = 1)
    {u : ℝ} (hu : |u| < A.outer) {y : E3} (hy : y ∈ C.sourceData.carrier) :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    (A.cutoff.read A.radius t y 0, A.cutoff.read A.radius t y 1) =
      (A.cutoff.read A.radius t z 0, A.cutoff.read A.radius t z 1) → y = z := by
  intro z he
  by_cases h : ‖y‖ < A.outer
  · have hd : A.cutoff.read A.radius t y 2 = 0 :=
      (source_axis A hy h).symm ▸ MeridianCutoff.axis_cut_depth A.cutoff ht
    have hz : A.cutoff.read A.radius t z 2 = 0 := MeridianCutoff.axis_cut_depth A.cutoff ht
    have hread : A.cutoff.read A.radius t y = A.cutoff.read A.radius t z := by
      ext j
      fin_cases j
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
      · exact hd.trans hz.symm
    simpa only [A.cutoff.unread_read] using
      congrArg (A.cutoff.unread A.radius_pos A.translation_small t) hread
  · exact False.elim ((A.cutoff.axis_crosses_exterior A.radius_pos A.translation_small
      hu (le_of_not_gt h) (A.joining_point hu.le t).1.1
      (congrArg Prod.fst he) (congrArg Prod.snd he)).2.2 ht)

/-- At a crossing with the stationary exterior, the front and back
continuations give opposite over-strands at the same planar crossing.
This applies along both joining arcs all the way to the stationary ends
(MWW (3.1) and l.1089–1095). -/
theorem front_back_crossing {t u : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) (hu : |u| < A.outer)
    {y : E3} (hy : A.outer ≤ ‖y‖) :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    let front := A.cutoff.read A.radius t z
    let back := A.cutoff.read A.radius (1 - t) z
    let still := meridianRead 0 0 y
    (still 0, still 1) = (front 0, front 1) → still 2 < front 2 ∧ back 2 < still 2 := by
  intro z front back still he
  let tf : AllTimes := ⟨t, trivial⟩
  let tb : AllTimes := ⟨1 - t, trivial⟩
  have htf : front ≠ 0 := (A.joining_point hu.le tf).1.1
  have htb : back ≠ 0 := (A.joining_point hu.le tb).1.1
  have hxy : (front 0, front 1) = (back 0, back 1) :=
    (congrArg (fun z : E3 => (z 0, z 1)) (A.cutoff.read_axis_reflect t u)).symm
  have hf : (A.cutoff.read A.radius t y 0, A.cutoff.read A.radius t y 1) =
      (front 0, front 1) := by
    rwa [A.cutoff.read_exterior t hy]
  have hb : (A.cutoff.read A.radius (1 - t) y 0, A.cutoff.read A.radius (1 - t) y 1) =
      (back 0, back 1) := by
    rw [A.cutoff.read_exterior (1 - t) hy]
    exact he.trans hxy
  have h₁ := (A.cutoff.axis_crosses_exterior A.radius_pos A.translation_small hu hy htf
    (congrArg Prod.fst hf) (congrArg Prod.snd hf)).1 ht
  have h₂ := (A.cutoff.axis_crosses_exterior A.radius_pos A.translation_small hu hy htb
    (congrArg Prod.fst hb) (congrArg Prod.snd hb)).2.1
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨by simpa only [A.cutoff.read_exterior t hy] using h₁,
    by simpa only [A.cutoff.read_exterior (1 - t) hy] using h₂⟩

end MeridianSweep
end SphericalMeridianChart
end ExoticS4.Movie

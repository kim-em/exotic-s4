import ExoticS4.Paper.Manifold.SatelliteOneHoleContour
import TauCeti.Topology.Homotopy.Path

/-!
# The three arcs of the positive one-hole contour

The two radial directions with real part `-1/4` mark the corners where the contour
leaves the outer cuff and returns to it. In traversal order the loop runs up the outer
meridian, down the chord, and back along the lower meridian (X l.864–883).
-/

open Set
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.OneHoleContour

private def cornerAngle : ℝ := Real.arccos (-(1 / 4))

private theorem angle_bounds : 0 < cornerAngle ∧ cornerAngle < Real.pi := by
  exact ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩

private theorem cos_angle : Real.cos cornerAngle = -(1 / 4) :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- First corner time in the positively oriented polar loop about the strand at one. -/
def upperCut : I := ⟨cornerAngle / (2 * Real.pi), div_nonneg angle_bounds.1.le (by positivity),
  (div_le_one (by positivity)).mpr (by linarith [angle_bounds.2, Real.pi_pos])⟩

/-- Second corner time of the same loop. -/
def lowerCut : I := σ upperCut

private def angle (t : I) := 2 * Real.pi * t.val

private theorem angle_upper : angle upperCut = cornerAngle := by
  unfold angle upperCut
  dsimp
  field_simp

private theorem angle_lower : angle lowerCut = 2 * Real.pi - cornerAngle := by
  change 2 * Real.pi * (1 - upperCut.val) = _
  rw [mul_sub, mul_one, ← angle_upper]
  rfl

private theorem angle_mono : Monotone angle :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity)

private theorem cut_order : upperCut ≤ lowerCut := by
  change upperCut.val ≤ 1 - upperCut.val
  change cornerAngle / (2 * Real.pi) ≤ 1 - cornerAngle / (2 * Real.pi)
  field_simp [Real.pi_pos.ne']
  linarith [angle_bounds.2]

private theorem dir_re (t : I) : (Circle.expLoop t : ℂ).re = Real.cos (angle t) := by
  rw [Circle.expLoop_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rfl

private theorem upper_norm {t : I} (ht : t ≤ upperCut) : ‖(loop t : ℂ)‖ = 2 := by
  apply contour_outer
  rw [dir_re, ← cos_angle]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) t.property.1) angle_bounds.2.le
    (angle_upper ▸ angle_mono ht)

private theorem lower_norm {t : I} (ht : lowerCut ≤ t) : ‖(loop t : ℂ)‖ = 2 := by
  apply contour_outer
  rw [dir_re, ← Real.cos_two_pi_sub (angle t), ← cos_angle]
  have hi := angle_mono ht
  rw [angle_lower] at hi
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (by unfold angle; nlinarith [mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le])
    angle_bounds.2.le (by linarith)

private theorem middle_re {t : I} (ht₀ : upperCut ≤ t) (ht₁ : t ≤ lowerCut) :
    (loop t : ℂ).re = 1 / 2 := by
  apply contour_chord
  rw [dir_re, ← cos_angle]
  have hlo := angle_mono ht₀
  have hhi := angle_mono ht₁
  rw [angle_upper] at hlo
  rw [angle_lower] at hhi
  rcases le_total (angle t) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi angle_bounds.1.le h hlo
  · rw [← Real.cos_two_pi_sub (angle t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi angle_bounds.1.le (by linarith) (by linarith)

/-- The first piece approaches the upper corner on the outer meridian. -/
def upperApproach : Path (outerCuff 1) (loop upperCut) :=
  (loop.subpath 0 upperCut).cast loop.source.symm rfl

/-- The second piece goes from the upper corner to the lower one on the chord. -/
def chordCrossing : Path (loop upperCut) (loop lowerCut) := loop.subpath upperCut lowerCut

/-- The last piece returns from the lower corner to the basepoint on the outer meridian. -/
def lowerReturn : Path (loop lowerCut) (outerCuff 1) :=
  (loop.subpath lowerCut 1).cast rfl loop.target.symm

private theorem conv_mem {a b : I} (hab : a ≤ b) (t : I) : Set.Icc.convexComb a b t ∈ Icc a b := by
  rw [← uIcc_of_le hab, ← Path.range_subpathAux]
  exact mem_range_self t

theorem upperApproach_norm (t : I) : ‖(upperApproach t : ℂ)‖ = 2 := by
  change ‖(loop (Set.Icc.convexComb 0 upperCut t) : ℂ)‖ = 2
  exact upper_norm (conv_mem (show (0 : I) ≤ upperCut from bot_le) t).2

theorem lowerReturn_norm (t : I) : ‖(lowerReturn t : ℂ)‖ = 2 := by
  change ‖(loop (Set.Icc.convexComb lowerCut 1 t) : ℂ)‖ = 2
  exact lower_norm (conv_mem (show lowerCut ≤ (1 : I) from le_top) t).1

theorem chordCrossing_re (t : I) : (chordCrossing t : ℂ).re = 1 / 2 := by
  change (loop (Set.Icc.convexComb upperCut lowerCut t) : ℂ).re = 1 / 2
  exact middle_re (conv_mem cut_order t).1 (conv_mem cut_order t).2

/-- In the order of its three pieces the oriented contour is the marked one-strand class. -/
theorem three_pieces_class :
    pathClass ((upperApproach.trans chordCrossing).trans lowerReturn) = innerMeridianOne := by
  refine (pathClass_eq (Path.Homotopic.Quotient.eq.mp ?_)).trans loop_class
  have first : (Path.Homotopic.Quotient.mk upperApproach).trans
      (Path.Homotopic.Quotient.mk chordCrossing) =
        Path.Homotopic.Quotient.mk ((loop.subpath 0 lowerCut).cast loop.source.symm rfl) :=
    Path.Homotopic.Quotient.subpath_cast_trans loop 0 upperCut lowerCut loop.source.symm rfl rfl
  have last : (Path.Homotopic.Quotient.mk ((loop.subpath 0 lowerCut).cast loop.source.symm rfl)).trans
      (Path.Homotopic.Quotient.mk lowerReturn) =
        Path.Homotopic.Quotient.mk ((loop.subpath 0 1).cast loop.source.symm loop.target.symm) :=
    Path.Homotopic.Quotient.subpath_cast_trans loop 0 lowerCut 1 loop.source.symm rfl loop.target.symm
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, first, last]
  rw [Path.subpath_zero_one]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.OneHoleContour

import ExoticS4.Paper.Manifold.CableOrdinarySlope
import ExoticS4.Paper.Manifold.NodeSlotCoordinates

/-!
# The C outer mark in the matched cable coordinates

In the stationary frame the (x_5) loop has fixed fibre coordinate.
On the inner side the full turn of the base is canceled by a negative
turn around the outer orbit circle (X l.505–509, 535–539, 605).
-/

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def cNodeTrack (t : I) : ℂ × ℂ :=
  (2 + (11 / 8 : ℂ) * ((Circle.expLoop t)⁻¹ : Circle),
    1 + (1 / 8 : ℂ) * (Circle.expLoop t : ℂ))

private theorem cNodeTrack_radius (t : I) : ‖(cNodeTrack t).1 - 2‖ = 11 / 8 := by
  rw [cNodeTrack, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
  norm_num [norm_div, Complex.norm_ofNat]

private theorem cNodeTrack_base_phase (t : I) :
    PantsShear.phase ((cNodeTrack t).2 - 1) = (Circle.expLoop t : ℂ) := by
  change PantsShear.phase (1 + (1 / 8 : ℂ) * (Circle.expLoop t : ℂ) - 1) = _
  rw [add_sub_cancel_left, show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num]
  exact PantsShear.phase_pos_mul (by norm_num) _

/-- The marked loop has constant fibre coordinate in both node frames, and
positive base phase. The rotating-side section uses this same mark (X l.537–539). -/
theorem cNodeTrack_stationary (t : I) :
    let p := cNodeTrack t
    (nodeFrame 2 (fun w ↦ Complex.arg (w - 1)) p).1 = 2 + 11 / 8 ∧
    (nodeFrame 2 (fun w ↦ oppositeNodeArg (w - 1)) p).1 = 2 + 11 / 8 ∧
    PantsShear.phase (p.2 - 1) = (Circle.expLoop t : ℂ) := by
  let p := cNodeTrack t
  have hp : ‖p.1 - 2‖ ≤ 3 / 2 := by rw [show ‖p.1 - 2‖ = _ from cNodeTrack_radius t]; norm_num
  have hw : p.2 - 1 ≠ 0 := by
    change 1 + (1 / 8 : ℂ) * (Circle.expLoop t : ℂ) - 1 ≠ 0
    rw [add_sub_cancel_left]
    exact mul_ne_zero (by norm_num) (Circle.expLoop t).coe_ne_zero
  have he : Complex.exp ((Complex.arg (p.2 - 1) : ℂ) * Complex.I) = (Circle.expLoop t : ℂ) := by
    rw [← cNodeTrack_base_phase t]
    change _ = (p.2 - 1) / (‖p.2 - 1‖ : ℂ)
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have he' : Complex.exp ((oppositeNodeArg (p.2 - 1) : ℂ) * Complex.I) =
      (Circle.expLoop t : ℂ) := by
    rw [oppositeNodeArg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have hneg : Complex.exp ((Complex.arg (-(p.2 - 1)) : ℂ) * Complex.I) =
        -(Circle.expLoop t : ℂ) := by
      have he₀ : Complex.exp ((Complex.arg (-(p.2 - 1)) : ℂ) * Complex.I) =
          (-(p.2 - 1)) / (‖-(p.2 - 1)‖ : ℂ) := by
        rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hw))),
          mul_comm]
        exact Complex.norm_mul_exp_arg_mul_I _
      rw [he₀, norm_neg, neg_div]
      exact congrArg Neg.neg (cNodeTrack_base_phase t)
    rw [hneg]
    ring
  have hm : p.1 - 2 = (11 / 8 : ℂ) * (Circle.expLoop t : ℂ)⁻¹ := by
    change 2 + (11 / 8 : ℂ) * ((Circle.expLoop t)⁻¹ : Circle) - 2 = _
    rw [add_sub_cancel_left, Circle.coe_inv]
  have hc : (11 / 8 : ℂ) * (Circle.expLoop t : ℂ)⁻¹ * (Circle.expLoop t : ℂ) = 11 / 8 := by
    rw [mul_assoc, inv_mul_cancel₀ (Circle.expLoop t).coe_ne_zero, mul_one]
  refine ⟨?_, ?_, cNodeTrack_base_phase t⟩
  · rw [nodeFrame_inner _ hp]
    change 2 + (p.1 - 2) * Complex.exp ((Complex.arg (p.2 - 1) : ℂ) * Complex.I) = _
    rw [hm, he, hc]
  · rw [nodeFrame_inner _ hp]
    change 2 + (p.1 - 2) * Complex.exp ((oppositeNodeArg (p.2 - 1) : ℂ) * Complex.I) = _
    rw [hm, he', hc]

private def cNodeOrbit (t : I) : RightOrbit :=
  ⟨(cNodeTrack t).1 - 1, by
    change ‖(cNodeTrack t).1 - 1 - 1‖ < 3 / 2 ∧ (cNodeTrack t).1 - 1 ≠ 2
    rw [show (cNodeTrack t).1 - 1 - 1 = (cNodeTrack t).1 - 2 by ring, cNodeTrack_radius]
    refine ⟨by norm_num, fun h ↦ ?_⟩
    have hr := cNodeTrack_radius t
    have he : (cNodeTrack t).1 = 3 := by linear_combination h
    norm_num [he] at hr⟩

/-- The stationary C-node mark projected to the rotating orbit annulus. -/
def cNodeOrbitLoop : Path (cNodeOrbit 0) (cNodeOrbit 0) where
  toFun := cNodeOrbit
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun t : I ↦
      2 + (11 / 8 : ℂ) * ((Circle.expLoop t)⁻¹ : Circle) - 1)
    rw [show (fun t : I ↦ 2 + (11 / 8 : ℂ) * ((Circle.expLoop t)⁻¹ : Circle) - 1) =
      (fun t : I ↦ 2 + (11 / 8 : ℂ) * (Circle.expLoop.inv t : ℂ) - 1) from rfl]
    exact (continuous_const.add (continuous_const.mul
      (continuous_subtypeVal.comp Circle.expLoop.inv.continuous))).sub continuous_const
  source' := rfl
  target' := by
    apply Subtype.ext
    simp [cNodeOrbit, cNodeTrack]

private def cOuterShift : Path ((cNodeOrbit 0).val - 2) ((cNodeOrbit 0).val - 2) :=
  cNodeOrbitLoop.map (continuous_subtypeVal.sub continuous_const)

private def cOuterDirection := PantsShear.phaseLoop cOuterShift
  (fun t ↦ sub_ne_zero.mpr (cNodeOrbit t).property.2)

private theorem cOuterDirection_degree :
    Circle.degree cOuterDirection = -1 := by
  rw [← show Circle.degree Circle.expLoop.inv = -1 by simp [Circle.degree_inv]]
  apply Circle.degree_eq_of_norm_sub_lt _ _ (z := cOuterShift)
    (w := fun t ↦ ((11 / 8 : ℝ) : ℂ) * (Circle.expLoop.inv t : ℂ))
  · intro t
    rfl
  · intro t
    exact (PantsShear.phase_pos_mul (by norm_num : (0 : ℝ) < 11 / 8) _).symm
  · intro t
    change ‖(2 + (11 / 8 : ℂ) * (Circle.expLoop.inv t : ℂ) - 1 - 2) -
      ((11 / 8 : ℝ) : ℂ) * (Circle.expLoop.inv t : ℂ)‖ <
        ‖((11 / 8 : ℝ) : ℂ) * (Circle.expLoop.inv t : ℂ)‖
    push_cast
    rw [show 2 + (11 / 8 : ℂ) * (Circle.expLoop.inv t : ℂ) - 1 - 2 -
      11 / 8 * (Circle.expLoop.inv t : ℂ) = -1 by ring,
      norm_neg, norm_one, norm_mul, Circle.norm_coe, mul_one]
    norm_num [norm_div, Complex.norm_ofNat]

/-- The stationary C-node mark reads as `(-1,1)` in the ordinary winding
coordinates (X l.535–539, 605). -/
theorem cFive_winding :
    Circle.degree (cNodeOrbitLoop.map cCuffDirection.continuous) = -1 ∧
      Circle.degree Circle.expLoop = 1 ∧
      ∀ t, let p := cNodeTrack t
        PantsShear.phase (p.2 - 1) = (Circle.expLoop t : ℂ) := by
  refine ⟨?_, Circle.degree_expLoop, cNodeTrack_base_phase⟩
  rw [← cOuterDirection_degree]
  exact (cCuffDirection_degree cNodeOrbitLoop cOuterDirection (fun _ ↦ rfl)).symm

end

end ExoticS4.KnotBar.CableBar

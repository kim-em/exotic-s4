module

public import ExoticS4.Lib.Movie.FoamSaddleRadialCollar
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Four closed rectangular pieces of the collared saddle

On either side of the critical height, each signed branch is determined
by its difference coordinate and its height. The radius is recovered
from a strictly increasing scalar equation. This describes the entire
pieces, including the vertical side and chronological collars
(BHPW Figure 1, l.458–487, l.597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The radius equation on a branch with nonnegative coefficient
(BHPW l.597–620). -/
def patchRadiusChange (a s : ℝ) : ℝ := s - 2 * a * cutoff s

/-- The radius equation is strictly increasing even where the radial
cutoff becomes zero (BHPW l.597–620). -/
theorem strictMono_patchRadiusChange {a : ℝ} (ha : 0 ≤ a) :
    StrictMono (patchRadiusChange a) := by
  intro s t h
  exact add_lt_add_of_lt_of_le h (neg_le_neg (mul_le_mul_of_nonneg_left
    (antitone_cutoff h.le) (mul_nonneg (by norm_num) ha)))

/-- Every compact difference coordinate has a radius in the closed disk,
including the stationary side endpoints (BHPW l.597–620). -/
theorem exists_patchRadius {a u : ℝ} (ha : 0 ≤ a) (hu : u ^ 2 ≤ 1) :
    ∃ s ∈ Icc (u ^ 2) 1, patchRadiusChange a s = u ^ 2 := by
  apply intermediate_value_Icc (a := u ^ 2) (b := 1) hu
  · exact (continuous_id.sub (continuous_const.mul contDiff_cutoff.continuous)).continuousOn
  · exact ⟨sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) ha)
      (cutoff_nonneg _)), by
        simpa only [patchRadiusChange, cutoff_outer (by norm_num : (1 / 2 : ℝ) ≤ 1),
          mul_zero, sub_zero] using hu⟩

/-- The coefficient has the sign of its chronological half, without a
monotonicity assumption (BHPW l.597–620). -/
theorem patch_coefficient_nonneg (upper : Bool) {t : ℝ}
    (ht : 0 ≤ endSign upper * (t - 1 / 2)) :
    0 ≤ endSign upper * timeCoefficient t := by
  exact (show endSign upper * timeCoefficient t =
      4 * (endSign upper * (t - 1 / 2)) *
        FoamCupModel.radialScale ((4 * t - 2) ^ 2) by unfold timeCoefficient; ring) ▸
    mul_nonneg (mul_nonneg (by norm_num) ht) (FoamCupModel.radialScale_pos _).le

/-- The two branch signs have unit square (BHPW l.597–620). -/
@[simp] theorem branchSign_sq (negative : Bool) : branchSign negative ^ 2 = 1 := by
  grind [branchSign]

/-- The chronological sign also has unit square (BHPW l.597–620). -/
@[simp] theorem endSign_sq (upper : Bool) : endSign upper ^ 2 = 1 := by
  grind [endSign]

/-- A closed piece is cut out by its chronological half and the sign of
its sum coordinate. All inequalities include their boundary
(BHPW l.597–620). -/
def patch (upper negative : Bool) : Set (DiskPlane × ℝ) :=
  {z | z ∈ saddle ∧ 0 ≤ endSign upper * (z.2 - 1 / 2) ∧
    0 ≤ branchSign negative * (z.1 0 + endSign upper * z.1 1)}

/-- The signed difference coordinate of a branch (BHPW l.597–620). -/
def patchDifference (upper negative : Bool) (p : DiskPlane) : ℝ :=
  branchSign negative * (p 0 - endSign upper * p 1)

/-- The actual saddle equation recovers the squared radius from the
signed difference coordinate (BHPW l.597–620). -/
theorem patchRadiusChange_norm {p : DiskPlane} {t : ℝ}
    (he : equation (p, t) = 0) (upper negative : Bool) :
    patchRadiusChange (endSign upper * timeCoefficient t) (‖p‖ ^ 2) =
      patchDifference upper negative p ^ 2 := by
  simp only [patchRadiusChange, patchDifference, mul_pow, branchSign_sq, one_mul]
  have hp : p 0 * p 1 = timeCoefficient t * cutoff (‖p‖ ^ 2) := sub_eq_zero.mp he
  rw [show 2 * (endSign upper * timeCoefficient t) * cutoff (‖p‖ ^ 2) =
      2 * endSign upper * (timeCoefficient t * cutoff (‖p‖ ^ 2)) by ring, ← hp,
    norm_sq_coordinates]
  nlinarith [show (endSign upper * p 1) ^ 2 = p 1 ^ 2 by simp [mul_pow]]

/-- On a fixed signed branch the difference coordinate determines the
whole spatial point, including the central axes (BHPW l.597–620). -/
theorem patchDifference_injective {upper negative : Bool} {t : ℝ}
    (ht : 0 ≤ endSign upper * (t - 1 / 2)) {p q : DiskPlane}
    (hp : equation (p, t) = 0) (hq : equation (q, t) = 0)
    (hps : 0 ≤ branchSign negative * (p 0 + endSign upper * p 1))
    (hqs : 0 ≤ branchSign negative * (q 0 + endSign upper * q 1))
    (hd : patchDifference upper negative p = patchDifference upper negative q) : p = q := by
  have hr : ‖p‖ ^ 2 = ‖q‖ ^ 2 :=
    (strictMono_patchRadiusChange (patch_coefficient_nonneg upper ht)).injective
      ((patchRadiusChange_norm hp upper negative).trans
        ((congrArg (fun u : ℝ => u ^ 2) hd).trans
          (patchRadiusChange_norm hq upper negative).symm))
  rw [norm_sq_coordinates, norm_sq_coordinates] at hr
  cases upper <;> cases negative <;> dsimp [patchDifference, branchSign, endSign] at hps hqs hd
  all_goals have hs := (sq_eq_sq₀ hps hqs).mp (by nlinarith [congrArg (fun u : ℝ => u ^ 2) hd])
  all_goals ext i
  all_goals fin_cases i <;> dsimp <;> linarith

/-- Recover planar coordinates from signed sum and difference
(BHPW l.597–620). -/
def patchPoint (upper negative : Bool) (u v : ℝ) : DiskPlane :=
  !₂[branchSign negative * (v + u) / 2,
    branchSign negative * endSign upper * (v - u) / 2]

/-- The reconstruction retains the prescribed difference coordinate
(BHPW l.597–620). -/
@[simp] theorem patchDifference_patchPoint (upper negative : Bool) (u v : ℝ) :
    patchDifference upper negative (patchPoint upper negative u v) = u := by
  cases upper <;> cases negative <;>
    simp [patchDifference, patchPoint, branchSign, endSign] <;> ring

/-- The reconstruction retains its signed sum coordinate
(BHPW l.597–620). -/
@[simp] theorem patchPoint_sum (upper negative : Bool) (u v : ℝ) :
    branchSign negative * ((patchPoint upper negative u v) 0 +
      endSign upper * (patchPoint upper negative u v) 1) = v := by
  cases upper <;> cases negative <;> simp [patchPoint, branchSign, endSign] <;> ring

/-- Squared radius of the reconstruction (BHPW l.597–620). -/
theorem norm_sq_patchPoint (upper negative : Bool) (u v : ℝ) :
    ‖patchPoint upper negative u v‖ ^ 2 = (u ^ 2 + v ^ 2) / 2 := by
  rw [norm_sq_coordinates]
  cases upper <;> cases negative <;> simp [patchPoint, branchSign, endSign] <;> ring

/-- A solution of the scalar radius equation gives a point of the
actual saddle, without an embedding hypothesis (BHPW l.597–620). -/
theorem equation_patchPoint {upper negative : Bool} {t u s : ℝ}
    (hs : u ^ 2 ≤ s)
    (he : patchRadiusChange (endSign upper * timeCoefficient t) s = u ^ 2) :
    equation (patchPoint upper negative u (Real.sqrt (2 * s - u ^ 2)), t) = 0 := by
  have hv : Real.sqrt (2 * s - u ^ 2) ^ 2 = 2 * s - u ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg u])
  have hr : ‖patchPoint upper negative u (Real.sqrt (2 * s - u ^ 2))‖ ^ 2 = s :=
    (norm_sq_patchPoint upper negative u _).trans (by linarith)
  simp only [equation, hr]
  cases upper <;> cases negative <;>
    dsimp [patchPoint, branchSign, endSign, patchRadiusChange] at he ⊢
  all_goals nlinarith

/-- Every difference parameter occurs on the entire indicated branch
at every height in its chronological half (BHPW l.597–620). -/
theorem exists_patchPoint (upper negative : Bool) {t u : ℝ}
    (ht : 0 ≤ endSign upper * (t - 1 / 2)) (hu : u ^ 2 ≤ 1) :
    ∃ p ∈ webDisk, equation (p, t) = 0 ∧
      0 ≤ branchSign negative * (p 0 + endSign upper * p 1) ∧
      patchDifference upper negative p = u := by
  obtain ⟨s, hs, he⟩ := exists_patchRadius (patch_coefficient_nonneg upper ht) hu
  refine ⟨patchPoint upper negative u (Real.sqrt (2 * s - u ^ 2)), ?_,
    equation_patchPoint hs.1 he, ?_, patchDifference_patchPoint _ _ _ _⟩
  · simpa only [webDisk, Metric.mem_closedBall, dist_zero_right] using
      (show ‖patchPoint upper negative u (Real.sqrt (2 * s - u ^ 2))‖ ≤ 1 by
        nlinarith [norm_sq_patchPoint upper negative u (Real.sqrt (2 * s - u ^ 2)),
          Real.sq_sqrt (show 0 ≤ 2 * s - u ^ 2 by nlinarith [hs.1, sq_nonneg u]), hs.2,
          norm_nonneg (patchPoint upper negative u (Real.sqrt (2 * s - u ^ 2)))])
  · simpa only [patchPoint_sum] using Real.sqrt_nonneg (2 * s - u ^ 2)

/-- The full geometric branch has its difference coordinate in the
closed parameter interval (BHPW l.597–620). -/
theorem patchDifference_sq_le_one {upper negative : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch upper negative) : patchDifference upper negative z.1 ^ 2 ≤ 1 := by
  rw [← patchRadiusChange_norm hz.1.1 upper negative]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num)
    (patch_coefficient_nonneg upper hz.2.1)) (cutoff_nonneg _))).trans
      (by nlinarith [show ‖z.1‖ ≤ 1 from by simpa [webDisk] using hz.1.2.1, norm_nonneg z.1])

/-- The branch pieces are compact, with their whole common boundaries
retained (BHPW l.597–620). -/
theorem isCompact_patch (upper negative : Bool) : IsCompact (patch upper negative) := by
  exact isCompact_saddle.inter_right ((isClosed_le continuous_const
    (by fun_prop : Continuous (fun z : DiskPlane × ℝ => endSign upper * (z.2 - 1 / 2)))).inter
      (isClosed_le continuous_const (by fun_prop : Continuous (fun z : DiskPlane × ℝ =>
        branchSign negative * (z.1 0 + endSign upper * z.1 1)))))

end ExoticS4.Movie.FoamSaddleModel

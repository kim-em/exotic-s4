import ExoticS4.Paper.Manifold.SatelliteAnnulusCorner
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Matching normal units when rounding the satellite strip

X 857–867. The physical disk coordinate is half the pants coordinate, whereas the
longitudinal angle has unit speed. Using the same rounding formula independently
in both coordinate systems can introduce a kink on the boundary circle's normal
section. Correcting the units before rounding gives the identity transition.
-/

open scoped ContDiff

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusCorner

/-- Rescale the original face normals by factors (a,b) in the diagonal coordinates
x = u-v and h = u+v used at an outer corner (X 861–867). -/
noncomputable def scaleNormals (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let u := a * ((q.2 + q.1) / 2)
  let v := b * ((q.2 - q.1) / 2)
  (u - v, u + v)

/-- The transition if each side uses the unweighted chart in its own units. -/
noncomputable def roundedScale (a b : ℝ) (q : ℝ × ℝ) :=
  chart (scaleNormals a b (chart.symm q))

/-- The tangential boundary coordinate already detects the two normal scales. -/
theorem roundedScale_boundary (a b x : ℝ) :
    (roundedScale a b (x, 0)).1 = ((a + b) * x + (b - a) * |x|) / 2 := by
  simp only [roundedScale, chart_symm_boundary]
  change a * ((-|x| + x) / 2) - b * ((-|x| - x) / 2) = _
  ring

/-- Differentiability along the common rounded boundary forces the two normal
scales to agree (X 861–867). For the physical units a = 1/2 and b = 1 this
rules out using the same unweighted formula independently on both sides. -/
theorem boundary_differentiable_iff (a b : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ ↦ (roundedScale a b (x, 0)).1) 0 ↔ a = b :=
  ⟨fun hd ↦ by
    by_contra h
    have hn : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have recover : (fun x : ℝ ↦
        (2 * (roundedScale a b (x, 0)).1 - (a + b) * x) * (b - a)⁻¹) = abs :=
      funext fun x ↦ by rw [roundedScale_boundary]; field_simp; ring
    exact not_differentiableAt_abs_zero (recover ▸
      ((hd.const_mul 2).sub (differentiableAt_id.const_mul (a + b))).mul_const (b - a)⁻¹),
   fun h ↦
    have eq : (fun x : ℝ ↦ (roundedScale a b (x, 0)).1) = fun x ↦ a * x :=
      funext fun x ↦ by rw [roundedScale_boundary, h]; ring
    eq ▸ differentiableAt_id.const_mul a⟩

/-- The independently rescaled normal chart is corrected by measuring each
normal in its original units before flattening the corner. The transition is
the identity on the whole normal plane, including the corner (X 861–867). -/
theorem calibrated_transition {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℝ × ℝ) :
    chart (scaleNormals a⁻¹ b⁻¹ (scaleNormals a b (chart.symm q))) = q :=
  have cancel (v : ℝ × ℝ) : scaleNormals a⁻¹ b⁻¹ (scaleNormals a b v) = v :=
    Prod.ext (by dsimp [scaleNormals]; field_simp; ring) (by dsimp [scaleNormals]; field_simp; ring)
  (congrArg chart (cancel _)).trans (chart.apply_symm_apply q)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusCorner

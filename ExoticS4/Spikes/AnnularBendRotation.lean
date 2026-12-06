module

public import ExoticS4.Paper.Manifold.AEndMotions
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# The common quarter-turn in the auxiliary annular gap

F l.2841–2847 changes from the sweep cut to the stacking cut by rotating a disk
transverse to the essential core. Use the same compactly supported smooth plane
motion at creation and contraction and take its product with the angular core.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry.AnnularRotation

open KnotBar
open scoped Manifold ContDiff Real

/-- Quarter-turn of a cross section, stationary before time zero and after time one.
Radius bounds below are in squared-radius coordinates of the chosen gap disk. -/
def turn (a b : ℝ) : AEndPlaneMotion ℝ :=
  AEndPlaneMotion.radial 0 (fun t : ℝ => (Real.pi / 2) * Real.smoothTransition t)
    (profile a b) (contDiff_const.mul Real.smoothTransition.contDiff) (contDiff_profile a b)

/-- The same transverse change of coordinates around the whole essential core. -/
def place (a b t : ℝ) : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯
    (Circle × ℂ) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongrOfModels ((turn a b).atTime t)

private theorem place_apply (a b t : ℝ) (p : Circle × ℂ) :
    place a b t p = (p.1, twist 0 ((Real.pi / 2) * Real.smoothTransition t) (profile a b) p.2) := by
  simp only [place, Diffeomorph.coe_prodCongrOfModels, Prod.map_apply', Diffeomorph.coe_refl,
    id_eq, turn, AEndPlaneMotion.radial_apply]

/-- The rotation is the identity before the motion begins. -/
theorem before (a b : ℝ) {t : ℝ} (ht : t ≤ 0) (p : Circle × ℂ) : place a b t p = p := by
  simp [place_apply, Real.smoothTransition.zero_of_nonpos ht, twist]

/-- All points outside the gap disk stay fixed at all times. -/
theorem outside {a b : ℝ} (hab : a ^ 2 < b ^ 2) (t : ℝ) (p : Circle × ℂ)
    (hp : b ^ 2 ≤ Complex.normSq p.2) : place a b t p = p := by
  rw [place_apply, twist_of_ge _ _ hab (by simpa only [sub_zero] using hp)]

/-- In the inner disk the final diffeomorphism takes the real stacking direction
to the imaginary direction and the imaginary direction to minus the real one. -/
theorem inside {a b : ℝ} (hab : a ^ 2 < b ^ 2) {t : ℝ} (ht : 1 ≤ t) (p : Circle × ℂ)
    (hp : Complex.normSq p.2 ≤ a ^ 2) : place a b t p = (p.1, p.2 * Complex.I) := by
  rw [place_apply, twist_of_le _ _ hab (by simpa only [sub_zero] using hp)]
  simp [Real.smoothTransition.one_of_one_le ht, Complex.exp_pi_div_two_mul_I]

/-- The full marked separation of either pair of parallel cores is carried by the
same constant normal rotation at both ends. The result is independent of the angle
along the solid torus (F l.2843–2847). -/
theorem parallel_displacement {a b : ℝ} (hab : a ^ 2 < b ^ 2) (θ : Circle) (z w : ℂ)
    (hz : Complex.normSq z ≤ a ^ 2) (hw : Complex.normSq w ≤ a ^ 2) :
    (place a b 1 (θ, w)).2 - (place a b 1 (θ, z)).2 = (w - z) * Complex.I := by
  rw [inside hab le_rfl (θ, w) hw, inside hab le_rfl (θ, z) hz, sub_mul]

end ExoticS4.SweepGeometry.AnnularRotation

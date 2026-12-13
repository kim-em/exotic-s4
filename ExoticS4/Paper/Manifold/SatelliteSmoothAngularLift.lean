import ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent
import TauCeti.Topology.Circle.Lift

/-!
# Smooth angular lifts of degree-one collar parametrizations

A continuous lift through the unit-period circle projection is smooth
because the projection is locally a diffeomorphism. The positive degree and
the local inverse give a positive angular derivative.
-/

open TauCeti Function Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

/-- The angular part of the unit-period cylinder projection.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def unitAngle (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

/-- The unit-angle projection is a smooth local diffeomorphism at every real angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem unitAngle_local : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ unitAngle := by
  intro x
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let d := AddCircle.diffeomorphCircle (1 : ℝ) ∞
  have ha := (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞ x).comp
    (hg := d.isLocalDiffeomorph (x : AddCircle (1 : ℝ)))
  have he : unitAngle = d ∘ (fun t : ℝ ↦ (t : AddCircle (1 : ℝ))) := by
    funext t
    change Circle.exp (2 * Real.pi * t) =
      AddCircle.diffeomorphCircle (1 : ℝ) ∞ (t : AddCircle (1 : ℝ))
    rw [AddCircle.diffeomorphCircle_apply_mk, div_one]
  rwa [← he] at ha

/-- A unit translation leaves the circle coordinate fixed.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem unitAngle_periodic : Periodic unitAngle 1 := by
  intro x
  unfold unitAngle
  rw [mul_add, Circle.exp_add]
  have h := Circle.exp_two_pi_mul_int (1 : ℤ)
  push_cast at h
  rw [h, mul_one]

/-- Given a degree-one smooth circle diffeomorphism, construct a smooth real
lift with unit deck translation and strictly positive angular derivative.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_smooth_angular_lift (f : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hdeg : f.toHomeomorph.toContinuousMap.circleDegree = 1) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, F (x + 1) = F x + 1) ∧
      (∀ x, 0 < deriv F x) ∧ ∀ x, unitAngle (F x) = f (unitAngle x) := by
  obtain ⟨L, hL, heq⟩ := Circle.exists_lift_continuousMap f.toHomeomorph.toContinuousMap
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let F : ℝ → ℝ := fun x ↦ L (c * x) / c
  have hF : Continuous F := (hL.comp (continuous_const.mul continuous_id)).div_const c
  have heq' (x : ℝ) : unitAngle (F x) = f (unitAngle x) := by
    change Circle.exp (c * (L (c * x) / c)) = f (Circle.exp (c * x))
    rw [show c * (L (c * x) / c) = L (c * x) from by
      rw [mul_comm, div_mul_cancel₀ _ hc.ne']]
    exact heq (c * x)
  have he : unitAngle ∘ F = f ∘ unitAngle := funext heq'
  have hloc : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ F := fun x ↦
    (he.symm ▸ ((unitAngle_local x).comp (hg := f.isLocalDiffeomorph (unitAngle x)))).of_comp_left
      (unitAngle_local (F x)) (hF.continuousAt)
  have hmono : StrictMono F := by
    intro x y hxy
    exact div_lt_div_of_pos_right
      (Circle.strictMono_lift hdeg hL heq (mul_lt_mul_of_pos_left hxy hc)) hc
  refine ⟨F, hloc.contMDiff.contDiff, ?_, ?_, heq'⟩
  · intro x
    have h := Circle.lift_add_two_pi_of_circleDegree_eq_one hdeg hL heq (c * x)
    change L (c * x + c) = L (c * x) + c at h
    change L (c * (x + 1)) / c = L (c * x) / c + 1
    rw [mul_add, mul_one, h, add_div, div_self hc.ne']
  · intro x
    have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hinj : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) F x) := by
      rw [← (hloc x).mfderivToContinuousLinearEquiv_coe hn0]
      exact ((hloc x).mfderivToContinuousLinearEquiv hn0).injective
    rw [mfderiv_eq_fderiv] at hinj
    change Injective (fderiv ℝ F x : ℝ → ℝ) at hinj
    refine lt_of_le_of_ne hmono.monotone.deriv_nonneg (Ne.symm ?_)
    intro hz
    have hzero : (fderiv ℝ F x) (1 : ℝ) = (fderiv ℝ F x) 0 := by
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, hz]
      simp
    exact one_ne_zero (hinj hzero)

/-- Given a degree-one smooth circle diffeomorphism and smooth depth data on
the circle, construct exact equivariant real lifts parametrizing the
transverse depth graph.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_smooth_transverse_collar_lift (f : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hdeg : f.toHomeomorph.toContinuousMap.circleDegree = 1)
    {g : Circle → ℝ} (hg : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ g) :
    ∃ F G : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ x, F (x + 1) = F x + 1) ∧ (∀ x, 0 < deriv F x) ∧ Periodic G 1 ∧
      ∀ x, cylinderProjection (F x, G x) = (f (unitAngle x), g (unitAngle x)) := by
  obtain ⟨F, hs, hd, hp, he⟩ := exists_smooth_angular_lift f hdeg
  refine ⟨F, g ∘ unitAngle, hs, (hg.comp unitAngle_local.contMDiff).contDiff, hd, hp, ?_, ?_⟩
  · exact unitAngle_periodic.comp g
  · intro x
    exact Prod.ext (he x) rfl

end ExoticS4.KnotBar.SignedDepth

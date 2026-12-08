import ExoticS4.Paper.Manifold.SatelliteStrictSelfLegs
import ExoticS4.Paper.Manifold.Twist

/-!
# Exchanging the finite satellite pants legs while fixing the exterior chart

A supported smooth half-turn about the midpoint interchanges the two small
puncture circles and fixes the ordinary radius-two circle. A matching angular
turn at the two unit self-collar levels leaves the central meridian unchanged.
-/

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding PantsShear

private abbrev PlaneDiffeo := ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ

/-- Exchange the two finite punctures by a smooth half-turn supported inside
the radius-three-halves disk about their midpoint. -/
def exchangeLegs : PlaneDiffeo where
  toFun := KnotBar.twist (1/2) Real.pi (profile 1 (3/2))
  invFun := KnotBar.twist (1/2) (-Real.pi) (profile 1 (3/2))
  left_inv := twist_neg_twist _ _ _
  right_inv := twist_twist_neg _ _ _
  contMDiff_toFun := (contDiff_twist _ _ (contDiff_profile _ _)).contMDiff
  contMDiff_invFun := (contDiff_twist _ _ (contDiff_profile _ _)).contMDiff

theorem exchangeLegs_inner {z : ℂ} (h : ‖z-1/2‖ ≤ 1) : exchangeLegs z = 1-z := by
  change KnotBar.twist _ _ _ _ = _
  rw [twist_of_le _ _ (by norm_num : (1:ℝ)^2 < (3/2:ℝ)^2)
    (by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z-1/2)]), Complex.exp_pi_mul_I]
  ring

theorem exchangeLegs_outer {z : ℂ} (h : 2 ≤ ‖z‖) : exchangeLegs z = z := by
  have hl := norm_add_le (z-1/2) (1/2:ℂ)
  norm_num [Complex.norm_real] at hl
  apply twist_of_ge _ _ (by norm_num : (1:ℝ)^2 < (3/2:ℝ)^2)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (z-1/2)]

private def selfRotation : (Circle × ℝ) ≃ₜ (Circle × ℝ) where
  toFun x := (Circle.exp (Real.pi*x.2)*x.1,x.2)
  invFun x := ((Circle.exp (Real.pi*x.2))⁻¹*x.1,x.2)
  left_inv x := Prod.ext (by simp) rfl
  right_inv x := Prod.ext (by simp) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem half_turn {t : ℝ} (ht : t=1 ∨ t= -1) (w : Circle) : selfRotation (w,t) = (-w,t) := by
  refine Prod.ext ?_ rfl
  apply Circle.ext
  rcases ht with rfl|rfl <;> change (Circle.exp _ : ℂ)*(w:ℂ) = - (w:ℂ) <;>
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The native self collar with a half-turn at both finite standard levels. -/
def exchangedSelfCollar (b : Bool) (k : ℝ) (hk : 0<k) :
    OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  selfRotation.toOpenPartialHomeomorph.trans (realSelfCollar p hp n b k hk)

@[simp] theorem exchangedSelfCollar_source (b : Bool) (k : ℝ) (hk : 0<k) :
    (exchangedSelfCollar p hp n b k hk).source = univ := by simp [exchangedSelfCollar]

theorem exchangedSelfCollar_target (b : Bool) (k : ℝ) (hk : 0<k) :
    (exchangedSelfCollar p hp n b k hk).target = selfBand p hp n b := by
  simp [exchangedSelfCollar,realSelfCollar_target]

theorem exchangedSelfCollar_zero (b : Bool) (k : ℝ) (hk : 0<k) (w : Circle) :
    exchangedSelfCollar p hp n b k hk (w,0) = strandMeridian p hp n b w := by
  change realSelfCollar p hp n b k hk ((Circle.exp (Real.pi*0))*w,0) = _
  simp [realSelfCollar_zero]

private def finitePoint (upper : Bool) (w : Circle) : ℂ := (if upper then 0 else 1) + ((1/4:ℝ):ℂ)*(w:ℂ)

private theorem exchange_finite (upper : Bool) (w : Circle) : exchangeLegs (finitePoint upper w) = finitePoint (!upper) (-w) := by
  have h : ‖((1/4:ℝ):ℂ)*(w:ℂ)‖ = 1/4 := by rw [norm_mul,Circle.norm_coe,mul_one]; norm_num
  have hh : ‖finitePoint upper w-1/2‖ ≤ 1 := by
    change ‖((if upper then 0 else 1):ℂ) + ((1/4:ℝ):ℂ)*(w:ℂ) - 1/2‖ ≤ 1
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    cases upper <;> rw [h] <;> norm_num
  rw [exchangeLegs_inner hh]
  cases upper <;> simp [finitePoint]
  ring

private theorem expLoop_onto (w : Circle) : ∃ t, Circle.expLoop t = w := by
  obtain ⟨t,ht⟩ := TauCeti.unitToCircle_surjective w
  exact ⟨t,(Circle.expLoop_apply t).trans ((TauCeti.unitToCircle_apply t).symm.trans ht)⟩

/-- All four finite indexed legs admit an alternative smooth planar normalization
which fixes the exterior radius-two circle pointwise and exchanges zero with one. -/
theorem exists_exchangedSelfLegs :
    ∃ (k : Bool → ℝ) (hk : ∀ b, 0<k b) (E : Bool → PlaneDiffeo),
      (∀ b, E b 0 = 1 ∧ E b 1 = 0 ∧ ∀ z, 2 ≤ ‖z‖ → E b z = z) ∧
      ∀ (s : I) (i : Fin 2) (r : Fin 3), r ≠ 2 → ∀ t : I,
        (normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm (legLoop r t) =
          exchangedSelfCollar p hp n (decide (i=1)) (k (decide (i=1))) (hk _)
            ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),pantsLegHeight i r) := by
  choose k hk e h₀ h₁ hfix hl using exists_strictSelfLegs p hp n
  refine ⟨k,hk,fun b ↦ (e b).trans exchangeLegs,?_,?_⟩
  · intro b
    change exchangeLegs (e b 0) = 1 ∧ exchangeLegs (e b 1) = 0 ∧ _
    rw [h₀,h₁,exchangeLegs_inner (by norm_num),exchangeLegs_inner (by norm_num)]
    refine ⟨by ring,by ring,?_⟩
    intro z hz
    have h₀' : z ∉ ball (0:ℂ) (1/3) := by simp [mem_ball,not_lt]; linarith
    have h₁' : z ∉ ball (1:ℂ) (1/3) := by
      rw [mem_ball,dist_eq_norm,not_lt]
      have h := norm_add_le (z-1) (1:ℂ)
      simp only [sub_add_cancel,norm_one] at h
      linarith
    change exchangeLegs (e b z) = z
    rw [hfix b (by exact fun h ↦ h.elim h₀' h₁')]
    exact exchangeLegs_outer hz
  intro s i r hr t
  let b := decide (i=1)
  obtain ⟨v,hv⟩ := expLoop_onto (-(Circle.expLoop t))
  have hs (upper : Bool) : exchangeLegs (legLoop (if upper then 0 else 1) v) = legLoop (if upper then 1 else 0) t := by
    have he := exchange_finite upper (Circle.expLoop v)
    rw [hv,neg_neg] at he
    cases upper
    · change exchangeLegs (finitePoint false (Circle.expLoop v)) = finitePoint true (Circle.expLoop t)
      rw [hv]
      exact he
    · change exchangeLegs (finitePoint true (Circle.expLoop v)) = finitePoint false (Circle.expLoop t)
      rw [hv]
      exact he
  have undo (q : ℂ) : (normalizedChart p hp n s b ((e b).trans exchangeLegs)).symm (exchangeLegs q) =
      (normalizedChart p hp n s b (e b)).symm q := by
    simp only [normalizedChart,OpenPartialHomeomorph.coe_trans_symm,Function.comp_apply]
    apply congrArg (roundedChart p hp n s b).symm
    change (e b).symm (exchangeLegs.symm (exchangeLegs q)) = (e b).symm q
    rw [exchangeLegs.symm_apply_apply]
  have h (upper : Bool) :
      (normalizedChart p hp n s b ((e b).trans exchangeLegs)).symm (legLoop (if upper then 1 else 0) t) =
        realSelfCollar p hp n b (k b) (hk b)
          ((if upper then Circle.expLoop.symm v else Circle.expLoop v),if upper then 1 else -1) := by
    exact (congrArg (normalizedChart p hp n s b ((e b).trans exchangeLegs)).symm (hs upper).symm).trans
      ((undo _).trans (hl b s upper v))
  fin_cases r
  · have hh := h false
    change _ = realSelfCollar p hp n b (k b) (hk b) (selfRotation (Circle.expLoop t,-1))
    rw [half_turn (Or.inr rfl)]
    simpa [hv] using hh
  · have hh : (normalizedChart p hp n s b ((e b).trans exchangeLegs)).symm (legLoop 1 t) =
        realSelfCollar p hp n b (k b) (hk b) (Circle.expLoop.symm v,1) := h true
    change _ = realSelfCollar p hp n b (k b) (hk b) (selfRotation (Circle.expLoop.symm t,1))
    rw [half_turn (Or.inl rfl)]
    apply hh.trans
    apply congrArg (realSelfCollar p hp n b (k b) (hk b))
    refine Prod.ext ?_ rfl
    change Circle.expLoop.symm v = -Circle.expLoop.symm t
    rw [StandardMarking.expLoop_reverse,StandardMarking.expLoop_reverse,hv,inv_neg]
  · exact (hr rfl).elim

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

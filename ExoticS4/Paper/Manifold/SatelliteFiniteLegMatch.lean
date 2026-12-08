import ExoticS4.Paper.Manifold.SatelliteFiniteLegRadii

/-!
# Exact simultaneous marking of the two finite Möbius legs

For arbitrary nonzero normalization and all sufficiently small reciprocal
radii, one smooth change of plane coordinates sends both entire angular
circles to the prescribed legs of radius one quarter. It fixes zero, one,
and the exterior end (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.PantsShear
open FiniteLegRadius

private theorem scale_bounds {c : ℂ} (hc : c ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ B > 0, ∀ {r : ℝ}, 0 < r → r < B → r*‖c‖ ∈ Ioo (0:ℝ) (min δ (1/4)) ∧
      r/‖c‖ ∈ Ioo (0:ℝ) (min δ (1/4)) := by
  let a := min δ (1/4)
  have ha : 0 < a := lt_min hd (by norm_num)
  have cp := norm_pos_iff.mpr hc
  refine ⟨min (a/‖c‖) (a*‖c‖), lt_min (div_pos ha cp) (mul_pos ha cp), ?_⟩
  intro r hr hr'
  exact ⟨⟨mul_pos hr cp, (lt_div_iff₀ cp).mp ((lt_min_iff.mp hr').1)⟩,
    ⟨div_pos hr cp, (div_lt_iff₀ cp).mpr ((lt_min_iff.mp hr').2)⟩⟩

private theorem upper_point {r c : ℂ} (hr : r ≠ 0) (hc : c ≠ 0) (w : Circle) :
    (1-r⁻¹*(w:ℂ)/c)⁻¹ = (r*c/(w:ℂ))/(r*c/(w:ℂ)-1) := by
  let v := r*c/(w:ℂ)
  have hv : v ≠ 0 := div_ne_zero (mul_ne_zero hr hc) (Circle.coe_ne_zero _)
  have hh : r⁻¹*(w:ℂ)/c = v⁻¹ := by dsimp [v]; simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  change _ = v/(v-1)
  rw [hh, show 1-v⁻¹ = (v-1)/v by field_simp]
  simp

/-- After a single smooth coordinate change both constant reciprocal-radius meridians
are the exact fixed finite legs, including their angular phase. On the zero leg
the native meridian argument runs in reverse. The external end is fixed pointwise. -/
theorem exists_linearFiniteMeridians (c : ℂ) (hc : c ≠ 0) :
    ∃ B > 0, ∀ {r : ℝ}, 0 < r → r < B →
      ∃ e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ, e 0 = 0 ∧ e 1 = 1 ∧
        EqOn e id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ ∧
        ∀ {t : ℝ}, 0 < t → t ≤ r → ∀ w : Circle,
          e ((1-(t:ℂ)*(w:ℂ)/c)⁻¹) = 1+((t/r:ℝ):ℂ)*(w:ℂ)/4 ∧
          e ((1-(t:ℂ)⁻¹*(w:ℂ)/c)⁻¹) = ((t/r:ℝ):ℂ)*((w⁻¹ : Circle):ℂ)/4 := by
  obtain ⟨g, hg₀, hg₁, hgf, hg⟩ := exists_straightenedFiniteLegs
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hg
  obtain ⟨B,hB,hsmall⟩ := scale_bounds hc hd
  refine ⟨B,hB,?_⟩
  intro r hr hbr
  obtain ⟨hs₀,hs₁⟩ := hsmall hr hbr
  let k₀ := 4*(r*‖c‖)
  let k₁ := 4*(r/‖c‖)
  have h₀ : k₀ ∈ Ioc (0:ℝ) 1 := ⟨by dsimp [k₀]; positivity, by dsimp [k₀]; linarith [hs₀.2.trans_le (min_le_right _ _)]⟩
  have h₁ : k₁ ∈ Ioc (0:ℝ) 1 := ⟨by dsimp [k₁]; positivity, by dsimp [k₁]; linarith [hs₁.2.trans_le (min_le_right _ _)]⟩
  let phaseC := circlePhase c hc
  let S := finiteLegChange (-phaseC) phaseC⁻¹ k₀ k₁ h₀ h₁
  have S₀ (z : ℂ) (hz : ‖z‖ ≤ 1/4) : S z = (k₀:ℂ)*(-phaseC:Circle)*z :=
    finiteLegChange_zero _ _ _ _ _ _ hz
  have S₁ (z : ℂ) (hz : ‖z-1‖ ≤ 1/4) : S z = 1+(k₁:ℂ)*(phaseC⁻¹:Circle)*(z-1) :=
    finiteLegChange_one _ _ _ _ _ _ hz
  let e := g.trans S.symm
  have cancel (x y : ℂ) (he : g x = S y) : e x = y := by
    change S.symm (g x) = y
    rw [he, S.symm_apply_apply]
  refine ⟨e, cancel 0 0 (hg₀.trans (by simp [S₀ 0 (by norm_num)])),
    cancel 1 1 (hg₁.trans (by simp [S₁ 1 (by norm_num)])), ?_, ?_⟩
  · intro z hz
    have ha : z ∉ ball 0 (1/3) := fun h ↦ hz (Or.inl h)
    have hb : z ∉ ball 1 (1/3) := fun h ↦ hz (Or.inr h)
    have H₀ : 1/3 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    have H₁ : 1/3 ≤ ‖z-1‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hb
    exact cancel z z ((hgf hz).trans (finiteLegChange_outside _ _ _ _ _ _ H₀ H₁).symm)
  · intro t ht htr w
    have hw := Circle.coe_ne_zero w
    have cp : (‖c‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
    have rp : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have tp : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have tsmall := hsmall ht (htr.trans_lt hbr)
    have hL : (t:ℂ)*(w:ℂ)/c ∈ ball 0 δ := by
      simpa [Metric.mem_ball, norm_div, norm_mul, abs_of_pos ht] using tsmall.2.2.trans_le (min_le_left _ _)
    have hU : (t:ℂ)*c/(w:ℂ) ∈ ball 0 δ := by
      simpa [Metric.mem_ball, norm_div, norm_mul, abs_of_pos ht] using tsmall.1.2.trans_le (min_le_left _ _)
    have L := (hδ hL).1
    have U := (hδ hU).2
    have qpos := (div_pos ht hr).le
    have hq (u : Circle) : ‖((t/r:ℝ):ℂ)*(u:ℂ)/4‖ ≤ 1/4 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg qpos, Circle.norm_coe, mul_one]
      norm_num
      linarith [(div_le_one hr).mpr htr]
    constructor
    · apply cancel _ _
      rw [L, S₁ _ (by rw [add_sub_cancel_left]; exact hq w), add_sub_cancel_left]
      change _ = 1+(k₁:ℂ)*(phaseC:ℂ)⁻¹*(((t/r:ℝ):ℂ)*(w:ℂ)/4)
      dsimp [k₁,phaseC,circlePhase,phase]
      push_cast
      field_simp
    · apply cancel _ _
      rw [upper_point tp hc, U, S₀ _ (hq w⁻¹)]
      change _ = (k₀:ℂ)*(-(phaseC:ℂ))*(((t/r:ℝ):ℂ)*(w:ℂ)⁻¹/4)
      dsimp [k₀,phaseC,circlePhase,phase]
      push_cast
      field_simp

/-- At the outer level of the linear coordinates the two native meridian circles are exactly
the prescribed finite legs with the correct angular parametrizations, simultaneously. -/
theorem exists_matchFiniteMeridians (c : ℂ) (hc : c ≠ 0) :
    ∃ B > 0, ∀ {r : ℝ}, 0 < r → r < B →
      ∃ e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ, e 0 = 0 ∧ e 1 = 1 ∧
        EqOn e id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ ∧
        ∀ w : Circle, e ((1-(r:ℂ)*(w:ℂ)/c)⁻¹) = 1+(w:ℂ)/4 ∧
          e ((1-(r:ℂ)⁻¹*(w:ℂ)/c)⁻¹) = ((w⁻¹ : Circle):ℂ)/4 := by
  obtain ⟨B,hB,H⟩ := exists_linearFiniteMeridians c hc
  refine ⟨B,hB,?_⟩
  intro r hr hr'
  obtain ⟨e,h₀,h₁,hf,he⟩ := H hr hr'
  exact ⟨e,h₀,h₁,hf,fun w ↦ by simpa [hr.ne'] using he hr le_rfl w⟩

end ExoticS4.KnotBar.PantsShear

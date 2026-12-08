import ExoticS4.Paper.Manifold.SatelliteSelfCuffTransitions

/-!
# Exact images of the two self-cuff banks

The lower bank maps to the punctured Apollonius disk of radius one fifteenth
in the normalized reciprocal coordinate. The upper bank is the exterior of
the circle of radius fifteen in the same coordinate, on the other side of the
actual self meridian (X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube

/-- Planar image of one physical self bank, in normalized reciprocal coordinates. -/
def bankImage (upper : Bool) (c : ℂ) : Set ℂ := {z | z ∈ PantsShear.pants ∧
  if upper then 15 < ‖c*(1-z⁻¹)‖ else ‖c*(1-z⁻¹)‖ < 1/15}

private theorem radius_bound (upper : Bool) (t : InnerHeight) (ht : onBank upper t) :
    if upper then 15 < bankRadius upper t else bankRadius upper t < 1/15 := by
  cases upper
  · have hd : 0 < 7/2+t.val := by linarith [t.property.1]
    exact (div_lt_iff₀ hd).mpr (by linarith [t.property.1])
  · have h : 1/2 < t.val := ht
    exact (lt_div_iff₀ (show 0 < t.val-1/2 by linarith)).mpr (by linarith [t.property.2])

private theorem inverse_height (upper : Bool) (r : ℝ) (hr : 0 < r)
    (hb : if upper then 15 < r else r < 1/15) :
    ∃ t : InnerHeight, onBank upper t ∧ bankRadius upper t = r := by
  let d := 2*(1+r)
  have hd : 0 < d := by dsimp [d]; positivity
  cases upper
  · have hl : r < 1/15 := hb
    let x := (1-7*r)/d
    have ha : 1/4 < x := (lt_div_iff₀ hd).mpr (by dsimp [d]; linarith)
    have hh : x < 1/2 := (div_lt_iff₀ hd).mpr (by dsimp [d]; linarith)
    have he : x*d = 1-7*r := div_mul_cancel₀ _ hd.ne'
    refine ⟨⟨x, ha, by linarith⟩, hh, ?_⟩
    apply (div_eq_iff (show 7/2+x ≠ 0 by linarith)).mpr
    change 1/2-x = r*(7/2+x)
    dsimp [d] at he
    nlinarith
  · have hl : 15 < r := hb
    let x := (9+r)/d
    have hh : 1/2 < x := (lt_div_iff₀ hd).mpr (by dsimp [d]; linarith)
    have ha : x < 3/4 := (div_lt_iff₀ hd).mpr (by dsimp [d]; linarith)
    have he : x*d = 9+r := div_mul_cancel₀ _ hd.ne'
    refine ⟨⟨x, by linarith, ha⟩, hh, ?_⟩
    apply (div_eq_iff (show x-1/2 ≠ 0 by linarith)).mpr
    change 9/2-x = r*(x-1/2)
    dsimp [d] at he
    nlinarith

private theorem recover_scaled_angle (b upper : Bool) (c : ℂ) (hc : c ≠ 0) (w : Circle) (t : InnerHeight) :
    c*(1-(bankCoordinate b upper c ((w:ℂ),t.val))⁻¹) = (bankRadius upper t : ℂ)*(markedAngle b w : ℂ) := by
  have he : (if b then -(w:ℂ) else (w:ℂ)) = (markedAngle b w : ℂ) := by cases b <;> rfl
  simp only [bankCoordinate, inv_inv, sub_sub_cancel, he]
  field_simp

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The normalized reciprocal chart radius detects each full open bank, with both sharp bounds. -/
theorem mem_bankImage_iff (s : I) (b upper : Bool) (z : ℂ) :
    z ∈ bankImage upper (bankScale p hp n b) ↔
      ∃ (w : Circle) (t : InnerHeight), onBank upper t ∧
        roundedChart p hp n s b (selfCollar p hp n b (w,t)) = z := by
  let c := bankScale p hp n b
  have hc : c ≠ 0 := bankScale_ne_zero p hp n b
  constructor
  · rintro ⟨hz, hb⟩
    let v := c*(1-z⁻¹)
    have hv : v ≠ 0 := by
      apply mul_ne_zero hc (sub_ne_zero.mpr ?_)
      intro he
      apply hz.2
      simpa using congrArg (·⁻¹) he.symm
    let r := ‖v‖
    have hr : 0 < r := norm_pos_iff.mpr hv
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    obtain ⟨t, ht, hrt⟩ := inverse_height upper r hr hb
    let a : Circle := ⟨v/(r:ℂ), mem_sphere_zero_iff_norm.mpr (by simp [r, hr.ne'])⟩
    let w := markedAngle b a
    refine ⟨w, t, ht, ?_⟩
    rw [roundedChart_selfCollar p hp n s b upper w t ht]
    have he : (if b then -(w:ℂ) else (w:ℂ)) = v/(r:ℂ) := by
      cases b
      · rfl
      · exact neg_neg _
    change (1-(bankRadius upper t : ℂ)*(if b then -(w:ℂ) else (w:ℂ))/c)⁻¹ = z
    rw [hrt, he, show (r:ℂ)*(v/(r:ℂ)) = v by field_simp]
    change (1-c*(1-z⁻¹)/c)⁻¹ = z
    rw [mul_div_cancel_left₀ _ hc, sub_sub_cancel, inv_inv]
  · rintro ⟨w, t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← roundedChart_target p hp n s b]
      exact (roundedChart p hp n s b).map_source (selfCollar_mem_roundedChart p hp n s b upper w t ht)
    · rw [roundedChart_selfCollar p hp n s b upper w t ht]
      have h := recover_scaled_angle b upper c hc w t
      have hr : 0 < bankRadius upper t := by
        cases upper
        · exact div_pos (by have := show t.val < 1/2 from ht; linarith) (by linarith [t.property.1])
        · exact div_pos (by linarith [t.property.2]) (by have := show 1/2 < t.val from ht; linarith)
      have hn : ‖c*(1-(bankCoordinate b upper c ((w:ℂ),t.val))⁻¹)‖ = bankRadius upper t := by
        rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
      change if upper then 15 < ‖c*(1-(bankCoordinate b upper c ((w:ℂ),t.val))⁻¹)‖ else _ < 1/15
      rw [hn]
      exact radius_bound upper t ht

/-- The selected inverse planar chart recovers both native coordinates everywhere on its exact bank image. -/
theorem chart_symm_bankImage (s : I) (b upper : Bool) {z : ℂ} (hz : z ∈ bankImage upper (bankScale p hp n b)) :
    ∃ (w : Circle) (t : InnerHeight), onBank upper t ∧
      bankInverse b upper (bankScale p hp n b) z = ((w:ℂ),t.val) ∧
      (roundedChart p hp n s b).symm z = selfCollar p hp n b (w,t) := by
  obtain ⟨w, t, ht, rfl⟩ := (mem_bankImage_iff p hp n s b upper z).mp hz
  exact ⟨w, t, ht, bankInverse_roundedChart p hp n s b upper w t ht,
    (roundedChart p hp n s b).left_inv (selfCollar_mem_roundedChart p hp n s b upper w t ht)⟩

/-- The upper bank ends at zero and the lower bank ends at one in the marked planar chart. -/
def bankPuncture (upper : Bool) : ℂ := if upper then 0 else 1

/-- A Euclidean radius about the finite puncture contained entirely in its corresponding self bank. -/
def bankDiskRadius (upper : Bool) (c : ℂ) : ℝ :=
  if upper then ‖c‖/(15+‖c‖) else 1/(1+15*‖c‖)

theorem bankDiskRadius_bounds (upper : Bool) {c : ℂ} (hc : c ≠ 0) : bankDiskRadius upper c ∈ Ioo (0:ℝ) 1 := by
  have hh := norm_pos_iff.mpr hc
  cases upper
  · have hd : 0 < 1+15*‖c‖ := by positivity
    exact ⟨div_pos zero_lt_one hd, (div_lt_iff₀ hd).mpr (by linarith)⟩
  · have hd : 0 < 15+‖c‖ := by positivity
    exact ⟨div_pos hh hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

/-- An explicit punctured Euclidean disk in each bank, uniform over the original meridian phase. -/
theorem puncturedDisk_subset_bankImage (upper : Bool) {c : ℂ} (hc : c ≠ 0) {z : ℂ}
    (hne : z ≠ bankPuncture upper) (hz : ‖z-bankPuncture upper‖ < bankDiskRadius upper c) :
    z ∈ bankImage upper c := by
  have hh := (bankDiskRadius_bounds upper hc).2
  have hsum : 1 ≤ ‖z‖ + ‖z-1‖ := by simpa using norm_sub_le z (z-1)
  have hcpos := norm_pos_iff.mpr hc
  have hends : z ∈ PantsShear.pants := by
    cases upper
    · have h : ‖z-1‖ < 1 := hz.trans hh
      refine ⟨?_, hne⟩
      rintro rfl
      norm_num at h
    · have h : ‖z-0‖ < 1 := hz.trans hh
      refine ⟨hne, ?_⟩
      rintro rfl
      norm_num at h
  have he : ‖c*(1-z⁻¹)‖ = ‖c‖*‖z-1‖/‖z‖ := by
    rw [show c*(1-z⁻¹) = c*(z-1)/z by field_simp [hends.1], norm_div, norm_mul]
  have zpos := norm_pos_iff.mpr hends.1
  refine ⟨hends, ?_⟩
  cases upper
  · change ‖c*(1-z⁻¹)‖ < 1/15
    rw [he]
    change ‖z-1‖ < 1/(1+15*‖c‖) at hz
    have H := (lt_div_iff₀ (show 0 < 1+15*‖c‖ by positivity)).mp hz
    apply (div_lt_iff₀ zpos).mpr
    nlinarith
  · change 15 < ‖c*(1-z⁻¹)‖
    rw [he]
    change ‖z-0‖ < ‖c‖/(15+‖c‖) at hz
    rw [sub_zero] at hz
    have H := (lt_div_iff₀ (show 0 < 15+‖c‖ by positivity)).mp hz
    apply (lt_div_iff₀ zpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsum hcpos.le]

/-- Every sufficiently small standard circular leg, with its original parametrization, lies on the indicated bank. -/
theorem circleLoop_bankImage (upper : Bool) {c : ℂ} (hc : c ≠ 0) {r : ℝ}
    (hr : 0 < r) (hr' : r < bankDiskRadius upper c) (u : I) :
    PantsShear.circleLoop (bankPuncture upper) r u ∈ bankImage upper c := by
  have he := PantsShear.norm_circleLoop_sub (bankPuncture upper) r u
  rw [abs_of_pos hr] at he
  apply puncturedDisk_subset_bankImage upper hc _ (he.trans_lt hr')
  intro hz
  rw [hz, sub_self, norm_zero] at he
  exact hr.ne he

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

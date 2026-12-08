import ExoticS4.Paper.Manifold.StationaryNodeConnectorEscape
import ExoticS4.Paper.Manifold.StationaryNodeSlit

/-!
# Stationary heights along the polygon-0 inter-strip connector

Compare the interpolated physical base radius with the seam-five taper
as the pants parameter tends to its puncture (X l.537–539, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

open BarPantsCollar

private theorem orbit_bounds (s : cuffRegion fixedCuffBase) :
    1 / 4 < ‖sectionOrbit s.val.val‖ ∧ ‖sectionOrbit s.val.val‖ ≤ 3 := by
  let z := sectionOrbit s.val.val
  have hs : 5 / 4 < ‖z - 1‖ ∧ ‖z - 1‖ < 3 / 2 := s.property
  have h₁ := norm_sub_le z (1 : ℂ)
  have h₂ := norm_sub_norm_le z (1 : ℂ)
  rw [norm_one] at h₁ h₂
  constructor <;> linarith [hs.1, hs.2]

private theorem cable_start_lower (s : cuffRegion fixedCuffBase) :
    cuffDepth s ^ 2 / 64 ≤ ‖(outerCableNodeParam s (outerCrossingBand s)).2 - 1‖ := by
  let δ := cuffDepth s
  let z := sectionOrbit s.val.val
  let h := outerCrossingBand s
  let q := (taperedProduct (s.val, h)).val
  have hd : 0 < δ ∧ δ < 1 / 4 := cuffDepth_bounds s
  have hz : 1 / 4 < ‖z‖ ∧ ‖z‖ ≤ 3 := orbit_bounds s
  have ho : q.1 ^ 2 * q.2 = z := taperedProduct_orbit _
  have hn : ‖q.1‖ ^ 2 * ‖q.2‖ = ‖z‖ := by simpa only [norm_mul, norm_pow] using congrArg norm ho
  have hs : ‖z‖ ^ 2 ≤ 9 := by nlinarith [sq_le_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 3)]
  have he : δ * ‖q.2‖ = δ * (2 - 4 * δ) + 200 * (δ * ‖z‖ ^ 2) + ‖z‖ ^ 2 * (3 / 2 - 4 * δ) / 4 := by
    have hr : ‖q.2‖ = taperedRadius z h := taperedProduct_radius _
    rw [hr, taperedRadius, Complex.normSq_eq_norm_sq]
    change δ * (5 / 2 - (1 / 2 + 4 * δ) + 200 * ‖z‖ ^ 2 +
      ‖z‖ ^ 2 * ((2 - (1 / 2 + 4 * δ)) / (1 / 2 + 4 * δ - 1 / 2))) = _
    rw [add_sub_cancel_left]
    field_simp [hd.1.ne']
    ring
  have hsmall : δ * ‖q.2‖ ≤ 512 := by
    rw [he]
    nlinarith [mul_le_mul hd.2.le hs (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4),
      mul_nonneg (sq_nonneg ‖z‖) hd.1.le, sq_nonneg δ]
  have hsq : δ / 4 ≤ ‖q.1‖ ^ 2 * 512 := calc
    _ ≤ δ * ‖z‖ := by nlinarith [mul_nonneg hd.1.le (sub_nonneg.mpr hz.1.le)]
    _ = ‖q.1‖ ^ 2 * (δ * ‖q.2‖) := by rw [← hn]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
  have hdd : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hd.1.le (show 0 ≤ 1 - δ by linarith [hd.2])]
  have h4 : (δ ^ 2) ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (sq_nonneg _) hd.1.le).mpr hdd
  have hbound : δ ^ 2 / 64 ≤ ‖q.1‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by nlinarith)
  change δ ^ 2 / 64 ≤ ‖1 + q.1 - 1‖
  simpa only [add_sub_cancel_left] using hbound

/-- The initial node fibre radius reads the depth of the marked cable section. -/
theorem outerCableNodeParam_fiberRadius (s : cuffRegion fixedCuffBase) (h : Band) :
    ‖(outerCableNodeParam s h).1 - 2‖ = 3 / 2 - cuffDepth s := by
  let q := (taperedProduct (s.val, h)).val
  have ho : q.1 ^ 2 * q.2 = sectionOrbit s.val.val := taperedProduct_orbit _
  have ha : q.1 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at ho
    have h := (orbit_bounds s).1
    rw [← ho, norm_zero] at h
    linarith
  change ‖2 + (sectionOrbit s.val.val - 1) * PantsShear.phase q.1 - 2‖ = _
  simp only [add_sub_cancel_left, norm_mul, PantsShear.phase, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ha), mul_one, cuffDepth, sub_sub_cancel]

private theorem seamFive_coord_fiber (p : Domain) : ‖(seamFiveCoord p).1 - 2‖ = ‖(p.2.1 : ℂ)‖ + 2 := by
  change ‖2 - outerFiberMap (p.2.1 : ℂ) - 2‖ = _
  rw [sub_sub_cancel_left, norm_neg, norm_outerFiberMap p.2.1.property.1]

private theorem seamFive_coord_base (p : Domain) :
    ‖(seamFiveCoord p).2 - 1‖ = baseSeamRadius p.2.1 p.2.2 := by
  change ‖1 + (baseSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ) - 1‖ = _
  simp only [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property p.2.2).le]

private theorem stationary_bounds (s : cuffRegion fixedCuffBase) (t : I) (d : Domain)
    (he : slotFiveSevenChart (outerCableCoreConnector s (outerCrossingBand s) t) = seamFiveCoord d) :
    let p := outerCableSeamFiveParameter s (outerCrossingBand s)
    ‖(d.2.1 : ℂ)‖ ≤ cuffDepth s ∧
      (1 - 4 * cuffDepth s) * pantsTaper p.2.1 ≤ unitSigmoid d.2.2 * pantsTaper d.2.1 := by
  let h := outerCrossingBand s
  let p := outerCableSeamFiveParameter s h
  let δ := cuffDepth s
  have hd : 0 < δ ∧ δ < 1 / 4 := cuffDepth_bounds s
  have hf := outerCableCoreConnector_fiberRadius s h t
  rw [he, seamFive_coord_fiber, outerCableNodeParam_fiberRadius] at hf
  have hb := outerCableCoreConnector_baseRadius s h t
  rw [he, seamFive_coord_base] at hb
  have hfar : baseSeamRadius p.2.1 p.2.2 ≤ δ ^ 2 / 64 := by
    have hu := pantsTaper_le_norm_sq (p.2.1 : ℂ)
    rw [outerCableSeamFiveParameter_norm s h] at hu
    linarith [baseSeamRadius_lt_bound p.2.1.property p.2.2]
  constructor
  · have hr : AffineMap.lineMap (3 / 2 - δ) (2 + δ) (t : ℝ) ≤ 2 + δ :=
      (convex_Iic (2 + δ)).lineMap_mem (by change 3 / 2 - δ ≤ _; linarith [hd.1]) (show 2 + δ ≤ 2 + δ from le_rfl) t.property
    linarith
  · have hrad : baseSeamRadius p.2.1 p.2.2 ≤ baseSeamRadius d.2.1 d.2.2 := by
      rw [hb]
      exact (convex_Ici (baseSeamRadius p.2.1 p.2.2)).lineMap_mem
        (hfar.trans (cable_start_lower s)) (show baseSeamRadius p.2.1 p.2.2 ≤ _ from le_rfl) t.property
    rw [outerCableSeamFiveParameter_radius s h] at hrad
    change 1 / 64 * (1 - 4 * cuffDepth s) * pantsTaper p.2.1 ≤ 1 / 64 * unitSigmoid d.2.2 * pantsTaper d.2.1 at hrad
    linarith

private def taperShape (z : ℂ) : ℝ :=
  sqNorm (z - 1) / ((1 + sqNorm z) ^ 2 * (1 + sqNorm (z - 1)))

private theorem taper_factor (z : ℂ) : pantsTaper z = ‖z‖ ^ 2 * taperShape z := by
  rw [pantsTaper, taperShape, sqNorm_eq z]
  ring

private theorem shape_continuous : Continuous taperShape := by
  let f := fun z : ℂ ↦ sqNorm (z - 1)
  have hc : Continuous f := contDiff_sqNorm.continuous.comp (continuous_id.sub continuous_const)
  exact hc.div (((continuous_const.add contDiff_sqNorm.continuous).pow 2).mul (continuous_const.add hc))
    fun z ↦ (pantsTaper_denom_pos z).ne'

private theorem shape_zero : taperShape 0 = 1 / 2 := by norm_num [taperShape, sqNorm_eq]

private theorem shape_nonneg (z : ℂ) : 0 ≤ taperShape z :=
  div_nonneg (by rw [sqNorm_eq]; positivity) (pantsTaper_denom_pos z).le

private theorem stationary_scaled (s : cuffRegion fixedCuffBase) (t : I) (d : Domain)
    (he : slotFiveSevenChart (outerCableCoreConnector s (outerCrossingBand s) t) = seamFiveCoord d) :
    let p := outerCableSeamFiveParameter s (outerCrossingBand s)
    (1 - 4 * cuffDepth s) * taperShape p.2.1 ≤ unitSigmoid d.2.2 * taperShape d.2.1 := by
  let p := outerCableSeamFiveParameter s (outerCrossingBand s)
  let δ := cuffDepth s
  obtain ⟨hn, hw⟩ := stationary_bounds s t d he
  have hend : ‖(p.2.1 : ℂ)‖ = δ := outerCableSeamFiveParameter_norm _ _
  have hsq := (sq_le_sq₀ (norm_nonneg _) (cuffDepth_bounds s).1.le).mpr hn
  change (1 - 4 * δ) * pantsTaper p.2.1 ≤ _ at hw
  rw [taper_factor p.2.1, hend, taper_factor d.2.1] at hw
  have hc : δ ^ 2 * ((1 - 4 * δ) * taperShape p.2.1) ≤ δ ^ 2 * (unitSigmoid d.2.2 * taperShape d.2.1) :=
    calc
      _ = (1 - 4 * δ) * (δ ^ 2 * taperShape p.2.1) := by ring
      _ ≤ _ := hw
      _ = ‖(d.2.1 : ℂ)‖ ^ 2 * (unitSigmoid d.2.2 * taperShape d.2.1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (mul_nonneg (unitSigmoid_pos _).le (shape_nonneg _))
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (cuffDepth_bounds s).1)).mp hc

/-- At every stationary chart overlap of this connector, the recovered
seam-five height tends to positive infinity as the cap radius approaches
its inner edge. The interpolation times may vary arbitrarily. -/
theorem outerCableCoreConnector_height_of_coordinates {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (d : ι → Domain)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0))
    (he : ∀ᶠ i in l, slotFiveSevenChart (outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i)) =
      seamFiveCoord (d i)) : Tendsto (fun i ↦ (d i).2.2) l atTop := by
  let p := fun i ↦ outerCableSeamFiveParameter (s i) (outerCrossingBand (s i))
  have hs : Tendsto (fun i ↦ ((d i).2.1 : ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun i ↦ norm_nonneg _) (he.mono fun i hm ↦ (stationary_bounds _ _ _ hm).1) hd
  have hp : Tendsto (fun i ↦ ((p i).2.1 : ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact hd.congr' (.of_forall fun i ↦ (outerCableSeamFiveParameter_norm (s i) (outerCrossingBand (s i))).symm)
  have hs' : Tendsto (fun i ↦ taperShape (d i).2.1) l (𝓝 (1 / 2)) := shape_zero ▸ shape_continuous.continuousAt.tendsto.comp hs
  have hp' : Tendsto (fun i ↦ taperShape (p i).2.1) l (𝓝 (1 / 2)) := shape_zero ▸ shape_continuous.continuousAt.tendsto.comp hp
  have hfrac : Tendsto (fun i ↦ 1 - 4 * cuffDepth (s i)) l (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hd)
  have hleft := hfrac.mul hp'
  rw [one_mul] at hleft
  rw [tendsto_atTop]
  intro R
  have hright := (tendsto_const_nhds (x := unitSigmoid R)).mul hs'
  have hgap := hright.eventually_lt hleft (by nlinarith [unitSigmoid_lt_one R])
  filter_upwards [hgap, he] with i hi hmatch
  apply unitSigmoid_strictMono.le_iff_le.mp
  by_contra! hlevel
  have hcmp := mul_le_mul_of_nonneg_right hlevel.le (shape_nonneg ((d i).2.1 : ℂ))
  exact (not_lt_of_ge ((stationary_scaled (s i) (t i) (d i) hmatch).trans hcmp)) hi

/-- Physical membership in the seam-five collar along a varying-time
connector forces its native height out the positive rounded end. -/
theorem outerCableCoreConnector_seamFive_height_tendsto {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (d : ι → Domain)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0))
    (he : ∀ᶠ i in l, outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i) = seamFiveCollar (d i)) :
    Tendsto (fun i ↦ (d i).2.2) l atTop := by
  apply outerCableCoreConnector_height_of_coordinates s t d hd
  filter_upwards [he] with i hi
  have hn := (outerCableCoreConnector_phases (s i) (outerCrossingBand (s i)) (t i)).1
  exact (congrArg slotFiveSevenChart hi).trans (slotFiveSevenChart_seamFiveCollar (d i) (hi ▸ hn))

/-- The portion of the varying-time connector seen in the rounded bar
escapes both its compact core and every potential native limit. -/
theorem outerCableCoreConnector_seamFive_bar_escape {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (d : ι → Domain) (a b : ℤ)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0))
    (he : ∀ᶠ i in l, outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i) = seamFiveCollar (d i)) :
    let q := fun i ↦ collar ProductBar.roundedProductBarPiece 1 a b (d i)
    (∀ᶠ i in l, (q i).2 ∉ ProductBar.roundedProductBarPiece.space.core) ∧
      ∀ y, ¬ Tendsto q l (𝓝 y) :=
  seamFiveNativeBar_escape_of_height d a b (outerCableCoreConnector_seamFive_height_tendsto s t d hd he)

end ExoticS4.KnotBar.CableBar

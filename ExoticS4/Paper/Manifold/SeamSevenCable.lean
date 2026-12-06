/-
A constant-thickness cable collar in the weighted seam 7 chart.
-/
module

public import ExoticS4.Paper.Manifold.SeamSevenFilling
public import TauCeti.Analysis.Complex.Sqrt

/-!
# The global C cable collar

Rescale `α` and `β` by reciprocal powers of a positive function of `α²β`.
The orbit coordinate and the `(1,-2)` circle action stay fixed. In the new
coordinates, `|β|` ranges over `(1/2,2)` at every point of the orbit disk
with its ordinary hole at `2` and its order-two exceptional point at `0`.
This uses the original corner block of X l.514–523.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

private noncomputable def cableScale (q : ℂ × ℂ) : ℝ :=
  1 + 400 * Complex.normSq (seamSevenOrbitValue q)

private theorem cableScale_pos (q : ℂ × ℂ) : 0 < cableScale q := by
  unfold cableScale
  linarith [Complex.normSq_nonneg (seamSevenOrbitValue q)]

/-- The orbit-base coordinate is a smooth polynomial. -/
theorem contDiff_seamSevenOrbitValue : ContDiff ℝ ∞ seamSevenOrbitValue :=
  (contDiff_fst.pow 2).mul contDiff_snd

private theorem contDiff_cableScale : ContDiff ℝ ∞ cableScale := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    rw [show (fun z : ℂ ↦ Complex.normSq z) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 from
      funext (fun z ↦ by simp [Complex.normSq_apply, sq])]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact contDiff_const.add (contDiff_const.mul (hn.comp contDiff_seamSevenOrbitValue))

private theorem cableScale_real_ne (q : ℂ × ℂ) : (cableScale q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (cableScale_pos q).ne'

private theorem cableScale_root_ne (q : ℂ × ℂ) : (Real.sqrt (cableScale q) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (cableScale_pos q)).ne'

private noncomputable def cableNormalize (q : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.sqrt (cableScale q) : ℂ) * q.1, q.2 / cableScale q)

private noncomputable def cableDenormalize (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1 / (Real.sqrt (cableScale q) : ℂ), (cableScale q : ℂ) * q.2)

private theorem cableNormalize_orbit (q : ℂ × ℂ) :
    seamSevenOrbitValue (cableNormalize q) = seamSevenOrbitValue q := by
  simp only [seamSevenOrbitValue, cableNormalize, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (cableScale_pos q).le]
  field_simp [cableScale_real_ne q]

private theorem cableDenormalize_orbit (q : ℂ × ℂ) :
    seamSevenOrbitValue (cableDenormalize q) = seamSevenOrbitValue q := by
  simp only [seamSevenOrbitValue, cableDenormalize, div_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (cableScale_pos q).le]
  field_simp [cableScale_real_ne q]

private theorem contDiff_cableNormalize : ContDiff ℝ ∞ cableNormalize := by
  have h₁ := Complex.ofRealCLM.contDiff.comp (contDiff_cableScale.sqrt
    (fun q ↦ (cableScale_pos q).ne'))
  have h₂ := Complex.ofRealCLM.contDiff.comp contDiff_cableScale
  change ContDiff ℝ ∞ (fun q : ℂ × ℂ ↦ ((Real.sqrt (cableScale q) : ℂ) * q.1, q.2 / cableScale q))
  simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_apply, Complex.ofRealCLM_apply] using
    (h₁.mul contDiff_fst).prodMk (contDiff_snd.mul (h₂.inv cableScale_real_ne))

private theorem contDiff_cableDenormalize : ContDiff ℝ ∞ cableDenormalize := by
  have h₁ := Complex.ofRealCLM.contDiff.comp (contDiff_cableScale.sqrt
    (fun q ↦ (cableScale_pos q).ne'))
  have h₂ := Complex.ofRealCLM.contDiff.comp contDiff_cableScale
  change ContDiff ℝ ∞ (fun q : ℂ × ℂ ↦ (q.1 / (Real.sqrt (cableScale q) : ℂ),
    (cableScale q : ℂ) * q.2))
  simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_apply, Complex.ofRealCLM_apply] using
    (contDiff_fst.mul (h₁.inv cableScale_root_ne)).prodMk (h₂.mul contDiff_snd)

private noncomputable def cableNormalization : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun := cableNormalize
  invFun := cableDenormalize
  left_inv q := by
    have h : cableScale (cableNormalize q) = cableScale q := by
      simp only [cableScale, cableNormalize_orbit]
    simp only [cableDenormalize, h]
    simp [cableNormalize, cableScale_root_ne q, cableScale_real_ne q, mul_div_cancel_left₀,
      mul_div_cancel₀]
  right_inv q := by
    have h : cableScale (cableDenormalize q) = cableScale q := by
      simp only [cableScale, cableDenormalize_orbit]
    simp only [cableNormalize, h]
    simp [cableDenormalize, cableScale_root_ne q, cableScale_real_ne q, mul_div_cancel_left₀,
      mul_div_cancel₀]
  continuous_toFun := contDiff_cableNormalize.continuous
  continuous_invFun := contDiff_cableDenormalize.continuous

/-- The cable chart target, including the exceptional circle over `α=0`. -/
@[expose] def seamSevenCableBlock : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{q | 1 / 2 < ‖q.2‖ ∧ ‖q.2‖ < 2 ∧ ‖seamSevenOrbitValue q - 1‖ < 3 / 2 ∧
      seamSevenOrbitValue q ≠ 2},
    (isOpen_lt continuous_const continuous_snd.norm).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        ((isOpen_lt (contDiff_seamSevenOrbitValue.continuous.sub continuous_const).norm
          continuous_const).inter
          (isOpen_ne_fun contDiff_seamSevenOrbitValue.continuous continuous_const)))⟩

private theorem cableDenormalize_mem {q : ℂ × ℂ} (hq : q ∈ seamSevenCableBlock) :
    cableDenormalize q ∈ seamSevenWeightedChart.target := by
  rw [seamSevenWeightedChart_target]
  simp only [mem_ofPred_eq, cableDenormalize_orbit]
  refine ⟨?_, hq.2.2.1, hq.2.2.2, ?_⟩
  · let r := ‖seamSevenOrbitValue q‖
    have hk : cableScale q = 1 + 400 * r ^ 2 := by
      rw [cableScale, Complex.normSq_eq_norm_sq]
    have hr : r = ‖q.1‖ ^ 2 * ‖q.2‖ := by simp [r, seamSevenOrbitValue, norm_pow]
    have hqα : ‖q.1‖ ^ 2 ≤ 2 * r := by
      rw [hr]
      nlinarith [mul_nonneg (sq_nonneg ‖q.1‖) (sub_nonneg.mpr hq.1.le)]
    have hc : 40 * r ≤ cableScale q := by
      rw [hk]
      nlinarith [sq_nonneg (20 * r - 1)]
    have hh : ‖(cableDenormalize q).1‖ ^ 2 = ‖q.1‖ ^ 2 / cableScale q := by
      simp only [cableDenormalize, norm_div, Complex.norm_real, Real.norm_of_nonneg
        (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (cableScale_pos q).le]
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)).1
    rw [hh, div_lt_iff₀ (cableScale_pos q)]
    linarith [cableScale_pos q]
  · by_cases hα : q.1 = 0
    · right
      have hc : cableScale q = 1 := by simp [cableScale, seamSevenOrbitValue, hα]
      simpa [cableDenormalize, hc] using And.intro hq.1 hq.2.1
    · left
      exact ⟨div_ne_zero hα (cableScale_root_ne q), mul_ne_zero (cableScale_real_ne q)
        (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hq.1))⟩

private noncomputable def cableChange : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  (cableNormalization.symm.toOpenPartialHomeomorph.restrOpen seamSevenCableBlock
    seamSevenCableBlock.isOpen).symm

/-- The full filled cable collar in `OSpace` with constant annular thickness. -/
noncomputable def seamSevenCableChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  seamSevenWeightedChart.trans cableChange

/-- The exact range of the full cable collar. -/
theorem seamSevenCableChart_target : seamSevenCableChart.target = seamSevenCableBlock := by
  rw [seamSevenCableChart, OpenPartialHomeomorph.trans_target]
  ext q
  change (q ∈ (univ : Set (ℂ × ℂ)) ∩ (seamSevenCableBlock : Set (ℂ × ℂ)) ∧
    cableDenormalize q ∈ seamSevenWeightedChart.target) ↔ q ∈ seamSevenCableBlock
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨mem_univ _, h⟩, cableDenormalize_mem h⟩⟩

/-- On the exceptional axis the radial normalization is the identity. Thus its
inverse chart reads the original filling coordinates there (X l.513–523, 786–787). -/
theorem seamSevenCableChart_symm_axis (q : fillBlock) (hα : q.val.1 = 0) :
    seamSevenCableChart.symm q.val = OpenGlue.inr fillGlue q := by
  change seamSevenWeightedChart.symm (cableDenormalize q.val) = _
  rw [show cableDenormalize q.val = q.val by
    simp [cableDenormalize, cableScale, seamSevenOrbitValue, hα, Prod.ext_iff]]
  exact seamSevenWeightedChart_symm_fill q

/-- At a regular orbit, the inverse normalized C collar uses the original
rotating bundle chart after undoing the radial normalization (X l.505–523). -/
theorem seamSevenCableChart_symm_regular {q : ℂ × ℂ} (hq : q ∈ seamSevenCableBlock)
    (hα : q.1 ≠ 0) :
    seamSevenCableChart.symm q =
      seamSevenProductChart.symm (1 + seamSevenOrbitValue q,
        1 + q.1 / (Real.sqrt (1 + 400 * Complex.normSq (seamSevenOrbitValue q)) : ℂ)) := by
  change seamSevenWeightedChart.symm (cableDenormalize q) = _
  rw [seamSevenWeightedChart_symm_regular (cableDenormalize_mem hq)
    (div_ne_zero hα (cableScale_root_ne q))
    (mul_ne_zero (cableScale_real_ne q) (norm_pos_iff.mp (by linarith [hq.1])))]
  apply congrArg seamSevenProductChart.symm
  exact Prod.ext (congrArg (1 + ·) (cableDenormalize_orbit q)) rfl

/-- The full cable collar is smooth on both sides. -/
theorem seamSevenCableChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenCableChart seamSevenCableChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenCableChart.symm
      seamSevenCableChart.target :=
  ⟨contDiff_cableNormalize.contMDiff.contMDiffOn.comp' seamSevenWeightedChart_smooth.1,
    seamSevenWeightedChart_smooth.2.comp' contDiff_cableDenormalize.contMDiff.contMDiffOn⟩

/-- The weighted rotation preserves the lifted orbit coordinate. -/
theorem seamSevenOrbitValue_rotate (u : Circle) (q : ℂ × ℂ) :
    seamSevenOrbitValue (seamSevenRotate u q) = seamSevenOrbitValue q := by
  unfold seamSevenOrbitValue seamSevenRotate
  field_simp [u.coe_ne_zero]

/-- The rotation preserves the entire cable collar, including its core. -/
theorem seamSevenCableRotate_mem (u : Circle) {q : ℂ × ℂ} (hq : q ∈ seamSevenCableBlock) :
    seamSevenRotate u q ∈ seamSevenCableBlock := by
  have hb : ‖(seamSevenRotate u q).2‖ = ‖q.2‖ := by simp [seamSevenRotate, norm_pow]
  change 1 / 2 < ‖(seamSevenRotate u q).2‖ ∧ ‖(seamSevenRotate u q).2‖ < 2 ∧
    ‖seamSevenOrbitValue (seamSevenRotate u q) - 1‖ < 3 / 2 ∧
    seamSevenOrbitValue (seamSevenRotate u q) ≠ 2
  rwa [hb, seamSevenOrbitValue_rotate]

/-- Every allowed point of the orbit disk occurs at every permitted radial thickness. -/
theorem seamSevenCableOrbit_surjective (r : ℝ) (z : ℂ) (hr : 1 / 2 < r ∧ r < 2)
    (hz : ‖z - 1‖ < 3 / 2 ∧ z ≠ 2) :
    ∃ q ∈ seamSevenCableBlock, ‖q.2‖ = r ∧ seamSevenOrbitValue q = z := by
  have hpos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans hr.1
  have hq : seamSevenOrbitValue (Complex.sqrt (z / r), r) = z := by
    simp [seamSevenOrbitValue, Complex.sq_sqrt, Complex.ofReal_ne_zero.mpr hpos.ne']
  refine ⟨(Complex.sqrt (z / r), r), ?_, by simp [hpos.le], hq⟩
  change 1 / 2 < ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ < 2 ∧
    ‖seamSevenOrbitValue (Complex.sqrt (z / r), r) - 1‖ < 3 / 2 ∧
    seamSevenOrbitValue (Complex.sqrt (z / r), r) ≠ 2
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, hq]
  exact ⟨hr.1, hr.2, hz.1, hz.2⟩

/-- Each fiber of the radius and orbit-value map is a single circle orbit. -/
theorem seamSevenCableOrbit_eq (p q : ℂ × ℂ) (hp : p ∈ seamSevenCableBlock)
    (hq : q ∈ seamSevenCableBlock) (hr : ‖p.2‖ = ‖q.2‖)
    (hz : seamSevenOrbitValue p = seamSevenOrbitValue q) :
    ∃ u : Circle, seamSevenRotate u q = p := by
  have hpβpos : 0 < ‖p.2‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hp.1
  have hpβ : p.2 ≠ 0 := norm_pos_iff.mp hpβpos
  have hqβ : q.2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hq.1)
  by_cases hqα : q.1 = 0
  · have hpα : p.1 = 0 := by
      simpa [seamSevenOrbitValue, hqα, hpβ] using hz
    let a := Complex.sqrt (q.2 / p.2)
    have ha : a ^ 2 = q.2 / p.2 := Complex.sq_sqrt _
    have hn : ‖a‖ = 1 := by
      have hh : ‖a‖ ^ 2 = 1 := by
        simpa only [norm_pow, norm_div, ← hr, div_self hpβpos.ne'] using congrArg norm ha
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow 2).symm)
    let u : Circle := ⟨a, mem_sphere_zero_iff_norm.2 hn⟩
    refine ⟨u, Prod.ext (by simp [seamSevenRotate, hqα, hpα]) ?_⟩
    change a⁻¹ ^ 2 * q.2 = p.2
    rw [inv_pow, ha, inv_div]
    exact div_mul_cancel₀ _ hqβ
  · have hpα : p.1 ≠ 0 := by
      intro h
      simp [seamSevenOrbitValue, h, hqα, hqβ] at hz
    have hn : ‖p.1‖ = ‖q.1‖ := by
      have hh := congrArg norm hz
      simp only [seamSevenOrbitValue, norm_mul, norm_pow, hr] at hh
      have hsq := mul_right_cancel₀ (norm_pos_iff.mpr hqβ).ne' hh
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let u : Circle := ⟨p.1 / q.1, mem_sphere_zero_iff_norm.2 (by simp [hn, hqα])⟩
    refine ⟨u, Prod.ext (div_mul_cancel₀ _ hqα) ?_⟩
    change (p.1 / q.1)⁻¹ ^ 2 * q.2 = p.2
    rw [inv_div, div_pow]
    field_simp [hpα]
    simpa [seamSevenOrbitValue, mul_comm] using hz.symm

end ExoticS4.KnotBar

/-
The exceptional solid-torus matching diffeomorphism and core bar for cable bar 67.
-/
import ExoticS4.Paper.Manifold.SeamSixSections
import ExoticS4.Paper.Manifold.SeamSevenSections
import ExoticS4.Paper.Manifold.BarFourModel

/-!
# The exceptional core match of cable bar 67

Paper X l.619–623 and l.640–648 construct bar `67` as the product of a cable seam with an
interval:
* it reverses the regular fiber (`ε = -1`: `x₆ ↦ -x₇`) and preserves the orientation of the
  orbit surface before cone filling;
* at the exceptional legs `6 : 10 ~ 7 : 11` (`k = 1`, `ε = -1`), equation (2.2) sends
  `x₁₀ ↦ -(x₇ - x₁₁) = x₁₁ - x₇` and `2x₁₀ - x₆ ↦ 2x₁₁ - x₇`, so the torus match extends
  across the removed solid tori and contributes no exposed boundary strip to Table 2.

This file constructs the explicit global smooth diffeomorphism
`cableCoreDiffeo : seamSixCoreBlock ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ fillBlock`
between the actual exceptional solid-torus collar `seamSixCoreBlock` of seam 6
(`SeamSixSections`) and the actual corner-filling solid torus `fillBlock` of seam 7
(`Corner`, `SeamSevenSections`), proves that it is smooth across both order-two cores
(`z = 0` and `α = 0`), proves the pointwise equivariance laws for `x₆ ↦ -x₇`,
`x₁₀ ↦ x₁₁ - x₇`, and `2x₁₀ - x₆ ↦ 2x₁₁ - x₇`, proves positive-real scaling of the
orbit coordinate `z² / w ↦ α² β`, and proves disjointness of the two core collars in `OSpace`.
-/

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

attribute [local instance] finrank_real_complex_fact'

/-- Ambient forward formula carrying `(z, w) ∈ seamSixCoreBlock` to `(α, β) ∈ fillBlock`:
`α = (1/2) z (√‖w‖ / w)`, `β = ((2 - 6‖w‖) / ‖w‖) w`. Since `w ≠ 0` everywhere on
`seamSixCoreBlock`, this is smooth across the order-two core `z = 0`. -/
noncomputable def cableCoreMap (q : ℂ × ℂ) : ℂ × ℂ :=
  ((((1 / 2 : ℝ) * Real.sqrt ‖q.2‖ : ℝ) : ℂ) * q.1 / q.2,
    (((2 - 6 * ‖q.2‖) / ‖q.2‖ : ℝ) : ℂ) * q.2)

/-- Ambient inverse formula carrying `(α, β) ∈ fillBlock` back to `(z, w) ∈ seamSixCoreBlock`:
`r_w = (2 - ‖β‖) / 6`, `w = (r_w / ‖β‖) β`, `z = 2 √r_w α (β / ‖β‖)`. Since `1/2 < ‖β‖ < 2`
on `fillBlock`, `β ≠ 0` everywhere and this is smooth across the order-two core `α = 0`. -/
noncomputable def cableCoreInv (p : ℂ × ℂ) : ℂ × ℂ :=
  (((2 * Real.sqrt ((2 - ‖p.2‖) / 6) / ‖p.2‖ : ℝ) : ℂ) * p.1 * p.2,
    ((((2 - ‖p.2‖) / 6) / ‖p.2‖ : ℝ) : ℂ) * p.2)

/-- `cableCoreMap` carries `seamSixCoreBlock` into `fillSet`. -/
theorem cableCoreMap_mem {q : ℂ × ℂ} (hq : q ∈ seamSixCoreBlock) :
    cableCoreMap q ∈ fillSet := by
  have hw0 : 0 < ‖q.2‖ := by simpa only [sub_zero] using hq.1.1
  have hw4 : ‖q.2‖ < 1 / 4 := by simpa only [sub_zero] using hq.1.2
  have hz : ‖q.1‖ ^ 2 < (1 / 4 : ℝ) * ‖q.2‖ := hq.2
  have hsqrt_pos : 0 < Real.sqrt ‖q.2‖ := Real.sqrt_pos.mpr hw0
  have hrb_pos : 0 < 2 - 6 * ‖q.2‖ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [cableCoreMap]
    rw [norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) hsqrt_pos.le)]
    rw [div_lt_iff₀ hw0]
    have hz_lt : ‖q.1‖ < (1 / 2 : ℝ) * Real.sqrt ‖q.2‖ := by
      have hsq : ‖q.1‖ ^ 2 < ((1 / 2 : ℝ) * Real.sqrt ‖q.2‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw0.le]
        linarith
      nlinarith [norm_nonneg q.1, hsqrt_pos]
    calc (1 / 2 : ℝ) * Real.sqrt ‖q.2‖ * ‖q.1‖
        < (1 / 2 : ℝ) * Real.sqrt ‖q.2‖ * ((1 / 2 : ℝ) * Real.sqrt ‖q.2‖) :=
          mul_lt_mul_of_pos_left hz_lt (by positivity)
      _ = (1 / 4 : ℝ) * ‖q.2‖ := by
          ring_nf
          rw [Real.sq_sqrt hw0.le]
  · dsimp only [cableCoreMap]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrb_pos.le hw0.le),
      div_mul_cancel₀ _ hw0.ne']
    linarith
  · dsimp only [cableCoreMap]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrb_pos.le hw0.le),
      div_mul_cancel₀ _ hw0.ne']
    linarith

/-- `cableCoreInv` carries `fillSet` back into `seamSixCoreBlock`. -/
theorem cableCoreInv_mem {p : ℂ × ℂ} (hp : p ∈ fillSet) :
    cableCoreInv p ∈ seamSixCoreBlock := by
  obtain ⟨hα, hβ1, hβ2⟩ := hp
  have hβ0 : 0 < ‖p.2‖ := lt_trans (by norm_num) hβ1
  set rw := (2 - ‖p.2‖) / 6
  have hrw0 : 0 < rw := by dsimp [rw]; linarith
  have hrw4 : rw < 1 / 4 := by dsimp [rw]; linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt rw := Real.sqrt_nonneg rw
  have hw_norm : ‖((((2 - ‖p.2‖) / 6) / ‖p.2‖ : ℝ) : ℂ) * p.2‖ = rw := by
    change ‖((rw / ‖p.2‖ : ℝ) : ℂ) * p.2‖ = rw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrw0.le hβ0.le),
      div_mul_cancel₀ _ hβ0.ne']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [cableCoreInv]
    rw [sub_zero, hw_norm]
    exact hrw0
  · dsimp only [cableCoreInv]
    rw [sub_zero, hw_norm]
    exact hrw4
  · dsimp only [cableCoreInv]
    rw [hw_norm, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg zero_le_two hsqrt_nonneg) hβ0.le),
      mul_right_comm, div_mul_cancel₀ _ hβ0.ne']
    change (2 * Real.sqrt rw * ‖p.1‖) ^ 2 < (1 / 4 : ℝ) * rw
    calc (2 * Real.sqrt rw * ‖p.1‖) ^ 2
        = 4 * rw * ‖p.1‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrw0.le]
          ring
      _ < 4 * rw * (1 / 4 : ℝ) ^ 2 := by
          have hα2 : ‖p.1‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
            (sq_lt_sq₀ (norm_nonneg p.1) (by norm_num)).mpr hα
          nlinarith
      _ = (1 / 4 : ℝ) * rw := by ring

/-- `cableCoreInv` is a left inverse to `cableCoreMap` on `seamSixCoreBlock`. -/
theorem cableCoreInv_map {q : ℂ × ℂ} (hq : q ∈ seamSixCoreBlock) :
    cableCoreInv (cableCoreMap q) = q := by
  have hw0 : 0 < ‖q.2‖ := by simpa only [sub_zero] using hq.1.1
  have hw4 : ‖q.2‖ < 1 / 4 := by simpa only [sub_zero] using hq.1.2
  have hw_ne : q.2 ≠ 0 := norm_pos_iff.mp hw0
  have hrb_pos : 0 < 2 - 6 * ‖q.2‖ := by linarith
  have hβ_norm : ‖(cableCoreMap q).2‖ = 2 - 6 * ‖q.2‖ := by
    dsimp only [cableCoreMap]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrb_pos.le hw0.le),
      div_mul_cancel₀ _ hw0.ne']
  have hrw : (2 - ‖(cableCoreMap q).2‖) / 6 = ‖q.2‖ := by
    rw [hβ_norm]; ring
  ext
  · dsimp only [cableCoreInv]
    rw [hrw, hβ_norm]
    dsimp only [cableCoreMap]
    have hsc : (2 * Real.sqrt ‖q.2‖ / (2 - 6 * ‖q.2‖)) *
        ((1 / 2 : ℝ) * Real.sqrt ‖q.2‖) * ((2 - 6 * ‖q.2‖) / ‖q.2‖) = 1 := by
      have hsq : Real.sqrt ‖q.2‖ * Real.sqrt ‖q.2‖ = ‖q.2‖ := Real.mul_self_sqrt hw0.le
      field_simp [hw0.ne', hrb_pos.ne']
      nlinarith [hsq]
    calc ((2 * Real.sqrt ‖q.2‖ / (2 - 6 * ‖q.2‖) : ℝ) : ℂ) *
          ((((1 / 2 : ℝ) * Real.sqrt ‖q.2‖ : ℝ) : ℂ) * q.1 / q.2) *
          ((((2 - 6 * ‖q.2‖) / ‖q.2‖ : ℝ) : ℂ) * q.2)
        = (((2 * Real.sqrt ‖q.2‖ / (2 - 6 * ‖q.2‖)) *
            ((1 / 2 : ℝ) * Real.sqrt ‖q.2‖) * ((2 - 6 * ‖q.2‖) / ‖q.2‖) : ℝ) : ℂ) *
            (q.1 / q.2 * q.2) := by push_cast; ring
      _ = q.1 := by rw [hsc, Complex.ofReal_one, one_mul, div_mul_cancel₀ _ hw_ne]
  · dsimp only [cableCoreInv]
    rw [hrw, hβ_norm]
    dsimp only [cableCoreMap]
    have hsc : (‖q.2‖ / (2 - 6 * ‖q.2‖)) * ((2 - 6 * ‖q.2‖) / ‖q.2‖) = 1 := by
      field_simp [hw0.ne', hrb_pos.ne']
      exact div_self (by linarith)
    calc ((‖q.2‖ / (2 - 6 * ‖q.2‖) : ℝ) : ℂ) *
          ((((2 - 6 * ‖q.2‖) / ‖q.2‖ : ℝ) : ℂ) * q.2)
        = (((‖q.2‖ / (2 - 6 * ‖q.2‖)) * ((2 - 6 * ‖q.2‖) / ‖q.2‖) : ℝ) : ℂ) * q.2 := by
          push_cast; ring
      _ = q.2 := by rw [hsc, Complex.ofReal_one, one_mul]

/-- `cableCoreMap` is a right inverse to `cableCoreInv` on `fillSet`. -/
theorem cableCoreMap_inv {p : ℂ × ℂ} (hp : p ∈ fillSet) :
    cableCoreMap (cableCoreInv p) = p := by
  obtain ⟨_, hβ1, hβ2⟩ := hp
  have hβ0 : 0 < ‖p.2‖ := lt_trans (by norm_num) hβ1
  have hβ_ne : p.2 ≠ 0 := norm_pos_iff.mp hβ0
  set rw := (2 - ‖p.2‖) / 6
  have hrw0 : 0 < rw := by dsimp [rw]; linarith
  have hw_norm : ‖(cableCoreInv p).2‖ = rw := by
    dsimp only [cableCoreInv]
    change ‖((rw / ‖p.2‖ : ℝ) : ℂ) * p.2‖ = rw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrw0.le hβ0.le),
      div_mul_cancel₀ _ hβ0.ne']
  have hrb : 2 - 6 * rw = ‖p.2‖ := by dsimp [rw]; ring
  have hw_ne : (cableCoreInv p).2 ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hrw0)
  ext
  · dsimp only [cableCoreMap]
    rw [hw_norm]
    dsimp only [cableCoreInv]
    change (((1 / 2 : ℝ) * Real.sqrt rw : ℝ) : ℂ) *
        (((2 * Real.sqrt rw / ‖p.2‖ : ℝ) : ℂ) * p.1 * p.2) /
        (((rw / ‖p.2‖ : ℝ) : ℂ) * p.2) = p.1
    have hsc : ((1 / 2 : ℝ) * Real.sqrt rw) * (2 * Real.sqrt rw / ‖p.2‖) = rw / ‖p.2‖ := by
      have hsq : Real.sqrt rw * Real.sqrt rw = rw := Real.mul_self_sqrt hrw0.le
      field_simp [hβ0.ne']
      nlinarith [hsq]
    have hnum : (((1 / 2 : ℝ) * Real.sqrt rw : ℝ) : ℂ) *
        (((2 * Real.sqrt rw / ‖p.2‖ : ℝ) : ℂ) * p.1 * p.2) =
        p.1 * (((rw / ‖p.2‖ : ℝ) : ℂ) * p.2) := by
      calc (((1 / 2 : ℝ) * Real.sqrt rw : ℝ) : ℂ) *
            (((2 * Real.sqrt rw / ‖p.2‖ : ℝ) : ℂ) * p.1 * p.2)
          = ((((1 / 2 : ℝ) * Real.sqrt rw) * (2 * Real.sqrt rw / ‖p.2‖) : ℝ) : ℂ) *
              p.1 * p.2 := by push_cast; ring
        _ = p.1 * (((rw / ‖p.2‖ : ℝ) : ℂ) * p.2) := by rw [hsc]; ring
    rw [hnum, mul_div_cancel_right₀ _ (by simpa only [cableCoreInv] using hw_ne)]
  · dsimp only [cableCoreMap]
    rw [hw_norm, hrb]
    dsimp only [cableCoreInv]
    change ((‖p.2‖ / rw : ℝ) : ℂ) * (((rw / ‖p.2‖ : ℝ) : ℂ) * p.2) = p.2
    have hsc : (‖p.2‖ / rw) * (rw / ‖p.2‖) = 1 := by
      field_simp [hrw0.ne', hβ0.ne']
    calc ((‖p.2‖ / rw : ℝ) : ℂ) * (((rw / ‖p.2‖ : ℝ) : ℂ) * p.2)
        = (((‖p.2‖ / rw) * (rw / ‖p.2‖) : ℝ) : ℂ) * p.2 := by push_cast; ring
      _ = p.2 := by rw [hsc, Complex.ofReal_one, one_mul]

/-- `cableCoreMap` is `C^∞` smooth on `{q | q.2 ≠ 0}` (including across `q.1 = 0`). -/
theorem contDiffOn_cableCoreMap : ContDiffOn ℝ ∞ cableCoreMap {q : ℂ × ℂ | q.2 ≠ 0} := by
  intro q hq
  have hq2 : q.2 ≠ 0 := hq
  have hn0 : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq2
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ ‖p.2‖) q :=
    (contDiff_snd.contDiffAt.norm ℝ hq2)
  have hsqrt : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ Real.sqrt ‖p.2‖) q :=
    (Real.contDiffAt_sqrt hn0).comp q hn
  have hc1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ (((1 / 2 : ℝ) * Real.sqrt ‖p.2‖ : ℝ) : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q (contDiffAt_const.mul hsqrt)
  have hf1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦
      (((1 / 2 : ℝ) * Real.sqrt ‖p.2‖ : ℝ) : ℂ) * p.1 / p.2) q := by
    have hinv : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ p.2⁻¹) q :=
      ((Complex.conjCLE.contDiff.contDiffAt.comp q contDiff_snd.contDiffAt).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp q
          ((contDiffAt_const (c := (1 : ℝ))).div (hn.pow 2)
            (pow_ne_zero 2 hn0)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.comp_apply, Pi.div_apply]
          rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.conjCLE_apply,
            Complex.ofRealCLM_apply, one_div])
    exact ((hc1.mul contDiff_fst.contDiffAt).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  have hf2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦
      (((2 - 6 * ‖p.2‖) / ‖p.2‖ : ℝ) : ℂ) * p.2) q := by
    have hr : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ (2 - 6 * ‖p.2‖) / ‖p.2‖) q :=
      (contDiffAt_const.sub (contDiffAt_const.mul hn)).div hn hn0
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q hr).mul contDiff_snd.contDiffAt
  exact (hf1.prodMk hf2).contDiffWithinAt

/-- `cableCoreInv` is `C^∞` smooth on `{p | p.2 ≠ 0 ∧ ‖p.2‖ < 2}` (including across `p.1 = 0`). -/
theorem contDiffOn_cableCoreInv :
    ContDiffOn ℝ ∞ cableCoreInv {p : ℂ × ℂ | p.2 ≠ 0 ∧ ‖p.2‖ < 2} := by
  intro p hp
  have hp2 : p.2 ≠ 0 := hp.1
  have hn0 : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp2
  have hrw0 : (2 - ‖p.2‖) / 6 ≠ 0 := by linarith [hp.2]
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦ ‖x.2‖) p :=
    contDiff_snd.contDiffAt.norm ℝ hp2
  have hrw : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦ (2 - ‖x.2‖) / 6) p :=
    (contDiffAt_const.sub hn).div_const 6
  have hsqrt : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦ Real.sqrt ((2 - ‖x.2‖) / 6)) p :=
    (Real.contDiffAt_sqrt hrw0).comp p hrw
  have hc1 : ContDiffAt ℝ ∞
      (fun x : ℂ × ℂ ↦ ((2 * Real.sqrt ((2 - ‖x.2‖) / 6) / ‖x.2‖ : ℝ) : ℂ)) p := by
    have hr : ContDiffAt ℝ ∞
        (fun x : ℂ × ℂ ↦ 2 * Real.sqrt ((2 - ‖x.2‖) / 6) / ‖x.2‖) p :=
      (contDiffAt_const.mul hsqrt).div hn hn0
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hr
  have hf1 : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦
      ((2 * Real.sqrt ((2 - ‖x.2‖) / 6) / ‖x.2‖ : ℝ) : ℂ) * x.1 * x.2) p :=
    (hc1.mul contDiff_fst.contDiffAt).mul contDiff_snd.contDiffAt
  have hf2 : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦
      (((2 - ‖x.2‖) / 6 / ‖x.2‖ : ℝ) : ℂ) * x.2) p := by
    have hr : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦ (2 - ‖x.2‖) / 6 / ‖x.2‖) p :=
      hrw.div hn hn0
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hr).mul contDiff_snd.contDiffAt
  exact (hf1.prodMk hf2).contDiffWithinAt

/-- **Smooth solid-torus matching diffeomorphism** between the exceptional core block of seam 6
and the corner-filling block of seam 7 (X l.619–623, 646–648). -/
noncomputable def cableCoreDiffeo :
    seamSixCoreBlock ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ fillBlock where
  toFun q := ⟨cableCoreMap q, cableCoreMap_mem q.property⟩
  invFun p := ⟨cableCoreInv p, cableCoreInv_mem p.property⟩
  left_inv q := Subtype.ext (cableCoreInv_map q.property)
  right_inv p := Subtype.ext (cableCoreMap_inv p.property)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff fillBlock _).mp
      (contDiffOn_cableCoreMap.contMDiffOn.comp_contMDiff contMDiff_subtypeVal
        fun q ↦ (baseEndAnnulus_zero_avoids q.property.1).1)
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff seamSixCoreBlock _).mp
      (contDiffOn_cableCoreInv.contMDiffOn.comp_contMDiff contMDiff_subtypeVal
        fun p ↦ ⟨fillBlock_beta_ne_zero p, p.property.2.2⟩)

@[simp] theorem coe_cableCoreDiffeo (q : seamSixCoreBlock) :
    (cableCoreDiffeo q : ℂ × ℂ) = cableCoreMap q := rfl

@[simp] theorem coe_cableCoreDiffeo_symm (p : fillBlock) :
    (cableCoreDiffeo.symm p : ℂ × ℂ) = cableCoreInv p := rfl

/-- `cableCoreDiffeo` sends the order-two core `z = 0` of seam 6 to the order-two core `α = 0`
of seam 7. -/
theorem cableCoreDiffeo_core (w : ℂ) (hw : w ∈ baseEndAnnulus 0) :
    ((cableCoreDiffeo (seamSixCorePoint w hw) : fillBlock) : ℂ × ℂ).1 = 0 := by
  rw [coe_cableCoreDiffeo]
  simp [cableCoreMap, seamSixCorePoint]

/-- **General torus-slope equivariance** of `cableCoreDiffeo`: a slope `(a, b)` on seam 6 maps
to the slope `(a - b, b)` on seam 7. -/
theorem cableCoreDiffeo_slope (a b : ℤ) (u : Circle) (q : seamSixCoreBlock) :
    cableCoreDiffeo (seamSixSlopePoint a b u q) =
      cornerSlopePoint (a - b) b u (cableCoreDiffeo q) := by
  apply Subtype.ext
  have hw0 : (q : ℂ × ℂ).2 ≠ 0 := (baseEndAnnulus_zero_avoids q.property.1).1
  have hu0 : (u : ℂ) ≠ 0 := u.coe_ne_zero
  have hub_norm : ‖(u : ℂ) ^ b * (q : ℂ × ℂ).2‖ = ‖(q : ℂ × ℂ).2‖ := by
    rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  ext
  · rw [coe_cableCoreDiffeo]
    dsimp only [cornerSlopePoint, cornerSlope]
    rw [coe_cableCoreDiffeo]
    dsimp only [cableCoreMap, seamSixSlopePoint, seamSixSlope]
    rw [hub_norm, zpow_sub₀ hu0]
    field_simp [hw0, zpow_ne_zero b hu0]
  · rw [coe_cableCoreDiffeo]
    dsimp only [cornerSlopePoint, cornerSlope]
    rw [coe_cableCoreDiffeo]
    dsimp only [cableCoreMap, seamSixSlopePoint, seamSixSlope]
    rw [hub_norm]
    ring

/-- **Regular-fiber reversal (`x₆ ↦ -x₇`, X l.620)**: `(1, 2)` on seam 6 maps to `(-1, 2) = -x₇`
on seam 7. -/
theorem cableCoreDiffeo_regular (u : Circle) (q : seamSixCoreBlock) :
    cableCoreDiffeo (seamSixCoreRotate u q) = seamSevenFillRotate u⁻¹ (cableCoreDiffeo q) := by
  have h := cableCoreDiffeo_slope 1 2 u q
  rw [show (1 : ℤ) - 2 = -1 by norm_num] at h
  exact h.trans (Subtype.ext (by simp [cornerSlopePoint, cornerSlope, seamSevenFillRotate,
    seamSevenRotate]))

/-- **Exceptional section match (`x₁₀ ↦ x₁₁ - x₇`, `k = 1`, `ε = -1`, X l.621–622, 646–647)**:
section `10` (`(1, 1)`) maps to `(0, 1) = (1, -1) - (1, -2) = x₁₁ - x₇`. -/
theorem cableCoreDiffeo_sectionTen (u : Circle) (q : seamSixCoreBlock) :
    cableCoreDiffeo (seamSixSlopePoint 1 1 u q) = cornerSlopePoint 0 1 u (cableCoreDiffeo q) := by
  simpa using cableCoreDiffeo_slope 1 1 u q

/-- **Solid-torus meridian preservation (`2x₁₀ - x₆ ↦ 2x₁₁ - x₇`, X l.646–647)**:
the meridian `(1, 0)` of seam 6 maps to the meridian `(1, 0)` of seam 7. -/
theorem cableCoreDiffeo_meridian (u : Circle) (q : seamSixCoreBlock) :
    cableCoreDiffeo (seamSixSlopePoint 1 0 u q) = cornerSlopePoint 1 0 u (cableCoreDiffeo q) := by
  simpa using cableCoreDiffeo_slope 1 0 u q

/-- **Orbit orientation preservation (X l.620–621)**: `cornerOrbit (cableCoreDiffeo q)` is a
positive real multiple `(1/4) (2 - 6‖w‖)` of `seamSixOrbit q`. -/
theorem cableCoreDiffeo_orbit (q : seamSixCoreBlock) :
    cornerOrbit (cableCoreDiffeo q) =
      (((1 / 4 : ℝ) * (2 - 6 * ‖(q : ℂ × ℂ).2‖) : ℝ) : ℂ) *
        seamSixOrbit q := by
  rw [coe_cableCoreDiffeo]
  have hw0 : 0 < ‖(q : ℂ × ℂ).2‖ := by simpa only [sub_zero] using q.property.1.1
  have hw_ne : (q : ℂ × ℂ).2 ≠ 0 := norm_pos_iff.mp hw0
  have hsc : ((1 / 2 : ℝ) * Real.sqrt ‖(q : ℂ × ℂ).2‖) ^ 2 *
      ((2 - 6 * ‖(q : ℂ × ℂ).2‖) / ‖(q : ℂ × ℂ).2‖) =
      (1 / 4 : ℝ) * (2 - 6 * ‖(q : ℂ × ℂ).2‖) := by
    rw [mul_pow, Real.sq_sqrt hw0.le]
    field_simp [hw0.ne']
    ring
  dsimp only [cornerOrbit, seamSixOrbit, cableCoreMap]
  calc ((((1 / 2 : ℝ) * Real.sqrt ‖(q : ℂ × ℂ).2‖ : ℝ) : ℂ) * (q : ℂ × ℂ).1 / (q : ℂ × ℂ).2) ^ 2 *
        ((((2 - 6 * ‖(q : ℂ × ℂ).2‖) / ‖(q : ℂ × ℂ).2‖ : ℝ) : ℂ) * (q : ℂ × ℂ).2)
      = ((((1 / 2 : ℝ) * Real.sqrt ‖(q : ℂ × ℂ).2‖) ^ 2 *
          ((2 - 6 * ‖(q : ℂ × ℂ).2‖) / ‖(q : ℂ × ℂ).2‖) : ℝ) : ℂ) *
          ((q : ℂ × ℂ).1 ^ 2 / (q : ℂ × ℂ).2 ^ 2 * (q : ℂ × ℂ).2) := by
        push_cast; ring
    _ = (((1 / 4 : ℝ) * (2 - 6 * ‖(q : ℂ × ℂ).2‖) : ℝ) : ℂ) *
          ((q : ℂ × ℂ).1 ^ 2 / (q : ℂ × ℂ).2) := by
        rw [hsc]
        congr 1
        field_simp [hw_ne]

/-- The two exceptional-core regions of seam 6 and seam 7 are completely disjoint in `OSpace`. -/
theorem disjoint_seamSixCore_fillBlock :
    Disjoint (range seamSixCoreInO) (range (OpenGlue.inr fillGlue)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨q₆, rfl⟩ ⟨q₇, h7⟩
  have h7' : OpenGlue.inl fillGlue (seamSixBundleChart.symm q₆) = OpenGlue.inr fillGlue q₇ :=
    h7.symm
  obtain ⟨hs, heq⟩ := OpenGlue.inl_eq_inr_iff.mp h7'
  have hα : (q₇ : ℂ × ℂ).1 ≠ 0 := (fillGlue_target_iff q₇).mp (heq ▸ fillGlue.map_source hs)
  have hsymm : fillGlue.symm q₇ = seamSixBundleChart.symm q₆ := by
    rw [← heq, fillGlue.left_inv hs]
  have h7_in_C : (fillInv q₇).2 ∈ baseEndAnnulus 1 := fillInv_mem_C q₇ hα
  have h6_in_B : (q₆ : ℂ × ℂ).2 ∈ baseEndAnnulus 0 := q₆.property.1
  have hproj : BundleSpace.proj (seamSixBundleChart.symm q₆) = (q₆ : ℂ × ℂ).2 := by
    rcases (Set.ext_iff.mp baseA_union_baseB (q₆ : ℂ × ℂ).2).mpr
      (baseEndAnnulus_zero_avoids h6_in_B) with hb | hb
    · have ht : (q₆ : ℂ × ℂ) ∈ seamSixBlockAChart.target :=
        (seamSixBlockAChart_target q₆).mpr ⟨seamSixCoreBlock_subset q₆.property, hb⟩
      have hl : seamSixBundleChart.symm q₆ = OpenGlue.inl bundleGlue (seamSixBlockAChart.symm q₆) :=
        OpenGlue.partialHomeomorph_symm_left seamSixBlockAChart seamSixBlockBChart
          seamSix_agree seamSix_inj ht
      rw [hl]
      exact (congrArg Prod.snd (seamSixBlockAChart_apply _)).symm.trans
        (congrArg Prod.snd (seamSixBlockAChart.right_inv ht))
    · have ht : (q₆ : ℂ × ℂ) ∈ seamSixBlockBChart.target :=
        (seamSixBlockBChart_target q₆).mpr ⟨seamSixCoreBlock_subset q₆.property, hb⟩
      have hr' : seamSixBundleChart.symm q₆ =
          OpenGlue.inr bundleGlue (seamSixBlockBChart.symm q₆) :=
        OpenGlue.partialHomeomorph_symm_right seamSixBlockAChart seamSixBlockBChart
          seamSix_agree seamSix_inj ht
      rw [hr']
      exact (congrArg Prod.snd (seamSixBlockBChart_apply _)).symm.trans
        (congrArg Prod.snd (seamSixBlockBChart.right_inv ht))
  have hproj7 : BundleSpace.proj (fillGlue.symm q₇) = (fillInv q₇).2 := by
    rw [fillGlue_symm_eq_seamSeven q₇ hα]
    rcases (Set.ext_iff.mp baseA_union_baseB (fillInv q₇).2).mpr
      (baseEndAnnulus_one_avoids h7_in_C) with hb | hb
    · rw [stationaryRegionChart_symm_of_mem_baseA seamSevenRegion seamSevenRegion_fixed
        (fillInv q₇) (fillInv_notMem_punctures q₇ hα) hb (fillInv_mem_seamSevenRegion q₇ hα)]
      rfl
    · rw [stationaryRegionChart_symm_of_mem_baseB seamSevenRegion seamSevenRegion_fixed
        (fillInv q₇) (fillInv_notMem_punctures q₇ hα) hb (fillInv_mem_seamSevenRegion q₇ hα)]
      rfl
  have hw_eq : (fillInv q₇).2 = (q₆ : ℂ × ℂ).2 := hproj7.symm.trans ((congrArg _ hsymm).trans hproj)
  linarith [baseEndAnnulus_zero_re h6_in_B, baseEndAnnulus_one_re (hw_eq ▸ h7_in_C)]

end ExoticS4.KnotBar

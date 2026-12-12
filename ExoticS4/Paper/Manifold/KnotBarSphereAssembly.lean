/-
Closed four-manifold assembly: torus caps, `KnotBarSphere`, `SphereGroupMarking`,
and `DetectionManifold` from the four-bar exterior and polygon cap attachments.
-/
import ExoticS4.Paper.Detection
import ExoticS4.Paper.Manifold.FourBarEuler
import ExoticS4.Paper.Manifold.FourBarMeridianSubdivision
import ExoticS4.Paper.Manifold.FourBarPolygonWords
import ExoticS4.Paper.Manifold.FourBarSmoothAtlas
import ExoticS4.Paper.Manifold.FourBarStationaryClosure
import ExoticS4.Paper.Manifold.PolygonAttachedExterior
import ExoticS4.Paper.Manifold.PolygonMeridianReading
import ExoticS4.Paper.Manifold.CapExteriorMeridians
import ExoticS4.Paper.Manifold.SatelliteBarGroups

/-!
# Closed four-manifold assembly (C6)

This file assembles the closed smooth four-manifold of Paper X Section 2
(`X = W ∪ (four caps T² × D²)`, X l.457–462, 692–715, 815–963) into the
downstream detection interfaces `TorusCap`, `KnotBarSphere`,
`SphereGroupMarking`, and `DetectionManifold`:

1. **Smooth radial rescaling & `TorusCap` construction** (`PolygonCap`):
   `radialDiskRescale` rescales `E2` onto the open unit disk `PolygonCap.disk`
   by `x ↦ x / √(3 + ‖x‖²)`, sending `{‖x‖ ≤ 1}` onto `{‖z‖ ≤ 1 / 2}`.
   Crossing with `Circle × Circle` yields
   `capRescaleDiffeomorph : ((Circle × Circle) × E2) ≃ₘ⟮𝓣, 𝓡 4⟯ Cap`,
   producing `capOfCollar : Fin 4 → TorusCap (closedAttachedFour ...)` with
   pairwise disjoint full ranges (`capOfCollar_disjoint`) and exact radius-one
   disk image `(capOfCollar j).closedDisk = includeCap C j '' capTruncation (1 / 2)`.

2. **Generic four-cap closure & meridian reading** (`PolygonCapClosureData`):
   For any closed four-cap assembly on a smooth four-manifold exterior `W`,
   transports free fundamental group isomorphisms across
   `PolygonCap.attachedExteriorHomeomorph` to every basepoint of `capExterior`,
   wires `PolygonMeridianReading.attachedFour_simplyConnected` and
   `closedAttachedFour_euler`, and aligns the product-framed cap meridians with
   `SphereGroupMarking.normal_circle` via `map_based_exteriorMeridian`.

3. **Four-bar closed manifold & conditional C6 constructors**:
   `FourBarAttachment.FourBarClosedManifold`, `FourBarAttachment.FourBarClosedSphere`,
   `KnotBarSphere.ofFourBarClosed`, `SphereGroupMarking.ofFourBarClosed` (evaluating
   the product-framed cap meridians via `FourBarPolygonWords.polygonWordValue_freeBasis`),
   and `DetectionManifold.ofFourBarClosed` (given `FourBarClosedSphere` and the closed-manifold
   compatibility data).
-/

set_option autoImplicit false

noncomputable section

open Set Topology Metric
open OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff unitInterval OAI.AlgebraicTopology.VanKampen

/-! ### Part 1: Smooth radial rescaling diffeomorphism & `TorusCap` construction -/

namespace ExoticS4.KnotBar.PolygonCap

/-- Linear isometry identifying `E2 = EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
private def e2ToComplex : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' x := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, pow_two]

private theorem e2ToComplex_apply (x : E2) : e2ToComplex x = ⟨x 0, x 1⟩ := rfl

/-- Normal radius `r > 1` in `E2` corresponding to disk radius `ρ ∈ (1/2, 1)`
under the radial rescaling `x ↦ x / √(3 + ‖x‖²)`. -/
def rescaleRadius (ρ : ℝ) : ℝ :=
  Real.sqrt 3 * ρ / Real.sqrt (1 - ρ ^ 2)

/-- Any annular radius `ρ ∈ (1/2, 1)` maps to a radius strictly greater than `1` in `E2`. -/
theorem one_lt_rescaleRadius {ρ : ℝ} (hlo : 1 / 2 < ρ) (hhi : ρ < 1) :
    1 < rescaleRadius ρ := by
  have hρpos : 0 < ρ := by linarith
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hden
  rw [rescaleRadius, one_lt_div hsqrt]
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 < (Real.sqrt 3 * ρ) ^ 2 := by
    rw [Real.sq_sqrt hden.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  have hnonneg : 0 ≤ Real.sqrt 3 * ρ := mul_nonneg (Real.sqrt_nonneg _) hρpos.le
  nlinarith [sq_nonneg (Real.sqrt (1 - ρ ^ 2) - Real.sqrt 3 * ρ)]

private def radialForward (x : E2) : ℂ :=
  ((Real.sqrt (3 + ‖x‖ ^ 2))⁻¹ : ℝ) • e2ToComplex x

private def radialInverse (z : ℂ) : E2 :=
  (Real.sqrt 3 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) • e2ToComplex.symm z

private theorem radialForward_norm (x : E2) :
    ‖radialForward x‖ = ‖x‖ / Real.sqrt (3 + ‖x‖ ^ 2) := by
  rw [radialForward, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    e2ToComplex.norm_map, div_eq_inv_mul]

private theorem radialForward_mem_disk (x : E2) : radialForward x ∈ (disk : Set ℂ) := by
  change radialForward x ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, radialForward_norm]
  have hpos : 0 < 3 + ‖x‖ ^ 2 := by positivity
  rw [div_lt_one (Real.sqrt_pos.mpr hpos)]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ < Real.sqrt (3 + ‖x‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private theorem radialInverse_radialForward (x : E2) :
    radialInverse (radialForward x) = x := by
  have hpos : 0 < 3 + ‖x‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (3 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm : 1 - ‖radialForward x‖ ^ 2 = 3 / (3 + ‖x‖ ^ 2) := by
    rw [radialForward_norm, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  have hscale : Real.sqrt 3 * (Real.sqrt (1 - ‖radialForward x‖ ^ 2))⁻¹ =
      Real.sqrt (3 + ‖x‖ ^ 2) := by
    rw [hnorm, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), inv_div]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
  rw [radialInverse, hscale, radialForward, map_smul, e2ToComplex.symm_apply_apply, smul_smul,
    mul_inv_cancel₀ hsqrt.ne', one_smul]

private theorem radialForward_radialInverse {z : ℂ} (hz : z ∈ (disk : Set ℂ)) :
    radialForward (radialInverse z) = z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsqrt : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr hden
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm : ‖radialInverse z‖ ^ 2 = 3 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    rw [radialInverse, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h3.le (inv_nonneg.mpr hsqrt.le)),
      e2ToComplex.symm.norm_map, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      inv_pow, Real.sq_sqrt hden.le]
    ring
  have hsum : 3 + ‖radialInverse z‖ ^ 2 = 3 / (1 - ‖z‖ ^ 2) := by
    rw [hnorm]
    field_simp [hden.ne']
    ring
  have hscale : (Real.sqrt (3 + ‖radialInverse z‖ ^ 2))⁻¹ *
      (Real.sqrt 3 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) = 1 := by
    rw [hsum, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h3.ne', hsqrt.ne']
  have h2 : e2ToComplex (radialInverse z) =
      (Real.sqrt 3 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) • z := by
    rw [radialInverse, map_smul, e2ToComplex.apply_symm_apply]
  rw [radialForward, h2, smul_smul, hscale, one_smul]

private theorem contDiff_radialForward : ContDiff ℝ ∞ radialForward := by
  have hsq : ContDiff ℝ ∞ (fun x : E2 ↦ 3 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hne : ∀ x : E2, 3 + ‖x‖ ^ 2 ≠ 0 := fun x ↦ by positivity
  have hsqrt : ContDiff ℝ ∞ (fun x : E2 ↦ Real.sqrt (3 + ‖x‖ ^ 2)) :=
    hsq.sqrt hne
  have hinv : ContDiff ℝ ∞ (fun x : E2 ↦ (Real.sqrt (3 + ‖x‖ ^ 2))⁻¹) :=
    hsqrt.inv fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  exact hinv.smul e2ToComplex.toContinuousLinearEquiv.contDiff

private theorem contDiffAt_radialInverse {z : ℂ} (hz : z ∈ (disk : Set ℂ)) :
    ContDiffAt ℝ ∞ radialInverse z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) z :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.sqrt (1 - ‖w‖ ^ 2)) z :=
    hsq.sqrt hden.ne'
  have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) z :=
    hsqrt.inv (Real.sqrt_pos.mpr hden).ne'
  exact (contDiffAt_const.mul hinv).smul
    e2ToComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt

/-- Smooth radial rescaling diffeomorphism from `E2` onto the open unit disk `PolygonCap.disk`,
given by `x ↦ x / √(3 + ‖x‖²)`. It maps the closed unit disk `{‖x‖ ≤ 1}` onto `{‖z‖ ≤ 1 / 2}`. -/
def radialDiskRescale : E2 ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ disk where
  toFun x := ⟨radialForward x, radialForward_mem_disk x⟩
  invFun z := radialInverse z.val
  left_inv x := radialInverse_radialForward x
  right_inv z := Subtype.ext (radialForward_radialInverse z.property)
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff disk _).mp contDiff_radialForward.contMDiff
  contMDiff_invFun := fun z ↦
    (contDiffAt_radialInverse z.property).contMDiffAt.comp z
      (contMDiff_subtypeVal (U := disk) z)

theorem radialDiskRescale_apply_val (x : E2) :
    (radialDiskRescale x : ℂ) = ((Real.sqrt (3 + ‖x‖ ^ 2))⁻¹ : ℝ) • e2ToComplex x := rfl

theorem radialDiskRescale_norm_le_half_iff (x : E2) :
    ‖(radialDiskRescale x : ℂ)‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1 := by
  change ‖radialForward x‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1
  rw [radialForward_norm]
  have hpos : 0 < 3 + ‖x‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (3 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [div_le_iff₀ hsqrt]
  constructor
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ (1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) h 2
    rw [mul_pow, Real.sq_sqrt hpos.le] at hsq
    nlinarith [norm_nonneg x]
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ (1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      nlinarith [norm_nonneg x]
    have hnonneg : 0 ≤ 1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2) := by positivity
    nlinarith [sq_nonneg (‖x‖ - 1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2))]

/-- On the circle of radius `rescaleRadius ρ` in `E2`, `radialDiskRescale` reproduces
the positive complex circle of radius `ρ`. -/
theorem radialDiskRescale_circle {ρ : ℝ} (hlo : 1 / 2 < ρ) (hhi : ρ < 1) (t : I) :
    (radialDiskRescale (WithLp.toLp 2 ![rescaleRadius ρ * (Circle.expLoop t : ℂ).re,
        rescaleRadius ρ * (Circle.expLoop t : ℂ).im]) : ℂ) =
      (Circle.expLoop t : ℂ) * (ρ : ℂ) := by
  have hρpos : 0 < ρ := by linarith
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hden
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let r := rescaleRadius ρ
  have hrpos : 0 < r := div_pos (mul_pos h3 hρpos) hsqrt
  let v : E2 := WithLp.toLp 2 ![r * (Circle.expLoop t : ℂ).re, r * (Circle.expLoop t : ℂ).im]
  have hv : e2ToComplex v = (r : ℂ) * (Circle.expLoop t : ℂ) := by
    apply Complex.ext <;> simp [e2ToComplex_apply, v]
  have hvnorm : ‖v‖ = r := by
    rw [← e2ToComplex.norm_map, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      Circle.norm_coe, mul_one]
  have hsum : 3 + ‖v‖ ^ 2 = 3 / (1 - ρ ^ 2) := by
    rw [hvnorm]
    dsimp only [r, rescaleRadius]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hden.le]
    field_simp [hden.ne']
    ring
  rw [radialDiskRescale_apply_val, hv, Complex.real_smul]
  have hcoeff : (Real.sqrt (3 + ‖v‖ ^ 2))⁻¹ * r = ρ := by
    rw [hsum, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp only [r, rescaleRadius]
    field_simp [h3.ne', hsqrt.ne']
  calc (((Real.sqrt (3 + ‖v‖ ^ 2))⁻¹ : ℝ) : ℂ) * ((r : ℂ) * (Circle.expLoop t : ℂ))
      = ((((Real.sqrt (3 + ‖v‖ ^ 2))⁻¹ * r : ℝ) : ℂ)) * (Circle.expLoop t : ℂ) := by
          push_cast; ring
    _ = (ρ : ℂ) * (Circle.expLoop t : ℂ) := by rw [hcoeff]
    _ = (Circle.expLoop t : ℂ) * (ρ : ℂ) := mul_comm _ _

/-- Product diffeomorphism `((Circle × Circle) × E2) ≃ₘ⟮𝓣, nativeModel⟯ Cap`
combining the identity on the torus with `radialDiskRescale` on the normal plane. -/
private def capRescaleNative :
    ((Circle × Circle) × E2) ≃ₘ⟮𝓣, nativeModel⟯ Cap where
  toEquiv := (Equiv.refl (Circle × Circle)).prodCongr radialDiskRescale.toEquiv
  contMDiff_toFun :=
    (contMDiff_id : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (id : Circle × Circle → Circle × Circle)).prodMap radialDiskRescale.contMDiff
  contMDiff_invFun :=
    (contMDiff_id : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (id : Circle × Circle → Circle × Circle)).prodMap radialDiskRescale.symm.contMDiff

/-- Smooth diffeomorphism `((Circle × Circle) × E2) ≃ₘ⟮𝓣, 𝓡 4⟯ PolygonCap.Cap`
transported to the common four-dimensional cap atlas `capChartedSpace`. -/
def capRescaleDiffeomorph :
    letI := capChartedSpace
    ((Circle × Circle) × E2) ≃ₘ⟮𝓣, 𝓡 4⟯ Cap :=
  letI := capChartedSpace
  capRescaleNative.trans capBridge.symm

theorem capRescaleDiffeomorph_apply (p : (Circle × Circle) × E2) :
    letI := capChartedSpace
    capRescaleDiffeomorph p = (p.1, radialDiskRescale p.2) := rfl

/-- The closed unit normal disk `{‖p.2‖ ≤ 1}` maps onto `PolygonCap.capTruncation (1 / 2)`. -/
theorem capRescaleDiffeomorph_closedUnit_image :
    letI := capChartedSpace
    capRescaleDiffeomorph '' {p : (Circle × Circle) × E2 | ‖p.2‖ ≤ 1} =
      capTruncation (1 / 2) := by
  let _ := capChartedSpace
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (radialDiskRescale_norm_le_half_iff p.2).mpr hp
  · intro hq
    refine ⟨capRescaleDiffeomorph.symm q, ?_, capRescaleDiffeomorph.apply_symm_apply q⟩
    have h := (radialDiskRescale_norm_le_half_iff (capRescaleDiffeomorph.symm q).2).mp
    have heq : capRescaleDiffeomorph (capRescaleDiffeomorph.symm q) = q :=
      capRescaleDiffeomorph.apply_symm_apply q
    have h2 : radialDiskRescale (capRescaleDiffeomorph.symm q).2 = q.2 :=
      congrArg Prod.snd heq
    exact h (h2.symm ▸ hq)

private theorem attached_isLocalDiffeomorph_inl {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] (C : Collar W) (h : C.IsSmooth) :
    letI := attachedChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (OpenGlue.inl C.chart) :=
  letI := capChartedSpace
  letI := capIsManifold
  OpenGlue.isLocalDiffeomorph_inl h.1 h.2

private theorem attached_isLocalDiffeomorph_inr {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] (C : Collar W) (h : C.IsSmooth) :
    letI := capChartedSpace
    letI := attachedChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (OpenGlue.inr C.chart) :=
  letI := capChartedSpace
  letI := capIsManifold
  OpenGlue.isLocalDiffeomorph_inr h.1 h.2

/-- Each cap inclusion into the four-cap attachment is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_includeCap {W : Type} [TopologicalSpace W] [Nonempty W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (hsmooth : ∀ j, (C j).IsSmooth) (j : Fin 4) :
    letI := capChartedSpace
    letI := attachedFourChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (includeCap C j) := by
  let _ := capChartedSpace
  let _ := capIsManifold
  let _ := attachedChartedSpace (C 0)
  let _ := attached_isManifold (C 0) (hsmooth 0).1 (hsmooth 0).2
  have h₁ (k : Fin 4) := liftCollar_isSmooth (C 0) (C k) (hsmooth 0) (hsmooth k)
  let _ := attachedChartedSpace (secondCollar C)
  let _ := attached_isManifold (secondCollar C) (h₁ 1).1 (h₁ 1).2
  have h₂ (k : Fin 4) := liftCollar_isSmooth (secondCollar C) (liftCollar (C 0) (C k))
    (h₁ 1) (h₁ k)
  let _ := attachedChartedSpace (thirdCollar C)
  let _ := attached_isManifold (thirdCollar C) (h₂ 2).1 (h₂ 2).2
  have h₃ := liftCollar_isSmooth (thirdCollar C)
    (liftCollar (secondCollar C) (liftCollar (C 0) (C 3))) (h₂ 2) (h₂ 3)
  let _ := attachedChartedSpace (fourthCollar C)
  have hl₁ := attached_isLocalDiffeomorph_inl (secondCollar C) (h₁ 1)
  have hl₂ := attached_isLocalDiffeomorph_inl (thirdCollar C) (h₂ 2)
  have hl₃ := attached_isLocalDiffeomorph_inl (fourthCollar C) h₃
  have hr₀ := attached_isLocalDiffeomorph_inr (C 0) (hsmooth 0)
  have hr₁ := attached_isLocalDiffeomorph_inr (secondCollar C) (h₁ 1)
  have hr₂ := attached_isLocalDiffeomorph_inr (thirdCollar C) (h₂ 2)
  have hr₃ := attached_isLocalDiffeomorph_inr (fourthCollar C) h₃
  fin_cases j
  · intro x
    exact ((hr₀ x).comp (hg := hl₁ _)).comp (hg := (hl₂ _).comp (hg := hl₃ _))
  · intro x
    exact (hr₁ x).comp (hg := (hl₂ _).comp (hg := hl₃ _))
  · intro x
    exact (hr₂ x).comp (hg := hl₃ _)
  · exact hr₃

/-- The exterior inclusion into the four-cap attachment is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_includeExterior {W : Type} [TopologicalSpace W] [Nonempty W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (hsmooth : ∀ j, (C j).IsSmooth) :
    letI := attachedFourChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (includeExterior C) := by
  let _ := capChartedSpace
  let _ := capIsManifold
  let _ := attachedChartedSpace (C 0)
  let _ := attached_isManifold (C 0) (hsmooth 0).1 (hsmooth 0).2
  have h₁ (k : Fin 4) := liftCollar_isSmooth (C 0) (C k) (hsmooth 0) (hsmooth k)
  let _ := attachedChartedSpace (secondCollar C)
  let _ := attached_isManifold (secondCollar C) (h₁ 1).1 (h₁ 1).2
  have h₂ (k : Fin 4) := liftCollar_isSmooth (secondCollar C) (liftCollar (C 0) (C k))
    (h₁ 1) (h₁ k)
  let _ := attachedChartedSpace (thirdCollar C)
  let _ := attached_isManifold (thirdCollar C) (h₂ 2).1 (h₂ 2).2
  have h₃ := liftCollar_isSmooth (thirdCollar C)
    (liftCollar (secondCollar C) (liftCollar (C 0) (C 3))) (h₂ 2) (h₂ 3)
  let _ := attachedChartedSpace (fourthCollar C)
  have hl₀ := attached_isLocalDiffeomorph_inl (C 0) (hsmooth 0)
  have hl₁ := attached_isLocalDiffeomorph_inl (secondCollar C) (h₁ 1)
  have hl₂ := attached_isLocalDiffeomorph_inl (thirdCollar C) (h₂ 2)
  have hl₃ := attached_isLocalDiffeomorph_inl (fourthCollar C) h₃
  intro x
  exact ((hl₀ x).comp (hg := hl₁ _)).comp (hg := (hl₂ _).comp (hg := hl₃ _))

/-- When the four attaching collar sources are pairwise disjoint, the full open cap
images `range (includeCap C i)` and `range (includeCap C j)` are pairwise disjoint. -/
theorem disjoint_range_includeCap {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (includeCap C i)) (range (includeCap C j)) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨p, rfl⟩ ⟨q, hq⟩
  by_cases hp : ‖(p.2 : ℂ)‖ ≤ 1 / 2
  · by_cases hq' : ‖(q.2 : ℂ)‖ ≤ 1 / 2
    · exact Set.disjoint_left.1 (disjoint_innerCaps C i j hij) ⟨p, hp, rfl⟩ ⟨q, hq', hq⟩
    · have hqa : q ∈ annulus := lt_of_not_ge hq'
      have hmem : includeCap C i p ∈ range (includeExterior C) :=
        ⟨(C j).chart.symm q, (includeCap_eq_exterior C j hqa).symm.trans hq⟩
      rw [range_includeExterior_eq_compl] at hmem
      exact hmem (mem_iUnion.mpr ⟨i, p, hp, rfl⟩)
  · have hpa : p ∈ annulus := lt_of_not_ge hp
    by_cases hq' : ‖(q.2 : ℂ)‖ ≤ 1 / 2
    · have hmem : includeCap C j q ∈ range (includeExterior C) :=
        ⟨(C i).chart.symm p, (includeCap_eq_exterior C i hpa).symm.trans hq.symm⟩
      rw [range_includeExterior_eq_compl] at hmem
      exact hmem (mem_iUnion.mpr ⟨j, q, hq', rfl⟩)
    · have hqa : q ∈ annulus := lt_of_not_ge hq'
      have hext : includeExterior C ((C i).chart.symm p) =
          includeExterior C ((C j).chart.symm q) :=
        (includeCap_eq_exterior C i hpa).symm.trans
          (hq.symm.trans (includeCap_eq_exterior C j hqa))
      have hpre := (isOpenEmbedding_includeExterior C).injective hext
      have hsi : (C i).chart.symm p ∈ (C i).chart.source :=
        (C i).chart.map_target ((C i).chart_target.symm ▸ hpa)
      have hsj : (C j).chart.symm q ∈ (C j).chart.source :=
        (C j).chart.map_target ((C j).chart_target.symm ▸ hqa)
      exact Set.disjoint_left.1 (hdis hij) hsi (hpre ▸ hsj)

/-- The four framed `TorusCap` embeddings into the closed four-manifold `closedAttachedFour`,
obtained by composing `includeCap C j` with the smooth radial rescaling `capRescaleDiffeomorph`. -/
def capOfCollar {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (j : Fin 4) :
    TorusCap (closedAttachedFour C K r hr hr' hdis hgraphs hsmooth hK hcover) where
  ι := letI := capChartedSpace; includeCap C j ∘ capRescaleDiffeomorph
  injective :=
    letI := capChartedSpace
    (isOpenEmbedding_includeCap C j).injective.comp capRescaleDiffeomorph.injective
  isLocalDiffeomorph := by
    let _ := capChartedSpace
    let _ := attachedFourChartedSpace C
    have hcap := isLocalDiffeomorph_includeCap C hsmooth j
    have hres := capRescaleDiffeomorph.isLocalDiffeomorph
    intro p
    exact (hres p).comp (hg := hcap _)

theorem capOfCollar_range {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (j : Fin 4) :
    range (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).ι =
      range (includeCap C j) := by
  let _ := capChartedSpace
  change range (includeCap C j ∘ capRescaleDiffeomorph) = range (includeCap C j)
  have hsurj : Function.Surjective (capRescaleDiffeomorph : (Circle × Circle) × E2 → Cap) :=
    capRescaleDiffeomorph.surjective
  rw [range_comp, hsurj.range_eq, image_univ]

/-- The four `capOfCollar` embeddings have pairwise disjoint full ranges. -/
theorem capOfCollar_disjoint {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover i).ι)
      (range (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).ι) := by
  rw [capOfCollar_range, capOfCollar_range]
  exact disjoint_range_includeCap C hdis i j hij

/-- The closed radius-one disk of `capOfCollar j` equals
`includeCap C j '' capTruncation (1 / 2)`. -/
theorem capOfCollar_closedDisk {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (j : Fin 4) :
    (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).closedDisk =
      includeCap C j '' capTruncation (1 / 2) := by
  let _ := capChartedSpace
  change (includeCap C j ∘ capRescaleDiffeomorph) ''
      {p : (Circle × Circle) × E2 | ‖p.2‖ ≤ 1} = _
  rw [image_comp, capRescaleDiffeomorph_closedUnit_image]

/-- The exterior of the four `capOfCollar` closed disks is equal to the complement
of the four half-radius cap truncations. -/
theorem capOfCollar_exterior_eq {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) :
    (⋃ j, (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).closedDisk)ᶜ =
      (⋃ j, includeCap C j '' capTruncation (1 / 2))ᶜ := by
  congr 1
  exact iUnion_congr (capOfCollar_closedDisk C K r hr hr' hdis hgraphs hsmooth hK hcover)

/-- Homeomorphism identifying the exterior `W` with the complement of the four
closed radius-one caps of `capOfCollar`. -/
def capOfCollarExteriorHomeomorph {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) :
    W ≃ₜ ↥(⋃ j, (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).closedDisk)ᶜ :=
  (attachedExteriorHomeomorph C).trans
    (Homeomorph.setCongr
      (capOfCollar_exterior_eq C K r hr hr' hdis hgraphs hsmooth hK hcover).symm)

theorem capOfCollarExteriorHomeomorph_apply_val {W : Type} [TopologicalSpace W] [T2Space W]
    [ConnectedSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (x : W) :
    (capOfCollarExteriorHomeomorph C K r hr hr' hdis hgraphs hsmooth hK hcover x).val =
      includeExterior C x := rfl

/-! ### Part 2: Generic four-cap closure, exterior π₁ transport, & meridian reading -/

/-- A homeomorphism induces an isomorphism of path-order fundamental groups. -/
private def pathGroupHomeomorphEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : PathGroup X x ≃* PathGroup Y (e x) where
  toFun := PathGroup.map e.toContinuousMap x
  invFun := PathGroup.mapOfEq e.symm.toContinuousMap
    (show e.symm.toContinuousMap (e x) = x from e.symm_apply_apply x)
  left_inv a := by
    obtain ⟨γ, rfl⟩ := pathClass_surjective x a
    have h1 : PathGroup.map e.toContinuousMap x (pathClass γ) =
        pathClass (γ.map e.continuous) :=
      PathGroup.map_pathClass e.toContinuousMap γ
    have hgf : e.symm.toContinuousMap (e x) = x := e.symm_apply_apply x
    have h2 : PathGroup.mapOfEq e.symm.toContinuousMap hgf (pathClass (γ.map e.continuous)) =
        pathClass (((γ.map e.continuous).map e.symm.continuous).cast hgf.symm hgf.symm) :=
      PathGroup.mapOfEq_pathClass e.symm.toContinuousMap hgf (γ.map e.continuous)
    exact (congrArg (PathGroup.mapOfEq e.symm.toContinuousMap hgf) h1).trans
      (h2.trans (congrArg pathClass (by
        ext t
        change e.symm (e (γ t)) = γ t
        exact e.symm_apply_apply (γ t))))
  right_inv b := by
    obtain ⟨γ, rfl⟩ := pathClass_surjective (e x) b
    have hgf : e.symm.toContinuousMap (e x) = x := e.symm_apply_apply x
    have h1 : PathGroup.mapOfEq e.symm.toContinuousMap hgf (pathClass γ) =
        pathClass ((γ.map e.symm.continuous).cast hgf.symm hgf.symm) :=
      PathGroup.mapOfEq_pathClass e.symm.toContinuousMap hgf γ
    have h2 := PathGroup.map_pathClass e.toContinuousMap
      ((γ.map e.symm.continuous).cast hgf.symm hgf.symm)
    exact (congrArg (PathGroup.map e.toContinuousMap x) h1).trans
      (h2.trans (congrArg pathClass (by
        ext t
        change e (e.symm (γ t)) = γ t
        exact e.apply_symm_apply (γ t))))
  map_mul' := (PathGroup.map e.toContinuousMap x).map_mul'

private theorem pathGroupHomeomorphEquiv_pathClass {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} (γ : Path x x) :
    pathGroupHomeomorphEquiv e x (pathClass γ) = pathClass (γ.map e.continuous) :=
  PathGroup.map_pathClass e.toContinuousMap γ

/-- For an arbitrary cap point `q ∈ annulus`, construct the positive real point
`(q.1, ‖q.2‖) ∈ annulus` at the same torus coordinate and disk radius. -/
private def realRadiusCapPoint (q : Cap) : Cap :=
  (q.1, ⟨(‖(q.2 : ℂ)‖ : ℂ), by
    change dist ((‖(q.2 : ℂ)‖ : ℂ)) 0 < 1
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mem_ball_zero_iff.mp q.2.property⟩)

private theorem realRadiusCapPoint_mem_annulus {q : Cap} (hq : q ∈ annulus) :
    realRadiusCapPoint q ∈ annulus := by
  change (1 / 2 : ℝ) < ‖((‖(q.2 : ℂ)‖ : ℂ))‖
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact hq

/-- Angular path in `Circle` from `1` to `z / ‖z‖` along `Circle.exp (t * arg z)`. -/
private def unitPhasePath {z : ℂ} (hz : z ≠ 0) :
    Path (1 : Circle) ⟨z / (‖z‖ : ℂ), by
      change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩ where
  toFun t := Circle.exp ((t : ℝ) * Complex.arg z)
  continuous_toFun := Circle.exp.continuous.comp
    (continuous_subtypeVal.mul continuous_const)
  source' := by simp
  target' := Subtype.ext <| by
    rw [Circle.coe_exp, Set.Icc.coe_one, one_mul]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact (eq_div_iff_mul_eq hnorm).mpr (by
      rw [mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I z)

/-- Closure and meridian-reading data for attaching four polygon caps to a smooth
four-manifold exterior `W` (X l.692–715, 815–907). -/
structure PolygonCapClosureData (W : Type) [TopologicalSpace W] [ChartedSpace E4 W]
    (base : W) (circuit : Fin 4 → Loops W base) : Type where
  /-- The four marked polygon cap collars on the exterior `W`. -/
  collar : Fin 4 → Collar W
  /-- Compact truncation of the exterior `W`. -/
  compactCore : Set W
  /-- Uniform cap truncation radius in `[1 / 2, 1)`. -/
  truncRadius : ℝ
  /-- Lower bound `1 / 2 ≤ truncRadius`. -/
  truncLower : 1 / 2 ≤ truncRadius
  /-- Upper bound `truncRadius < 1`. -/
  truncUpper : truncRadius < 1
  /-- Pairwise disjointness of the four polygon collar attaching regions. -/
  collarDisjoint : Pairwise fun i j ↦ Disjoint (collar i).chart.source (collar j).chart.source
  /-- Closedness of the four cap attaching graphs (Hausdorffness). -/
  collarGraphClosed : ∀ j, IsClosed (OpenGlue.graph (collar j).chart)
  /-- Smoothness of the four cap attaching charts. -/
  collarSmooth : ∀ j, (collar j).IsSmooth
  /-- Compactness of the exterior truncation. -/
  compactCoreIsCompact : IsCompact compactCore
  /-- The compact exterior truncation and the four truncated caps cover `W`. -/
  radialCover : ∀ x, x ∈ compactCore ∨
    ∃ j, x ∈ (collar j).chart.source ∧ (collar j).chart x ∈ capTruncation truncRadius
  /-- Reading of the four positive cap meridians onto the four circuit classes. -/
  meridianReading : PolygonMeridianReading collar base circuit

namespace PolygonCapClosureData

variable {W : Type} [TopologicalSpace W] [T2Space W] [PathConnectedSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {base : W} {circuit : Fin 4 → Loops W base}
  (D : PolygonCapClosureData W base circuit)

/-- The closed smooth four-manifold obtained by attaching the four polygon caps to `W`. -/
def closedManifold : ClosedSmooth4 :=
  closedAttachedFour D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover

/-- The four framed `TorusCap` embeddings into `D.closedManifold`. -/
def cap (j : Fin 4) : TorusCap D.closedManifold :=
  capOfCollar D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover j

/-- The four torus caps have pairwise disjoint full ranges. -/
theorem cap_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (D.cap i).ι) (range (D.cap j).ι) :=
  capOfCollar_disjoint D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover i j hij

/-- Each closed radius-one cap disk equals `includeCap D.collar j '' capTruncation (1 / 2)`. -/
theorem cap_closedDisk (j : Fin 4) :
    (D.cap j).closedDisk = includeCap D.collar j '' capTruncation (1 / 2) :=
  capOfCollar_closedDisk D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover j

/-- The exterior of the four `D.cap` closed disks equals the complement of the four
half-radius cap truncations. -/
theorem cap_exterior_eq :
    (⋃ j, (D.cap j).closedDisk)ᶜ =
      (⋃ j, includeCap D.collar j '' capTruncation (1 / 2))ᶜ :=
  capOfCollar_exterior_eq D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover

/-- Homeomorphism identifying `W` with the complement of the four closed radius-one caps. -/
def exteriorHomeomorph : W ≃ₜ ↥(⋃ j, (D.cap j).closedDisk)ᶜ :=
  capOfCollarExteriorHomeomorph D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover

theorem exteriorHomeomorph_apply_val (x : W) :
    (D.exteriorHomeomorph x).val = includeExterior D.collar x := rfl

/-- Transport a `FreeGroup (Fin 4)` isomorphism on `W` across `D.exteriorHomeomorph` to
every basepoint of the cap exterior. -/
theorem exterior_free (E : PathGroup W base ≃* FreeGroup (Fin 4))
    (w : ↥(⋃ j, (D.cap j).closedDisk)ᶜ) :
    Nonempty (FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ w ≃* FreeGroup (Fin 4)) := by
  let _ : PathConnectedSpace ↥(⋃ j, (D.cap j).closedDisk)ᶜ :=
    D.exteriorHomeomorph.surjective.pathConnectedSpace D.exteriorHomeomorph.continuous
  let γ : Path (D.exteriorHomeomorph base) w :=
    PathConnectedSpace.somePath (D.exteriorHomeomorph base) w
  let eBase : FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ w ≃*
      FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ (D.exteriorHomeomorph base) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
  let eHomeo : FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ (D.exteriorHomeomorph base) ≃*
      PathGroup W base :=
    pathGroupEquiv.symm.trans (pathGroupHomeomorphEquiv D.exteriorHomeomorph base).symm
  exact ⟨(eBase.trans eHomeo).trans E⟩

/-- Simple connectivity of `D.closedManifold` when the read circuits normally generate. -/
theorem simplyConnected (hgen : Subgroup.normalClosure (range circuit) = ⊤) :
    SimplyConnectedSpace D.closedManifold :=
  D.meridianReading.attachedFour_simplyConnected hgen

/-- Euler characteristic two for `D.closedManifold` when `W` has Euler characteristic two. -/
theorem euler (hW : HasEulerCharacteristic ℚ W 2) :
    eulerChar4 D.closedManifold = 2 :=
  closedAttachedFour_euler D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover hW

private theorem includeCap_mem_exterior (j : Fin 4) {q : Cap} (hq : q ∈ annulus) :
    includeCap D.collar j q ∈ (⋃ k, (D.cap k).closedDisk)ᶜ := by
  rw [D.cap_exterior_eq, ← range_includeExterior_eq_compl]
  exact ⟨(D.collar j).chart.symm q, (includeCap_eq_exterior D.collar j hq).symm⟩

private def annulusPhasePath (i : Fin 4) (q : Cap) (hq : q ∈ annulus) :
    Path (D.exteriorHomeomorph ((D.collar i).chart.symm (realRadiusCapPoint q)))
      (D.exteriorHomeomorph ((D.collar i).chart.symm q)) :=
  let hz : (q.2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hq)
  let ρ : ℝ := ‖(q.2 : ℂ)‖
  let hρ : ρ < 1 := mem_ball_zero_iff.mp q.2.property
  let γ := unitPhasePath hz
  { toFun := fun s ↦
      ⟨includeCap D.collar i
        (q.1, ⟨(γ.toFun s : ℂ) * (ρ : ℂ), by
          change dist ((γ.toFun s : ℂ) * (ρ : ℂ)) 0 < 1
          rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hρ⟩),
        D.includeCap_mem_exterior i (by
          change (1 / 2 : ℝ) < ‖(γ.toFun s : ℂ) * (ρ : ℂ)‖
          rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hq)⟩
    continuous_toFun := by
      refine ((isOpenEmbedding_includeCap D.collar i).continuous.comp ?_).subtype_mk _
      exact continuous_const.prodMk
        (((continuous_subtypeVal.comp γ.continuous).mul
          continuous_const).subtype_mk _)
    source' := Subtype.ext <| by
      have h1 : (γ.toFun 0 : ℂ) = 1 := congrArg Subtype.val γ.source'
      have hq1 : (q.1, ⟨(γ.toFun 0 : ℂ) * (ρ : ℂ), by
          change dist ((γ.toFun 0 : ℂ) * (ρ : ℂ)) 0 < 1
          rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hρ⟩) = realRadiusCapPoint q :=
        Prod.ext rfl (Subtype.ext (by
          change (γ.toFun 0 : ℂ) * (ρ : ℂ) = (ρ : ℂ)
          rw [h1, one_mul]))
      exact (congrArg (includeCap D.collar i) hq1).trans
        (includeCap_eq_exterior D.collar i (realRadiusCapPoint_mem_annulus hq))
    target' := Subtype.ext <| by
      have h1 : (γ.toFun 1 : ℂ) = (q.2 : ℂ) / (ρ : ℂ) := congrArg Subtype.val γ.target'
      have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hq1 : (q.1, ⟨(γ.toFun 1 : ℂ) * (ρ : ℂ), by
          change dist ((γ.toFun 1 : ℂ) * (ρ : ℂ)) 0 < 1
          rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hρ⟩) = q :=
        Prod.ext rfl (Subtype.ext (by
          change (γ.toFun 1 : ℂ) * (ρ : ℂ) = (q.2 : ℂ)
          rw [h1, div_mul_cancel₀ _ hρne]))
      exact (congrArg (includeCap D.collar i) hq1).trans
        (includeCap_eq_exterior D.collar i hq) }

private def capExteriorMeridian (i : Fin 4) (q : Cap) (hq : q ∈ annulus) :
    Path (D.exteriorHomeomorph ((D.collar i).chart.symm q))
      (D.exteriorHomeomorph ((D.collar i).chart.symm q)) :=
  (attachedMeridian D.collar i q hq).map (Homeomorph.setCongr D.cap_exterior_eq.symm).continuous

private theorem capExteriorMeridian_apply_val (i : Fin 4) (q : Cap) (hq : q ∈ annulus) (t : I) :
    (D.capExteriorMeridian i q hq t).val = includeCap D.collar i (meridian q t) := rfl

private theorem annulusPhasePath_homotopic (i : Fin 4) (q : Cap) (hq : q ∈ annulus) :
    ((D.annulusPhasePath i q hq).trans (D.capExteriorMeridian i q hq)).Homotopic
      ((D.capExteriorMeridian i (realRadiusCapPoint q) (realRadiusCapPoint_mem_annulus hq)).trans
        (D.annulusPhasePath i q hq)) := by
  let hz : (q.2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hq)
  let ρ : ℝ := ‖(q.2 : ℂ)‖
  let hρ : ρ < 1 := mem_ball_zero_iff.mp q.2.property
  let γ := unitPhasePath hz
  let H : C(I × I, ↥(⋃ j, (D.cap j).closedDisk)ᶜ) :=
    { toFun := fun u ↦
        ⟨includeCap D.collar i
          (q.1, ⟨(Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ)), by
            change dist ((Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ))) 0 < 1
            rw [dist_zero_right, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
              one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
            exact hρ⟩),
          D.includeCap_mem_exterior i (by
            change (1 / 2 : ℝ) <
              ‖(Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ))‖
            rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
            exact hq)⟩
      continuous_toFun := by
        have h1 : Continuous fun u : I × I ↦ (Circle.expLoop u.2 : ℂ) :=
          continuous_subtypeVal.comp (Circle.expLoop.continuous.comp continuous_snd)
        have h2 : Continuous fun u : I × I ↦ (γ.toFun u.1 : ℂ) :=
          continuous_subtypeVal.comp (γ.continuous.comp continuous_fst)
        have hdisk : Continuous fun u : I × I ↦
            (⟨(Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ)), by
              change dist
                ((Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ))) 0 < 1
              rw [dist_zero_right, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
                one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
              exact hρ⟩ : disk) :=
          (h1.mul (h2.mul continuous_const)).subtype_mk _
        exact ((isOpenEmbedding_includeCap D.collar i).continuous.comp
          (continuous_const.prodMk hdisk)).subtype_mk _ }
  apply KnotBar.homotopic_of_square H
  · intro s
    apply Subtype.ext
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h0 : (Circle.expLoop 0 : ℂ) = 1 := by
      rw [Circle.expLoop.source]
      rfl
    change (γ.toFun s : ℂ) * (ρ : ℂ) =
      (Circle.expLoop 0 : ℂ) * ((γ.toFun s : ℂ) * (ρ : ℂ))
    rw [h0, one_mul]
  · intro t
    apply Subtype.ext
    rw [capExteriorMeridian_apply_val]
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h1 : (γ.toFun 1 : ℂ) = (q.2 : ℂ) / (ρ : ℂ) := congrArg Subtype.val γ.target'
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    change (Circle.expLoop t : ℂ) * (q.2 : ℂ) =
      (Circle.expLoop t : ℂ) * ((γ.toFun 1 : ℂ) * (ρ : ℂ))
    rw [h1, div_mul_cancel₀ _ hρne]
  · intro t
    apply Subtype.ext
    rw [capExteriorMeridian_apply_val]
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h0 : (γ.toFun 0 : ℂ) = 1 := congrArg Subtype.val γ.source'
    change (Circle.expLoop t : ℂ) * (ρ : ℂ) =
      (Circle.expLoop t : ℂ) * ((γ.toFun 0 : ℂ) * (ρ : ℂ))
    rw [h0, one_mul]
  · intro s
    apply Subtype.ext
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h1 : (Circle.expLoop 1 : ℂ) = 1 := by
      rw [Circle.expLoop.target]
      rfl
    change (γ.toFun s : ℂ) * (ρ : ℂ) =
      (Circle.expLoop 1 : ℂ) * ((γ.toFun s : ℂ) * (ρ : ℂ))
    rw [h1, one_mul]

private def unconjugatedTail (i : Fin 4) :
    Path base ((D.collar i).chart.symm (D.meridianReading.point i)) :=
  let t : Loops W base := (D.meridianReading.reading i).choose
  let α : Path base base := Quotient.out (toPathClass t⁻¹)
  α.trans (D.meridianReading.tail i)

omit [T2Space W] [PathConnectedSpace W] [IsManifold (𝓡 4) ∞ W] in
private theorem pathClass_unconjugatedTail (i : Fin 4) :
    pathClass (((D.unconjugatedTail i).trans
      (exteriorMeridian (D.collar i) (D.meridianReading.point i)
        (D.meridianReading.point_mem i))).trans
        (D.unconjugatedTail i).symm) = circuit i := by
  let R := D.meridianReading
  let t : Loops W base := (R.reading i).choose
  have ht : toLoop (Path.Homotopic.Quotient.mk (R.tail i) ▷
      Path.Homotopic.Quotient.mk (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i)) ▷
      (Path.Homotopic.Quotient.mk (R.tail i)).symm) =
      t * circuit i * t⁻¹ :=
    (R.reading i).choose_spec
  let α : Path base base := Quotient.out (toPathClass t⁻¹)
  have hα : pathClass α = t⁻¹ := by
    apply toPathClass_injective base
    change Path.Homotopic.Quotient.mk (Quotient.out (toPathClass t⁻¹)) = toPathClass t⁻¹
    exact Quotient.out_eq (toPathClass t⁻¹)
  have hmid : pathClass (((R.tail i).trans
      (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans (R.tail i).symm) =
      t * circuit i * t⁻¹ := by
    rw [← ht]
    apply toPathClass_injective base
    change Path.Homotopic.Quotient.mk
      (((R.tail i).trans (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans
        (R.tail i).symm) = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  have hconj : pathClass (((α.trans (R.tail i)).trans
      (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans
        (α.trans (R.tail i)).symm) =
      pathClass α * pathClass (((R.tail i).trans
        (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans (R.tail i).symm) *
        (pathClass α)⁻¹ := by
    apply toPathClass_injective base
    simp only [toPathClass_mul, toPathClass_inv]
    change Path.Homotopic.Quotient.mk _ =
      (Path.Homotopic.Quotient.mk α ▷
        Path.Homotopic.Quotient.mk (((R.tail i).trans
          (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans (R.tail i).symm)) ▷
        (Path.Homotopic.Quotient.mk α).symm
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
  change pathClass (((α.trans (R.tail i)).trans
      (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans
        (α.trans (R.tail i)).symm) = _
  rw [hconj, hα, hmid]
  group

/-- The phase-aligned meridian foot in the cap exterior of `D`. -/
abbrev meridianFoot (i : Fin 4) : ↥(⋃ j, (D.cap j).closedDisk)ᶜ :=
  D.exteriorHomeomorph ((D.collar i).chart.symm (realRadiusCapPoint (D.meridianReading.point i)))

/-- The unconjugated, phase-aligned basing tail from `D.exteriorHomeomorph base` to
`D.meridianFoot i`. -/
def meridianTail (i : Fin 4) : Path (D.exteriorHomeomorph base) (D.meridianFoot i) :=
  ((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).trans
    (D.annulusPhasePath i (D.meridianReading.point i) (D.meridianReading.point_mem i)).symm

/-- The positive product-framed meridian loop at `D.meridianFoot i`. -/
def meridianLoop (i : Fin 4) : Path (D.meridianFoot i) (D.meridianFoot i) :=
  D.capExteriorMeridian i (realRadiusCapPoint (D.meridianReading.point i))
    (realRadiusCapPoint_mem_annulus (D.meridianReading.point_mem i))

/-- The normal coordinate radius in `E2` of `D.meridianLoop i`. -/
def meridianRadius (i : Fin 4) : ℝ :=
  rescaleRadius ‖((D.meridianReading.point i).2 : ℂ)‖

omit [T2Space W] [PathConnectedSpace W] [IsManifold (𝓡 4) ∞ W] in
/-- Each exterior meridian runs at radius strictly greater than `1`. -/
theorem meridianRadius_gt_one (i : Fin 4) : 1 < D.meridianRadius i :=
  one_lt_rescaleRadius (D.meridianReading.point_mem i)
    (mem_ball_zero_iff.mp (D.meridianReading.point i).2.property)

/-- Pointwise agreement of `D.meridianLoop i` with the product-framed circle of `(D.cap i).ι`. -/
theorem meridianLoop_normal_circle (i : Fin 4) (t : I) :
    (D.meridianLoop i t).val = (D.cap i).ι ((D.meridianReading.point i).1,
      WithLp.toLp 2 ![D.meridianRadius i * (Circle.expLoop t : ℂ).re,
        D.meridianRadius i * (Circle.expLoop t : ℂ).im]) := by
  change includeCap D.collar i (meridian (realRadiusCapPoint (D.meridianReading.point i)) t) =
    includeCap D.collar i (letI := capChartedSpace; capRescaleDiffeomorph
      ((D.meridianReading.point i).1,
        WithLp.toLp 2 ![D.meridianRadius i * (Circle.expLoop t : ℂ).re,
          D.meridianRadius i * (Circle.expLoop t : ℂ).im]))
  congr 1
  rw [capRescaleDiffeomorph_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (radialDiskRescale_circle (D.meridianReading.point_mem i)
    (mem_ball_zero_iff.mp (D.meridianReading.point i).2.property) t).symm

/-- Free-group isomorphism on the cap exterior transported from a `FreeGroupBasis` on `W`. -/
def meridianFreeBasis (B : FreeGroupBasis (Fin 4) (Loops W base)) :
    PathGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ (D.exteriorHomeomorph base) ≃* FreeGroup (Fin 4) :=
  (pathGroupHomeomorphEquiv D.exteriorHomeomorph base).symm.trans B.repr

/-- Each transported, phase-aligned cap meridian maps to the corresponding generator
of `FreeGroup (Fin 4)` when `B i = circuit i`. -/
theorem meridianFreeBasis_apply (B : FreeGroupBasis (Fin 4) (Loops W base))
    (hB : ∀ i, B i = circuit i) (i : Fin 4) :
    D.meridianFreeBasis B
      (pathClass (((D.meridianTail i).trans (D.meridianLoop i)).trans (D.meridianTail i).symm)) =
      FreeGroup.of i := by
  let q := D.meridianReading.point i
  let hq := D.meridianReading.point_mem i
  have hmap : (((D.unconjugatedTail i).trans (exteriorMeridian (D.collar i) q hq)).trans
      (D.unconjugatedTail i).symm).map D.exteriorHomeomorph.continuous =
      (((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).trans
        (D.capExteriorMeridian i q hq)).trans
        ((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).symm := by
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    congr 2
    apply Path.ext
    funext t
    apply Subtype.ext
    exact congrArg (fun γ ↦ (γ t).val) (map_exteriorMeridian D.collar i q hq)
  have hphase : pathClass (((D.meridianTail i).trans (D.meridianLoop i)).trans
      (D.meridianTail i).symm) =
      pathClass ((((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).trans
        (D.capExteriorMeridian i q hq)).trans
          ((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).symm) := by
    have hsq := Path.Homotopic.Quotient.eq.mpr (D.annulusPhasePath_homotopic i q hq)
    simp only [Path.Homotopic.Quotient.mk_trans] at hsq
    apply toPathClass_injective (D.exteriorHomeomorph base)
    change Path.Homotopic.Quotient.mk
        (((D.meridianTail i).trans (D.meridianLoop i)).trans (D.meridianTail i).symm) =
      Path.Homotopic.Quotient.mk _
    dsimp only [meridianTail, meridianLoop]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.trans_assoc]
    have hmid : (Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm ▷
        Path.Homotopic.Quotient.mk
          (D.capExteriorMeridian i (realRadiusCapPoint q) (realRadiusCapPoint_mem_annulus hq)) ▷
        Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq) =
        Path.Homotopic.Quotient.mk (D.capExteriorMeridian i q hq) := by
      rw [← hsq, left_cancelled]
    rw [← Path.Homotopic.Quotient.trans_assoc
        ((Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm),
      ← Path.Homotopic.Quotient.trans_assoc
        ((Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm ▷ _),
      Path.Homotopic.Quotient.trans_assoc
        ((Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm),
      hmid]
  rw [hphase, ← hmap, ← pathGroupHomeomorphEquiv_pathClass D.exteriorHomeomorph,
    D.pathClass_unconjugatedTail i]
  change B.repr ((pathGroupHomeomorphEquiv D.exteriorHomeomorph base).symm
    (pathGroupHomeomorphEquiv D.exteriorHomeomorph base (circuit i))) = FreeGroup.of i
  rw [MulEquiv.symm_apply_apply, ← hB i]
  exact B.repr_apply_coe i

end PolygonCapClosureData

end ExoticS4.KnotBar.PolygonCap

/-! ### Part 3: Four-bar handle inclusions & closed manifold assembly -/

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment BarFourModel ProductBar PolygonCap

section FourBarInclusions

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

/-- The four-bar exterior is path connected
(using any point of `CableBar.Section × CableBar.Band`). -/
theorem pathConnectedSpace (p : CableBar.Section × CableBar.Band) :
    PathConnectedSpace (Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (barZeroThreeBasedCover H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p).starCover.connected

/-- Inclusion of bar `03` into the four-bar exterior. -/
def barZeroThreeInclusion :
    C(H₀₃.Bar, Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  BarAttachment.barMap (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃

/-- Inclusion of bar `12` into the four-bar exterior. -/
def barTwelveInclusion :
    C(H₁₂.Bar, Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp <|
    (CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
      CableBar.taperedEndCollars).comp <|
      (BarAttachment.coreMap
        (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
        roundedProductBarPiece a₄₅ b₄₅).comp
        (BarAttachment.barMap barTwelveSeamPair H₁₂ a₁₂ b₁₂)

/-- Inclusion of the rounded product bar `45` into the four-bar exterior. -/
def barFortyFiveInclusion :
    C(roundedProductBarPiece.Bar, Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp <|
    (CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
      CableBar.taperedEndCollars).comp
      (BarAttachment.barMap
        (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
        roundedProductBarPiece a₄₅ b₄₅)

theorem isOpenEmbedding_barZeroThreeInclusion :
    IsOpenEmbedding (barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  BarAttachment.isOpenEmbedding_bar _ H₀₃ a₀₃ b₀₃

theorem isOpenEmbedding_barTwelveInclusion :
    IsOpenEmbedding (barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (BarAttachment.isOpenEmbedding_core _ H₀₃ a₀₃ b₀₃).comp <|
    OpenGlue.isOpenEmbedding_inl.comp <|
      (BarAttachment.isOpenEmbedding_core _ roundedProductBarPiece a₄₅ b₄₅).comp
        (BarAttachment.isOpenEmbedding_bar barTwelveSeamPair H₁₂ a₁₂ b₁₂)

theorem isOpenEmbedding_barFortyFiveInclusion :
    IsOpenEmbedding (barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (BarAttachment.isOpenEmbedding_core _ H₀₃ a₀₃ b₀₃).comp <|
    OpenGlue.isOpenEmbedding_inl.comp
      (BarAttachment.isOpenEmbedding_bar _ roundedProductBarPiece a₄₅ b₄₅)

private theorem inverse_chart_smooth_local {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Four M] [ChartedSpace Four N] [Nonempty M] {f : M → N}
    (ho : IsOpenEmbedding f) (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (ho.toOpenPartialHomeomorph f).symm
      (ho.toOpenPartialHomeomorph f).target := by
  rintro _ ⟨x, -, rfl⟩
  apply (OpenGlue.contMDiffAt_of_comp_isLocalDiffeomorphAt (hf x) ?_).contMDiffWithinAt
  exact contMDiffAt_id.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ho.toOpenPartialHomeomorph_left_inv)

/-- Bar `03` enters the four-bar exterior by a smooth local diffeomorphism
in its native product model. -/
theorem isLocalDiffeomorph_barZeroThreeInclusion :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞
      (barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) := by
  let _ := coreChartedSpace
  let _ := CableHandleAttachment.taperedChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := CableHandleAttachment.taperedIsManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  have hcore :=
    CableHandleAttachment.tapered_core_isLocalDiffeomorph H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have hS : ContMDiff BarPantsCollar.model (𝓡 4) ∞ (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart :=
    hcore.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  have hS' : ContMDiffOn (𝓡 4) BarPantsCollar.model ∞
      (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.symm (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.target :=
    (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
      (inverse_chart_smooth_local _ hcore)
  let _ := barChartedSpace H₀₃
  have hbar :=
    BarFourModel.isLocalDiffeomorph_bar (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃ hS hS'
  have hbr := (barBridge H₀₃).symm.isLocalDiffeomorph
  intro p
  exact (hbr p).comp (hg := hbar _)

/-- Bar `12` enters the four-bar exterior by a smooth local diffeomorphism
in its native product model. -/
theorem isLocalDiffeomorph_barTwelveInclusion :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞
      (barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) := by
  let _ := coreChartedSpace
  let _ := coreIsManifold
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ : IsManifold (𝓡 4) ∞
      (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ := oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ := barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment
      (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
      roundedProductBarPiece a₄₅ b₄₅)) :=
    twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := twoHandleBarsSpace_isManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := CableBar.cylinderChartedSpace
  have _ := CableBar.cylinderIsManifold
  let _ := CableHandleAttachment.taperedChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := CableHandleAttachment.taperedIsManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ : ChartedSpace Four
      (OpenGlue (BarAttachment.attachment (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃)) :=
    chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  have h12 := core_seam_smooth _ barTwelveSeamPair_smooth
  have h12' := core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth
  have h45 := barFortyFiveSeamPair.liftToAttachment_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂ h12 h12'
    (core_seam_smooth _ barFortyFiveSeamPair_smooth)
  have h45' := barFortyFiveSeamPair.liftToAttachment_symm_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂
    h12 h12' (core_seam_symm_smooth _ barFortyFiveSeamPair_symm_smooth)
  have htap := CableHandleAttachment.tapered_attachment_smooth H₁₂ roundedProductBarPiece
    a₁₂ b₁₂ a₄₅ b₄₅
  have hcore :=
    CableHandleAttachment.tapered_core_isLocalDiffeomorph H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have hS : ContMDiff BarPantsCollar.model (𝓡 4) ∞ (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart :=
    hcore.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  have hS' : ContMDiffOn (𝓡 4) BarPantsCollar.model ∞
      (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.symm (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.target :=
    (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
      (inverse_chart_smooth_local _ hcore)
  let _ := barChartedSpace H₁₂
  have hs1 := BarFourModel.isLocalDiffeomorph_bar barTwelveSeamPair H₁₂ a₁₂ b₁₂ h12 h12'
  have hs2 := BarFourModel.isLocalDiffeomorph_core
    (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    roundedProductBarPiece a₄₅ b₄₅ h45 h45'
  have hs3 := OpenGlue.isLocalDiffeomorph_inl htap.1 htap.2
  have hs4 :=
    BarFourModel.isLocalDiffeomorph_core (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃ hS hS'
  have hbr := (barBridge H₁₂).symm.isLocalDiffeomorph
  intro p
  exact (((hbr p).comp (hg := hs1 _)).comp (hg := hs2 _)).comp
    (hg := (hs3 _).comp (hg := hs4 _))

/-- The rounded product bar `45` enters the four-bar exterior by a smooth local diffeomorphism
in its native product model. -/
theorem isLocalDiffeomorph_barFortyFiveInclusion :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞
      (barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) := by
  let _ := coreChartedSpace
  let _ := coreIsManifold
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ : IsManifold (𝓡 4) ∞
      (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ := oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ := barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment
      (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
      roundedProductBarPiece a₄₅ b₄₅)) :=
    twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := twoHandleBarsSpace_isManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := CableBar.cylinderChartedSpace
  have _ := CableBar.cylinderIsManifold
  let _ := CableHandleAttachment.taperedChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := CableHandleAttachment.taperedIsManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ : ChartedSpace Four
      (OpenGlue (BarAttachment.attachment (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃)) :=
    chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  have h12 := core_seam_smooth _ barTwelveSeamPair_smooth
  have h12' := core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth
  have h45 := barFortyFiveSeamPair.liftToAttachment_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂ h12 h12'
    (core_seam_smooth _ barFortyFiveSeamPair_smooth)
  have h45' := barFortyFiveSeamPair.liftToAttachment_symm_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂
    h12 h12' (core_seam_symm_smooth _ barFortyFiveSeamPair_symm_smooth)
  have htap := CableHandleAttachment.tapered_attachment_smooth H₁₂ roundedProductBarPiece
    a₁₂ b₁₂ a₄₅ b₄₅
  have hcore :=
    CableHandleAttachment.tapered_core_isLocalDiffeomorph H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have hS : ContMDiff BarPantsCollar.model (𝓡 4) ∞ (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart :=
    hcore.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  have hS' : ContMDiffOn (𝓡 4) BarPantsCollar.model ∞
      (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.symm (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.target :=
    (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
      (inverse_chart_smooth_local _ hcore)
  let _ := barChartedSpace roundedProductBarPiece
  have hs2 := BarFourModel.isLocalDiffeomorph_bar
    (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    roundedProductBarPiece a₄₅ b₄₅ h45 h45'
  have hs3 := OpenGlue.isLocalDiffeomorph_inl htap.1 htap.2
  have hs4 :=
    BarFourModel.isLocalDiffeomorph_core (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃ hS hS'
  have hbr := (barBridge roundedProductBarPiece).symm.isLocalDiffeomorph
  intro p
  exact ((hbr p).comp (hg := hs2 _)).comp (hg := (hs3 _).comp (hg := hs4 _))

end FourBarInclusions

/-- Complete closed four-manifold assembly data from the sequential four-bar exterior
and four smooth polygon cap collars (X l.692–715, 815–907). -/
structure FourBarClosedManifold
    (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
    (p : CableBar.Section × CableBar.Band) : Type where
  /-- Shear-sum condition on bar `12` for core collapse. -/
  shearTwelve : a₁₂ 1 + b₁₂ 1 = 0
  /-- Shear-sum condition on bar `45` for core collapse. -/
  shearFortyFive : a₄₅ 1 + b₄₅ 1 = 1
  /-- Shear-sum condition on bar `03` for core collapse. -/
  shearZeroThree : a₀₃ 1 + b₀₃ 1 = 0
  /-- Closed outward collar rays on bar `12` (Hausdorff criterion). -/
  closedRaysTwelve : H₁₂.space.IsClosedRays
  /-- Closed outward collar rays on bar `03` (Hausdorff criterion). -/
  closedRaysZeroThree : H₀₃.space.IsClosedRays
  /-- Rational singular Euler characteristic of bar `12`'s 3-manifold factor. -/
  eulerTwelve : ℤ
  /-- Proof of the rational singular Euler characteristic for bar `12`. -/
  hasEulerTwelve : HasEulerCharacteristic ℚ H₁₂.space.carrier eulerTwelve
  /-- Rational singular Euler characteristic of bar `03`'s 3-manifold factor. -/
  eulerZeroThree : ℤ
  /-- Proof of the rational singular Euler characteristic for bar `03`. -/
  hasEulerZeroThree : HasEulerCharacteristic ℚ H₀₃.space.carrier eulerZeroThree
  /-- The four-cap closure and meridian-reading data on the four-bar exterior. -/
  caps :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    PolygonCapClosureData (Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
      (coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ oBase)
      (polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)

namespace FourBarClosedManifold

variable {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
  {p : CableBar.Section × CableBar.Band}
  (M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)

/-- The four-bar exterior space `W`. -/
abbrev exterior (_ : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) : Type :=
  Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The core basepoint in the four-bar exterior `W`. -/
abbrev basepoint (_ : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) :
    Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ :=
  coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ oBase

/-- The four-bar exterior is Hausdorff. -/
theorem exterior_t2Space : T2Space M.exterior :=
  t2Space_of_closedRays H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ M.closedRaysTwelve M.closedRaysZeroThree

/-- The four-bar exterior is path connected. -/
theorem exterior_pathConnectedSpace : PathConnectedSpace M.exterior :=
  FourBarAttachment.pathConnectedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

/-- The closed smooth four-manifold obtained by attaching the four polygon caps to the
four-bar exterior (X l.692–715). -/
def closedManifold : ClosedSmooth4 :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.closedManifold

/-- The four framed `TorusCap` embeddings into `M.closedManifold`. -/
def cap (j : Fin 4) : TorusCap M.closedManifold :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.cap j

/-- The four torus caps have pairwise disjoint full ranges. -/
theorem cap_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (M.cap i).ι) (range (M.cap j).ι) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.cap_disjoint i j hij

/-- The four polygon cap collars on `M.exterior`, projected without requiring
`ChartedSpace E4 M.exterior` in the local context. -/
def collar : Fin 4 → Collar M.exterior :=
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.collar

/-- Each closed radius-one cap disk equals `includeCap M.collar j '' capTruncation (1 / 2)`. -/
theorem cap_closedDisk (j : Fin 4) :
    letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
    (M.cap j).closedDisk = includeCap M.collar j '' capTruncation (1 / 2) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.cap_closedDisk j

/-- Homeomorphism identifying `M.exterior` with the complement of the four
closed radius-one caps. -/
def exteriorHomeomorph : M.exterior ≃ₜ ↥(⋃ j, (M.cap j).closedDisk)ᶜ :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.exteriorHomeomorph

/-- **Theorem 2.2 (free exterior fundamental group)**: at every basepoint of the cap exterior,
the fundamental group is free of rank four (X l.816–856). -/
theorem exterior_free (w : ↥(⋃ j, (M.cap j).closedDisk)ᶜ) :
    Nonempty (FundamentalGroup ↥(⋃ j, (M.cap j).closedDisk)ᶜ w ≃* FreeGroup (Fin 4)) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  obtain ⟨E, -⟩ := exists_mulEquiv_freeGroup H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
    M.shearTwelve M.shearFortyFive M.shearZeroThree
  exact M.caps.exterior_free E w

/-- **Proposition 2.3 (simple connectivity)**: filling the four polygon caps produces a
simply connected closed four-manifold (X l.889–907). -/
theorem simplyConnected : SimplyConnectedSpace M.closedManifold := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.simplyConnected
    (normalClosure_polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
      M.shearTwelve M.shearFortyFive M.shearZeroThree)

/-- **Euler characteristic two**: `eulerChar4 M.closedManifold = 2` (X l.705–715, 902–904). -/
theorem euler : eulerChar4 M.closedManifold = 2 := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.euler
    (FourBarAttachment.hasEulerCharacteristic H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      M.hasEulerTwelve M.hasEulerZeroThree)

/-- The three-dimensional collared handle-bar factor for index `0` (bar `03`), `1` (bar `12`),
and `2` (the rounded product bar `45`). -/
def handleBarSpace (_ : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) :
    Fin 3 → CollaredGenusTwoEnd
  | ⟨0, _⟩ => H₀₃.space
  | ⟨1, _⟩ => H₁₂.space
  | ⟨_ + 2, _⟩ => roundedProductBarPiece.space

/-- The smooth open inclusion of each handle bar `S¹ × H` into `M.closedManifold`. -/
def handleBarPlace : ∀ i : Fin 3, C(Circle × (M.handleBarSpace i).carrier, M.closedManifold)
  | ⟨0, _⟩ =>
      letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
      (includeExteriorMap M.collar).comp
        (barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨1, _⟩ =>
      letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
      (includeExteriorMap M.collar).comp
        (barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨_ + 2, _⟩ =>
      letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
      (includeExteriorMap M.collar).comp
        (barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)

/-- Each handle-bar placement into `M.closedManifold` is an open embedding. -/
theorem handleBarPlace_isOpenEmbedding (i : Fin 3) :
    IsOpenEmbedding (M.handleBarPlace i) := by
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  match i with
  | ⟨0, _⟩ =>
      exact (isOpenEmbedding_includeExterior M.collar).comp
        (isOpenEmbedding_barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨1, _⟩ =>
      exact (isOpenEmbedding_includeExterior M.collar).comp
        (isOpenEmbedding_barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨_ + 2, _⟩ =>
      exact (isOpenEmbedding_includeExterior M.collar).comp
        (isOpenEmbedding_barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)

/-- Each handle-bar placement into `M.closedManifold` is a smooth local diffeomorphism. -/
theorem handleBarPlace_isLocalDiffeomorph (i : Fin 3) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞ (M.handleBarPlace i) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : ChartedSpace E4 (AttachedFour M.collar) := attachedFourChartedSpace M.collar
  have hext : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (includeExterior M.collar) :=
    isLocalDiffeomorph_includeExterior M.collar M.caps.collarSmooth
  match i with
  | ⟨0, _⟩ =>
      have hb := isLocalDiffeomorph_barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      intro q
      exact (hb q).comp (hg := hext _)
  | ⟨1, _⟩ =>
      have hb := isLocalDiffeomorph_barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      intro q
      exact (hb q).comp (hg := hext _)
  | ⟨_ + 2, _⟩ =>
      have hb := isLocalDiffeomorph_barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      intro q
      exact (hb q).comp (hg := hext _)

/-- Each handle-bar placement into `M.closedManifold` is smooth. -/
theorem handleBarPlace_contMDiff (i : Fin 3) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞ (M.handleBarPlace i) :=
  (M.handleBarPlace_isLocalDiffeomorph i).contMDiff

/-- Each handle-bar placement into `M.closedManifold` is an immersion. -/
theorem handleBarPlace_immersive (i : Fin 3) (q : Circle × (M.handleBarSpace i).carrier) :
    Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) (M.handleBarPlace i) q) :=
  ((M.handleBarPlace_isLocalDiffeomorph i q).mfderivToContinuousLinearEquiv (by simp)).injective

end FourBarClosedManifold

/-- Orientation, separating cut along `Y`, cut-sign compatibility on the four caps and three
placed handle bars, and satellite peripheral identifications on bars `03` and `12`,
parameterized over an abstract closed manifold `X` to keep structure elaboration lightweight. -/
structure ClosedCutAndBarData (p₁ p₂ : ℕ) (X : ClosedSmooth4)
    (cap : Fin 4 → TorusCap X) (barSpace : Fin 3 → CollaredGenusTwoEnd)
    (barPlace : ∀ i, C(Circle × (barSpace i).carrier, X)) : Type where
  /-- Oddness of the first torus-knot companion parameter `p₁`. -/
  oddOne : Odd p₁
  /-- Oddness of the second torus-knot companion parameter `p₂`. -/
  oddTwo : Odd p₂
  /-- Orientation of the closed smooth four-manifold. -/
  orientation : X.Orientation
  /-- Smooth separating cut along `Y = ∂O`. -/
  cutY : Cut X
  /-- All four polygon caps lie strictly on the positive (`Z`) side of `cutY`. -/
  capPos : ∀ j p, 0 < cutY.f ((cap j).ι p)
  /-- Marked group comparison for bar `03` with `SatelliteBarGroup p₁`. -/
  barZeroThreeEquiv :
    PathGroup (barSpace 0).carrier (barSpace 0).basepoint ≃* Satellite.SatelliteBarGroup p₁
  /-- The first self cuff of bar `03` maps to `satelliteSelfA p₁`. -/
  barZeroThreeSelfA :
    barZeroThreeEquiv ((barSpace 0).cuffClass 0) = Satellite.satelliteSelfA p₁
  /-- The second self cuff of bar `03` maps to `satelliteSelfB p₁`. -/
  barZeroThreeSelfB :
    barZeroThreeEquiv ((barSpace 0).cuffClass 1) = Satellite.satelliteSelfB p₁
  /-- The external cuff of bar `03` maps to `satelliteExternal p₁`. -/
  barZeroThreeExt :
    barZeroThreeEquiv ((barSpace 0).cuffClass 2) = Satellite.satelliteExternal p₁
  /-- Marked group comparison for bar `12` with `SatelliteBarGroup p₂`. -/
  barTwelveEquiv :
    PathGroup (barSpace 1).carrier (barSpace 1).basepoint ≃* Satellite.SatelliteBarGroup p₂
  /-- The first self cuff of bar `12` maps to `satelliteSelfA p₂`. -/
  barTwelveSelfA :
    barTwelveEquiv ((barSpace 1).cuffClass 0) = Satellite.satelliteSelfA p₂
  /-- The second self cuff of bar `12` maps to `satelliteSelfB p₂`. -/
  barTwelveSelfB :
    barTwelveEquiv ((barSpace 1).cuffClass 1) = Satellite.satelliteSelfB p₂
  /-- The external cuff of bar `12` maps to `satelliteExternal p₂`. -/
  barTwelveExt :
    barTwelveEquiv ((barSpace 1).cuffClass 2) = Satellite.satelliteExternal p₂
  /-- The compact piece of each placed handle bar lies on the nonnegative side of `cutY`. -/
  closedPieceNonneg : ∀ (i : Fin 3) (z : Circle) (q : (barSpace i).carrier),
    q ∈ (barSpace i).closedPiece → 0 ≤ cutY.f (barPlace i (z, q))
  /-- The interior of the compact piece of each placed handle bar lies on the positive side. -/
  interiorPos : ∀ (i : Fin 3) (z : Circle) (q : (barSpace i).carrier),
    q ∈ interior (barSpace i).closedPiece → 0 < cutY.f (barPlace i (z, q))

/-- Closed four-manifold assembly data equipped with orientation, cut along `Y`,
cut-sign compatibility on the caps and handle bars, and satellite peripheral
identifications on the two knot bars `03` and `12` (the product bar `45` is marked
via `roundedEndGroupEquiv`). -/
abbrev FourBarClosedSphere (p₁ p₂ : ℕ)
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    (M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) : Type :=
  ClosedCutAndBarData p₁ p₂ M.closedManifold M.cap M.handleBarSpace M.handleBarPlace

namespace FourBarClosedSphere

variable {p₁ p₂ : ℕ} {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
  {p : CableBar.Section × CableBar.Band}
  {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
  (S : FourBarClosedSphere p₁ p₂ M)

/-- The marked bar space for each of the three handle bars, using `barZeroThreeEquiv`,
`barTwelveEquiv`, and `roundedEndGroupEquiv` for product bar `45`. -/
def markedBarSpace :
    ∀ i : Fin 3, MarkedBarSpace (Satellite.satelliteBarGroups p₁ p₂ S.oddOne S.oddTwo) i
  | ⟨0, _⟩ =>
      { space := H₀₃.space
        groupEquiv := S.barZeroThreeEquiv
        selfA_eq := S.barZeroThreeSelfA
        selfB_eq := S.barZeroThreeSelfB
        external_eq := S.barZeroThreeExt }
  | ⟨1, _⟩ =>
      { space := H₁₂.space
        groupEquiv := S.barTwelveEquiv
        selfA_eq := S.barTwelveSelfA
        selfB_eq := S.barTwelveSelfB
        external_eq := S.barTwelveExt }
  | ⟨_ + 2, _⟩ =>
      { space := roundedProductBarPiece.space
        groupEquiv := roundedEndGroupEquiv
        selfA_eq := roundedEnd_cuffWords.1
        selfB_eq := roundedEnd_cuffWords.2.1
        external_eq := roundedEnd_cuffWords.2.2 }

/-- The placed handle bar for each of the three handle bars in `M.closedManifold`. -/
def placedHandleBar (i : Fin 3) :
    PlacedHandleBar S.cutY (Satellite.satelliteBarGroups p₁ p₂ S.oddOne S.oddTwo) i :=
  match i with
  | ⟨0, _⟩ =>
      { marked := FourBarClosedSphere.markedBarSpace S 0
        place := M.handleBarPlace 0
        place_embedding := M.handleBarPlace_isOpenEmbedding 0
        place_smooth := M.handleBarPlace_contMDiff 0
        place_immersive := M.handleBarPlace_immersive 0
        closedPiece_nonneg := S.closedPieceNonneg 0
        interior_pos := S.interiorPos 0 }
  | ⟨1, _⟩ =>
      { marked := FourBarClosedSphere.markedBarSpace S 1
        place := M.handleBarPlace 1
        place_embedding := M.handleBarPlace_isOpenEmbedding 1
        place_smooth := M.handleBarPlace_contMDiff 1
        place_immersive := M.handleBarPlace_immersive 1
        closedPiece_nonneg := S.closedPieceNonneg 1
        interior_pos := S.interiorPos 1 }
  | ⟨n + 2, hn⟩ =>
      { marked := FourBarClosedSphere.markedBarSpace S ⟨n + 2, hn⟩
        place := M.handleBarPlace ⟨n + 2, hn⟩
        place_embedding := M.handleBarPlace_isOpenEmbedding ⟨n + 2, hn⟩
        place_smooth := M.handleBarPlace_contMDiff ⟨n + 2, hn⟩
        place_immersive := M.handleBarPlace_immersive ⟨n + 2, hn⟩
        closedPiece_nonneg := S.closedPieceNonneg ⟨n + 2, hn⟩
        interior_pos := S.interiorPos ⟨n + 2, hn⟩ }

end FourBarClosedSphere

end ExoticS4.KnotBar.FourBarAttachment

/-! ### Part 4: Conditional `KnotBarSphere`, `SphereGroupMarking`, and `DetectionManifold` -/

namespace ExoticS4

open KnotBar KnotBar.PolygonCap KnotBar.FourBarAttachment

/-- Identity marked equivalence of `BarGroups` (local helper). -/
private def barGroupsMarkedEquivId (A : BarGroups) : BarGroups.MarkedEquiv A A where
  group _ := MulEquiv.refl _
  piece _ _ := MulEquiv.refl _
  incl_eq _ _ _ := rfl
  selfA_eq _ := rfl
  selfB_eq _ := rfl
  external_eq _ := rfl
  longitude_eq _ := rfl
  meridian_eq _ := rfl

/-- **C6 `KnotBarSphere` assembly**: construct a `KnotBarSphere p₁ p₂` from the closed
four-bar + four-cap smooth manifold data (X l.692–715, 815–963). -/
def KnotBarSphere.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (S : FourBarClosedSphere p₁ p₂ M) :
    KnotBarSphere p₁ p₂ where
  X := M.closedManifold
  o := S.orientation
  cutY := S.cutY
  cap := M.cap
  cap_pos := S.capPos
  cap_disjoint := M.cap_disjoint
  bars := KnotBar.Satellite.satelliteBarGroups p₁ p₂ S.oddOne S.oddTwo
  placedBar := FourBarClosedSphere.placedHandleBar S
  companion₁ := KnotBar.Satellite.satelliteBarGroups_companion₁ p₁ p₂ S.oddOne S.oddTwo
  companion₂ := KnotBar.Satellite.satelliteBarGroups_companion₂ p₁ p₂ S.oddOne S.oddTwo
  exterior_free := M.exterior_free
  simplyConnected := M.simplyConnected
  euler := M.euler

/-- **C6 `SphereGroupMarking` assembly**: read the actual product-framed cap meridians of
`KnotBarSphere.ofFourBarClosed S` onto the free basis of `FreeGroup (Fin 4)` via
`PolygonCap.map_based_exteriorMeridian` and `FourBarPolygonWords.polygonWordValue_freeBasis`
(X l.658–715, 815–856). -/
def SphereGroupMarking.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (S : FourBarClosedSphere p₁ p₂ M) :
    SphereGroupMarking (KnotBarSphere.ofFourBarClosed S) :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let hB := polygonWordValue_freeBasis H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
    M.shearTwelve M.shearFortyFive M.shearZeroThree
  let B : FreeGroupBasis (Fin 4) (Loops M.exterior M.basepoint) := hB.choose
  { odd₁ := S.oddOne
    odd₂ := S.oddTwo
    bars := barGroupsMarkedEquivId _
    base := M.caps.exteriorHomeomorph M.basepoint
    foot := M.caps.meridianFoot
    tail := M.caps.meridianTail
    loop := M.caps.meridianLoop
    torusPoint := fun i ↦ (M.caps.meridianReading.point i).1
    radius := M.caps.meridianRadius
    outside := M.caps.meridianRadius_gt_one
    normal_circle := M.caps.meridianLoop_normal_circle
    basis := M.caps.meridianFreeBasis B
    basis_eq := M.caps.meridianFreeBasis_apply B hB.choose_spec }

/-- **C6 `DetectionManifold` assembly**: assemble a complete `DetectionManifold` for distinct
primes `p₁, p₂ ≥ 5` from the closed four-bar + four-cap smooth manifold data
(X l.815–963, 1103–1116). -/
def DetectionManifold.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂)
    (S : FourBarClosedSphere p₁ p₂ M) :
    DetectionManifold where
  p₁ := p₁
  p₂ := p₂
  prime₁ := hp₁
  prime₂ := hp₂
  distinct := hne
  five_le₁ := h5₁
  five_le₂ := h5₂
  sphere := KnotBarSphere.ofFourBarClosed S
  groups := SphereGroupMarking.ofFourBarClosed S

end ExoticS4

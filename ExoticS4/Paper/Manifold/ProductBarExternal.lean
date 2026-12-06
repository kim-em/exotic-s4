/-
The external annulus of the rounded product-bar boundary.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarCore

import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
-- Unfold the full-domain partial diffeomorphism conversion to compute its source and map.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The external annulus of the rounded product bar

Around height zero the half-angle torus chart reads the boundary equation of
X l.624–632, l.650–656 as `‖z‖² = 1/2 + t²`. Dividing out the positive
radius gives the full annular neighborhood, with the signed height as interval
coordinate.
-/

public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

/-- The open annulus around height zero in the rounded core boundary. -/
@[expose] def externalStrip : Opens RoundedBoundary :=
  ⟨{p | p.val.val.2 ∈ Ioo (-1 : ℝ) 1}, isOpen_Ioo.preimage (by fun_prop)⟩

/-- The height interval of the external annulus in the rounded boundary. -/
@[expose] def externalHeightInterval : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private def hoopRadius (t : ℝ) : ℝ := Real.sqrt (1 / 2 + t ^ 2)

private theorem hoopRadius_pos (t : ℝ) : 0 < hoopRadius t := by
  exact Real.sqrt_pos.mpr (by positivity)

private theorem hoopRadius_sq (t : ℝ) : hoopRadius t ^ 2 = 1 / 2 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem hoopRadius_lt (t : externalHeightInterval) : hoopRadius t.val < Real.sqrt 2 := by
  apply (sq_lt_sq₀ (hoopRadius_pos _).le (Real.sqrt_nonneg _)).mp
  rw [hoopRadius_sq, Real.sq_sqrt (by norm_num)]
  have ht : (t.val : ℝ) ^ 2 < 1 ^ 2 := by
    have habs : |t.val| < 1 := abs_lt.mpr t.property
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr habs
  linarith

private def externalFoot (p : externalStrip) : punctureDisk :=
  ⟨p.val.val.val.1, by
    have he := (Set.ext_iff.mp roundedCore_boundary p.val.val).mp p.val.property
    change coreEquation p.val.val.val = 0 at he
    have hr := hoopRadius_lt (⟨p.val.val.val.2, p.property⟩ : externalHeightInterval)
    have hs := (sq_lt_sq₀ (hoopRadius_pos _).le (Real.sqrt_nonneg _)).mpr hr
    change hoopRadius p.val.val.val.2 ^ 2 < (Real.sqrt 2) ^ 2 at hs
    rw [hoopRadius_sq, Real.sq_sqrt (by norm_num)] at hs
    change torusRadiusSq p.val.val.val.1 < 2
    unfold coreEquation at he
    linarith⟩

private theorem externalFoot_norm (p : externalStrip) :
    ‖(punctureDiskHomeomorph (externalFoot p)).val‖ = hoopRadius p.val.val.val.2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (hoopRadius_pos _).le).mp
  rw [punctureDiskHomeomorph_norm_sq, hoopRadius_sq]
  have he := (Set.ext_iff.mp roundedCore_boundary p.val.val).mp p.val.property
  change p.val.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq p.val.val.val.1 = 0 at he
  change torusRadiusSq p.val.val.val.1 = 1 / 2 + p.val.val.val.2 ^ 2
  linarith

private def positiveDiskPoint (p : externalStrip) : ({0}ᶜ : Set ℂ) :=
  ⟨(punctureDiskHomeomorph (externalFoot p)).val, fun h ↦ by
    have hn := externalFoot_norm p
    rw [h, norm_zero] at hn
    exact (hoopRadius_pos _).ne' hn.symm⟩

private def stripDirection (p : externalStrip) : Circle :=
  (homeomorphUnitSphereProd ℂ (positiveDiskPoint p)).1

private def stripHeight (p : externalStrip) : externalHeightInterval :=
  ⟨p.val.val.val.2, p.property⟩

private def hoop (p : Circle × externalHeightInterval) : ({0}ᶜ : Set ℂ) :=
  (homeomorphUnitSphereProd ℂ).symm (p.1, ⟨hoopRadius p.2.val, hoopRadius_pos _⟩)

private theorem hoop_norm (p : Circle × externalHeightInterval) :
    ‖(hoop p).val‖ = hoopRadius p.2.val := by
  have he := congrArg (fun q ↦ q.2.val)
    ((homeomorphUnitSphereProd ℂ).apply_symm_apply (p.1, ⟨hoopRadius p.2.val, hoopRadius_pos _⟩))
  exact (homeomorphUnitSphereProd_apply_snd_coe ℂ (hoop p)).symm.trans he

private def hoopInDisk (p : Circle × externalHeightInterval) : Metric.ball (0 : ℂ) (Real.sqrt 2) :=
  ⟨(hoop p).val, by rw [Metric.mem_ball, dist_zero_right, hoop_norm]; exact hoopRadius_lt p.2⟩

private def stripPoint (p : Circle × externalHeightInterval) : externalStrip :=
  let q := punctureDiskHomeomorph.symm (hoopInDisk p)
  have hq : torusRadiusSq q.val = 1 / 2 + p.2.val ^ 2 := by
    rw [← punctureDiskHomeomorph_norm_sq q]
    change ‖(punctureDiskHomeomorph (punctureDiskHomeomorph.symm (hoopInDisk p))).val‖ ^ 2 = _
    rw [Homeomorph.apply_symm_apply]
    change ‖(hoop p).val‖ ^ 2 = _
    rw [hoop_norm, hoopRadius_sq]
  have hp : coreEquation (q.val, p.2.val) = 0 := by
    unfold coreEquation
    rw [hq]
    ring
  ⟨⟨⟨(q.val, p.2.val), hp.le⟩, (Set.ext_iff.mp roundedCore_boundary _).mpr hp⟩, p.2.property⟩

/-- Half-angle polar coordinates parametrize the entire annular strip of the rounded
boundary (X l.624–632 and l.650–656). -/
def externalStripHomeomorph : externalStrip ≃ₜ Circle × externalHeightInterval where
  toFun p := (stripDirection p, stripHeight p)
  invFun := stripPoint
  left_inv p := by
    have hp : hoop (stripDirection p, stripHeight p) = positiveDiskPoint p := by
      apply (homeomorphUnitSphereProd ℂ).injective
      rw [hoop, Homeomorph.apply_symm_apply]
      refine Prod.ext rfl (Subtype.ext ?_)
      exact (externalFoot_norm p).symm.trans
        (homeomorphUnitSphereProd_apply_snd_coe ℂ (positiveDiskPoint p)).symm
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hb : hoopInDisk (stripDirection p, stripHeight p) =
        punctureDiskHomeomorph (externalFoot p) :=
      Subtype.ext (congrArg (fun z : ({0}ᶜ : Set ℂ) ↦ z.val) hp)
    have he := (congrArg punctureDiskHomeomorph.symm hb).trans
      (punctureDiskHomeomorph.symm_apply_apply _)
    exact Prod.ext (congrArg Subtype.val he) rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    have hx : externalFoot (stripPoint p) = punctureDiskHomeomorph.symm (hoopInDisk p) :=
      Subtype.ext (by rfl)
    have hy : positiveDiskPoint (stripPoint p) = hoop p := by
      apply Subtype.ext
      change (punctureDiskHomeomorph (externalFoot (stripPoint p))).val = _
      rw [hx, Homeomorph.apply_symm_apply]
      rfl
    exact (congrArg (fun z ↦ (homeomorphUnitSphereProd ℂ z).1) hy).trans
      (congrArg Prod.fst ((homeomorphUnitSphereProd ℂ).apply_symm_apply
        (p.1, ⟨hoopRadius p.2.val, hoopRadius_pos _⟩)))
  continuous_toFun := by
    have hf : Continuous externalFoot := (continuous_fst.comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _
    have hc : Continuous positiveDiskPoint :=
      (continuous_subtypeVal.comp (punctureDiskHomeomorph.continuous.comp hf)).subtype_mk _
    exact (continuous_fst.comp ((homeomorphUnitSphereProd ℂ).continuous.comp hc)).prodMk
      ((continuous_snd.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _)
  continuous_invFun := by
    have hr : Continuous hoopRadius := by unfold hoopRadius; fun_prop
    have hh : Continuous hoop := (homeomorphUnitSphereProd ℂ).symm.continuous.comp
      (continuous_fst.prodMk ((hr.comp (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))
    have hd : Continuous hoopInDisk := (continuous_subtypeVal.comp hh).subtype_mk _
    have h := (continuous_subtypeVal.comp (punctureDiskHomeomorph.symm.continuous.comp hd)).prodMk
      (continuous_subtypeVal.comp continuous_snd)
    exact (((h.subtype_mk (fun p ↦ (stripPoint p).val.val.property)).subtype_mk
      (fun p ↦ (stripPoint p).val.property)).subtype_mk (fun p ↦ (stripPoint p).property))

/-- The interval parameter is the actual height in the boundary. -/
@[simp] theorem externalStripHomeomorph_height (p : externalStrip) :
    (externalStripHomeomorph p).2.val = p.val.val.val.2 := by rfl

private theorem hoopRadius_contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ hoopRadius :=
  ((contMDiff_const (c := (1 / 2 : ℝ))).add (contMDiff_id.pow 2)).sqrt (fun x ↦ by
    change 1 / 2 + x ^ 2 ≠ 0
    positivity)

private instance roundedBoundary_isManifold : IsManifold (𝓡 2) ∞ RoundedBoundary :=
  TauCeti.isManifold_boundary roundedCore

private theorem stripAmbient_contMDiff :
    ContMDiff (𝓡 2) ambientModel ∞ (fun p : externalStrip ↦ p.val.val.val) :=
  ((roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
    contMDiff_id).comp contMDiff_subtypeVal

private theorem stripDirection_contMDiff : ContMDiff (𝓡 2) (𝓡 1) ∞ stripDirection := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have hf : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ externalFoot :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff punctureDisk _).mp
      (contMDiff_fst.comp stripAmbient_contMDiff)
  have hz : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p : externalStrip ↦ (punctureDiskHomeomorph (externalFoot p)).val) :=
    (contMDiff_subtypeVal.comp (punctureDiskDiffeomorph.contMDiff.comp hf)).congr
      (fun p ↦ congrArg Subtype.val (punctureDiskDiffeomorph_apply (externalFoot p)).symm)
  have hr := hoopRadius_contMDiff.comp (contMDiff_snd.comp stripAmbient_contMDiff)
  have hrinv := hr.inv₀ (fun p ↦ (hoopRadius_pos p.val.val.val.2).ne')
  let u (p : externalStrip) : ℂ :=
    (hoopRadius p.val.val.val.2)⁻¹ • (punctureDiskHomeomorph (externalFoot p)).val
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u := hrinv.smul hz
  have hunit (p : externalStrip) : u p ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (by
      change ‖(hoopRadius p.val.val.val.2)⁻¹ • (punctureDiskHomeomorph (externalFoot p)).val‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hoopRadius_pos _)),
        externalFoot_norm, inv_mul_cancel₀ (hoopRadius_pos _).ne'])
  refine (hu.codRestrict_sphere hunit).congr (fun p ↦ ?_)
  apply Circle.ext
  change ((homeomorphUnitSphereProd ℂ (positiveDiskPoint p)).1 : ℂ) = u p
  rw [homeomorphUnitSphereProd_apply_fst_coe]
  change ‖(punctureDiskHomeomorph (externalFoot p)).val‖⁻¹ •
    (punctureDiskHomeomorph (externalFoot p)).val = u p
  rw [externalFoot_norm]

private theorem hoopInDisk_contMDiff :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (show Circle × externalHeightInterval → roundDiskOpen from hoopInDisk) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff roundDiskOpen _).mp
  have hθ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × externalHeightInterval ↦ (p.1 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  have ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × externalHeightInterval ↦ p.2.val) :=
    contMDiff_subtypeVal.comp contMDiff_snd
  exact ((hoopRadius_contMDiff.comp ht).smul hθ).congr fun p ↦ by
    change hoopRadius p.2.val • (p.1 : ℂ) = (hoop p).val
    exact (homeomorphUnitSphereProd_symm_apply_coe ℂ
      (p.1, ⟨hoopRadius p.2.val, hoopRadius_pos _⟩)).symm

/-- The external annular strip is smoothly parametrized by angle and height in the
actual rounded boundary (X l.624–632 and l.650–656). -/
def externalStripDiffeomorph :
    externalStrip ≃ₘ⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × externalHeightInterval) where
  toEquiv := externalStripHomeomorph.toEquiv
  contMDiff_toFun := by
    have hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ stripHeight :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff externalHeightInterval _).mp
        (contMDiff_snd.comp stripAmbient_contMDiff)
    exact stripDirection_contMDiff.prodMk hh
  contMDiff_invFun := by
    have ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Circle × externalHeightInterval ↦ p.2.val) :=
      contMDiff_subtypeVal.comp contMDiff_snd
    have hq := contMDiff_subtypeVal.comp
      (punctureDiskDiffeomorph.symm.contMDiff.comp hoopInDisk_contMDiff)
    have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ambientModel ∞
        (fun p : Circle × externalHeightInterval ↦ ((stripPoint p).val.val.val : Ambient)) :=
      (hq.prodMk ht).congr (fun p ↦ Prod.ext
        (congrArg Subtype.val (punctureDiskDiffeomorph_symm_apply (hoopInDisk p)).symm) rfl)
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff externalStrip _).mp
      ((roundedBoundary_contMDiff_iff_ambient (fun p ↦ (stripPoint p).val)).mpr h)

private theorem scaledAngle_mem (t : externalHeightInterval) :
    (Real.pi / 2) * t.val ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hp : 0 < Real.pi / 2 := by positivity
  exact ⟨by linarith [mul_lt_mul_of_pos_left t.property.1 hp],
    by linarith [mul_lt_mul_of_pos_left t.property.2 hp]⟩

/-- A smooth real parameter for the entire height interval, sending zero to zero. -/
def externalHeightDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ externalHeightInterval where
  toFun s := ⟨Real.arctan s / (Real.pi / 2), by
    have hp : 0 < Real.pi / 2 := by positivity
    change -1 < Real.arctan s / (Real.pi / 2) ∧ Real.arctan s / (Real.pi / 2) < 1
    exact ⟨(lt_div_iff₀ hp).mpr (by simpa using (Real.arctan_mem_Ioo s).1),
      (div_lt_iff₀ hp).mpr (by simpa using (Real.arctan_mem_Ioo s).2)⟩⟩
  invFun t := Real.tan ((Real.pi / 2) * t.val)
  left_inv s := by
    change Real.tan ((Real.pi / 2) * (Real.arctan s / (Real.pi / 2))) = s
    rw [show (Real.pi / 2) * (Real.arctan s / (Real.pi / 2)) = Real.arctan s by
      field_simp [Real.pi_ne_zero], Real.tan_arctan]
  right_inv t := by
    apply Subtype.ext
    change Real.arctan (Real.tan ((Real.pi / 2) * t.val)) / (Real.pi / 2) = t.val
    rw [Real.arctan_tan (scaledAngle_mem t).1 (scaledAngle_mem t).2]
    field_simp [Real.pi_ne_zero]
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff externalHeightInterval _).mp
    exact (Real.contDiff_arctan.div_const (Real.pi / 2)).contMDiff
  contMDiff_invFun := by
    intro t
    let angle (t : externalHeightInterval) : ℝ := (Real.pi / 2) * t.val
    change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Real.tan ∘ angle) t
    have hθ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ angle :=
      (contMDiff_const (c := Real.pi / 2)).mul contMDiff_subtypeVal
    have ht : ContDiffAt ℝ ∞ Real.tan (angle t) :=
      Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (scaledAngle_mem t)).ne'
    exact ht.comp_contMDiffAt hθ.contMDiffAt

/-- The normal coordinate uses the rescaled arctangent. -/
theorem externalHeightDiffeomorph_val (s : ℝ) :
    (externalHeightDiffeomorph s).val = Real.arctan s / (Real.pi / 2) := by rfl

@[simp] theorem externalHeightDiffeomorph_zero_val : (externalHeightDiffeomorph 0).val = 0 := by
  change Real.arctan 0 / (Real.pi / 2) = 0
  simp

/-- The external collar of the rounded boundary, with the whole real line as normal
coordinate (X l.624–632 and l.650–656). -/
def externalCollarChart :
    externalStrip ≃ₘ⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) :=
  externalStripDiffeomorph.trans
    ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr externalHeightDiffeomorph.symm)

private def zeroHeight : externalHeightInterval := ⟨0, by change -1 < (0 : ℝ) ∧ 0 < 1; norm_num⟩

/-- The external annulus as a smooth collar into the entire rounded boundary. -/
def externalCuffCollar :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (Circle × ℝ) RoundedBoundary ∞ :=
  externalCollarChart.symm.toPartialDiffeomorph.trans
    (PartialDiffeomorph.subtypeVal _ ∞ externalStrip
      ⟨externalStripDiffeomorph.symm (1, zeroHeight)⟩)

/-- The collar is defined on the entire circle times the real line. -/
@[simp] theorem externalCuffCollar_source : externalCuffCollar.source = univ := by
  rw [externalCuffCollar, PartialDiffeomorph.trans_source]
  simp [Diffeomorph.toPartialDiffeomorph]

/-- The image of the collar is precisely the open strip of heights between `-1` and `1`. -/
@[simp] theorem externalCuffCollar_target : externalCuffCollar.target = externalStrip := by
  rw [externalCuffCollar, PartialDiffeomorph.trans_target]
  simp [Diffeomorph.toPartialDiffeomorph]

/-- The ambient height is the rescaled arctangent of the collar coordinate. -/
theorem externalCuffCollar_height (u : Circle) (s : ℝ) :
    (externalCuffCollar (u, s)).val.val.2 = Real.arctan s / (Real.pi / 2) := by
  rw [externalCuffCollar, PartialDiffeomorph.coe_trans]
  simp only [Function.comp_apply, PartialDiffeomorph.coe_subtypeVal]
  rfl

/-- At every collar height the torus projection is radial in the half-angle disk.
The radius and the external cuff angle are read separately (X l.624–632, l.650–656). -/
theorem externalCuffCollar_disk (u : Circle) (s : ℝ) :
    ∃ z : roundDiskOpen,
      z.val = Real.sqrt (1 / 2 + (externalHeightDiffeomorph s).val ^ 2) • (u : ℂ) ∧
        (externalCuffCollar (u, s)).val.val.1 = (punctureDiskDiffeomorph.symm z).val := by
  refine ⟨hoopInDisk (u, externalHeightDiffeomorph s), rfl, ?_⟩
  rw [externalCuffCollar, PartialDiffeomorph.coe_trans]
  simp only [Function.comp_apply, PartialDiffeomorph.coe_subtypeVal]
  change (stripPoint (u, externalHeightDiffeomorph s)).val.val.val.1 = _
  exact congrArg Subtype.val (punctureDiskDiffeomorph_symm_apply
    (hoopInDisk (u, externalHeightDiffeomorph s))).symm

/-- The torus coordinate retraces the same radius on the two sides of the external
cuff (X l.750–756). -/
theorem externalCuffCollar_torus_neg (u : Circle) (s : ℝ) :
    (externalCuffCollar (u, -s)).val.val.1 = (externalCuffCollar (u, s)).val.val.1 := by
  obtain ⟨p, hp, hpu⟩ := externalCuffCollar_disk u (-s)
  obtain ⟨q, hq, hqu⟩ := externalCuffCollar_disk u s
  have hpq : p = q := by
    apply Subtype.ext
    rw [hp, hq]
    simp [externalHeightDiffeomorph_val, Real.arctan_neg, neg_div]
  rw [hpu, hqu, hpq]

/-- The angular basepoint of the external cuff projects to the real half-angle ray
(X l.750–753). -/
theorem externalCuffCollar_one_torus_snd (s : ℝ) :
    (externalCuffCollar (1, s)).val.val.1.2 = (-1 : Circle) := by
  obtain ⟨z, hz, hz'⟩ := externalCuffCollar_disk 1 s
  rw [hz', punctureDiskDiffeomorph_symm_apply]
  apply punctureDiskHomeomorph_symm_snd_of_im_zero
  rw [hz]
  simp [Complex.real_smul]

/-- The actual smooth external cuff, at height zero on the rounded boundary
(X l.624–632 and l.650–656). -/
def externalCuff : C(Circle, RoundedBoundary) where
  toFun u := (externalStripDiffeomorph.symm (u, zeroHeight)).val
  continuous_toFun := continuous_subtypeVal.comp
    (externalStripDiffeomorph.symm.continuous.comp (continuous_id.prodMk continuous_const))

/-- The height-zero external cuff is embedded. -/
theorem externalCuff_isEmbedding : IsEmbedding externalCuff :=
  IsEmbedding.subtypeVal.comp (externalStripDiffeomorph.symm.toHomeomorph.isEmbedding.comp
    (IsEmbedding.of_leftInverse (f := Prod.fst) (g := fun u : Circle ↦ (u, zeroHeight))
      (fun _ ↦ rfl) continuous_fst (continuous_id.prodMk continuous_const)))

/-- The marked external cuff is smoothly parametrized by the positive angular coordinate. -/
theorem externalCuff_contMDiff : ContMDiff (𝓡 1) (𝓡 2) ∞ externalCuff :=
  contMDiff_subtypeVal.comp (externalStripDiffeomorph.symm.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const))

/-- The central circle of the full annular chart is the actual external cuff. -/
@[simp] theorem externalCuffCollar_zero (u : Circle) :
    externalCuffCollar (u, 0) = externalCuff u := by
  have h : externalHeightDiffeomorph 0 = zeroHeight :=
    Subtype.ext externalHeightDiffeomorph_zero_val
  rw [externalCuffCollar, PartialDiffeomorph.coe_trans]
  simp only [Function.comp_apply, PartialDiffeomorph.coe_subtypeVal]
  unfold Diffeomorph.toPartialDiffeomorph
  change (externalStripDiffeomorph.symm (u, externalHeightDiffeomorph 0)).val =
    (externalStripDiffeomorph.symm (u, zeroHeight)).val
  rw [h]

/-- The range of the external cuff is the whole zero-height locus. -/
theorem range_externalCuff :
    range externalCuff = {p : RoundedBoundary | p.val.val.2 = 0} := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro hp
    have hp₀ : p.val.val.2 = 0 := hp
    let q : externalStrip := ⟨p, by change p.val.val.2 ∈ Ioo (-1 : ℝ) 1; simp [hp₀]⟩
    have h : (externalStripDiffeomorph q).2 = zeroHeight := Subtype.ext hp₀
    refine ⟨(externalStripDiffeomorph q).1, ?_⟩
    change (externalStripDiffeomorph.symm ((externalStripDiffeomorph q).1, zeroHeight)).val = p
    rw [← h, Prod.eta, Diffeomorph.symm_apply_apply]

/-- The positive and negative sheets are disjoint. -/
theorem signedSheets_disjoint :
    Disjoint (signedSheet 1 : Set RoundedBoundary) (signedSheet (-1) : Set RoundedBoundary) := by
  refine disjoint_left.mpr fun p hp hn ↦ ?_
  change 0 < (1 : ℝ) * p.val.val.2 at hp
  change 0 < (-1 : ℝ) * p.val.val.2 at hn
  linarith

/-- The actual external cuff separates the two open punctured tori (X l.652–656). -/
theorem externalCuff_complement :
    (range externalCuff)ᶜ =
      (signedSheet 1 : Set RoundedBoundary) ∪ (signedSheet (-1) : Set RoundedBoundary) := by
  rw [range_externalCuff]
  ext p
  change p.val.val.2 ≠ 0 ↔ 0 < (1 : ℝ) * p.val.val.2 ∨ 0 < (-1 : ℝ) * p.val.val.2
  rw [one_mul, neg_one_mul, neg_pos]
  exact ne_iff_lt_or_gt.trans or_comm


end

end ExoticS4.KnotBar.ProductBar

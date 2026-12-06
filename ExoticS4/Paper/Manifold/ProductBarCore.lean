/-
A compact rounded core for the product handle bar.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarTorus
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Existence

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# A compact model for the product-bar core

The product handle bar of X l.624–632 uses the product of a torus with a disk removed
and an interval. In the square torus use `2 + Re(u) + Re(v)` as a squared radial
coordinate near `(-1, -1)`. The equation `t² + 1/2 ≤ 2 + Re(u) + Re(v)` closes the
interval fibers and rounds their junction with the puncture annulus.
-/

public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

/-- The compact torus coordinates, with a real vertical coordinate. -/
abbrev Ambient := (Circle × Circle) × ℝ

/-- The product model of the ambient three-manifold. -/
abbrev ambientModel := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)

/-- A nonnegative radial function on the torus that vanishes precisely at its puncture.
The value at either cutting circle is at least two. -/
@[expose] def torusRadiusSq (q : Circle × Circle) : ℝ := 2 + (q.1 : ℂ).re + (q.2 : ℂ).re

/-- The rounded boundary is the zero level of this equation (X l.624–632). -/
@[expose] def coreEquation (q : Ambient) : ℝ := q.2 ^ 2 + 1 / 2 - torusRadiusSq q.1

private theorem realPart_contMDiff :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u : Circle ↦ (u : ℂ).re) :=
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  Complex.reCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))

/-- The rounding equation is smooth. -/
theorem coreEquation_contMDiff : ContMDiff ambientModel 𝓘(ℝ, ℝ) ∞ coreEquation :=
  ((contMDiff_snd.pow 2).add contMDiff_const).sub
    ((contMDiff_const.add (realPart_contMDiff.comp (contMDiff_fst.comp contMDiff_fst))).add
      (realPart_contMDiff.comp (contMDiff_snd.comp contMDiff_fst)))

private theorem hasDerivAt_rotate_re (u : Circle) :
    HasDerivAt (fun s : ℝ ↦ ((Circle.exp s * u : Circle) : ℂ).re) (-(u : ℂ).im) 0 := by
  have hf : (fun s : ℝ ↦ ((Circle.exp s * u : Circle) : ℂ).re) =
      fun s : ℝ ↦ Real.cos s * (u : ℂ).re - Real.sin s * (u : ℂ).im := by
    funext s
    simp [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  rw [hf]
  simpa using! ((Real.hasDerivAt_cos 0).mul_const (u : ℂ).re).sub
    ((Real.hasDerivAt_sin 0).mul_const (u : ℂ).im)

private theorem regular_of_curve {q : Ambient} (c : ℝ → Ambient) (h0 : c 0 = q)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) ambientModel c 0) {r : ℝ}
    (hd : HasDerivAt (coreEquation ∘ c) r 0) (hr : r ≠ 0) :
    TauCeti.IsRegularPoint ambientModel 𝓘(ℝ, ℝ) coreEquation q := by
  rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
  intro hz
  have he := mvfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (coreEquation_contMDiff.mdifferentiableAt (by simp)) hc h0 (1 : ℝ)
  have hl : mvfderiv 𝓘(ℝ, ℝ) (coreEquation ∘ c) 0 (1 : ℝ) = r :=
    (TauCeti.mvfderiv_eq_fderiv_apply _ _ _).trans (fderiv_apply_one_eq_deriv.trans hd.deriv)
  exact hr (hl.symm.trans (he.trans (by rw [hz]; exact zero_apply _)))

private theorem realPart_of_im_zero (u : Circle) (h : (u : ℂ).im = 0) :
    (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := by
  have hs := Complex.sq_norm_sub_sq_im (u : ℂ)
  have hsq : (u : ℂ).re ^ 2 = (1 : ℝ) ^ 2 := by simpa [h] using hs.symm
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- At any boundary point either the vertical derivative or a circle rotation derivative
is nonzero. The simultaneous stationary values of the radial function are 0, 2, and 4. -/
theorem coreEquation_regular : TauCeti.IsRegularValue ambientModel 𝓘(ℝ, ℝ) coreEquation 0 := by
  rw [TauCeti.isRegularValue_iff]
  rintro ⟨⟨u, v⟩, t⟩ ht
  if ht₀ : t = 0 then
    if hu : (u : ℂ).im = 0 then
      have hv : (v : ℂ).im ≠ 0 := by
        intro hv
        rcases realPart_of_im_zero u hu with hu' | hu' <;>
          rcases realPart_of_im_zero v hv with hv' | hv' <;>
          norm_num [coreEquation, torusRadiusSq, ht₀, hu', hv'] at ht
      let curve (s : ℝ) : Ambient := ((u, Circle.exp s * v), t)
      refine regular_of_curve curve (by simp [curve])
        ((contMDiff_const.prodMk (contMDiff_circleExp.mul contMDiff_const) |>.prodMk
          contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) ?_ hv
      simpa [curve, Function.comp_def, coreEquation, torusRadiusSq] using
        (hasDerivAt_const (2 + (u : ℂ).re) (x := (0 : ℝ))).add
          (hasDerivAt_rotate_re v) |>.const_sub (t ^ 2 + 1 / 2)
    else
      let curve (s : ℝ) : Ambient := ((Circle.exp s * u, v), t)
      refine regular_of_curve curve (by simp [curve])
        (((contMDiff_circleExp.mul contMDiff_const).prodMk contMDiff_const |>.prodMk
          contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) ?_ hu
      simpa [curve, Function.comp_def, coreEquation, torusRadiusSq] using
        ((hasDerivAt_rotate_re u).const_add 2 |>.add_const (v : ℂ).re).const_sub
          (t ^ 2 + 1 / 2)
  else
    let curve (s : ℝ) : Ambient := ((u, v), t + s)
    refine regular_of_curve (r := 2 * t) curve (by simp [curve])
      ((contMDiff_const.prodMk (contMDiff_const.add contMDiff_id)).mdifferentiableAt
        (n := ∞) (by simp)) ?_ (mul_ne_zero (by norm_num) ht₀)
    simpa [curve, Function.comp_def, coreEquation, mul_comm] using
      ((((hasDerivAt_id (0 : ℝ)).const_add t).pow 2).add_const (1 / 2)).sub_const
        (torusRadiusSq (u, v))

private theorem torusRadiusSq_le (q : Circle × Circle) : torusRadiusSq q ≤ 4 := by
  have h₁ := Complex.re_le_norm (q.1 : ℂ)
  have h₂ := Complex.re_le_norm (q.2 : ℂ)
  simp only [Circle.norm_coe] at h₁ h₂
  unfold torusRadiusSq
  linarith

/-- The compact regular sublevel inside the ambient three-manifold (X l.624–632). -/
@[expose] def roundedCore : Set Ambient := {q | coreEquation q ≤ 0}

/-- Compactness of the rounded core follows from the compact torus base and the bounded
vertical coordinate (X l.624–632). -/
theorem isCompact_roundedCore : IsCompact roundedCore := by
  refine ((isCompact_univ : IsCompact (univ : Set (Circle × Circle))).prod
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
      (isClosed_le coreEquation_contMDiff.continuous continuous_const) ?_
  intro q hq
  have he : q.2 ^ 2 + 1 / 2 ≤ torusRadiusSq q.1 := sub_nonpos.mp hq
  have ht : q.2 ^ 2 < (2 : ℝ) ^ 2 := by linarith [torusRadiusSq_le q.1]
  exact ⟨mem_univ _, abs_le.mp (abs_lt_of_sq_lt_sq ht (by norm_num)).le⟩

instance : CompactSpace roundedCore := isCompact_iff_compactSpace.mp isCompact_roundedCore

theorem ambient_dim :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 2 + 1 := by
  simp [Module.finrank_prod]

instance : ChartedSpace (EuclideanHalfSpace (2 + 1)) roundedCore :=
  TauCeti.scalarRegularSublevelChartedSpace (coreEquation_contMDiff.of_le (by simp))
    coreEquation_regular ambient_dim

/-- The rounded core is a compact smooth three-manifold with boundary. -/
instance : IsManifold (𝓡∂ (2 + 1)) ∞ roundedCore :=
  TauCeti.isManifold_scalarRegularSublevel coreEquation_regular ambient_dim (by simp)
    coreEquation_contMDiff

/-- The boundary of the compact model is precisely the zero set of the rounding equation. -/
theorem roundedCore_boundary :
    (𝓡∂ (2 + 1)).boundary roundedCore = {q | coreEquation q.val = 0} :=
  TauCeti.boundary_scalarRegularSublevel coreEquation_regular ambient_dim (by simp)
    coreEquation_contMDiff

/-- The compact model has a smooth collar on its entire boundary. -/
def roundedCoreCollar : TauCeti.SmoothCollar 2 ∞ roundedCore :=
  Classical.choice (TauCeti.nonempty_smoothCollar (n := 2) (M := roundedCore))

/-- The underlying torus region of each open side of the rounded boundary (X l.652–656). -/
@[expose] def cutTorus : Opens (Circle × Circle) :=
  ⟨{q | 1 / 2 < torusRadiusSq q},
    isOpen_lt continuous_const (by unfold torusRadiusSq; fun_prop)⟩

/-- The smooth boundary supplied by the regular sublevel atlas. -/
abbrev RoundedBoundary := ↥((𝓡∂ (2 + 1)).boundary roundedCore)

private theorem height_sq (p : RoundedBoundary) :
    p.val.val.2 ^ 2 = torusRadiusSq p.val.val.1 - 1 / 2 := by
  have hp := (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
  change p.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq p.val.val.1 = 0 at hp
  linarith

/-- Removing the zero-height external curve separates the boundary by sign of height
(X l.652–656). -/
@[expose] def signedSheet (sign : ℝ) : Opens RoundedBoundary :=
  ⟨{p | 0 < sign * p.val.val.2}, isOpen_lt continuous_const (by fun_prop)⟩

private def sheetPoint (sign : ℝ) (hSign : sign ^ 2 = 1) (q : cutTorus) :
    signedSheet sign :=
  let p : Ambient := (q.val, sign * Real.sqrt (torusRadiusSq q.val - 1 / 2))
  have hg : 0 < torusRadiusSq q.val - 1 / 2 := sub_pos.mpr q.property
  have hp : coreEquation p = 0 := by
    change (sign * Real.sqrt (torusRadiusSq q.val - 1 / 2)) ^ 2 + 1 / 2 -
      torusRadiusSq q.val = 0
    rw [mul_pow, hSign, one_mul, Real.sq_sqrt hg.le]
    ring
  ⟨⟨⟨p, hp.le⟩, by rw [roundedCore_boundary]; exact hp⟩, by
    change 0 < sign * (sign * Real.sqrt (torusRadiusSq q.val - 1 / 2))
    rw [← mul_assoc, ← pow_two, hSign, one_mul]
    exact Real.sqrt_pos.2 hg⟩

/-- Each of the two open sheets is homeomorphic to the same torus with an open end
at the cut. The homeomorphism is the actual torus projection (X l.652–656). -/
def signedSheetHomeomorph (sign : ℝ) (hSign : sign ^ 2 = 1) : signedSheet sign ≃ₜ cutTorus where
  toFun p := ⟨p.val.val.val.1, by
    have hp : 0 < sign * p.val.val.val.2 := p.property
    have hne : p.val.val.val.2 ≠ 0 := fun h ↦ by simp [h] at hp
    have hs := sq_pos_of_ne_zero hne
    rw [height_sq p.val] at hs
    exact sub_pos.mp hs⟩
  invFun := sheetPoint sign hSign
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change (p.val.val.val.1, sign * Real.sqrt (torusRadiusSq p.val.val.val.1 - 1 / 2)) =
      p.val.val.val
    refine Prod.ext rfl ?_
    rw [← height_sq p.val]
    have hp : 0 < sign * p.val.val.val.2 := p.property
    have hh : (sign * p.val.val.val.2) ^ 2 = p.val.val.val.2 ^ 2 := by rw [mul_pow, hSign, one_mul]
    rw [← hh, Real.sqrt_sq hp.le, ← mul_assoc, ← pow_two, hSign, one_mul]
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun q : cutTorus ↦
      (q.val, sign * Real.sqrt (torusRadiusSq q.val - 1 / 2)))
    unfold torusRadiusSq
    fun_prop

private def externalLevelPoint (q : {q : Circle × Circle // torusRadiusSq q = 1 / 2}) :
    {p : RoundedBoundary // p.val.val.2 = 0} :=
  have hq : coreEquation (q.val, 0) = 0 := by simp [coreEquation, q.property]
  ⟨⟨⟨(q.val, 0), hq.le⟩, by rw [roundedCore_boundary]; exact hq⟩, rfl⟩

/-- The zero-height section on the rounded core's boundary projects to the cut circle
of the torus, and the inverse inserts height zero (X l.624–632, l.652–656). -/
def externalLevelHomeomorph :
    {p : RoundedBoundary // p.val.val.2 = 0} ≃ₜ {q : Circle × Circle // torusRadiusSq q = 1 / 2}
    where
  toFun p := ⟨p.val.val.val.1, by have hp := height_sq p.val; rw [p.property] at hp; linarith⟩
  invFun := externalLevelPoint
  left_inv p := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl p.property.symm)))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous
        (fun q : {q : Circle × Circle // torusRadiusSq q = 1 / 2} ↦ (q.val, (0 : ℝ))) :=
      continuous_subtypeVal.prodMk continuous_const
    exact ((h.subtype_mk fun q ↦ (externalLevelPoint q).val.val.property).subtype_mk
      fun q ↦ (externalLevelPoint q).val.property).subtype_mk fun q ↦
        (externalLevelPoint q).property

/-- The open interior of the rounded compact model, in the ambient smooth atlas. -/
@[expose] def roundedInterior : Opens Ambient :=
  ⟨{q | coreEquation q < 0}, isOpen_lt coreEquation_contMDiff.continuous continuous_const⟩

/-- The half-space atlas recognizes the ambient strict sublevel as the core's interior. -/
theorem roundedCore_interior :
    (𝓡∂ (2 + 1)).interior roundedCore = {q | q.val ∈ roundedInterior} :=
  TauCeti.interior_scalarRegularSublevel coreEquation_regular ambient_dim (by simp)
    coreEquation_contMDiff

private def heightLimit (q : cutTorus) : ℝ := Real.sqrt (torusRadiusSq q.val - 1 / 2)

private theorem heightLimit_pos (q : cutTorus) : 0 < heightLimit q :=
  Real.sqrt_pos.2 (sub_pos.mpr q.property)

private theorem heightLimit_sq (q : cutTorus) :
    heightLimit q ^ 2 = torusRadiusSq q.val - 1 / 2 :=
  Real.sq_sqrt (sub_nonneg.mpr q.property.le)

private def interiorProj (x : roundedInterior) : cutTorus :=
  ⟨x.val.1, by
    have hx : x.val.2 ^ 2 + 1 / 2 < torusRadiusSq x.val.1 := sub_neg.mp x.property
    change 1 / 2 < torusRadiusSq x.val.1
    linarith [sq_nonneg x.val.2]⟩

private theorem abs_height_lt (q : roundedInterior) :
    |q.val.2| < heightLimit (interiorProj q) := by
  apply abs_lt_of_sq_lt_sq _ (heightLimit_pos _).le
  rw [heightLimit_sq]
  exact lt_sub_iff_add_lt.mpr (sub_neg.mp q.property)

private abbrev unitHeight := Ioo (-1 : ℝ) 1

private def normalizedHeight (q : roundedInterior) : unitHeight :=
  ⟨q.val.2 / heightLimit (interiorProj q), abs_lt.mp (by
    rw [abs_div, abs_of_pos (heightLimit_pos _), div_lt_one (heightLimit_pos _)]
    exact abs_height_lt q)⟩

private def scaledHeight (p : cutTorus × unitHeight) : roundedInterior :=
  ⟨(p.1.val, p.2.val * heightLimit p.1), by
    have h : |p.2.val * heightLimit p.1| < heightLimit p.1 := by
      rw [abs_mul, abs_of_pos (heightLimit_pos _)]
      exact mul_lt_of_lt_one_left (heightLimit_pos _) (abs_lt.mpr p.2.property)
    have hs := (sq_lt_sq₀ (abs_nonneg _) (heightLimit_pos _).le).2 h
    rw [sq_abs, heightLimit_sq] at hs
    change (p.2.val * heightLimit p.1) ^ 2 + 1 / 2 - torusRadiusSq p.1.val < 0
    linarith⟩

private def heightHomeomorph : roundedInterior ≃ₜ cutTorus × unitHeight where
  toFun q := (interiorProj q, normalizedHeight q)
  invFun := scaledHeight
  left_inv q := Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ (heightLimit_pos _).ne'))
  right_inv p := Prod.ext rfl (Subtype.ext (mul_div_cancel_right₀ _ (heightLimit_pos _).ne'))
  continuous_toFun := by
    have h : Continuous interiorProj :=
      (continuous_fst.comp continuous_subtypeVal).subtype_mk _
    have hₗ : Continuous heightLimit := by unfold heightLimit torusRadiusSq; fun_prop
    exact h.prodMk (((continuous_snd.comp continuous_subtypeVal).div (hₗ.comp h)
      (fun q ↦ (heightLimit_pos (interiorProj q)).ne')).subtype_mk _)
  continuous_invFun := by
    have hₗ : Continuous heightLimit := by unfold heightLimit torusRadiusSq; fun_prop
    exact ((continuous_subtypeVal.comp continuous_fst).prodMk
      ((continuous_subtypeVal.comp continuous_snd).mul (hₗ.comp continuous_fst))).subtype_mk _

/-- The rounded interior is the actual product over the cut torus. The first coordinate
is the ambient torus projection (X l.624–632). -/
def roundedInteriorHomeomorph : roundedInterior ≃ₜ cutTorus × ℝ :=
  heightHomeomorph.trans ((Homeomorph.refl _).prodCongr (orderIsoIooNegOneOne ℝ).symm.toHomeomorph)

@[simp] theorem roundedInteriorHomeomorph_proj (q : roundedInterior) :
    (roundedInteriorHomeomorph q).1.val = q.val.1 := by rfl


private def oppositeCircle : Opens Circle := ⟨{(1 : Circle)}ᶜ, isOpen_compl_singleton⟩

private def axis : Opens ℝ := ⟨Ioo (-Real.sqrt 2) (Real.sqrt 2), isOpen_Ioo⟩

private theorem re_gap_pos (u : oppositeCircle) : 0 < 1 - (u.val : ℂ).re := by
  have hu := Complex.re_le_norm (u.val : ℂ)
  rw [Circle.norm_coe] at hu
  refine sub_pos.mpr (lt_of_le_of_ne hu fun he ↦ u.property (Circle.ext ?_))
  have hi : (u.val : ℂ).im = 0 := by
    have hs := Complex.sq_norm_sub_sq_re (u.val : ℂ)
    rw [Circle.norm_coe, he, sub_self] at hs
    exact pow_eq_zero_iff (n := 2) (by decide) |>.1 hs.symm
  exact Complex.ext (by simpa using he) (by simpa using hi)

private def halfAngle (u : oppositeCircle) : ℝ :=
  (u.val : ℂ).im / Real.sqrt (1 - (u.val : ℂ).re)

private theorem halfAngle_sq (u : oppositeCircle) : halfAngle u ^ 2 = 1 + (u.val : ℂ).re := by
  rw [halfAngle, div_pow, Real.sq_sqrt (re_gap_pos u).le, div_eq_iff (re_gap_pos u).ne']
  have hs := Complex.sq_norm_sub_sq_re (u.val : ℂ)
  rw [Circle.norm_coe] at hs
  linarith only [hs, show (1 + (u.val : ℂ).re) * (1 - (u.val : ℂ).re) =
    1 - (u.val : ℂ).re ^ 2 by ring]

private theorem halfAngle_mem (u : oppositeCircle) : halfAngle u ∈ axis := by
  apply abs_lt.mp
  refine abs_lt_of_sq_lt_sq ?_ (Real.sqrt_nonneg 2)
  rw [halfAngle_sq, Real.sq_sqrt (by norm_num)]
  linarith [re_gap_pos u]

private theorem axis_sq_lt (x : axis) : (x.val : ℝ) ^ 2 < 2 := by
  have h := abs_lt.mpr x.property
  have hp := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) (abs_nonneg x.val))
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs x.val]

private def fromHalfAngle (x : axis) : ℂ :=
  ⟨(x.val : ℝ) ^ 2 - 1, x.val * Real.sqrt (2 - (x.val : ℝ) ^ 2)⟩

private theorem norm_fromHalfAngle (x : axis) : ‖fromHalfAngle x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm]
  change ((x.val : ℝ) ^ 2 - 1) * ((x.val : ℝ) ^ 2 - 1) +
    (x.val * Real.sqrt (2 - (x.val : ℝ) ^ 2)) * (x.val * Real.sqrt (2 - (x.val : ℝ) ^ 2)) = _
  rw [← sq (x.val * Real.sqrt (2 - (x.val : ℝ) ^ 2)), mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr (axis_sq_lt x).le)]
  ring

private def fromHalfAngleCircle (x : axis) : oppositeCircle :=
  ⟨⟨fromHalfAngle x, mem_sphere_zero_iff_norm.mpr (norm_fromHalfAngle x)⟩, fun h ↦ by
    have hr := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    change (x.val : ℝ) ^ 2 - 1 = 1 at hr
    linarith [axis_sq_lt x]⟩

/-- The half-angle coordinate identifies the circle minus the point opposite the puncture
with an open interval. Its square is `1 + Re(z)` (X l.624–632). -/
private def halfAngleHomeomorph : oppositeCircle ≃ₜ axis where
  toFun u := ⟨halfAngle u, halfAngle_mem u⟩
  invFun := fromHalfAngleCircle
  left_inv u := by
    apply Subtype.ext
    apply Circle.ext
    refine Complex.ext ?_ ?_
    · change halfAngle u ^ 2 - 1 = (u.val : ℂ).re
      rw [halfAngle_sq]
      ring
    · change halfAngle u * Real.sqrt (2 - halfAngle u ^ 2) = (u.val : ℂ).im
      rw [halfAngle_sq, show 2 - (1 + (u.val : ℂ).re) = 1 - (u.val : ℂ).re by ring]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (re_gap_pos u)).ne'
  right_inv x := by
    apply Subtype.ext
    change x.val * Real.sqrt (2 - (x.val : ℝ) ^ 2) /
      Real.sqrt (1 - ((x.val : ℝ) ^ 2 - 1)) = x.val
    rw [show 1 - ((x.val : ℝ) ^ 2 - 1) = 2 - (x.val : ℝ) ^ 2 by ring]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (sub_pos.mpr (axis_sq_lt x))).ne'
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_subtypeVal)).div
      (by fun_prop) fun u ↦ (Real.sqrt_pos.2 (re_gap_pos u)).ne'
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous fromHalfAngle
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun x : axis ↦ ((x.val : ℝ) ^ 2 - 1,
        x.val * Real.sqrt (2 - (x.val : ℝ) ^ 2))) by fun_prop)

private theorem halfAngle_contMDiff : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ halfAngle := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : oppositeCircle ↦ (z.val : ℂ)) := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_subtypeVal
  have hRe := Complex.reCLM.contDiff.contMDiff.comp hc
  have hIm := Complex.imCLM.contDiff.contMDiff.comp hc
  exact hIm.div₀ ((contMDiff_const.sub hRe).sqrt (fun z ↦ (re_gap_pos z).ne'))
    (fun z ↦ (Real.sqrt_pos.2 (re_gap_pos z)).ne')

private theorem fromHalfAngle_contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
    (fun x : axis ↦ (fromHalfAngleCircle x).val) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have hx : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : axis → ℝ) := contMDiff_subtypeVal
  have hr := (hx.pow 2).sub (contMDiff_const (c := (1 : ℝ)))
  have hi := hx.mul (((contMDiff_const (c := (2 : ℝ))).sub (hx.pow 2)).sqrt
    (fun x ↦ (sub_pos.mpr (axis_sq_lt x)).ne'))
  have hcast : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ Complex.ofRealCLM :=
    Complex.ofRealCLM.contDiff.contMDiff
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fromHalfAngle :=
    ((hcast.comp hr).add (hi.smul (contMDiff_const (c := Complex.I)))).congr
      (fun x ↦ by
        apply Complex.ext <;> simp [fromHalfAngle, Complex.real_smul, -Complex.ofReal_pow])
  exact h.codRestrict_sphere (fun x ↦ mem_sphere_zero_iff_norm.mpr (norm_fromHalfAngle x))

private theorem re_ge_neg_one (u : Circle) : -1 ≤ (u : ℂ).re := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (u : ℂ))).1
  simpa only [Circle.norm_coe] using h

/-- The puncture disk, including its center, in the torus (X l.624–632). -/
@[expose] def punctureDisk : Opens (Circle × Circle) :=
  ⟨{q | torusRadiusSq q < 2}, isOpen_lt (by unfold torusRadiusSq; fun_prop) continuous_const⟩

private theorem punctureDisk_ne_one (q : punctureDisk) : q.val.1 ≠ 1 ∧ q.val.2 ≠ 1 := by
  have hq : torusRadiusSq q.val < 2 := q.property
  unfold torusRadiusSq at hq
  constructor
  · intro h
    simp only [h, Circle.coe_one, Complex.one_re] at hq
    linarith [re_ge_neg_one q.val.2]
  · intro h
    simp only [h, Circle.coe_one, Complex.one_re] at hq
    linarith [re_ge_neg_one q.val.1]

private def diskX (q : punctureDisk) : oppositeCircle :=
  ⟨q.val.1, (punctureDisk_ne_one q).1⟩

private def diskY (q : punctureDisk) : oppositeCircle :=
  ⟨q.val.2, (punctureDisk_ne_one q).2⟩

private def diskCoord (q : punctureDisk) : ℂ :=
  ⟨halfAngle (diskX q), halfAngle (diskY q)⟩

private theorem diskCoord_sq (q : punctureDisk) : ‖diskCoord q‖ ^ 2 = torusRadiusSq q.val := by
  rw [Complex.sq_norm]
  change halfAngle (diskX q) * halfAngle (diskX q) + halfAngle (diskY q) * halfAngle (diskY q) = _
  rw [← sq, ← sq, halfAngle_sq, halfAngle_sq]
  unfold diskX diskY torusRadiusSq
  ring

/-- The round target of the half-angle puncture chart. -/
@[expose] def roundDiskOpen : Opens ℂ := ⟨Metric.ball 0 (Real.sqrt 2), Metric.isOpen_ball⟩

private abbrev roundDisk := roundDiskOpen

private theorem norm_lt_radius (z : roundDisk) : ‖z.val‖ < Real.sqrt 2 := by
  have h : dist z.val 0 < Real.sqrt 2 := z.property
  rwa [dist_zero_right] at h

private def roundX (z : roundDisk) : axis :=
  ⟨z.val.re, abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (norm_lt_radius z))⟩

private def roundY (z : roundDisk) : axis :=
  ⟨z.val.im, abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (norm_lt_radius z))⟩

private def fromDisk (z : roundDisk) : punctureDisk :=
  ⟨((halfAngleHomeomorph.symm (roundX z)).val, (halfAngleHomeomorph.symm (roundY z)).val), by
    have hn := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mpr (norm_lt_radius z)
    rw [Complex.sq_norm, Real.sq_sqrt (by norm_num)] at hn
    change (2 : ℝ) + ((z.val.re ^ 2) - 1) + ((z.val.im ^ 2) - 1) < 2
    rw [Complex.normSq_apply] at hn
    nlinarith⟩

/-- The half-angle coordinates identify the puncture disk with a round disk of radius
`√2` and make `torusRadiusSq` exactly the squared distance to the center (X l.624–632). -/
def punctureDiskHomeomorph :
    punctureDisk ≃ₜ Metric.ball (0 : ℂ) (Real.sqrt 2) where
  toFun q := ⟨diskCoord q, by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2),
      diskCoord_sq, Real.sq_sqrt (by norm_num)]
    exact q.property⟩
  invFun := fromDisk
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (halfAngleHomeomorph.symm_apply_apply (diskX q)))
      (congrArg Subtype.val (halfAngleHomeomorph.symm_apply_apply (diskY q)))
  right_inv z := by
    apply Subtype.ext
    exact Complex.ext (congrArg Subtype.val (halfAngleHomeomorph.apply_symm_apply (roundX z)))
      (congrArg Subtype.val (halfAngleHomeomorph.apply_symm_apply (roundY z)))
  continuous_toFun := by
    have hX : Continuous diskX := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
    have hY : Continuous diskY := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_subtypeVal.comp (halfAngleHomeomorph.continuous.comp hX)).prodMk
        (continuous_subtypeVal.comp (halfAngleHomeomorph.continuous.comp hY)))).subtype_mk _
  continuous_invFun := by
    have hX : Continuous roundX := (Complex.continuous_re.comp continuous_subtypeVal).subtype_mk _
    have hY : Continuous roundY := (Complex.continuous_im.comp continuous_subtypeVal).subtype_mk _
    exact ((continuous_subtypeVal.comp (halfAngleHomeomorph.symm.continuous.comp hX)).prodMk
      (continuous_subtypeVal.comp (halfAngleHomeomorph.symm.continuous.comp hY))).subtype_mk _

/-- The half-angle puncture chart is a smooth diffeomorphism (X l.624–632). -/
def punctureDiskDiffeomorph :
    punctureDisk ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯ roundDiskOpen where
  toEquiv := punctureDiskHomeomorph.toEquiv
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff roundDiskOpen _).mp
    have hf : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ diskX :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff oppositeCircle _).mp
        (contMDiff_fst.comp contMDiff_subtypeVal)
    have hg : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ diskY :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff oppositeCircle _).mp
        (contMDiff_snd.comp contMDiff_subtypeVal)
    have hcast : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ Complex.ofRealCLM :=
      Complex.ofRealCLM.contDiff.contMDiff
    change ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ diskCoord
    exact ((hcast.comp (halfAngle_contMDiff.comp hf)).add
      ((halfAngle_contMDiff.comp hg).smul (contMDiff_const (c := Complex.I)))).congr
      (fun q ↦ by apply Complex.ext <;> simp [diskCoord, Complex.real_smul])
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff punctureDisk _).mp
    have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ roundX :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff axis _).mp
        (Complex.reCLM.contDiff.contMDiff.comp contMDiff_subtypeVal)
    have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ roundY :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff axis _).mp
        (Complex.imCLM.contDiff.contMDiff.comp contMDiff_subtypeVal)
    exact (fromHalfAngle_contMDiff.comp hf).prodMk (fromHalfAngle_contMDiff.comp hg)

@[simp] theorem punctureDiskDiffeomorph_apply (q : punctureDisk) :
    punctureDiskDiffeomorph q = punctureDiskHomeomorph q := by rfl

@[simp] theorem punctureDiskDiffeomorph_symm_apply (z : roundDiskOpen) :
    punctureDiskDiffeomorph.symm z = punctureDiskHomeomorph.symm z := by rfl

/-- Inverse half-angle coordinates as two complex points of unit norm. -/
theorem punctureDiskDiffeomorph_symm_complex (z : roundDiskOpen) :
    (((punctureDiskDiffeomorph.symm z).val.1 : ℂ),
      ((punctureDiskDiffeomorph.symm z).val.2 : ℂ)) =
    (⟨z.val.re ^ 2 - 1, z.val.re * Real.sqrt (2 - z.val.re ^ 2)⟩,
     ⟨z.val.im ^ 2 - 1, z.val.im * Real.sqrt (2 - z.val.im ^ 2)⟩) := by
  rfl

/-- Smoothness in the intrinsic rounded boundary can be read in the ambient product chart. -/
theorem roundedBoundary_contMDiff_iff_ambient {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} (f : M → RoundedBoundary) :
    ContMDiff I (𝓡 2) ∞ f ↔ ContMDiff I ambientModel ∞ (fun p ↦ (f p).val.val) := by
  have h := TauCeti.contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
    coreEquation_regular ambient_dim (by simp) coreEquation_contMDiff (J := I) le_rfl
    (g := (Subtype.val : RoundedBoundary → roundedCore) ∘ f) (t := univ)
  exact (TauCeti.contMDiff_iff_comp_subtypeVal_boundary (I := I) (f := f)).trans
    (by simpa only [contMDiffOn_univ] using! h.symm)

/-- Either side of the rounded boundary is smoothly identified with the open cut torus
by the torus projection (X l.652–656). -/
def signedSheetDiffeomorph (sign : ℝ) (hSign : sign ^ 2 = 1) :
    signedSheet sign ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ cutTorus where
  toEquiv := (signedSheetHomeomorph sign hSign).toEquiv
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff cutTorus _).mp
    exact contMDiff_fst.comp
      (((roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
        contMDiff_id).comp contMDiff_subtypeVal)
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (signedSheet sign) _).mp
    apply (roundedBoundary_contMDiff_iff_ambient
      (fun q ↦ ((signedSheetHomeomorph sign hSign).symm q).val)).mpr
    have hr : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : cutTorus ↦ torusRadiusSq q.val - 1 / 2) :=
      (((contMDiff_const.add (realPart_contMDiff.comp contMDiff_fst)).add
        (realPart_contMDiff.comp contMDiff_snd)).comp contMDiff_subtypeVal).sub contMDiff_const
    exact contMDiff_subtypeVal.prodMk ((contMDiff_const (c := sign)).mul
      (hr.sqrt fun q ↦ (sub_pos.mpr q.property).ne'))

@[simp] theorem signedSheetDiffeomorph_apply_val (sign : ℝ) (hSign : sign ^ 2 = 1)
    (p : signedSheet sign) : (signedSheetDiffeomorph sign hSign p).val = p.val.val.val.1 := by
  rfl

@[simp] theorem signedSheetDiffeomorph_symm_apply_val (sign : ℝ) (hSign : sign ^ 2 = 1)
    (q : cutTorus) :
    ((signedSheetDiffeomorph sign hSign).symm q).val.val.val =
      (q.val, sign * Real.sqrt (torusRadiusSq q.val - 1 / 2)) := by
  rfl

/-- The circle enclosing the puncture is a round circle in the half-angle coordinates
(X l.624–632, l.652–656). -/
def cutCircleHomeomorph : {q : Circle × Circle // torusRadiusSq q = 1 / 2} ≃ₜ Circle := by
  let S : Set (Circle × Circle) := {q | torusRadiusSq q = 1 / 2}
  let R : Set ℂ := Metric.sphere 0 (Real.sqrt (1 / 2))
  have hS : S ⊆ (punctureDisk : Set (Circle × Circle)) := by
    intro q hq
    change torusRadiusSq q = 1 / 2 at hq
    change torusRadiusSq q < 2
    rw [hq]
    norm_num
  have hR : R ⊆ roundDisk := by
    intro z hz
    have h := Metric.mem_sphere.mp hz
    change dist z 0 < Real.sqrt 2
    rw [h]
    gcongr
    norm_num
  let ex : ↥(((↑) : punctureDisk → Circle × Circle) ⁻¹' S) ≃ₜ S :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by rwa [Subtype.range_coe])
  let ey : ↥(((↑) : roundDisk → ℂ) ⁻¹' R) ≃ₜ R :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by rwa [Subtype.range_coe])
  have he (p : punctureDisk) : p.val ∈ S ↔ (punctureDiskHomeomorph p).val ∈ R := by
    change torusRadiusSq p.val = 1 / 2 ↔ diskCoord p ∈ R
    rw [← diskCoord_sq]
    change ‖diskCoord p‖ ^ 2 = 1 / 2 ↔ dist (diskCoord p) 0 = Real.sqrt (1 / 2)
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  exact ex.symm.trans ((punctureDiskHomeomorph.subtype he).trans
    (ey.trans (TauCeti.sphereCircleHomeomorph 0 (Real.sqrt_pos.2 (by norm_num)))))

/-- The external marking of the rounded product boundary is a circle at height zero
(X l.624–632, l.652–656). -/
def roundedExternalHomeomorph : {p : RoundedBoundary // p.val.val.2 = 0} ≃ₜ Circle :=
  externalLevelHomeomorph.trans cutCircleHomeomorph

/-- The squared puncture radius is continuous in the torus variables. -/
theorem torusRadiusSq_continuous : Continuous torusRadiusSq := by
  unfold torusRadiusSq
  fun_prop

private theorem eq_neg_one_of_re (u : Circle) (h : (u : ℂ).re = -1) : u = -1 := by
  have him : (u : ℂ).im ^ 2 = 0 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe, h]
    norm_num
  exact Circle.ext (Complex.ext (by simpa using h) (by
    have hi := (pow_eq_zero_iff (n := 2) (by decide)).mp him
    simpa using hi))

/-- The puncture is the only point with zero squared radius in the torus
of X l.624–632. -/
theorem torusRadiusSq_pos_iff (q : Circle × Circle) : 0 < torusRadiusSq q ↔ q ≠ (-1, -1) := by
  have h₁ := re_ge_neg_one q.1
  have h₂ := re_ge_neg_one q.2
  unfold torusRadiusSq
  constructor
  · rintro h rfl
    norm_num at h
  · intro h
    by_contra! hc
    have hq₁ : (q.1 : ℂ).re = -1 := by linarith
    have hq₂ : (q.2 : ℂ).re = -1 := by linarith
    exact h (Prod.ext (eq_neg_one_of_re q.1 hq₁) (eq_neg_one_of_re q.2 hq₂))

/-- The disk chart measures the squared puncture radius exactly (X l.624–632). -/
theorem punctureDiskHomeomorph_norm_sq (q : punctureDisk) :
    ‖(punctureDiskHomeomorph q).val‖ ^ 2 = torusRadiusSq q.val :=
  diskCoord_sq q

/-- The real ray in the half-angle disk leaves the second torus coordinate at the puncture
angle (X l.750–753). -/
theorem punctureDiskHomeomorph_symm_snd_of_im_zero
    (w : Metric.ball (0 : ℂ) (Real.sqrt 2)) (hw : w.val.im = 0) :
    (punctureDiskHomeomorph.symm w).val.2 = (-1 : Circle) := by
  apply Circle.ext
  change fromHalfAngle (roundY w) = (-1 : ℂ)
  apply Complex.ext <;> simp [fromHalfAngle, roundY, hw]

end

end ExoticS4.KnotBar.ProductBar

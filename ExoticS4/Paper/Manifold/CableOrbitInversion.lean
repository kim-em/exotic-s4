module

public import ExoticS4.Paper.Manifold.PantsDegree
import ExoticS4.Paper.Manifold.CableSmoothRadius
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Analysis.Complex.UnitDisc.Cylinder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exchanging the two ends of a cable orbit annulus

The ordinary puncture and the outside end are exchanged by the two ordinary
matches of bar 67 (X l.605, 619–623). After the ordinary punctures are moved to
the centers of unit disks, the cone marks have radii (4/9) and (12/13).
The radial change below exchanges the ends and agrees with complex inversion
near the cone marks when combined with angular reversal.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- The product of the two cone radii after centering at the ordinary punctures. -/
def inversionScale : ℝ := 16 / 39

private theorem inversionScale_pos : 0 < inversionScale := by
  norm_num [inversionScale]

private def radialDenominator (r : ℝ) : ℝ :=
  inversionScale * (1 + r / 10) + smoothPositive (r - inversionScale * (1 + r / 10))

private theorem radialDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < radialDenominator r :=
  add_pos_of_pos_of_nonneg (mul_pos inversionScale_pos (by linarith))
    (smoothPositive_nonneg _)

private def upperEndFactor (r : ℝ) : ℝ :=
  1 - smoothPositive (2 * r - 1)

private theorem upperEndFactor_pos {r : ℝ} (hr : r < 1) :
    0 < upperEndFactor r := by
  unfold upperEndFactor
  rcases le_or_gt (2 * r - 1) 0 with h | h
  · rw [smoothPositive_zero_of_nonpos h]
    norm_num
  · linarith [smoothPositive_le_self h.le]

private theorem antitone_upperEndFactor : Antitone upperEndFactor := by
  intro r s h
  exact sub_le_sub_left (monotone_smoothPositive (by linarith)) _

/-- Reverse the radius, sending radius zero to one and one to zero. In the
middle interval around the B cone radius this is exactly ( (16/39)/r ). -/
def invertedRadius (r : ℝ) : ℝ :=
  inversionScale / radialDenominator r * upperEndFactor r

open scoped ContDiff in
private theorem contDiff_radialDenominator : ContDiff ℝ ∞ radialDenominator := by
  unfold radialDenominator
  have ha : ContDiff ℝ ∞ (fun r : ℝ ↦ inversionScale * (1 + r / 10)) := by fun_prop
  exact ha.add (contDiff_smoothPositive.comp (contDiff_id.sub ha))

open scoped ContDiff in
private theorem contDiff_upperEndFactor : ContDiff ℝ ∞ upperEndFactor :=
  contDiff_const.sub (contDiff_smoothPositive.comp (by fun_prop))

open scoped ContDiff in
private theorem contDiffAt_invertedRadius {r : ℝ} (hr : 0 ≤ r) :
    ContDiffAt ℝ ∞ invertedRadius r :=
  (contDiffAt_const.div contDiff_radialDenominator.contDiffAt
    (radialDenominator_pos hr).ne').mul contDiff_upperEndFactor.contDiffAt

private theorem continuousOn_invertedRadius :
    ContinuousOn invertedRadius (Icc (0 : ℝ) 1) :=
  fun _ h ↦ (contDiffAt_invertedRadius h.1).continuousAt.continuousWithinAt

@[simp] theorem invertedRadius_zero : invertedRadius 0 = 1 := by
  unfold invertedRadius radialDenominator upperEndFactor
  rw [smoothPositive_zero_of_nonpos (by norm_num [inversionScale]),
    smoothPositive_zero_of_nonpos (by norm_num)]
  norm_num [inversionScale]

@[simp] theorem invertedRadius_one : invertedRadius 1 = 0 := by
  unfold invertedRadius upperEndFactor
  rw [smoothPositive_eq_self (by norm_num)]
  ring

private theorem radialDenominator_strictMono : StrictMono radialDenominator := by
  intro r s hrs
  have h : r - inversionScale * (1 + r / 10) ≤ s - inversionScale * (1 + s / 10) := by
    unfold inversionScale
    linarith
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) inversionScale_pos)
    (monotone_smoothPositive h)

private theorem strictAntiOn_invertedRadius : StrictAntiOn invertedRadius (Icc (0 : ℝ) 1) := by
  intro r hr s hs h
  have hquot : inversionScale / radialDenominator s < inversionScale / radialDenominator r :=
    div_lt_div_of_pos_left inversionScale_pos (radialDenominator_pos hr.1)
      (radialDenominator_strictMono h)
  have hmul := mul_le_mul_of_nonneg_left (antitone_upperEndFactor h.le)
    (div_nonneg inversionScale_pos.le (radialDenominator_pos hs.1).le)
  exact hmul.trans_lt (mul_lt_mul_of_pos_right hquot (upperEndFactor_pos (h.trans_le hs.2)))

open scoped ContDiff in
private theorem deriv_invertedRadius_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv invertedRadius r < 0 := by
  let a : ℝ → ℝ := fun t ↦ inversionScale * (1 + t / 10)
  let g : ℝ → ℝ := fun t ↦ smoothPositive (t - a t)
  have ha : HasDerivAt a (inversionScale / 10) r := by
    convert (((hasDerivAt_id r).div_const 10).const_add 1).const_mul inversionScale using 1
    · funext t
      dsimp [a, id]
    · ring
  have hg : ContDiff ℝ ∞ g := by
    exact contDiff_smoothPositive.comp (contDiff_id.sub (by dsimp [a]; fun_prop))
  have hgm : Monotone g := by
    intro x y hxy
    exact monotone_smoothPositive (by dsimp [a]; unfold inversionScale; linarith)
  have hden : HasDerivAt radialDenominator (inversionScale / 10 + deriv g r) r :=
    ha.add ((hg.differentiable (by simp)).differentiableAt.hasDerivAt)
  have hpos : 0 < inversionScale / 10 + deriv g r :=
    add_pos_of_pos_of_nonneg (div_pos inversionScale_pos (by norm_num)) hgm.deriv_nonneg
  have hu : HasDerivAt upperEndFactor (deriv upperEndFactor r) r :=
    (contDiff_upperEndFactor.differentiable (by simp)).differentiableAt.hasDerivAt
  have hnonpos := antitone_upperEndFactor.deriv_nonpos (x := r)
  have hd := radialDenominator_pos hr.1.le
  have hf := ((hasDerivAt_const r inversionScale).div hden hd.ne').mul hu
  rw [show deriv invertedRadius r = _ from hf.deriv, zero_mul, zero_sub]
  exact add_neg_of_neg_of_nonpos
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos inversionScale_pos hpos)) (sq_pos_of_pos hd))
      (upperEndFactor_pos hr.2))
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg inversionScale_pos.le hd.le) hnonpos)

private theorem mapsTo_invertedRadius : MapsTo invertedRadius (Icc (0 : ℝ) 1) (Icc 0 1) := by
  intro r hr
  have h := strictAntiOn_invertedRadius.antitoneOn
  simpa using And.intro (h hr (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hr.2)
    (h (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hr hr.1)

private def closedRadiusInversion : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun r ↦
    ⟨invertedRadius r, mapsTo_invertedRadius r.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro r s h
      exact Subtype.ext
        ((strictAntiOn_invertedRadius.injOn r.property s.property) (congrArg Subtype.val h))
    · intro s
      have hs : s.val ∈ Icc (invertedRadius 1) (invertedRadius 0) := by
        simpa only [invertedRadius_zero, invertedRadius_one] using s.property
      obtain ⟨r, hr, he⟩ :=
        intermediate_value_Icc' (zero_le_one' ℝ) continuousOn_invertedRadius hs
      exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuousOn_invertedRadius.comp_continuous
      continuous_subtypeVal Subtype.property).subtype_mk _)

private theorem invertedRadius_mem_Ioo (r : Icc (0 : ℝ) 1) :
    r.val ∈ Ioo (0 : ℝ) 1 ↔ (closedRadiusInversion r).val ∈ Ioo (0 : ℝ) 1 := by
  change _ ↔ invertedRadius r.val ∈ Ioo (0 : ℝ) 1
  constructor
  · intro hr
    have h := strictAntiOn_invertedRadius
    simpa using And.intro (h r.property (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hr.right)
      (h (show (0 : ℝ) ∈ Icc 0 1 by norm_num) r.property hr.left)
  · intro hr
    exact ⟨lt_of_le_of_ne r.property.left (by
      intro he
      simpa [← he] using hr.2),
      lt_of_le_of_ne r.property.right (by
        intro he
        simpa [he] using hr.1)⟩

private def openInClosed :
    Ioo (0 : ℝ) 1 ≃ₜ { r : Icc (0 : ℝ) 1 // r.val ∈ Ioo (0 : ℝ) 1 } where
  toFun r := ⟨⟨r, r.property.left.le, r.property.right.le⟩, r.property⟩
  invFun r := ⟨r.val.val, r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The radial homeomorphism interchanging the two ends of the annulus. -/
public def radiusInversion : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
  openInClosed.trans
    ((closedRadiusInversion.subtype invertedRadius_mem_Ioo).trans openInClosed.symm)

@[simp] theorem radiusInversion_val (r : Ioo (0 : ℝ) 1) :
    (radiusInversion r).val = invertedRadius r := rfl

private abbrev radialInterval : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

private instance : Nonempty radialInterval := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩

/-- The radius exchange as a partial map on the real line. -/
private def radiusChart : OpenPartialHomeomorph ℝ ℝ :=
  let E := radialInterval.openPartialHomeomorphSubtypeCoe inferInstance
  E.symm.trans (radiusInversion.transOpenPartialHomeomorph E)

private theorem radiusChart_source : radiusChart.source = Ioo 0 1 := by
  simp [radiusChart, Homeomorph.transOpenPartialHomeomorph, radialInterval]

private theorem radiusChart_target : radiusChart.target = Ioo 0 1 := by
  simp [radiusChart, Homeomorph.transOpenPartialHomeomorph, radialInterval]

private theorem radiusChart_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radiusChart r = invertedRadius r := by
  change ((radiusInversion ((radialInterval.openPartialHomeomorphSubtypeCoe
    inferInstance).symm r)).val) = _
  rw [radiusInversion_val]
  have ht : r ∈ (radialInterval.openPartialHomeomorphSubtypeCoe inferInstance).target := by
    simpa [radialInterval] using hr
  exact congrArg invertedRadius ((radialInterval.openPartialHomeomorphSubtypeCoe
    inferInstance).right_inv ht)

private theorem radiusChart_inv_val (r : Ioo (0 : ℝ) 1) :
    radiusChart.symm r.val = (radiusInversion.symm r).val := by
  change ((radiusInversion.symm ((radialInterval.openPartialHomeomorphSubtypeCoe
    inferInstance).symm r.val)).val) = _
  exact congrArg (fun t : Ioo (0 : ℝ) 1 ↦ (radiusInversion.symm t).val)
    ((radialInterval.openPartialHomeomorphSubtypeCoe inferInstance).left_inv (mem_univ r))

open scoped ContDiff in
private theorem contDiffAt_radiusChart_symm {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ radiusChart.symm r := by
  have ht : r ∈ radiusChart.target := radiusChart_target.symm ▸ hr
  have hs : radiusChart.symm r ∈ Ioo (0 : ℝ) 1 :=
    radiusChart_source ▸ radiusChart.map_target ht
  have hm : ∀ᶠ x in nhds (radiusChart.symm r), x ∈ Ioo (0 : ℝ) 1 :=
    isOpen_Ioo.mem_nhds hs
  have hnear : radiusChart =ᶠ[nhds (radiusChart.symm r)] invertedRadius :=
    hm.mono fun _ h ↦ radiusChart_eq h
  have hf := contDiffAt_invertedRadius hs.1.le
  exact radiusChart.contDiffAt_symm_deriv (deriv_invertedRadius_neg hs).ne ht
    ((hf.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq hnear)
    (hf.congr_of_eventuallyEq hnear)

/-- The radial homeomorphism is exact inversion on an open neighborhood of the B cone radius. -/
theorem invertedRadius_eq_div {r : ℝ} (hr : 11 / 25 < r) (hs : r < 1 / 2) :
    invertedRadius r = inversionScale / r := by
  have hden : 1 / 100 ≤ r - inversionScale * (1 + r / 10) := by
    unfold inversionScale
    linarith
  rw [invertedRadius, radialDenominator, upperEndFactor,
    smoothPositive_eq_self hden, smoothPositive_zero_of_nonpos (by linarith)]
  simp

@[simp] theorem invertedRadius_cone : invertedRadius (4 / 9) = 12 / 13 := by
  rw [invertedRadius_eq_div (by norm_num) (by norm_num)]
  norm_num [inversionScale]

open Metric TauCeti

private abbrev PuncturedDisc := ↥(ball (0 : ℂ) 1 \ {0})

/-- Angular reversal and radial inversion interchange the ends of the punctured
disc. In the region containing the marked cone the formula is complex inversion. -/
def puncturedDiscInversion : PuncturedDisc ≃ₜ PuncturedDisc :=
  Complex.UnitDisc.puncturedPolar.trans
    (((Homeomorph.inv Circle).prodCongr radiusInversion).trans
      Complex.UnitDisc.puncturedPolar.symm)

/-- On a band about the cone point the end exchange is the holomorphic inversion
with scale equal to the product of the cone radii (X l.619–623). -/
theorem puncturedDiscInversion_eq_div (z : PuncturedDisc)
    (hr : 11 / 25 < ‖z.val‖) (hs : ‖z.val‖ < 1 / 2) :
    (puncturedDiscInversion z).val = (inversionScale : ℂ) / z.val := by
  have hz : z.val ≠ 0 := by simpa using z.property.right
  change (Complex.UnitDisc.puncturedPolar.symm
    (((Complex.UnitDisc.puncturedPolar z).1)⁻¹,
      radiusInversion (Complex.UnitDisc.puncturedPolar z).2)).val = _
  simp only [Complex.UnitDisc.puncturedPolar_symm_apply, radiusInversion_val,
    Complex.UnitDisc.puncturedPolar_apply_snd, invertedRadius_eq_div hr hs, Circle.coe_inv,
    Complex.UnitDisc.puncturedPolar_apply_fst, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_inv, mul_inv_rev]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

private def polarExchange (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  (f ‖z‖ : ℂ) * (PantsShear.phase z)⁻¹

private theorem polarExchange_contDiffAt {f : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hf : ContDiffAt ℝ ∞ f ‖z‖) : ContDiffAt ℝ ∞ (polarExchange f) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) z := contDiffAt_norm ℂ hz
  have hs := (PantsShear.contDiffOn_phase z hz).contDiffAt
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz)
  have hp : PantsShear.phase z ≠ 0 :=
    div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hf.comp z hn)).mul (hs.inv hp)

private theorem puncturedDiscInversion_val (z : PuncturedDisc) :
    (puncturedDiscInversion z).val = polarExchange invertedRadius z.val := by
  change (Complex.UnitDisc.puncturedPolar.symm
    (((Complex.UnitDisc.puncturedPolar z).1)⁻¹, radiusInversion
      (Complex.UnitDisc.puncturedPolar z).2)).val = _
  simp only [polarExchange, Complex.UnitDisc.puncturedPolar_symm_apply, radiusInversion_val,
    Complex.UnitDisc.puncturedPolar_apply_snd, Circle.coe_inv,
    Complex.UnitDisc.puncturedPolar_apply_fst, Complex.real_smul, Complex.ofReal_inv,
    PantsShear.phase, div_eq_mul_inv, mul_comm ((‖z.val‖ : ℂ)⁻¹)]

private theorem puncturedDiscInversion_symm_val (z : PuncturedDisc) :
    (puncturedDiscInversion.symm z).val = polarExchange radiusChart.symm z.val := by
  change (Complex.UnitDisc.puncturedPolar.symm
    (((Complex.UnitDisc.puncturedPolar z).1)⁻¹, radiusInversion.symm
      (Complex.UnitDisc.puncturedPolar z).2)).val = _
  rw [polarExchange, ← Complex.UnitDisc.puncturedPolar_apply_snd, radiusChart_inv_val]
  simp only [Complex.UnitDisc.puncturedPolar_symm_apply, Circle.coe_inv,
    Complex.UnitDisc.puncturedPolar_apply_fst, Complex.real_smul, Complex.ofReal_inv,
    PantsShear.phase, div_eq_mul_inv, mul_comm ((‖z.val‖ : ℂ)⁻¹)]

private def normalizeDisk (c : ℂ) (r : ℝ) (hr : 0 < r) :
    ball c r ≃ₜ Complex.UnitDisc where
  toFun z := Complex.UnitDisc.mk ((z.val - c) / (r : ℂ)) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact dist_eq_norm z.val c ▸ z.property)
  invFun z := ⟨(r : ℂ) * (z : ℂ) + c, by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]
    exact z.norm_lt_one⟩
  left_inv z := by
    apply Subtype.ext
    change (r : ℂ) * ((z.val - c) / (r : ℂ)) + c = z.val
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), sub_add_cancel]
  right_inv z := by
    apply Complex.UnitDisc.coe_injective
    change (((r : ℂ) * (z : ℂ) + c) - c) / (r : ℂ) = z
    simp [Complex.ofReal_ne_zero.mpr hr.ne']
  continuous_toFun := Complex.UnitDisc.isEmbedding_coe.continuous_iff.mpr
    ((continuous_subtypeVal.sub continuous_const).div_const _)
  continuous_invFun := ((continuous_const.mul Complex.UnitDisc.continuous_coe).add
    continuous_const).subtype_mk _

private def puncturedDiscCoordinates (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) :
    ↥(ball c r \ {a.val}) ≃ₜ PuncturedDisc :=
  let n := normalizeDisk c r hr
  let e := n.trans (unitDiscMoebiusHomeomorph (n a))
  let h := e.subtype (p := fun z : ball c r ↦ z.val ≠ a.val)
    (q := fun z : Complex.UnitDisc ↦ (z : ℂ) ≠ 0) (by
    intro z
    change z.val ≠ a.val ↔ (unitDiscMoebiusHomeomorph (n a) (n z) : ℂ) ≠ 0
    rw [unitDiscMoebiusHomeomorph_apply]
    have hz : ((unitDiscMoebius (n a) (n z) : Complex.UnitDisc) : ℂ) = 0 ↔ n z = n a := by
      simpa only [Complex.UnitDisc.coe_zero] using
        (Complex.UnitDisc.coe_injective.eq_iff (a := unitDiscMoebius (n a) (n z)) (b := 0)).trans
          (unitDiscMoebius_eq_zero_iff (n a) (n z))
    simp only [ne_eq, hz, n.injective.eq_iff, Subtype.val_inj])
  let b : ↥(ball c r \ {a.val}) ≃ₜ {z : ball c r // z.val ≠ a.val} :=
    { toFun := fun z ↦
        ⟨⟨z.val, z.property.left⟩, fun hz ↦ z.property.right (mem_singleton_iff.mpr hz)⟩
      invFun := fun z ↦ ⟨z.val.val, z.val.property, fun hz ↦ z.property (mem_singleton_iff.mp hz)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtypeVal.subtype_mk _ }
  let d : {z : Complex.UnitDisc // (z : ℂ) ≠ 0} ≃ₜ PuncturedDisc :=
    { toFun := fun z ↦ ⟨z.val, mem_ball_zero_iff.mpr z.val.norm_lt_one,
        fun hz ↦ z.property (mem_singleton_iff.mp hz)⟩
      invFun := fun z ↦ ⟨Complex.UnitDisc.mk z.val (mem_ball_zero_iff.mp z.property.left),
        fun hz ↦ z.property.right (mem_singleton_iff.mpr hz)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (Complex.UnitDisc.continuous_coe.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := by
        apply Continuous.subtype_mk
        rw [Complex.UnitDisc.isEmbedding_coe.continuous_iff]
        exact continuous_subtypeVal }
  b.trans (h.trans d)

/-- The B orbit disk after recentering on its ordinary puncture at 1. -/
public def bOrbitCoordinates : ↥(ball (0 : ℂ) (9 / 4) \ {1}) ≃ₜ ↥(ball (0 : ℂ) 1 \ {0}) :=
  puncturedDiscCoordinates 0 (9 / 4) (by norm_num) ⟨1, by norm_num [mem_ball_zero_iff]⟩

/-- The C orbit disk after recentering on its ordinary puncture at 2. -/
public def cOrbitCoordinates : ↥(ball (1 : ℂ) (3 / 2) \ {2}) ≃ₜ ↥(ball (0 : ℂ) 1 \ {0}) :=
  puncturedDiscCoordinates 1 (3 / 2) (by norm_num) ⟨2, by
    rw [mem_ball, dist_eq_norm, show (2 : ℂ) - 1 = 1 by norm_num, norm_one]
    norm_num⟩

/-- The base homeomorphism for the two ordinary ends of the cable bar
(X Table 2, l.605, 619–623). -/
public def swappedOrbitDisks : ↥(ball (0 : ℂ) (9 / 4) \ {1}) ≃ₜ
    ↥(ball (1 : ℂ) (3 / 2) \ {2}) :=
  bOrbitCoordinates.trans (puncturedDiscInversion.trans cOrbitCoordinates.symm)

/-- In the two centered orbit disks the exchange inverts the circle and reverses
the radial interval. Thus it interchanges the two ordinary ends (X l.605, 619–623). -/
public theorem swappedOrbitDisks_polar (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    Complex.UnitDisc.puncturedPolar (cOrbitCoordinates (swappedOrbitDisks z)) =
      (((Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).1)⁻¹,
        radiusInversion (Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).2) := by
  change Complex.UnitDisc.puncturedPolar
    (cOrbitCoordinates (cOrbitCoordinates.symm (puncturedDiscInversion (bOrbitCoordinates z)))) = _
  rw [Homeomorph.apply_symm_apply]
  change Complex.UnitDisc.puncturedPolar (Complex.UnitDisc.puncturedPolar.symm _) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem puncturedDiscCoordinates_val (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) (z : ↥(ball c r \ {a.val})) :
    (puncturedDiscCoordinates c r hr a z).val =
      (unitDiscMoebius (normalizeDisk c r hr a)
        (normalizeDisk c r hr ⟨z.val, z.property.left⟩) : ℂ) := by
  change (unitDiscMoebiusHomeomorph (normalizeDisk c r hr a)
    (normalizeDisk c r hr ⟨z.val, z.property.left⟩) : ℂ) = _
  rw [unitDiscMoebiusHomeomorph_apply]

private theorem puncturedDiscCoordinates_symm_val (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) (z : PuncturedDisc) :
    ((puncturedDiscCoordinates c r hr a).symm z).val =
      (r : ℂ) * (unitDiscMoebius (-(normalizeDisk c r hr a))
        (Complex.UnitDisc.mk z.val (mem_ball_zero_iff.mp z.property.left)) : ℂ) + c := by
  change (r : ℂ) * ((unitDiscMoebiusHomeomorph (normalizeDisk c r hr a)).symm
    (Complex.UnitDisc.mk z.val (mem_ball_zero_iff.mp z.property.left)) : ℂ) + c = _
  rw [unitDiscMoebiusHomeomorph_symm, unitDiscMoebiusHomeomorph_apply]

private def orbitToCentered (c : ℂ) (r : ℝ) (a : ball c r) (z : ℂ) : ℂ :=
  let u := (z - c) / (r : ℂ)
  let v := (a.val - c) / (r : ℂ)
  (u - v) / (1 - (starRingEnd ℂ) v * u)

private def orbitFromCentered (c : ℂ) (r : ℝ) (a : ball c r) (z : ℂ) : ℂ :=
  let v := (a.val - c) / (r : ℂ)
  (r : ℂ) * ((z + v) / (1 + (starRingEnd ℂ) v * z)) + c

private theorem orbitToCentered_val (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) (z : ↥(ball c r \ {a.val})) :
    orbitToCentered c r a z.val = (puncturedDiscCoordinates c r hr a z).val := by
  rw [puncturedDiscCoordinates_val, coe_unitDiscMoebius]
  rfl

private theorem orbitFromCentered_val (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) (z : PuncturedDisc) :
    orbitFromCentered c r a z.val = ((puncturedDiscCoordinates c r hr a).symm z).val := by
  rw [puncturedDiscCoordinates_symm_val, coe_unitDiscMoebius,
    Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_mk]
  simp only [orbitFromCentered, sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add]
  rfl

private theorem orbitToCentered_contDiffAt (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) {z : ℂ} (hz : z ∈ ball c r) :
    ContDiffAt ℝ ∞ (orbitToCentered c r a) z := by
  let u : ℂ → ℂ := fun w ↦ (w - c) / (r : ℂ)
  let v := (a.val - c) / (r : ℂ)
  have hU : ContDiff ℝ ∞ u := by dsimp [u]; fun_prop
  have hv : ‖v‖ < 1 := (normalizeDisk c r hr a).norm_lt_one
  have hu : ‖u z‖ < 1 := (normalizeDisk c r hr ⟨z, hz⟩).norm_lt_one
  have hd : ‖(starRingEnd ℂ) v * u z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv.le).trans_lt hu
  have hnum : ContDiffAt ℝ ∞ (fun w ↦ u w - v) z := hU.contDiffAt.sub contDiffAt_const
  have hden : ContDiffAt ℝ ∞ (fun w ↦ 1 - (starRingEnd ℂ) v * u w) z :=
    contDiffAt_const.sub (contDiffAt_const.mul hU.contDiffAt)
  have hi : ContDiffAt ℝ ∞ (fun w ↦ (1 - (starRingEnd ℂ) v * u w)⁻¹) z :=
    ContDiffAt.fun_inv (𝕜 := ℝ) (f := fun w ↦ 1 - (starRingEnd ℂ) v * u w)
      hden (isUnit_one_sub_of_norm_lt_one hd).ne_zero
  change ContDiffAt ℝ ∞ (fun w : ℂ ↦ (u w - v) / (1 - (starRingEnd ℂ) v * u w)) z
  simpa only [div_eq_mul_inv] using hnum.mul hi

private theorem orbitFromCentered_contDiffAt (c : ℂ) (r : ℝ) (hr : 0 < r)
    (a : ball c r) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (orbitFromCentered c r a) z := by
  let v := (a.val - c) / (r : ℂ)
  have hv : ‖v‖ < 1 := (normalizeDisk c r hr a).norm_lt_one
  have hd : ‖-((starRingEnd ℂ) v * z)‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv.le).trans_lt hz
  have hden : 1 + (starRingEnd ℂ) v * z ≠ 0 := by
    simpa only [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hd).ne_zero
  have hn : ContDiffAt ℝ ∞ (fun w ↦ w + v) z := contDiffAt_id.add contDiffAt_const
  have hd' : ContDiffAt ℝ ∞ (fun w ↦ 1 + (starRingEnd ℂ) v * w) z :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hi : ContDiffAt ℝ ∞ (fun w ↦ (1 + (starRingEnd ℂ) v * w)⁻¹) z :=
    ContDiffAt.fun_inv (𝕜 := ℝ) (f := fun w ↦ 1 + (starRingEnd ℂ) v * w) hd' hden
  have hquot : ContDiffAt ℝ ∞ (fun w ↦ (w + v) / (1 + (starRingEnd ℂ) v * w)) z := by
    simpa only [div_eq_mul_inv] using hn.mul hi
  exact (contDiffAt_const.mul hquot).add contDiffAt_const

private def bOrdinary : ball (0 : ℂ) (9 / 4) := ⟨1, by norm_num [mem_ball_zero_iff]⟩

private def cOrdinary : ball (1 : ℂ) (3 / 2) :=
  ⟨2, by rw [mem_ball, dist_eq_norm, show (2 : ℂ) - 1 = 1 by norm_num, norm_one]; norm_num⟩

/-- The orbit exchange evaluated in the plane. It agrees with the restricted map
on the B orbit disk (X l.619–623). -/
public def swapOrbits (z : ℂ) : ℂ :=
  orbitFromCentered 1 (3 / 2) cOrdinary
    (polarExchange invertedRadius (orbitToCentered 0 (9 / 4) bOrdinary z))

/-- The inverse evaluated in the plane, on the C orbit disk. -/
public def swapOrbitsInv (z : ℂ) : ℂ :=
  orbitFromCentered 0 (9 / 4) bOrdinary
    (polarExchange radiusChart.symm (orbitToCentered 1 (3 / 2) cOrdinary z))

public theorem swappedOrbitDisks_eq (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    (swappedOrbitDisks z).val = swapOrbits z.val := by
  rw [swapOrbits, orbitToCentered_val 0 (9 / 4) (by norm_num) bOrdinary z,
    ← puncturedDiscInversion_val, orbitFromCentered_val 1 (3 / 2) (by norm_num) cOrdinary]
  rfl

public theorem swappedOrbitDisks_symm_eq (z : ↥(ball (1 : ℂ) (3 / 2) \ {2})) :
    (swappedOrbitDisks.symm z).val = swapOrbitsInv z.val := by
  rw [swapOrbitsInv, orbitToCentered_val 1 (3 / 2) (by norm_num) cOrdinary z,
    ← puncturedDiscInversion_symm_val, orbitFromCentered_val 0 (9 / 4) (by norm_num) bOrdinary]
  rfl

public theorem contDiffAt_swapOrbits {z : ℂ} (hz : z ∈ ball (0 : ℂ) (9 / 4) \ {1}) :
    ContDiffAt ℝ ∞ swapOrbits z := by
  let b := bOrbitCoordinates ⟨z, hz⟩
  have hb : orbitToCentered 0 (9 / 4) bOrdinary z = b.val :=
    orbitToCentered_val 0 (9 / 4) (by norm_num) bOrdinary ⟨z, hz⟩
  have hbn : b.val ≠ 0 := by simpa using b.property.2
  apply ContDiffAt.comp z
  · apply orbitFromCentered_contDiffAt 1 (3 / 2) (by norm_num)
    rw [hb, ← puncturedDiscInversion_val]
    exact mem_ball_zero_iff.mp (puncturedDiscInversion b).property.1
  · have hpolar : ContDiffAt ℝ ∞ (polarExchange invertedRadius)
        (orbitToCentered 0 (9 / 4) bOrdinary z) := by
      rw [hb]
      exact polarExchange_contDiffAt hbn (contDiffAt_invertedRadius (norm_nonneg _))
    exact hpolar.comp z (orbitToCentered_contDiffAt 0 (9 / 4) (by norm_num) _ hz.1)

public theorem contDiffAt_swapOrbitsInv {z : ℂ} (hz : z ∈ ball (1 : ℂ) (3 / 2) \ {2}) :
    ContDiffAt ℝ ∞ swapOrbitsInv z := by
  let c := cOrbitCoordinates ⟨z, hz⟩
  have hc : orbitToCentered 1 (3 / 2) cOrdinary z = c.val :=
    orbitToCentered_val 1 (3 / 2) (by norm_num) cOrdinary ⟨z, hz⟩
  have hcn : c.val ≠ 0 := by simpa using c.property.2
  apply ContDiffAt.comp z
  · apply orbitFromCentered_contDiffAt 0 (9 / 4) (by norm_num)
    rw [hc, ← puncturedDiscInversion_symm_val]
    exact mem_ball_zero_iff.mp (puncturedDiscInversion.symm c).property.1
  · have hpolar : ContDiffAt ℝ ∞ (polarExchange radiusChart.symm)
        (orbitToCentered 1 (3 / 2) cOrdinary z) := by
      rw [hc]
      exact polarExchange_contDiffAt hcn (contDiffAt_radiusChart_symm
        ⟨norm_pos_iff.mpr hcn, mem_ball_zero_iff.mp c.property.1⟩)
    exact hpolar.comp z (orbitToCentered_contDiffAt 1 (3 / 2) (by norm_num) _ hz.1)

public theorem bOrbitCoordinates_val (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    (bOrbitCoordinates z).val = ((4 / 9 : ℂ) * (z.val - 1)) / (1 - (16 / 81 : ℂ) * z.val) := by
  rw [bOrbitCoordinates, puncturedDiscCoordinates_val, coe_unitDiscMoebius]
  change ((z.val - 0) / ((9 / 4 : ℝ) : ℂ) - (1 - 0) / ((9 / 4 : ℝ) : ℂ)) /
    (1 - (starRingEnd ℂ) ((1 - 0) / ((9 / 4 : ℝ) : ℂ)) * ((z.val - 0) / ((9 / 4 : ℝ) : ℂ))) = _
  push_cast
  simp only [sub_zero, map_div₀, map_one, map_ofNat]
  ring

public theorem cOrbitCoordinates_symm_val (z : ↥(ball (0 : ℂ) 1 \ {0})) :
    (cOrbitCoordinates.symm z).val =
      (2 + (13 / 6 : ℂ) * z.val) / (1 + (2 / 3 : ℂ) * z.val) := by
  rw [cOrbitCoordinates, puncturedDiscCoordinates_symm_val, coe_unitDiscMoebius,
    Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_mk]
  change ((3 / 2 : ℝ) : ℂ) *
    ((z.val - -((2 - 1) / ((3 / 2 : ℝ) : ℂ))) /
      (1 - (starRingEnd ℂ) (-((2 - 1) / ((3 / 2 : ℝ) : ℂ))) * z.val)) + 1 = _
  have hn := mem_ball_zero_iff.mp z.property.left
  have hsmall : ‖(2 / 3 : ℂ) * z.val‖ < 1 := by
    rw [norm_mul, norm_div]
    norm_num [Complex.norm_ofNat]
    nlinarith
  have hden : 1 + (2 / 3 : ℂ) * z.val ≠ 0 := by
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (x := -((2 / 3 : ℂ) * z.val)) (by simpa using hsmall)).ne_zero
  have hden' : (3 : ℂ) + z.val * 2 ≠ 0 := by
    convert mul_ne_zero (show (3 : ℂ) ≠ 0 by norm_num) hden using 1
    ring
  push_cast
  simp only [map_neg, map_div₀, map_sub, map_one, map_ofNat]
  ring_nf
  field_simp [hden']
  ring

private abbrev BDisk := ↥(ball (0 : ℂ) (9 / 4) \ {1})

private def bCone : BDisk := ⟨0, by simp⟩

private theorem norm_bOrbitCoordinates_cone : ‖(bOrbitCoordinates bCone).val‖ = 4 / 9 := by
  rw [bOrbitCoordinates_val]
  change ‖((4 / 9 : ℂ) * (0 - 1)) / (1 - (16 / 81 : ℂ) * 0)‖ = _
  norm_num [norm_div, Complex.norm_ofNat]

private theorem swappedOrbitDisks_val (z : BDisk)
    (hr : 11 / 25 < ‖(bOrbitCoordinates z).val‖) (hs : ‖(bOrbitCoordinates z).val‖ < 1 / 2) :
    (swappedOrbitDisks z).val =
      z.val * ((130 / 81 : ℂ) / ((925 / 1053 : ℂ) * z.val - 5 / 13)) := by
  let w := puncturedDiscInversion (bOrbitCoordinates z)
  have hz₁ : z.val - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ z.property.right (mem_singleton_iff.mpr h))
  have hzNorm := mem_ball_zero_iff.mp z.property.left
  have hzSmall : ‖(16 / 81 : ℂ) * z.val‖ < 1 := by
    rw [norm_mul, norm_div]
    norm_num [Complex.norm_ofNat]
    nlinarith
  have hzDen := (isUnit_one_sub_of_norm_lt_one hzSmall).ne_zero
  have hw : w.val * (z.val - 1) = (12 / 13 : ℂ) * (1 - (16 / 81 : ℂ) * z.val) := by
    change (puncturedDiscInversion (bOrbitCoordinates z)).val * (z.val - 1) = _
    rw [puncturedDiscInversion_eq_div _ hr hs, bOrbitCoordinates_val]
    push_cast [inversionScale]
    field_simp
    ring
  have hd : (1 + (2 / 3 : ℂ) * w.val) * (z.val - 1) =
      (925 / 1053 : ℂ) * z.val - 5 / 13 := by
    rw [add_mul, one_mul, mul_assoc, hw]
    ring
  have hn : (2 + (13 / 6 : ℂ) * w.val) * (z.val - 1) =
      z.val * (130 / 81 : ℂ) := by
    rw [add_mul, mul_assoc, hw]
    ring
  change (cOrbitCoordinates.symm w).val = _
  rw [cOrbitCoordinates_symm_val, ← hd, ← mul_div_assoc, ← hn, mul_div_mul_right _ _ hz₁]

/-- The cable end exchange takes the cone point to the cone point. -/
public theorem swappedOrbitDisks_zero (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) (hz : z.val = 0) :
    (swappedOrbitDisks z).val = 0 := by
  have hz' : z = bCone := Subtype.ext hz
  rw [hz', swappedOrbitDisks_val]
  · exact zero_mul _
  · rw [norm_bOrbitCoordinates_cone]
    norm_num
  · rw [norm_bOrbitCoordinates_cone]
    norm_num

private def orbitMultiplier (z : BDisk) : ℂ :=
  if z.val = 0 then -(338 / 81 : ℂ) else (swappedOrbitDisks z).val / z.val

private theorem orbitMultiplier_eq (z : BDisk) :
    (swappedOrbitDisks z).val = z.val * orbitMultiplier z := by
  by_cases h : z.val = 0
  · simp only [h, zero_mul, swappedOrbitDisks_zero z h]
  · rw [orbitMultiplier, ite_eq_right h, mul_div_cancel₀ _ h]

private theorem orbitMultiplier_ne_zero (z : BDisk) : orbitMultiplier z ≠ 0 := by
  by_cases h : z.val = 0
  · rw [orbitMultiplier, ite_eq_left h]
    norm_num
  · rw [orbitMultiplier, ite_eq_right h]
    apply div_ne_zero _ h
    intro hz
    have he : swappedOrbitDisks z = swappedOrbitDisks bCone :=
      Subtype.ext (hz.trans (swappedOrbitDisks_zero bCone rfl).symm)
    exact h (congrArg Subtype.val (swappedOrbitDisks.injective he))

private theorem continuous_orbitMultiplier : Continuous orbitMultiplier := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hbase : Continuous (fun u : BDisk ↦ (swappedOrbitDisks u).val) :=
    continuous_subtypeVal.comp swappedOrbitDisks.continuous
  by_cases hz : z.val = 0
  · have hzc : z = bCone := Subtype.ext hz
    subst z
    let f : BDisk → ℂ := fun u ↦ (130 / 81 : ℂ) / ((925 / 1053 : ℂ) * u.val - 5 / 13)
    have hd : Continuous (fun u : BDisk ↦ (925 / 1053 : ℂ) * u.val - 5 / 13) :=
      (continuous_const.mul continuous_subtypeVal).sub continuous_const
    have hn : (925 / 1053 : ℂ) * bCone.val - 5 / 13 ≠ 0 := by
      change (925 / 1053 : ℂ) * 0 - 5 / 13 ≠ 0
      norm_num
    have hconst : ContinuousAt (fun _ : BDisk ↦ (130 / 81 : ℂ)) bCone := continuousAt_const
    have hf : ContinuousAt f bCone := hconst.div (hd.continuousAt (x := bCone)) hn
    apply hf.congr
    have hnorm : Continuous (fun u : BDisk ↦ ‖(bOrbitCoordinates u).val‖) :=
      (continuous_subtypeVal.comp bOrbitCoordinates.continuous).norm
    have hopen :
        IsOpen {u : BDisk | 11 / 25 < ‖(bOrbitCoordinates u).val‖ ∧
            ‖(bOrbitCoordinates u).val‖ < 1 / 2} :=
      (isOpen_lt (continuous_const (y := (11 / 25 : ℝ))) hnorm).inter
        (isOpen_lt hnorm (continuous_const (y := (1 / 2 : ℝ))))
    have hnear := hopen.mem_nhds (x := bCone) (by
      change 11 / 25 < ‖(bOrbitCoordinates bCone).val‖ ∧ ‖(bOrbitCoordinates bCone).val‖ < 1 / 2
      rw [norm_bOrbitCoordinates_cone]
      norm_num)
    filter_upwards [hnear] with u hu
    by_cases h : u.val = 0
    · rw [orbitMultiplier, ite_eq_left h]
      dsimp [f]
      rw [h]
      norm_num
    · rw [orbitMultiplier, ite_eq_right h, swappedOrbitDisks_val u hu.left hu.right,
        mul_div_cancel_left₀ _ h]
  · apply (hbase.continuousAt.div continuous_subtypeVal.continuousAt hz).congr
    have hnear : {u : BDisk | u.val ≠ 0} ∈ nhds z :=
      (isOpen_ne_fun continuous_subtypeVal continuous_const).mem_nhds hz
    filter_upwards [hnear] with u hu
    exact (ite_eq_right hu).symm

/-- The nonvanishing ratio of the swapped orbit coordinate to its B coordinate,
extended continuously at the cone. This is the factor for the weighted section lift. -/
public def swappedOrbitMultiplier : C(↥(ball (0 : ℂ) (9 / 4) \ {1}), ℂ) :=
  ⟨orbitMultiplier, continuous_orbitMultiplier⟩

public theorem swappedOrbitMultiplier_ne_zero (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    swappedOrbitMultiplier z ≠ 0 :=
  orbitMultiplier_ne_zero z

public theorem swappedOrbitDisks_eq_mul (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    (swappedOrbitDisks z).val = z.val * swappedOrbitMultiplier z :=
  orbitMultiplier_eq z

/-- The multiplier evaluated in the plane, with its extended value at the cone. -/
public def swapOrbitFactor (z : ℂ) : ℂ :=
  if z = 0 then -(338 / 81 : ℂ) else swapOrbits z / z

public theorem swappedOrbitMultiplier_eq (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    swappedOrbitMultiplier z = swapOrbitFactor z.val := by
  change orbitMultiplier z = _
  simp only [orbitMultiplier, swapOrbitFactor, swappedOrbitDisks_eq]

public theorem contDiffAt_swapOrbitFactor {z : ℂ} (hz : z ∈ ball (0 : ℂ) (9 / 4) \ {1}) :
    ContDiffAt ℝ ∞ swapOrbitFactor z := by
  by_cases h : z = 0
  · subst z
    let f : ℂ → ℂ := fun w ↦ (130 / 81 : ℂ) / ((925 / 1053 : ℂ) * w - 5 / 13)
    have hn : (925 / 1053 : ℂ) * 0 - 5 / 13 ≠ 0 := by norm_num
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (925 / 1053 : ℂ) * w - 5 / 13) 0 := by fun_prop
    have hi : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((925 / 1053 : ℂ) * w - 5 / 13)⁻¹) 0 :=
      ContDiffAt.fun_inv (𝕜 := ℝ) (f := fun w : ℂ ↦ (925 / 1053 : ℂ) * w - 5 / 13) hd hn
    have hf : ContDiffAt ℝ ∞ f 0 := by
      have hc : ContDiffAt ℝ ∞ (fun _ : ℂ ↦ (130 / 81 : ℂ)) 0 := contDiffAt_const
      simpa only [f, div_eq_mul_inv] using hc.mul hi
    apply hf.congr_of_eventuallyEq
    let u := orbitToCentered 0 (9 / 4) bOrdinary
    have hu : ContinuousAt (fun w ↦ ‖u w‖) 0 :=
      (orbitToCentered_contDiffAt 0 (9 / 4) (by norm_num) bOrdinary hz.1).continuousAt.norm
    have he : ‖u 0‖ = 4 / 9 := by
      rw [show u 0 = (bOrbitCoordinates bCone).val from
        orbitToCentered_val 0 (9 / 4) (by norm_num) bOrdinary bCone]
      exact norm_bOrbitCoordinates_cone
    have hlo : ∀ᶠ w in nhds (0 : ℂ), 11 / 25 < ‖u w‖ :=
      (continuousAt_const.eventually_lt hu) (by rw [he]; norm_num)
    have hhi : ∀ᶠ w in nhds (0 : ℂ), ‖u w‖ < 1 / 2 :=
      (hu.eventually_lt continuousAt_const) (by rw [he]; norm_num)
    have hm : ∀ᶠ w in nhds (0 : ℂ), w ∈ ball (0 : ℂ) (9 / 4) \ {1} :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds hz
    filter_upwards [hlo, hhi, hm] with w hl hh hw
    by_cases hw₀ : w = 0
    · subst w
      norm_num [swapOrbitFactor, f]
    · let x : BDisk := ⟨w, hw⟩
      have hu' : u w = (bOrbitCoordinates x).val :=
        orbitToCentered_val 0 (9 / 4) (by norm_num) bOrdinary x
      rw [hu'] at hl hh
      rw [swapOrbitFactor, ite_eq_right hw₀, ← swappedOrbitDisks_eq x,
        swappedOrbitDisks_val x hl hh]
      exact mul_div_cancel_left₀ _ hw₀
  · have hf : ContDiffAt ℝ ∞ (fun w ↦ swapOrbits w / w) z := by
      simpa only [div_eq_mul_inv] using (contDiffAt_swapOrbits hz).mul (contDiffAt_inv ℝ h)
    apply hf.congr_of_eventuallyEq
    have hm : ∀ᶠ w in nhds z, w ≠ 0 :=
      (isOpen_ne_fun continuous_id continuous_const).mem_nhds h
    exact hm.mono fun w hw ↦ ite_eq_right hw

private theorem bOrbitCoordinates_norm_gt (z : BDisk) (hz : ‖z.val‖ = 121 / 64) :
    3 / 5 < ‖(bOrbitCoordinates z).val‖ := by
  let d := 1 - (16 / 81 : ℂ) * z.val
  have hsmall : ‖(16 / 81 : ℂ) * z.val‖ < 1 := by
    rw [norm_mul, hz]
    norm_num [norm_div, Complex.norm_ofNat]
  have hd : d ≠ 0 := (isUnit_one_sub_of_norm_lt_one hsmall).ne_zero
  rw [bOrbitCoordinates_val, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hd)]
  apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
  have hsq : Complex.normSq z.val = (121 / 64 : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hz]
  have hre := Complex.re_le_norm z.val
  rw [hz] at hre
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, map_mul]
  change (3 / 5 : ℝ) ^ 2 * Complex.normSq d <
    Complex.normSq (4 / 9 : ℂ) * Complex.normSq (z.val - 1)
  simp only [d, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im]
  have hdre : (16 / 81 : ℂ).re = 16 / 81 := by norm_num
  have hdim : (16 / 81 : ℂ).im = 0 := by norm_num
  have hcre : (4 / 9 : ℂ).re = 4 / 9 := by norm_num
  have hcim : (4 / 9 : ℂ).im = 0 := by norm_num
  rw [hdre, hdim, hcre, hcim, Complex.normSq_apply] at *
  nlinarith

private theorem cOrbitCoordinates_symm_re_gt (w : PuncturedDisc)
    (hw : ‖w.val‖ < 2 / 3) : 1 < (cOrbitCoordinates.symm w).val.re := by
  let d := 1 + (2 / 3 : ℂ) * w.val
  have hs : ‖(2 / 3 : ℂ) * w.val‖ < 1 := by
    rw [norm_mul]
    norm_num [norm_div, Complex.norm_ofNat]
    nlinarith
  have hd : d ≠ 0 := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -((2 / 3 : ℂ) * w.val))
    exact (by simpa only [sub_neg_eq_add, norm_neg] using (h (by rw [norm_neg]; exact hs)).ne_zero)
  have he : (cOrbitCoordinates.symm w).val - 1 =
      (1 + (3 / 2 : ℂ) * w.val) / d := by
    rw [cOrbitCoordinates_symm_val]
    change (2 + (13 / 6 : ℂ) * w.val) / d - 1 = _
    field_simp [hd]
    dsimp only [d]
    ring
  have hpos : 0 < ((1 + (3 / 2 : ℂ) * w.val) / d).re := by
    rw [Complex.div_re, ← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr hd)
    have hre := neg_le_of_abs_le (Complex.abs_re_le_norm w.val)
    have hpoly := mul_pos (show 0 < 1 - (3 / 2 : ℝ) * ‖w.val‖ by linarith)
      (show 0 < 1 - (2 / 3 : ℝ) * ‖w.val‖ by linarith)
    simp only [d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    have hcre : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    have hcim : (3 / 2 : ℂ).im = 0 := by norm_num
    have hdre : (2 / 3 : ℂ).re = 2 / 3 := by norm_num
    have hdim : (2 / 3 : ℂ).im = 0 := by norm_num
    rw [hcre, hcim, hdre, hdim]
    have hnorm := Complex.normSq_eq_norm_sq w.val
    rw [Complex.normSq_apply] at hnorm
    nlinarith
  rw [← he, Complex.sub_re, Complex.one_re] at hpos
  linarith

/-- The actual B-node orbit circle is sent into the ordinary-puncture chart
on the C side (X l.786–792). -/
public theorem swappedOrbitDisks_re_gt (z : ↥(ball (0 : ℂ) (9 / 4) \ {1}))
    (hz : ‖z.val‖ = 121 / 64) :
    1 < (swappedOrbitDisks z).val.re := by
  let w := bOrbitCoordinates z
  have hw : 3 / 5 < ‖w.val‖ := bOrbitCoordinates_norm_gt z hz
  have hwb : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property.1
  have hm := strictAntiOn_invertedRadius (show (3 / 5 : ℝ) ∈ Icc 0 1 by norm_num)
    ⟨(by positivity : 0 ≤ ‖w.val‖), hwb.le⟩ hw
  have hbound : invertedRadius (3 / 5) < 2 / 3 := by
    unfold invertedRadius upperEndFactor radialDenominator
    rw [smoothPositive_eq_self (by norm_num [inversionScale]),
      smoothPositive_eq_self (by norm_num)]
    norm_num [inversionScale]
  change 1 < (cOrbitCoordinates.symm (puncturedDiscInversion w)).val.re
  apply cOrbitCoordinates_symm_re_gt
  have hrad : ‖(puncturedDiscInversion w).val‖ = invertedRadius ‖w.val‖ := by
    rw [← Complex.UnitDisc.puncturedPolar_apply_snd]
    change ((Complex.UnitDisc.puncturedPolar (Complex.UnitDisc.puncturedPolar.symm
      (((Homeomorph.inv Circle).prodCongr radiusInversion)
        (Complex.UnitDisc.puncturedPolar w)))).2 : ℝ) = _
    rw [Homeomorph.apply_symm_apply]
    change (radiusInversion (Complex.UnitDisc.puncturedPolar w).2).val = _
    rw [radiusInversion_val, Complex.UnitDisc.puncturedPolar_apply_snd]
  rw [hrad]
  exact hm.trans hbound

/-- Read the ordinary-chart bound in an equal orbit coordinate. -/
public theorem swappedOrbitDisks_re_gt_of_eq (z : ↥(ball (0 : ℂ) (9 / 4) \ {1}))
    {w : ℂ} (he : w = (swappedOrbitDisks z).val) (hz : ‖z.val‖ = 121 / 64) :
    1 < w.re := by
  subst w
  exact swappedOrbitDisks_re_gt z hz

public theorem phase_mul_div_ne_neg {z n d : ℂ} (hz : z ≠ 0)
    (hn : 0 < n.re) (hd : 0 < d.re) :
    PantsShear.phase (z * n / d) ≠ -PantsShear.phase z := by
  have hdn : d ≠ 0 := by
    intro he
    simp [he] at hd
  have hnn : n ≠ 0 := by
    intro he
    simp [he] at hn
  let m := ‖z * n / d‖
  have hm : 0 < m := norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hz hnn) hdn)
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  intro h
  change z * n / d / (m : ℂ) = -(z / (‖z‖ : ℂ)) at h
  have he : n * (‖z‖ : ℂ) = -((m : ℂ) * d) := by
    field_simp [hdn, Complex.ofReal_ne_zero.mpr hm.ne',
      Complex.ofReal_ne_zero.mpr hz'.ne'] at h
    simpa only [mul_comm d (m : ℂ)] using h
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul,
    Complex.neg_re] at hr
  nlinarith [mul_pos hn hz', mul_pos hm hd]

public theorem positive_factor_re {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm w).trans_lt hw)

private def bDirection : C(BDisk, Circle) :=
  ⟨fun z ↦ (Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).1,
    (Complex.UnitDisc.puncturedPolar.continuous.comp bOrbitCoordinates.continuous).fst⟩

private theorem coe_puncturedPolar_phase (z : PuncturedDisc) :
    ((Complex.UnitDisc.puncturedPolar z).1 : ℂ) = PantsShear.phase z.val := by
  rw [Complex.UnitDisc.puncturedPolar_apply_fst, Complex.real_smul, Complex.ofReal_inv,
    PantsShear.phase, div_eq_mul_inv, mul_comm]

private theorem puncturedDiscInversion_phase (z : PuncturedDisc) :
    PantsShear.phase (puncturedDiscInversion z).val =
      ((Complex.UnitDisc.puncturedPolar z).1 : ℂ)⁻¹ := by
  rw [← coe_puncturedPolar_phase]
  change ((Complex.UnitDisc.puncturedPolar (Complex.UnitDisc.puncturedPolar.symm
    (((Homeomorph.inv Circle).prodCongr radiusInversion)
      (Complex.UnitDisc.puncturedPolar z)))).1 : ℂ) = _
  rw [Homeomorph.apply_symm_apply]
  exact Circle.coe_inv _

open scoped unitInterval in
/-- On the B-node radius a negative orbit turn becomes a positive winding
around the ordinary C puncture (X l.605, 786–792). -/
public theorem degree_swappedOrbitDisks {z : ↥(ball (0 : ℂ) (9 / 4) \ {1})} {u v : Circle}
    (γ : Path z z) (μ : Path u u) (ν : Path v v)
    (hγ : ∀ t, (γ t).val = (121 / 64 : ℂ) * (μ t : ℂ))
    (hν : ∀ t, (ν t : ℂ) = PantsShear.phase ((swappedOrbitDisks (γ t)).val - 2)) :
    Circle.degree ν = -Circle.degree μ := by
  let β := γ.map bDirection.continuous
  have hβ : Circle.degree β = Circle.degree μ := by
    apply Circle.degree_eq_of_forall_ne_neg
    intro t h
    let x := (γ t).val
    have hxnorm : ‖x‖ = 121 / 64 := by
      change ‖(γ t).val‖ = _
      rw [hγ, norm_mul, Circle.norm_coe, mul_one]
      norm_num [norm_div, Complex.norm_ofNat]
    have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxnorm]; norm_num)
    have hc : ((β t : Circle) : ℂ) = PantsShear.phase (bOrbitCoordinates (γ t)).val :=
      coe_puncturedPolar_phase _
    have hphase : PantsShear.phase x = μ t := by
      change PantsShear.phase (γ t).val = _
      rw [hγ]
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        PantsShear.phase_pos_mul (by norm_num : (0 : ℝ) < 121 / 64) (μ t)
    have hn : 0 < (((4 / 9 : ℂ) * (1 - x⁻¹))).re := by
      have hsmall : ‖x⁻¹‖ < 1 := by rw [norm_inv, hxnorm]; norm_num
      have hpos := positive_factor_re hsmall
      rw [show (4 / 9 : ℂ) = ((4 / 9 : ℝ) : ℂ) by norm_num]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    have hd : 0 < (1 - (16 / 81 : ℂ) * x).re := by
      apply positive_factor_re
      rw [norm_mul, hxnorm]
      norm_num [norm_div, Complex.norm_ofNat]
    have hb : (bOrbitCoordinates (γ t)).val =
        x * ((4 / 9 : ℂ) * (1 - x⁻¹)) / (1 - (16 / 81 : ℂ) * x) := by
      rw [bOrbitCoordinates_val]
      congr 1
      change (4 / 9 : ℂ) * (x - 1) = _
      field_simp [hx]
    exact (phase_mul_div_ne_neg hx hn hd) (by
      rw [← hb, ← hc, hphase]
      exact congrArg (fun c : Circle ↦ (c : ℂ)) h)
  have hνβ : Circle.degree ν = Circle.degree β.inv := by
    apply Circle.degree_eq_of_forall_ne_neg
    intro t h
    let w := puncturedDiscInversion (bOrbitCoordinates (γ t))
    have hw : w.val ≠ 0 := fun he ↦ w.property.2 (Set.mem_singleton_iff.mpr he)
    have hwNorm : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property.1
    have hsmall : ‖(2 / 3 : ℂ) * w.val‖ < 1 := by
      rw [norm_mul]
      norm_num [norm_div, Complex.norm_ofNat]
      nlinarith
    have hd := positive_factor_re (w := -((2 / 3 : ℂ) * w.val))
      (by rw [norm_neg]; exact hsmall)
    rw [sub_neg_eq_add] at hd
    have hden : 1 + (2 / 3 : ℂ) * w.val ≠ 0 := by
      intro he
      simp [he] at hd
    have hv : (swappedOrbitDisks (γ t)).val - 2 =
        w.val * (5 / 6 : ℂ) / (1 + (2 / 3 : ℂ) * w.val) := by
      change (cOrbitCoordinates.symm w).val - 2 = _
      rw [cOrbitCoordinates_symm_val]
      apply (eq_div_iff hden).mpr
      rw [sub_mul, div_mul_cancel₀ _ hden]
      ring
    exact (phase_mul_div_ne_neg hw (by norm_num : (0 : ℝ) < (5 / 6 : ℂ).re) hd) (by
      rw [← hv, ← hν, puncturedDiscInversion_phase]
      exact congrArg (fun c : Circle ↦ (c : ℂ)) h)
  rw [hνβ, Circle.degree_inv, hβ]

private theorem bOrbitCoordinates_near_one (z : BDisk) (hz : ‖z.val-1‖ < 1 / 4) :
    ‖(bOrbitCoordinates z).val‖ ≤ (2 / 3) * ‖z.val-1‖ := by
  let d := 1 - (16 / 81 : ℂ) * z.val
  have hn := norm_sub_norm_le z.val (1 : ℂ)
  rw [norm_one] at hn
  have hd := norm_sub_norm_le (1 : ℂ) ((16 / 81 : ℂ) * z.val)
  rw [norm_one,norm_mul] at hd
  norm_num [norm_div,Complex.norm_ofNat] at hd
  have hd' : (2 / 3 : ℝ) ≤ ‖d‖ := by dsimp [d]; linarith
  rw [bOrbitCoordinates_val,norm_div,norm_mul,div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd')]
  norm_num [norm_div,Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hd' (norm_nonneg (z.val-1))]

private theorem invertedRadius_near_zero {r : ℝ} (hr : 0 ≤ r) (hs : r < 1 / 6) :
    invertedRadius r = 1 / (1 + r / 10) := by
  unfold invertedRadius radialDenominator upperEndFactor inversionScale
  rw [smoothPositive_zero_of_nonpos (by linarith : r - 16 / 39 * (1 + r / 10) ≤ 0),
    smoothPositive_zero_of_nonpos (by linarith : 2*r - 1 ≤ 0)]
  field_simp [show 1+r/10 ≠ 0 by positivity]
  ring

private theorem cOrbitCoordinates_outer_depth (w : PuncturedDisc) :
    3 / 2 - ‖(cOrbitCoordinates.symm w).val - 1‖ ≤ 15 * (1 - ‖w.val‖) := by
  let d := 1 + (2 / 3 : ℂ) * w.val
  let n := ‖(cOrbitCoordinates.symm w).val - 1‖
  have hw : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property.1
  have hn : n < 3 / 2 := by
    simpa only [n, mem_ball, dist_eq_norm] using (cOrbitCoordinates.symm w).property.1
  have hd := norm_sub_norm_le (1 : ℂ) (-((2 / 3 : ℂ) * w.val))
  rw [norm_one,norm_neg,sub_neg_eq_add,norm_mul] at hd
  norm_num [norm_div,Complex.norm_ofNat] at hd
  have hd' : (1 / 3 : ℝ) ≤ ‖d‖ := by dsimp [d]; linarith
  have hd₀ : d ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : ((cOrbitCoordinates.symm w).val - 1) * d = 1 + (3 / 2 : ℂ)*w.val := by
    rw [cOrbitCoordinates_symm_val]
    change ((_ / d) - 1) * d = _
    field_simp [hd₀]
    dsimp [d]
    ring
  have hnorm := congrArg (fun x : ℂ ↦ ‖x‖^2) he
  change ‖_ * d‖^2 = _ at hnorm
  rw [norm_mul,mul_pow] at hnorm
  change n^2 * ‖d‖^2 = ‖1 + (3 / 2 : ℂ)*w.val‖^2 at hnorm
  have hid : (9 / 4 : ℝ)*‖d‖^2 - ‖1+(3 / 2 : ℂ)*w.val‖^2 = 5 / 4*(1-‖w.val‖^2) := by
    simp only [d,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
    norm_num
    ring
  have hn₀ : 0 ≤ n := norm_nonneg _
  have hs : 0 ≤ 9 / 4 - n^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hn₀)]
  have hd₂ : 1 / 9 ≤ ‖d‖^2 := by nlinarith [sq_nonneg (‖d‖-1/3)]
  have ha := mul_le_mul_of_nonneg_left hd₂ hs
  have hl : 3 / 2 - n ≤ (2 / 3) * (9 / 4 - n^2) := by
    nlinarith [mul_nonneg hn₀ (sub_nonneg.mpr hn.le)]
  change 3 / 2 - n ≤ _
  nlinarith [sq_nonneg (1-‖w.val‖)]

/-- The entire B disk of radius one quarter about the ordinary hole lands
in the fixed C cuff. Its positive distance to the outer orbit boundary is
at most the distance to the original B puncture (X l.605, 619–623). -/
public theorem swappedOrbitDisks_fixedCuff_depth (z : ↥(ball (0 : ℂ) (9 / 4) \ {1}))
    (hz : ‖z.val-1‖ < 1 / 4) :
    0 < 3 / 2 - ‖(swappedOrbitDisks z).val-1‖ ∧
      3 / 2 - ‖(swappedOrbitDisks z).val-1‖ ≤ ‖z.val-1‖ := by
  let r := ‖(bOrbitCoordinates z).val‖
  let w := cOrbitCoordinates (swappedOrbitDisks z)
  have hr : r ≤ (2 / 3) * ‖z.val-1‖ := bOrbitCoordinates_near_one z hz
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hs : r < 1 / 6 := by linarith
  have hw := congrArg (fun q : Circle × Ioo (0 : ℝ) 1 ↦ q.2.val) (swappedOrbitDisks_polar z)
  simp only [Complex.UnitDisc.puncturedPolar_apply_snd,radiusInversion_val] at hw
  change ‖w.val‖ = invertedRadius r at hw
  rw [invertedRadius_near_zero hr₀ hs] at hw
  have he := (eq_div_iff (by positivity : 1 + r / 10 ≠ 0)).mp hw
  have hw₁ : ‖w.val‖ ≤ 1 := (mem_ball_zero_iff.mp w.property.1).le
  have hd := cOrbitCoordinates_outer_depth w
  rw [show cOrbitCoordinates.symm w = swappedOrbitDisks z from cOrbitCoordinates.symm_apply_apply _] at hd
  have hb : ‖(swappedOrbitDisks z).val-1‖ < 3 / 2 := by
    simpa only [mem_ball,dist_eq_norm] using (swappedOrbitDisks z).property.1
  exact ⟨sub_pos.mpr hb,by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hw₁)]⟩

/-- Approaching the B puncture forces the matched C orbit radius to the
outer boundary, with arbitrary angular coordinate. -/
public theorem swappedOrbitDisks_tendsto_outer {ι : Type*} {l : Filter ι}
    (z : ι → ↥(ball (0 : ℂ) (9 / 4) \ {1})) (hz : Filter.Tendsto (fun j ↦ (z j).val) l (𝓝 1)) :
    Filter.Tendsto (fun j ↦ ‖(swappedOrbitDisks (z j)).val-1‖) l (𝓝 (3 / 2 : ℝ)) := by
  have ht : Filter.Tendsto (fun j ↦ ‖(z j).val-1‖) l (𝓝 0) := by
    simpa using (hz.sub_const 1).norm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4), ht.eventually_lt_const hε] with j hj he
  obtain ⟨hpos,hle⟩ := swappedOrbitDisks_fixedCuff_depth (z j) hj
  simpa only [Real.dist_eq,abs_of_neg (sub_neg.mpr (sub_pos.mp hpos)),neg_sub] using hle.trans_lt he

end

end ExoticS4.KnotBar.CableBar

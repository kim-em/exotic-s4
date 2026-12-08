import ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
import ExoticS4.Paper.Manifold.ProductBarPantsPlane
import TauCeti.Topology.CellularSet.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# Planar pants from the actual satellite cut cylinder

In polar coordinates the excised closed rectangle is a closed two-cell in a bounded
annulus. Collapsing it while fixing the two annular ends identifies its exterior with
a plane punctured twice. The final marked Möbius map sends the external puncture to
infinity and the two banks of the physical self meridian to the finite punctures
(X l.652–656, 864–883).
-/

open Set Metric Topology Function
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli

/-- Axial coordinate on the cylinder cut at the middle strand meridian. -/
abbrev Height := Ioo (-(2:ℝ)) 2
/-- The angular cylinder before removing the external sector. -/
abbrev Cyl := Circle × Height
private abbrev PlaneStar := {z : ℂ | z ≠ 0}

/-- Orient the angular coordinate towards the actual separating chord on the selected side. -/
def markedAngle (b : Bool) (w : Circle) : Circle := if b then -w else w
private theorem signed_twice (b : Bool) (w : Circle) : markedAngle b (markedAngle b w) = w := by cases b <;> simp [markedAngle]
private theorem signed_cont (b : Bool) : Continuous (markedAngle b) := by
  cases b
  · exact continuous_id
  · exact continuous_id.neg
private theorem signed_re (b : Bool) (w : Circle) : ((markedAngle b w : Circle) : ℂ).re = facing b w := by
  cases b <;> simp [markedAngle, facing]

/-- Positive planar radius, tending from zero to infinity between the two self-meridian banks. -/
def endRadius (t : Height) := (2+t.val)/(2-t.val)
private theorem radii_pos (t : Height) : 0 < endRadius t := div_pos (by linarith [t.property.1]) (by linarith [t.property.2])

private theorem radii_cont : Continuous endRadius :=
  (continuous_const.add continuous_subtypeVal).div (continuous_const.sub continuous_subtypeVal) fun t ↦
    (show 0 < 2-t.val by linarith [t.property.2]).ne'

private def axis (r : ℝ) (hr : 0 < r) : Height :=
  ⟨2*(r-1)/(r+1), (lt_div_iff₀ (by linarith)).mpr (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

private theorem radii_axis (r : ℝ) (hr : 0 < r) : endRadius (axis r hr) = r := by
  change (2+2*(r-1)/(r+1))/(2-2*(r-1)/(r+1))=r
  field_simp [show r+1 ≠ 0 by linarith]
  ring

private theorem axis_radii (t : Height) : axis (endRadius t) (radii_pos t) = t := by
  apply Subtype.ext
  change 2*((2+t.val)/(2-t.val)-1)/((2+t.val)/(2-t.val)+1)=t.val
  field_simp [show 2-t.val ≠ 0 by linarith [t.property.2]]
  ring

private theorem radial_norm (r : ℝ) (hr : 0 ≤ r) (w : Circle) : ‖(r : ℂ)*(w : ℂ)‖=r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]

private def angle (z : PlaneStar) : Circle :=
  ⟨z.val / (‖z.val‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.property)])⟩

private theorem radial_angle (z : PlaneStar) : (‖z.val‖ : ℂ)*(angle z : ℂ) = z.val := by
  change _ * (_ / _) = _
  rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr z.property))]

private theorem angle_cont : Continuous angle := by
  apply Continuous.subtype_mk
  exact continuous_subtypeVal.div (Complex.continuous_ofReal.comp continuous_subtypeVal.norm)
    fun z ↦ by exact_mod_cast (norm_ne_zero_iff.mpr z.property)

private def cylinderPlane (b : Bool) : Cyl ≃ₜ PlaneStar where
  toFun q := ⟨(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ), mul_ne_zero (by exact_mod_cast (radii_pos q.2).ne') (Circle.coe_ne_zero _)⟩
  invFun z := (markedAngle b (angle z), axis ‖z.val‖ (norm_pos_iff.mpr z.property))
  left_inv q := by
    have hn := radial_norm _ (radii_pos q.2).le (markedAngle b q.1)
    apply Prod.ext
    · change markedAngle b (angle _) = _
      rw [← signed_twice b q.1]
      apply congrArg (markedAngle b)
      apply Subtype.ext
      change ((endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ))/(‖(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)‖ : ℂ) = _
      rw [hn, mul_div_cancel_left₀ _ (by exact_mod_cast (radii_pos q.2).ne')]
    · apply Subtype.ext
      change 2*(_-1)/(_+1) = _
      rw [hn]
      exact congrArg Subtype.val (axis_radii q.2)
  right_inv z := by
    apply Subtype.ext
    change (endRadius (axis ‖z.val‖ (norm_pos_iff.mpr z.property)) : ℂ)*(markedAngle b (markedAngle b (angle z)) : ℂ) = _
    rw [radii_axis, signed_twice, radial_angle]
  continuous_toFun := ((Complex.continuous_ofReal.comp (radii_cont.comp continuous_snd)).mul
    (continuous_subtypeVal.comp ((signed_cont b).comp continuous_fst))).subtype_mk _
  continuous_invFun := by
    apply Continuous.prodMk ((signed_cont b).comp angle_cont)
    apply Continuous.subtype_mk
    change Continuous (fun z : PlaneStar ↦ 2*(‖z.val‖-1)/(‖z.val‖+1))
    fun_prop (disch := intro z; positivity)

private def aperture := Real.arccos (1/4)
private theorem aperture_pos : 0 < aperture := Real.arccos_pos.mpr (by norm_num)
private theorem aperture_lt : aperture < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
private theorem cos_aperture : Real.cos aperture = 1/4 := Real.cos_arccos (by norm_num) (by norm_num)

private def reach := Real.log (5/3)
private theorem reach_pos : 0 < reach := Real.log_pos (by norm_num)
private theorem exp_reach : Real.exp reach = 5/3 := Real.exp_log (by norm_num)
private theorem exp_neg_reach : Real.exp (-reach) = 3/5 := by rw [Real.exp_neg, exp_reach]; norm_num

private def sectorMap (v : ℝ × ℝ) : ℂ :=
  (Real.exp (reach*v.2) : ℂ)*(Circle.exp (aperture*v.1) : ℂ)

private theorem sector_cont : Continuous sectorMap := by unfold sectorMap; fun_prop

private theorem sector_norm (v : ℝ × ℝ) : ‖sectorMap v‖ = Real.exp (reach*v.2) :=
  radial_norm _ (Real.exp_pos _).le _

private def box := closedBall (0 : ℝ × ℝ) 1
private def sector := sectorMap '' box

private theorem box_iff (v : ℝ × ℝ) : v ∈ box ↔ |v.1| ≤ 1 ∧ |v.2| ≤ 1 := by
  rw [box, mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]

private theorem square_angle (w : Circle) :
    |(w : ℂ).arg| ≤ aperture ↔ 1/4 ≤ (w : ℂ).re := by
  have hh : Real.cos |(w : ℂ).arg| = (w : ℂ).re := by
    rw [Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one]
  have hb : |(w : ℂ).arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  rw [← hh, ← cos_aperture]
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) aperture_lt.le
  · intro h
    by_contra! hlt
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi aperture_pos.le hb hlt).not_ge h

private theorem sector_radial {r : ℝ} (hr : 0 < r) (w : Circle) :
    (r : ℂ)*(w : ℂ) ∈ sector ↔ 3/5 ≤ r ∧ r ≤ 5/3 ∧ 1/4 ≤ (w : ℂ).re := by
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨hx, hy⟩ := (box_iff v).mp hv
    have hn := congrArg norm he
    change ‖sectorMap v‖ = ‖(r : ℂ)*(w : ℂ)‖ at hn
    rw [sector_norm, radial_norm r hr.le] at hn
    have hw : Circle.exp (aperture*v.1) = w := by
      apply Subtype.ext
      change (Real.exp (reach*v.2) : ℂ)*_ = _ at he
      rw [hn] at he
      exact mul_left_cancel₀ (by exact_mod_cast hr.ne') he
    have ht : |aperture*v.1| ≤ aperture := by rw [abs_mul, abs_of_pos aperture_pos]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hx aperture_pos.le
    have hl := (abs_le.mp hy).1
    have hu := (abs_le.mp hy).2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hn, ← exp_neg_reach, Real.exp_le_exp]; nlinarith [mul_le_mul_of_nonneg_left hl reach_pos.le]
    · rw [← hn, ← exp_reach, Real.exp_le_exp]; nlinarith [mul_le_mul_of_nonneg_left hu reach_pos.le]
    · apply (square_angle w).mp
      rw [← hw, Circle.arg_exp (by linarith [(abs_le.mp ht).1, aperture_lt]) (by linarith [(abs_le.mp ht).2, aperture_lt])]
      exact ht
  · rintro ⟨hl, hu, hw⟩
    let v : ℝ × ℝ := ((w : ℂ).arg / aperture, Real.log r / reach)
    refine ⟨v, (box_iff v).mpr ⟨?_, ?_⟩, ?_⟩
    · change |(w : ℂ).arg / aperture| ≤ 1
      rw [abs_div, abs_of_pos aperture_pos, div_le_one aperture_pos]
      exact (square_angle w).mpr hw
    · change |Real.log r / reach| ≤ 1
      rw [abs_div, abs_of_pos reach_pos, div_le_one reach_pos, abs_le]
      constructor
      · apply Real.exp_le_exp.mp
        rw [exp_neg_reach, Real.exp_log hr]
        exact hl
      · apply Real.exp_le_exp.mp
        rw [exp_reach, Real.exp_log hr]
        exact hu
    · change (Real.exp (reach*(Real.log r/reach)) : ℂ)*(Circle.exp (aperture*((w : ℂ).arg/aperture)) : ℂ) = _
      rw [mul_div_cancel₀ _ reach_pos.ne', mul_div_cancel₀ _ aperture_pos.ne', Real.exp_log hr, Circle.exp_arg]

private theorem sector_cylinder (b : Bool) (q : Cyl) :
    (cylinderPlane b q).val ∈ sector ↔ 1/4 ≤ facing b q.1 ∧ |q.2.val| ≤ 1/2 := by
  rw [show (cylinderPlane b q).val = (endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ) from rfl, sector_radial (radii_pos _) _, signed_re, abs_le]
  have hr : 0 < 2-q.2.val := by linarith [q.2.property.2]
  unfold endRadius
  rw [le_div_iff₀ hr, div_le_iff₀ hr]
  constructor
  · rintro ⟨hl, hu, ha⟩
    exact ⟨ha, by linarith, by linarith⟩
  · rintro ⟨ha, hl, hu⟩
    exact ⟨by linarith, by linarith, ha⟩

private theorem box_sector_cellular : TauCeti.IsCellularSet (ℝ × ℝ) sector := by
  let U := {x : ℝ × ℝ | |aperture*x.1| < Real.pi}
  have ho : IsOpen U := isOpen_lt ((continuous_const.mul continuous_fst).abs) continuous_const
  have hb : box ⊆ U := by
    intro x hx
    change |aperture*x.1| < Real.pi
    rw [abs_mul, abs_of_pos aperture_pos]
    have hh := mul_le_mul_of_nonneg_left ((box_iff x).mp hx).1 aperture_pos.le
    rw [mul_one] at hh
    exact hh.trans_lt aperture_lt
  apply (TauCeti.isCellularSet_closedBall (0 : ℝ × ℝ) (show (0:ℝ) ≤ 1 by norm_num)).image ho hb sector_cont.continuousOn
  rintro v hv w hw he
  have hnorm := congrArg norm he
  change ‖sectorMap v‖ = ‖sectorMap w‖ at hnorm
  rw [sector_norm, sector_norm] at hnorm
  have hvw := Real.exp_injective hnorm
  have h₂ : v.2 = w.2 := mul_left_cancel₀ reach_pos.ne' hvw
  have hangle : Circle.exp (aperture*v.1) = Circle.exp (aperture*w.1) := by
    apply Subtype.ext
    unfold sectorMap at he
    rw [h₂] at he
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos (reach*w.2)).ne') he
  have hh := congrArg (fun u : Circle ↦ (u : ℂ).arg) hangle
  change (Circle.exp (aperture*v.1) : ℂ).arg = (Circle.exp (aperture*w.1) : ℂ).arg at hh
  change |aperture*v.1| < Real.pi at hv
  change |aperture*w.1| < Real.pi at hw
  rw [Circle.arg_exp (abs_lt.mp hv).1 (abs_lt.mp hv).2.le,
    Circle.arg_exp (abs_lt.mp hw).1 (abs_lt.mp hw).2.le] at hh
  exact Prod.ext (mul_left_cancel₀ aperture_pos.ne' hh) h₂

private def supported := {z : ℂ | 1/2 < ‖z‖ ∧ ‖z‖ < 2}
private theorem supported_open : IsOpen supported := by
  change IsOpen ({z : ℂ | (1/2:ℝ) < ‖z‖} ∩ {z : ℂ | ‖z‖ < 2})
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem sector_supported : sector ⊆ supported := by
  rintro z ⟨v, hv, rfl⟩
  have h := (sector_radial (Real.exp_pos (reach*v.2)) (Circle.exp (aperture*v.1))).mp
    (show (Real.exp (reach*v.2) : ℂ)*(Circle.exp (aperture*v.1) : ℂ) ∈ sector from ⟨v, hv, rfl⟩)
  change 1/2 < ‖sectorMap v‖ ∧ ‖sectorMap v‖ < 2
  rw [sector_norm]
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

private theorem sector_one : (1:ℂ) ∈ sector := by
  refine ⟨0, (box_iff _).mpr (by norm_num), ?_⟩
  simp [sectorMap]

private theorem sector_zero : (0:ℂ) ∉ sector := by
  intro h
  have hh := (sector_supported h).1
  norm_num at hh

private def outside := {z : ℂ | z ≠ 0 ∧ z ∉ sector}
private def punctured (c : ℂ) := {z : ℂ | z ≠ 0 ∧ z ≠ c}

private theorem closed_collapse {f : ℂ → ℂ} (hf : Continuous f) (hid : ∀ z ∉ supported, f z = z) : IsClosedMap f := by
  intro A hA
  let K := closedBall (0:ℂ) 2
  let O := ball (0:ℂ) 2
  have hfix (z : ℂ) (hz : z ∉ O) : f z = z := hid z (fun h ↦ hz (by simpa [O, mem_ball, dist_zero_right] using h.2))
  have hi : f '' A = f '' (K ∩ A) ∪ (A ∩ Oᶜ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases h : x ∈ O
      · exact Or.inl ⟨x, ⟨ball_subset_closedBall h, hx⟩, rfl⟩
      · right
        rw [hfix x h]
        exact ⟨hx, h⟩
    · rintro (⟨x, hx, rfl⟩|⟨ha, h⟩)
      · exact ⟨x, hx.2, rfl⟩
      · exact ⟨z, ha, hfix z h⟩
  rw [hi]
  exact (((isCompact_closedBall _ _).inter_right hA).image hf).isClosed.union (hA.inter isOpen_ball.isClosed_compl)

private def rescale (c : ℂ) (hc : c ≠ 0) : punctured c ≃ₜ StandardMarking.planarPants where
  toFun z := ⟨z.val/c, div_ne_zero z.property.1 hc, fun h ↦ z.property.2 ((div_eq_one_iff_eq hc).mp h)⟩
  invFun z := ⟨z.val*c, mul_ne_zero z.property.1 hc, fun h ↦ z.property.2 (mul_right_cancel₀ hc (h.trans (one_mul c).symm))⟩
  left_inv z := Subtype.ext (div_mul_cancel₀ z.val hc)
  right_inv z := Subtype.ext (mul_div_cancel_right₀ z.val hc)
  continuous_toFun := (continuous_subtypeVal.div_const _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.mul_const _).subtype_mk _

private theorem exists_marked_collapse :
    ∃ (c : ℂ) (_ : c ≠ 0) (e : outside ≃ₜ StandardMarking.planarPants) (m : C(ℂ, ℂ)),
      (∀ z, m z = 0 ↔ z ∈ sector) ∧ (∀ z : outside, (e z).val⁻¹ = m z.val) ∧
      ∀ z : ℂ, (‖z‖ ≤ 1/2 ∨ 2 ≤ ‖z‖) → m z = 1-z/c := by
  let _ : ChartedSpace (ℝ × ℝ) ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.chartedSpace
  obtain ⟨f, hcont, hsur, hfib, hfix⟩ := box_sector_cellular.exists_collapse supported_open sector_supported
  let c := f 1
  have hzero : f 0 = 0 := hfix 0 (by change ¬(1/2 < ‖(0:ℂ)‖ ∧ _); norm_num)
  have hc : c ≠ 0 := by
    intro he
    rcases (hfib 1 0).mp (he.trans hzero.symm) with h | h
    · exact one_ne_zero h
    · exact sector_zero h.2
  have fzero (z : ℂ) : f z = 0 ↔ z = 0 := by
    calc
      f z = 0 ↔ f z = f 0 := by rw [hzero]
      _ ↔ z = 0 := (hfib z 0).trans (or_iff_left (fun h ↦ sector_zero h.2))
  have fc (z : ℂ) : f z = c ↔ z ∈ sector := by
    rw [show c = f 1 from rfl, hfib]
    exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ sector_one) And.left, fun h ↦ Or.inr ⟨h, sector_one⟩⟩
  let V := punctured c
  have heq : outside = f ⁻¹' V := by
    ext z
    exact (and_congr (fzero z).not (fc z).not).symm
  have hclosed := (closed_collapse hcont hfix).restrictPreimage V
  have hconi := hcont.restrictPreimage (s := V)
  have hinj : Injective (V.restrictPreimage f) := by
    intro x y he
    apply Subtype.ext
    have hh := (hfib x.val y.val).mp (congrArg Subtype.val he)
    exact hh.resolve_right (fun h ↦ x.property.2 ((fc x.val).mpr h.1))
  have hsur' : Surjective (V.restrictPreimage f) := by
    intro y
    obtain ⟨x, hx⟩ := hsur y.val
    exact ⟨⟨x, show f x ∈ V from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  let e := (Equiv.ofBijective (V.restrictPreimage f) ⟨hinj, hsur'⟩).toHomeomorphOfContinuousClosed hconi hclosed
  let h := (Homeomorph.setCongr heq).trans (e.trans ((rescale c hc).trans ProductBar.pantsMobius.toHomeomorph))
  let m : C(ℂ, ℂ) := ⟨fun z ↦ 1-f z/c, continuous_const.sub (hcont.div_const _)⟩
  refine ⟨c, hc, h, m, ?_, ?_, ?_⟩
  · intro z
    change 1-f z/c = 0 ↔ z ∈ sector
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hc, fc]
  · intro z
    change ((1-f z.val/c)⁻¹)⁻¹ = _
    rw [inv_inv]
    rfl
  · intro z hz
    have hf : f z = z := hfix z (by
      rintro ⟨hl, hu⟩
      rcases hz with hh|hh <;> linarith)
    change 1-f z/c = _
    rw [hf]

private def stripPlane (b : Bool) : stripSide b ≃ₜ outside where
  toFun q := ⟨(cylinderPlane b q.val).val, (cylinderPlane b q.val).property,
    (sector_cylinder b q.val).not.mpr q.property⟩
  invFun z := ⟨(cylinderPlane b).symm ⟨z.val, z.property.1⟩, by
    apply (sector_cylinder b _).not.mp
    rw [Homeomorph.apply_symm_apply]
    exact z.property.2⟩
  left_inv q := Subtype.ext ((cylinderPlane b).symm_apply_apply _)
  right_inv z := Subtype.ext (congrArg (fun q : PlaneStar ↦ q.val) ((cylinderPlane b).apply_symm_apply ⟨z.val, z.property.1⟩))
  continuous_toFun := (continuous_subtypeVal.comp ((cylinderPlane b).continuous.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((cylinderPlane b).symm.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _

/-- The reciprocal of the planar chart extends continuously across the entire removed
external sector, where it vanishes precisely. Near the two self banks its exact value
retains the original meridian argument and radial end coordinate. -/
theorem exists_markedPlanarPants (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ∃ (c : ℂ) (_ : c ≠ 0) (e : cutSide p hp n b ≃ₜ StandardMarking.planarPants) (m : C(Cyl, ℂ)),
      (∀ q : Cyl, m q = 0 ↔ 1/4 ≤ facing b q.1 ∧ |q.2.val| ≤ 1/2) ∧
      (∀ x : stripSide b, (e (stripHomeomorph p hp n b x)).val⁻¹ = m x.val) ∧
      ∀ q : Cyl, (endRadius q.2 ≤ 1/2 ∨ 2 ≤ endRadius q.2) →
        m q = 1-(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)/c := by
  obtain ⟨c, hc, e, m, hzero, hm, hend⟩ := exists_marked_collapse
  let m' := m.comp ((ContinuousMap.subtypeVal _).comp (cylinderPlane b).toContinuousMap)
  refine ⟨c, hc, (stripHomeomorph p hp n b).symm.trans ((stripPlane b).trans e), m', ?_, ?_, ?_⟩
  · intro q
    exact (hzero (cylinderPlane b q).val).trans (sector_cylinder b q)
  · intro x
    change (e (stripPlane b ((stripHomeomorph p hp n b).symm (stripHomeomorph p hp n b x)))).val⁻¹ = _
    rw [Homeomorph.symm_apply_apply]
    exact hm (stripPlane b x)
  · intro q hq
    apply hend (cylinderPlane b q).val
    change ‖(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)‖ ≤ 1/2 ∨ 2 ≤ ‖(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)‖
    rwa [radial_norm _ (radii_pos _).le]

/-- Each cut side of the physical satellite boundary is homeomorphic to the standard
planar pants, with an explicit marking near both banks of the cut self meridian. -/
theorem exists_planarPants (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ∃ (c : ℂ) (_ : c ≠ 0) (e : cutSide p hp n b ≃ₜ StandardMarking.planarPants),
      ∀ x : stripSide b, (endRadius x.val.2 ≤ 1/2 ∨ 2 ≤ endRadius x.val.2) →
        (e (stripHomeomorph p hp n b x)).val =
          (1 - (endRadius x.val.2 : ℂ)*(markedAngle b x.val.1 : ℂ)/c)⁻¹ := by
  obtain ⟨c, hc, e, m, _, hm, hend⟩ := exists_markedPlanarPants p hp n b
  refine ⟨c, hc, e, ?_⟩
  intro x hx
  exact (inv_inv _).symm.trans (congrArg (·⁻¹) ((hm x).trans (hend x.val hx)))

/-- A choice of the marked planar coordinates on the full selected physical cut side. -/
def planarEquiv (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : cutSide p hp n b ≃ₜ StandardMarking.planarPants :=
  (exists_markedPlanarPants p hp n b).choose_spec.choose_spec.choose

private def incl (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : OpenPartialHomeomorph StandardMarking.planarPants
    (DrilledTube.boundaryFaces p hp) :=
  ((cutSide_open p hp n b).isOpenEmbedding_subtypeVal.comp (planarEquiv p hp n b).symm.isOpenEmbedding).toOpenPartialHomeomorph
    (fun z ↦ ((planarEquiv p hp n b).symm z).val)

private def inclPlane : OpenPartialHomeomorph StandardMarking.planarPants ℂ :=
  StandardMarking.planarPants.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

/-- The selected topological pants chart on the actual physical satellite boundary. -/
def planarChart (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : OpenPartialHomeomorph (DrilledTube.boundaryFaces p hp) ℂ :=
  (incl p hp n b).symm.trans inclPlane

/-- The chart is defined on precisely the marked strand region cut along its actual self meridian. -/
theorem planarChart_source (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    (planarChart p hp n b).source = cutSide p hp n b := by
  have he : (planarChart p hp n b).source = range (fun z ↦ ((planarEquiv p hp n b).symm z).val) := by
    simp [planarChart, incl, inclPlane]
  rw [he]
  ext q
  exact ⟨fun ⟨z, h⟩ ↦ h ▸ ((planarEquiv p hp n b).symm z).property,
    fun h ↦ ⟨planarEquiv p hp n b ⟨q, h⟩, congrArg Subtype.val ((planarEquiv p hp n b).symm_apply_apply _)⟩⟩

/-- The target is the complete twice-punctured plane in the marking convention of the paper. -/
theorem planarChart_target (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    (planarChart p hp n b).target = PantsShear.pants := by
  rw [planarChart, OpenPartialHomeomorph.trans_target]
  have hs : (incl p hp n b).symm.target = univ := rfl
  have ht : inclPlane.target = range (Subtype.val : StandardMarking.planarPants → ℂ) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  rw [hs, preimage_univ, inter_univ, ht, Subtype.range_coe]
  rfl

/-- The inverse chart places each point by the same homeomorphism as the marked planar coordinates. -/
theorem planarChart_symm_apply (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (z : StandardMarking.planarPants) :
    (planarChart p hp n b).symm z = ((planarEquiv p hp n b).symm z).val := by
  change incl p hp n b (inclPlane.symm z.val) = _
  have h : inclPlane.symm z.val = z := inclPlane.left_inv (show z ∈ inclPlane.source from mem_univ _)
  rw [h]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

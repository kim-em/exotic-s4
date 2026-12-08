import ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
import ExoticS4.Paper.Manifold.ProductBarPantsPlane
import ExoticS4.Paper.Manifold.SatelliteSectorPlane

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

private theorem aperture_lt : aperture < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
private theorem cos_aperture : Real.cos aperture = 1/4 := Real.cos_arccos (by norm_num) (by norm_num)

private theorem exp_reach : Real.exp reach = 5/3 := Real.exp_log (by norm_num)
private theorem exp_neg_reach : Real.exp (-reach) = 3/5 := by rw [Real.exp_neg, exp_reach]; norm_num

private theorem sector_norm (v : ℝ × ℝ) : ‖sectorMap v‖ = Real.exp (reach*v.2) :=
  radial_norm _ (Real.exp_pos _).le _

private def box := closedBall (0 : ℝ × ℝ) 1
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

private def stripPlane (b : Bool) : stripSide b ≃ₜ sectorPants where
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

/-- The selected planar chart on the full physical cut side, obtained from the smooth
logarithmic-sector collapse and the marked Möbius map. -/
def planarEquiv (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : cutSide p hp n b ≃ₜ StandardMarking.planarPants :=
  (stripHomeomorph p hp n b).symm.trans ((stripPlane b).trans
    (sectorPantsDiffeomorph.toHomeomorph.trans ProductBar.pantsMobius.toHomeomorph))

/-- The full selected planar chart has the explicit reciprocal throughout the physical cut strip. -/
theorem planarEquiv_reciprocal (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (x : stripSide b) :
    (planarEquiv p hp n b (stripHomeomorph p hp n b x)).val⁻¹ =
      1-sectorCollapse ((endRadius x.val.2 : ℂ)*(markedAngle b x.val.1 : ℂ)) := by
  simp only [planarEquiv, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  change ((1-(sectorPantsDiffeomorph (stripPlane b x)).val)⁻¹)⁻¹ = _
  rw [inv_inv, sectorPantsDiffeomorph_apply]
  rfl

/-- A full exterior parallel on the actual cut side of the satellite boundary. -/
def sectorParallelPoint (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (v : sphere (0 : ℝ × ℝ) 1) (r : Ioc (1 : ℝ) (6/5)) : cutSide p hp n b :=
  stripHomeomorph p hp n b ((stripPlane b).symm (sectorParallel v r))

/-- Angular and axial cylinder coordinates for a point of the logarithmic sector chart,
including the whole perimeter of the removed square. -/
def logarithmicCylinder (b : Bool) (x : ℝ × ℝ) : Cyl :=
  (cylinderPlane b).symm ⟨sectorMap x,sectorMap_ne_zero x⟩

theorem logarithmicCylinder_continuous (b : Bool) : Continuous (logarithmicCylinder b) :=
  (cylinderPlane b).symm.continuous.comp (sector_cont.subtype_mk _)

/-- The native angular and axial coordinates of both logarithmic sector charts. -/
theorem logarithmicCylinder_angle (b : Bool) (x : ℝ × ℝ) :
    (logarithmicCylinder b x).1 = markedAngle b (Circle.exp (aperture*x.1)) := by
  apply congrArg (markedAngle b)
  apply Subtype.ext
  change sectorMap x / (‖sectorMap x‖ : ℂ) = _
  rw [sector_norm, sectorMap]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Real.exp_pos (reach*x.2)).ne')

theorem logarithmicCylinder_height (b : Bool) (x : ℝ × ℝ) :
    (logarithmicCylinder b x).2.val = 2*(Real.exp (reach*x.2)-1)/(Real.exp (reach*x.2)+1) := by
  change 2*(‖sectorMap x‖-1)/(‖sectorMap x‖+1) = _
  rw [sector_norm]

theorem logarithmicCylinder_injOn (b : Bool) : InjOn (logarithmicCylinder b) (closedBall 0 (6/5)) := by
  intro x hx y hy he
  have h := (cylinderPlane b).symm.injective he
  have hh := congrArg sectorRead (congrArg Subtype.val h)
  rwa [sectorRead_sectorMap (by simpa using hx), sectorRead_sectorMap (by simpa using hy)] at hh

/-- The angular and axial inequalities in the physical cylinder on the entire excised square. -/
theorem logarithmicCylinder_square (b : Bool) {x : ℝ × ℝ} (hx : ‖x‖ ≤ 1) :
    1/4 ≤ facing b (logarithmicCylinder b x).1 ∧ |(logarithmicCylinder b x).2.val| ≤ 1/2 := by
  apply (sector_cylinder b _).mp
  rw [logarithmicCylinder, Homeomorph.apply_symm_apply]
  exact ⟨x,by simpa using hx,rfl⟩

/-- Read an exterior parallel directly in the physical product coordinates of the bar. -/
theorem sectorParallelPoint_product (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (v : sphere (0 : ℝ × ℝ) 1) (r : Ioc (1 : ℝ) (6/5)) :
    let q := logarithmicCylinder b (r.val • v.val)
    ((SeparatingSlit.placementHomeomorph p hp n).symm (sectorParallelPoint p hp n b v r).val).val =
      ((halfAnnulus b (q.1,(openRimParam q.2).val.1)).val,(openRimParam q.2).val.2) :=
  strip_coordinates p hp n b _

/-- The selected physical chart retains every logarithmic approach direction to the external cuff. -/
theorem planarEquiv_sectorParallel (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    (v : sphere (0 : ℝ × ℝ) 1) (r : Ioc (1 : ℝ) (6/5)) :
    sectorRead (1-(planarEquiv p hp n b (sectorParallelPoint p hp n b v r)).val⁻¹) =
      (r.val * SectorCollapse.weight (r.val • v.val)) • v.val := by
  simp only [planarEquiv, sectorParallelPoint, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  change sectorRead (1-((1-(sectorPantsDiffeomorph (sectorParallel v r)).val)⁻¹)⁻¹) = _
  rw [inv_inv, sub_sub_cancel]
  exact sectorParallel_coordinates v r

/-- Every approach to the removed sector escapes to infinity in the selected pants chart. -/
theorem planarEquiv_tendsto_external (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool)
    {ι : Type*} {l : Filter ι} (x : ι → stripSide b) {z : ℂ} (hz : z ∈ sector)
    (h : Filter.Tendsto (fun i ↦ (endRadius (x i).val.2 : ℂ)*(markedAngle b (x i).val.1 : ℂ)) l (𝓝 z)) :
    Filter.Tendsto (fun i ↦ ‖(planarEquiv p hp n b (stripHomeomorph p hp n b (x i))).val‖) l Filter.atTop := by
  let e (i : ι) := planarEquiv p hp n b (stripHomeomorph p hp n b (x i))
  have ho : Filter.Tendsto (fun i ↦ (e i).val⁻¹) l (𝓝 0) := by
    have h' := (tendsto_const_nhds (x:=(1:ℂ))).sub (sectorCollapse_smooth.continuous.continuousAt.tendsto.comp h)
    simpa only [e, planarEquiv_reciprocal, Function.comp_def, (sectorCollapse_eq_one z).mpr hz, sub_self] using h'
  have hr : Filter.Tendsto (fun i ↦ ‖(e i).val⁻¹‖) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ho.norm, Filter.Eventually.of_forall fun i ↦ ?_⟩
    exact norm_pos_iff.mpr (inv_ne_zero (e i).property.1)
  simpa only [Function.comp_def, norm_inv, inv_inv] using tendsto_inv_nhdsGT_zero.comp hr

/-- The reciprocal of the planar chart extends continuously across the entire removed
external sector, where it vanishes precisely. Near the two self banks its exact value
retains the original meridian argument and radial end coordinate. -/
theorem exists_markedPlanarPants (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) :
    ∃ (c : ℂ) (_ : c ≠ 0) (e : cutSide p hp n b ≃ₜ StandardMarking.planarPants) (m : C(Cyl, ℂ)),
      (∀ q : Cyl, m q = 0 ↔ 1/4 ≤ facing b q.1 ∧ |q.2.val| ≤ 1/2) ∧
      (∀ x : stripSide b, (e (stripHomeomorph p hp n b x)).val⁻¹ = m x.val) ∧
      ∀ q : Cyl, (endRadius q.2 ≤ 1/2 ∨ 2 ≤ endRadius q.2) →
        m q = 1-(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)/c := by
  let m : C(Cyl,ℂ) := ⟨fun q ↦ 1-sectorCollapse (cylinderPlane b q).val,
    continuous_const.sub (sectorCollapse_smooth.continuous.comp
      (continuous_subtypeVal.comp (cylinderPlane b).continuous))⟩
  refine ⟨1,one_ne_zero,planarEquiv p hp n b,m,?_,planarEquiv_reciprocal p hp n b,?_⟩
  · intro q
    change 1-sectorCollapse _ = 0 ↔ _
    rw [sub_eq_zero, eq_comm, sectorCollapse_eq_one, sector_cylinder]
  · intro q hq
    have hh := sectorCollapse_fixed_ends (cylinderPlane b q).val (by
      change ‖(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)‖ ≤ 1/2 ∨ 2 ≤ ‖(endRadius q.2 : ℂ)*(markedAngle b q.1 : ℂ)‖
      rwa [radial_norm _ (radii_pos _).le])
    change 1-sectorCollapse _ = _
    rw [hh, div_one]
    rfl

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

/-- On its source the physical chart reads the selected planar homeomorphism. -/
theorem planarChart_apply (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (x : cutSide p hp n b) :
    planarChart p hp n b x.val = (planarEquiv p hp n b x).val := by
  have hz : (planarEquiv p hp n b x).val ∈ (planarChart p hp n b).target := by
    rw [planarChart_target]
    exact (planarEquiv p hp n b x).property
  have h := (planarChart p hp n b).right_inv hz
  rwa [planarChart_symm_apply, Homeomorph.symm_apply_apply] at h

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

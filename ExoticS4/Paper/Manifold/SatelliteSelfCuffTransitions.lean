import ExoticS4.Paper.Manifold.SatelliteSelfCuffCollars

/-!
# Smooth planar coordinates on both banks of the satellite self cuffs

Near an inner meridian the opened square runs along a vertical edge at radius
zero. Converting its native height into the planar radius gives a rational
function on each bank. Composing with the marked Möbius map gives the actual
rounded chart and preserves the original angular coordinate (X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

/-- Select the upper or lower open half of the native self collar. -/
def onBank (upper : Bool) (t : ℝ) : Prop := if upper then 1/2 < t else t < 1/2

/-- Rational polar radius in the native wall height on a selected bank. -/
def bankRadius (upper : Bool) (t : ℝ) : ℝ :=
  if upper then (9/2-t)/(t-1/2) else (1/2-t)/(7/2+t)

private def bankLevel (upper : Bool) (t : InnerHeight) (ht : onBank upper t) : Height :=
  ⟨if upper then 5/2-t else -3/2-t, by
    cases upper <;> simp [onBank] at ht ⊢ <;> constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem bankRim (upper : Bool) (t : InnerHeight) (ht : onBank upper t) :
    (openRimParam (bankLevel upper t ht)).val.1 = 0 ∧
    (openRimParam (bankLevel upper t ht)).val.2.val = t.val := by
  cases upper
  · have h := openRimParam_lower (bankLevel false t ht) (by change -3/2-t.val ≤ -(3/2); linarith [t.property.1])
    exact ⟨h.1, h.2.trans (by change -3/2-(-3/2-t.val)=t.val; ring)⟩
  · have h := openRimParam_upper (bankLevel true t ht) (by change 3/2 ≤ 5/2-t.val; linarith [t.property.2])
    exact ⟨h.1, h.2.trans (by change 5/2-(5/2-t.val)=t.val; ring)⟩

private def bankStrip (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) : stripSide b :=
  ⟨(w, bankLevel upper t ht), by
    rintro ⟨_, hh⟩
    have h := (abs_le.mp hh)
    cases upper
    · change -(1/2) ≤ -3/2-t.val ∧ _ at h
      linarith [t.property.1]
    · change _ ∧ 5/2-t.val ≤ 1/2 at h
      linarith [t.property.2]⟩

private theorem bankLevel_radius (upper : Bool) (t : InnerHeight) (ht : onBank upper t) :
    endRadius (bankLevel upper t ht) = bankRadius upper t := by
  cases upper <;> simp [endRadius, bankLevel, bankRadius] <;> ring_nf

private theorem bankRadius_range (upper : Bool) (t : InnerHeight) (ht : onBank upper t) :
    0 < bankRadius upper t ∧ (bankRadius upper t ≤ 1/2 ∨ 2 ≤ bankRadius upper t) := by
  cases upper
  · have ha : t.val < 1/2 := ht
    change 0 < (1/2-t.val)/(7/2+t.val) ∧ _
    have hd : 0 < 7/2+t.val := by linarith [t.property.1]
    exact ⟨div_pos (by linarith) hd, Or.inl ((div_le_iff₀ hd).mpr (by linarith [t.property.1]))⟩
  · have ha : 1/2 < t.val := ht
    change 0 < (9/2-t.val)/(t.val-1/2) ∧ _
    have hd : 0 < t.val-1/2 := by linarith
    exact ⟨div_pos (by linarith [t.property.2]) hd, Or.inr ((le_div_iff₀ hd).mpr (by linarith [t.property.2]))⟩

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private theorem strip_selfCollar (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) :
    (stripHomeomorph p hp n b (bankStrip b upper w t ht)).val = selfCollar p hp n b (w,t) := by
  apply (placementHomeomorph p hp n).symm.injective
  apply Subtype.ext
  rw [strip_coordinates]
  obtain ⟨hr, hh⟩ := bankRim upper t ht
  change ((halfAnnulus b (w,(openRimParam (bankLevel upper t ht)).val.1)).val,
    (openRimParam (bankLevel upper t ht)).val.2) = _
  rw [hr]
  obtain ⟨hz, hy⟩ := selfCollar_coordinates p hp n b w t
  exact Prod.ext (Subtype.ext ((halfAnnulus_inner b w).trans hz.symm)) (Subtype.ext (hh.trans hy.symm))

/-- The nonzero normalization of the chosen physical planar chart. -/
def bankScale (b : Bool) : ℂ := (exists_markedPlanarPants p hp n b).choose

theorem bankScale_ne_zero (b : Bool) : bankScale p hp n b ≠ 0 :=
  (exists_markedPlanarPants p hp n b).choose_spec.choose

/-- The planar marking is rational in the native collar height and meridian phase on both banks. -/
def bankCoordinate (b upper : Bool) (c : ℂ) (q : ℂ × ℝ) : ℂ :=
  (1 - (bankRadius upper q.2 : ℂ) * (if b then -q.1 else q.1) / c)⁻¹

/-- The actual rounded planar chart agrees pointwise on the inner walls with the displayed rational map. -/
theorem roundedChart_selfCollar (s : I) (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) :
    roundedChart p hp n s b (selfCollar p hp n b (w,t)) =
      bankCoordinate b upper (bankScale p hp n b) ((w:ℂ),t.val) := by
  let e := planarEquiv p hp n b
  let x := bankStrip b upper w t ht
  let y := stripHomeomorph p hp n b x
  have hc : (planarChart p hp n b) y.val = (e y).val := by
    have htarget : (e y).val ∈ (planarChart p hp n b).target := by rw [planarChart_target]; exact (e y).property
    have h := (planarChart p hp n b).right_inv htarget
    rwa [planarChart_symm_apply, show (planarEquiv p hp n b).symm (e y) = y from e.symm_apply_apply _] at h
  have he : (physicalAmbient p hp n s).symm (selfCollar p hp n b (w,t)) = selfCollar p hp n b (w,t) :=
    (physicalAmbient p hp n s).symm_apply_eq.mpr (ambient_selfCollar p hp n s b w t).symm
  change (planarChart p hp n b) ((physicalAmbient p hp n s).symm _) = _
  rw [he, ← strip_selfCollar p hp n b upper w t ht]
  rw [show (planarChart p hp n b) (stripHomeomorph p hp n b x).val = (e y).val from hc]
  obtain ⟨m, _, hm, hends⟩ := (exists_markedPlanarPants p hp n b).choose_spec.choose_spec.choose_spec
  have hrad : endRadius x.val.2 = bankRadius upper t := bankLevel_radius upper t ht
  have hr := (bankRadius_range upper t ht).2
  rw [← hrad] at hr
  have h := (inv_inv (e y).val).symm.trans (congrArg (·⁻¹) ((hm x).trans (hends x.val hr)))
  rw [hrad] at h
  cases b <;> simpa [e, y, x, bankStrip, bankCoordinate, markedAngle, bankScale] using h

/-- The selected bank of the native collar lies in the source of the corresponding rounded pants chart. -/
theorem selfCollar_mem_roundedChart (s : I) (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) :
    selfCollar p hp n b (w,t) ∈ (roundedChart p hp n s b).source := by
  refine ⟨mem_univ _, ?_⟩
  have he := (physicalAmbient p hp n s).symm_apply_eq.mpr (ambient_selfCollar p hp n s b w t).symm
  change (physicalAmbient p hp n s).symm _ ∈ (planarChart p hp n b).source
  rw [he, planarChart_source, ← strip_selfCollar p hp n b upper w t ht]
  exact (stripHomeomorph p hp n b (bankStrip b upper w t ht)).property

private theorem bankCoordinate_pants (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) :
    bankCoordinate b upper (bankScale p hp n b) ((w:ℂ),t.val) ∈ PantsShear.pants := by
  rw [← roundedChart_selfCollar p hp n (0:I) b upper w t ht, ← roundedChart_target p hp n (0:I) b]
  exact (roundedChart p hp n 0 b).map_source (selfCollar_mem_roundedChart p hp n 0 b upper w t ht)

/-- Smoothness in ambient angle and height coordinates at every point of the physical overlap. -/
theorem bankCoordinate_smooth (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) :
    ContDiffAt ℝ ∞ (bankCoordinate b upper (bankScale p hp n b)) ((w:ℂ),t.val) := by
  let c := bankScale p hp n b
  let a : ℂ × ℝ → ℂ := fun q ↦ if b then -q.1 else q.1
  have ha : ContDiff ℝ ∞ a := by cases b <;> dsimp [a] <;> fun_prop
  have hr : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ ↦ bankRadius upper q.2) ((w:ℂ),t.val) := by
    cases upper
    · have hd : 7/2+t.val ≠ 0 := by linarith [t.property.1]
      dsimp [bankRadius]
      fun_prop (disch := assumption)
    · have hd : t.val-1/2 ≠ 0 := by have := show 1/2 < t.val from ht; linarith
      dsimp [bankRadius]
      fun_prop (disch := assumption)
  have he := (bankCoordinate_pants p hp n b upper w t ht).1
  have hd : 1 - (bankRadius upper t.val : ℂ)*a ((w:ℂ),t.val)/c ≠ 0 := by
    intro h
    apply he
    change (1 - (bankRadius upper t.val : ℂ)*a ((w:ℂ),t.val)/c)⁻¹ = 0
    rw [h, inv_zero]
  exact (contDiffAt_const.sub (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hr).mul ha.contDiffAt).div_const c)).inv hd

/-- Inverse planar transition, recovering the original embedded meridian angle and native height. -/
def bankInverse (b upper : Bool) (c z : ℂ) : ℂ × ℝ :=
  let v := c*(1-z⁻¹)
  let r := ‖v‖
  ((if b then -v else v)/(r:ℂ), if upper then (9+r)/(2*(1+r)) else (1-7*r)/(2*(1+r)))

private theorem height_radius (upper : Bool) (t : InnerHeight) (ht : onBank upper t) :
    (if upper then (9+bankRadius upper t)/(2*(1+bankRadius upper t)) else
      (1-7*bankRadius upper t)/(2*(1+bankRadius upper t))) = t.val := by
  have hr := (bankRadius_range upper t ht).1
  have hd : 2*(1+bankRadius upper t) ≠ 0 := by positivity
  cases upper
  · have he : bankRadius false t * (7/2+t.val) = 1/2-t.val :=
      div_mul_cancel₀ _ (show 7/2+t.val ≠ 0 by linarith [t.property.1])
    apply (div_eq_iff hd).mpr
    nlinarith [he]
  · have he : bankRadius true t * (t.val-1/2) = 9/2-t.val :=
      div_mul_cancel₀ _ (show t.val-1/2 ≠ 0 by have := show 1/2 < t.val from ht; linarith)
    apply (div_eq_iff hd).mpr
    nlinarith [he]

/-- The planar inverse recovers the angle and the original height on both actual self banks. -/
theorem bankInverse_roundedChart (s : I) (b upper : Bool) (w : Circle) (t : InnerHeight) (ht : onBank upper t) :
    bankInverse b upper (bankScale p hp n b) (roundedChart p hp n s b (selfCollar p hp n b (w,t))) = ((w:ℂ),t.val) := by
  rw [roundedChart_selfCollar p hp n s b upper w t ht]
  let c := bankScale p hp n b
  let r := bankRadius upper t.val
  let a := (markedAngle b w : ℂ)
  have hc : c ≠ 0 := bankScale_ne_zero p hp n b
  have hr : 0 < r := (bankRadius_range upper t ht).1
  have hev : c*(1-(bankCoordinate b upper c ((w:ℂ),t.val))⁻¹) = (r:ℂ)*a := by
    have hsign : (if b then -(w:ℂ) else (w:ℂ)) = a := by cases b <;> rfl
    simp only [bankCoordinate, inv_inv, sub_sub_cancel, hsign]
    change c*((r:ℂ)*a/c) = (r:ℂ)*a
    field_simp
  have hrn : ‖(r:ℂ)*a‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, show ‖a‖ = 1 from Circle.norm_coe _, mul_one]
  change bankInverse b upper c (bankCoordinate b upper c ((w:ℂ),t.val)) = _
  dsimp only [bankInverse]
  rw [hev, hrn]
  refine Prod.ext ?_ (height_radius upper t ht)
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  cases b <;> dsimp [a, markedAngle] <;> field_simp

/-- The inverse transition is smooth in ordinary planar coordinates throughout the twice-punctured plane. -/
theorem bankInverse_smooth (b upper : Bool) {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ PantsShear.pants) :
    ContDiffAt ℝ ∞ (bankInverse b upper c) z := by
  let v : ℂ → ℂ := fun y ↦ c*(1-y⁻¹)
  have h₀ : v z ≠ 0 := by
    apply mul_ne_zero hc (sub_ne_zero.mpr ?_)
    intro he
    apply hz.2
    simpa using congrArg (·⁻¹) he.symm
  have hv : ContDiffAt ℝ ∞ v z := contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.inv hz.1))
  have hr := (contDiffAt_norm ℝ h₀ (n := ∞)).comp z hv
  have ha : ContDiffAt ℝ ∞ (fun y ↦ if b then -v y else v y) z := by cases b <;> simp [hv, hv.neg]
  have hn : (‖v z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h₀)
  have hd : 2*(1+‖v z‖) ≠ 0 := by positivity
  have hangle : ContDiffAt ℝ ∞ (fun y ↦ (if b then -v y else v y)/(‖v y‖:ℂ)) z := by
    simp only [div_eq_mul_inv]
    exact ha.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).inv hn)
  refine hangle.prodMk ?_
  cases upper
  · exact (contDiffAt_const.sub (contDiffAt_const.mul hr)).div (contDiffAt_const.mul (contDiffAt_const.add hr)) hd
  · exact (contDiffAt_const.add hr).div (contDiffAt_const.mul (contDiffAt_const.add hr)) hd

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

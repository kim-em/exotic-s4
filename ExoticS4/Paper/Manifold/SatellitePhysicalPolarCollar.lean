import ExoticS4.Paper.Manifold.SatellitePhysicalPolarLimit

/-!
# A two-sided satellite collar in ordinary planar polar coordinates

The inverse rounded pants charts give the two banks of the same physical cuff.
Their reciprocal radii run from zero to two thirds, reaching one half at
signed levels minus and plus one (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding

private def rad (t : ℝ) : ℝ := 2*|t|/(1+3*|t|)

private theorem rad_nonneg (t : ℝ) : 0 ≤ rad t := by unfold rad; positivity
private theorem rad_pos {t : ℝ} (ht : t ≠ 0) : 0 < rad t := by
  exact div_pos (mul_pos (by norm_num) (abs_pos.mpr ht)) (by positivity)
private theorem rad_lt (t : ℝ) : rad t < 2/3 := by
  apply (div_lt_iff₀ (by positivity : 0 < 1+3*|t|)).mpr
  linarith
private theorem rad_cont : Continuous rad := by
  unfold rad
  exact (continuous_const.mul continuous_abs).div (continuous_const.add (continuous_const.mul continuous_abs))
    (fun t ↦ by change 1+3*|t|≠0; positivity)
private theorem rad_inj {t v : ℝ} (h : rad t = rad v) : |t| = |v| := by
  have h' := (div_eq_div_iff (by positivity : 1+3*|t|≠0) (by positivity : 1+3*|v|≠0)).mp h
  linarith

private def angle (b : Bool) (w : Circle) : Circle := if b then w⁻¹ else w
private theorem angle_cont (b : Bool) : Continuous (angle b) := by
  cases b
  · exact continuous_id
  · exact continuous_inv
private theorem angle_inj (b : Bool) : Function.Injective (angle b) := by
  cases b <;> simp [angle,Function.Injective]

private def ray (b : Bool) (x : Circle × ℝ) : ℂ := ((rad x.2 : ℂ)*(angle b x.1:ℂ))⁻¹

private theorem ray_mem (b : Bool) (x : Circle × ℝ) (hx : x.2 ≠ 0) : ray b x ∈ PantsShear.pants := by
  have hnorm : ‖(rad x.2:ℂ)*(angle b x.1:ℂ)‖ = rad x.2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rad_nonneg _),Circle.norm_coe,mul_one]
  refine ⟨inv_ne_zero (norm_pos_iff.mp (hnorm.symm ▸ rad_pos hx)),?_⟩
  intro he
  have hh := congrArg norm (inv_eq_one.mp he)
  rw [hnorm,norm_one] at hh
  linarith [rad_lt x.2]

private theorem ray_cont (b : Bool) {x : Circle × ℝ} (hx : x.2 ≠ 0) : ContinuousAt (ray b) x := by
  have hc : Continuous (fun q : Circle × ℝ ↦ ((angle b q.1):ℂ)) :=
    continuous_subtypeVal.comp ((angle_cont b).comp continuous_fst)
  apply ((Complex.continuous_ofReal.comp (rad_cont.comp continuous_snd)).continuousAt.mul hc.continuousAt).inv₀
  change (rad x.2:ℂ)*(angle b x.1:ℂ) ≠ 0
  exact mul_ne_zero (by exact_mod_cast (rad_pos hx).ne') (Circle.coe_ne_zero _)

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private def zeroPolar (s : I) (w : Circle) : boundaryFaces p hp :=
  physicalAmbient p hp n s (sectorSlit p hp n false (polarRim w))

private theorem zero_as_marked (s : I) (w : Circle) :
    zeroPolar p hp n s w = roundedSectorCollar p hp n s ((perimeterPhase p hp n).symm w,0) := by
  apply congrArg (physicalAmbient p hp n s)
  change sectorSlit p hp n false (polarRim w) = markedSectorCollar p hp n ((perimeterPhase p hp n).symm w,0)
  rw [markedSectorCollar_zero, ← markedSectorRim_apply]
  apply congrArg (sectorSlit p hp n false)
  change _ = markedSectorRim p hp n ((markedSectorRim p hp n).symm (polarRim w))
  rw [Homeomorph.apply_symm_apply]

private theorem zero_not_pants (s : I) (b : Bool) (w : Circle) :
    zeroPolar p hp n s w ∉ (roundedChart p hp n s b).source := by
  intro he
  have hh : zeroPolar p hp n s w ∈ (roundedChart p hp n s false).source ∪ (roundedChart p hp n s true).source :=
    by cases b <;> first | exact Or.inl he | exact Or.inr he
  rw [roundedCharts_cover] at hh
  apply hh (Or.inl (Or.inl ?_))
  change (zeroPolar p hp n s w).val ∈ range (roundedCuff p hp n s)
  rw [zero_as_marked,roundedSectorCollar_zero]
  exact mem_range_self _

private def bank (s : I) (b : Bool) (x : Circle × ℝ) : boundaryFaces p hp :=
  if x.2 = 0 then zeroPolar p hp n s x.1 else (roundedChart p hp n s b).symm (ray b x)

private theorem bank_cont (s : I) (b : Bool) : Continuous (bank p hp n s b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.2 = 0
  · change Tendsto _ _ (𝓝 (bank p hp n s b x))
    rw [bank,ite_eq_left hx]
    apply Tendsto.if
    · have hcont := (physicalAmbient p hp n s).continuous.comp
        ((sectorSlit p hp n false).continuous.comp (polarRim.continuous.comp (continuous_fst (Y:=ℝ))))
      exact hcont.continuousAt.tendsto.mono_left inf_le_left
    · let F := 𝓝 x ⊓ 𝓟 {y : Circle × ℝ | y.2 ≠ 0}
      have hr : Tendsto (fun q : Circle × ℝ ↦ rad q.2) F (𝓝 0) := by
        have h := (rad_cont.comp continuous_snd).continuousAt (x:=x) |>.tendsto.mono_left (show F ≤ 𝓝 x from inf_le_left)
        have h₀ : rad x.2=0 := by simp [hx,rad]
        change Tendsto (fun q : Circle × ℝ ↦ rad q.2) F (𝓝 (rad x.2)) at h
        rwa [h₀] at h
      have hpos : ∀ᶠ q in F, 0 < rad q.2 := by
        have hn : ∀ᶠ q in F, q.2≠0 := mem_inf_of_right (mem_principal_self _)
        exact hn.mono fun _ h ↦ rad_pos h
      have hw : Tendsto (fun q : Circle × ℝ ↦ angle b q.1) F (𝓝 (angle b x.1)) :=
        ((angle_cont b).comp continuous_fst).continuousAt.tendsto.mono_left inf_le_left
      have h := tendsto_roundedChart_symm_polar p hp n s b hr hpos hw
      cases b
      · exact h
      · simpa only [angle,ite_true,polarSlit_opposite,zeroPolar,ray] using h
  · have hc := (roundedChart p hp n s b).symm.continuousAt (by rw [OpenPartialHomeomorph.symm_source,roundedChart_target]; exact ray_mem b x hx) |>.comp (ray_cont b hx)
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with y hy
    simp [bank,hy]

private def side (t : ℝ) : Bool := decide (0<t)

private def polarBand (s : I) : C(Circle × ℝ,boundaryFaces p hp) where
  toFun x := if x.2 ≤ 0 then bank p hp n s false x else bank p hp n s true x
  continuous_toFun := Continuous.if_le (bank_cont p hp n s false) (bank_cont p hp n s true)
    continuous_snd continuous_const (fun x hx ↦ by simp [bank,hx])

private theorem polarBand_zero (s : I) (w : Circle) :
    polarBand p hp n s (w,0) = zeroPolar p hp n s w := by simp [polarBand,bank]

private theorem polarBand_off (s : I) (x : Circle × ℝ) (hx : x.2 ≠ 0) :
    polarBand p hp n s x = (roundedChart p hp n s (side x.2)).symm (ray (side x.2) x) := by
  by_cases h : x.2 ≤ 0 <;> simp [polarBand,bank,side,h,hx,show (0<x.2) ↔ ¬x.2≤0 from lt_iff_not_ge]

private theorem polarBand_source (s : I) (x : Circle × ℝ) (hx : x.2 ≠ 0) :
    polarBand p hp n s x ∈ (roundedChart p hp n s (side x.2)).source := by
  rw [polarBand_off p hp n s x hx]
  exact (roundedChart p hp n s _).map_target (by rw [roundedChart_target]; exact ray_mem _ x hx)

private theorem ray_injective (w u : Circle) (t v : ℝ) (ht : t ≠ 0) (hs : side t = side v)
    (hray : ray (side t) (w,t) = ray (side t) (u,v)) : (w,t) = (u,v) := by
  change ((rad t:ℂ)*(angle (side t) w:ℂ))⁻¹ = ((rad v:ℂ)*(angle (side t) u:ℂ))⁻¹ at hray
  have hm := inv_injective hray
  change (rad t:ℂ)*(angle (side t) w:ℂ) = (rad v:ℂ)*(angle (side t) u:ℂ) at hm
  have hr := congrArg norm hm
  simp only [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg (rad_nonneg _)] at hr
  have hphase : angle (side t) w = angle (side t) u := by
    rw [← hr] at hm
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast (rad_pos ht).ne') hm)
  refine Prod.ext ((angle_inj (side t)) hphase) ?_
  have hh := rad_inj hr
  by_cases h : 0 < t <;> by_cases h' : 0 < v
  · simpa only [abs_of_pos h,abs_of_pos h'] using hh
  · simp [side,h,h'] at hs
  · simp [side,h,h'] at hs
  · simpa only [abs_of_nonpos (not_lt.mp h),abs_of_nonpos (not_lt.mp h'),neg_inj] using hh

private theorem off_injective (s : I) (w u : Circle) (t v : ℝ) (ht : t ≠ 0) (hv : v ≠ 0)
    (he : polarBand p hp n s (w,t) = polarBand p hp n s (u,v)) : (w,t) = (u,v) := by
  have ha := polarBand_source p hp n s (w,t) ht
  have hb := polarBand_source p hp n s (u,v) hv
  have hdis (a b : Bool) (hab : a ≠ b) : Disjoint (roundedChart p hp n s a).source (roundedChart p hp n s b).source := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact roundedCharts_disjoint p hp n s
    · exact (roundedCharts_disjoint p hp n s).symm
    · exact (hab rfl).elim
  have hs : side t = side v := by
    by_contra hn
    exact (disjoint_left.mp (hdis _ _ hn)) (he ▸ ha) hb
  rw [polarBand_off p hp n s (w,t) ht,polarBand_off p hp n s (u,v) hv] at he
  change (roundedChart p hp n s (side t)).symm (ray (side t) (w,t)) = (roundedChart p hp n s (side v)).symm (ray (side v) (u,v)) at he
  rw [← hs] at he
  apply ray_injective w u t v ht hs
  exact (roundedChart p hp n s (side t)).symm.injOn
    (by rw [OpenPartialHomeomorph.symm_source,roundedChart_target]; exact ray_mem _ (w,t) ht)
    (by rw [OpenPartialHomeomorph.symm_source,roundedChart_target]; exact ray_mem _ (u,v) hv) he

private theorem polarBand_inj (s : I) : Function.Injective (polarBand p hp n s) := by
  have zero_off (w : Circle) (x : Circle × ℝ) (hx : x.2 ≠ 0) :
      polarBand p hp n s (w,0) ≠ polarBand p hp n s x := by
    rw [polarBand_zero]
    intro h
    exact zero_not_pants p hp n s _ w (h ▸ polarBand_source p hp n s x hx)
  rintro ⟨w,t⟩ ⟨u,v⟩ he
  by_cases ht : t = 0
  · subst t
    by_cases hv : v=0
    · subst v
      rw [polarBand_zero,polarBand_zero] at he
      exact Prod.ext (polarRim.injective ((sectorSlit_embedding p hp n false).injective
        ((physicalAmbient p hp n s).injective he))) rfl
    · exact (zero_off w (u,v) hv he).elim
  by_cases hv : v=0
  · subst v
    exact (zero_off u (w,t) ht he.symm).elim
  exact off_injective p hp n s w u t v ht hv he

/-- Ordinary polar coordinates on the two actual pants with their common physical slit
as zero section, in the reciprocal-phase angular parametrization. -/
def polarCollar (s : I) : OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (polarBand p hp n s).continuous (polarBand_inj p hp n s)
    (isOpenMap_of_mem_collar_or_pants p hp n s (polarBand p hp n s).continuous (polarBand_inj p hp n s) (by
      rintro ⟨w,t⟩
      by_cases ht : t=0
      · subst t
        left
        rw [polarBand_zero,zero_as_marked]
        exact (roundedSectorCollar p hp n s).map_source (by simp)
      · exact Or.inr ⟨side t,polarBand_source p hp n s (w,t) ht⟩))).toOpenPartialHomeomorph _

@[simp] theorem polarCollar_source (s : I) : (polarCollar p hp n s).source = univ := rfl

/-- Every nonzero level lies on its prescribed physical pants and has ordinary planar
radius strictly greater than three halves. -/
theorem polarCollar_off (s : I) (w : Circle) {t : ℝ} (ht : t ≠ 0) :
    let b := decide (0<t)
    let q := polarCollar p hp n s (w,t)
    q ∈ (roundedChart p hp n s b).source ∧ 3/2 < ‖roundedChart p hp n s b q‖ := by
  have hs := polarBand_source p hp n s (w,t) ht
  change _ ∧ 3/2 < ‖roundedChart p hp n s (side t) (polarBand p hp n s (w,t))‖
  refine ⟨hs,?_⟩
  rw [polarBand_off p hp n s (w,t) ht]
  change 3/2 < ‖roundedChart p hp n s (side t) ((roundedChart p hp n s (side t)).symm _)‖
  rw [(roundedChart p hp n s (side t)).right_inv (by rw [roundedChart_target]; exact ray_mem _ (w,t) ht)]
  change 3/2 < ‖((rad t:ℂ)*(angle (side t) w:ℂ))⁻¹‖
  rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg (rad_nonneg _),Circle.norm_coe,mul_one,← one_div]
  exact (lt_div_iff₀ (rad_pos ht)).mpr (by linarith [rad_lt t])

/-- Off the central circle the ordinary reciprocal angle and radius recover the physical point. -/
theorem polarCollar_apply_ne_zero (s : I) (w : Circle) {t : ℝ} (ht : t ≠ 0) :
    polarCollar p hp n s (w,t) = (roundedChart p hp n s (decide (0<t))).symm
      ((((2*|t|/(1+3*|t|):ℝ):ℂ)*((if 0<t then w⁻¹ else w : Circle):ℂ))⁻¹) := by
  have h := polarBand_off p hp n s (w,t) ht
  change polarBand p hp n s (w,t) = _
  simpa only [ray,angle,side,rad,decide_eq_true_eq] using h

/-- The physical center reads the original four-edge traversal in the polar phase coordinate. -/
theorem polarCollar_zero (s : I) (w : Circle) : polarCollar p hp n s (w,0) =
    roundedSectorCollar p hp n s ((perimeterPhase p hp n).symm w,0) :=
  (polarBand_zero p hp n s w).trans (zero_as_marked p hp n s w)

/-- The two signed unit levels are the actual inverse pants charts on the ordinary
radius-two circle, traversed in opposite directions by the two banks. -/
theorem polarCollar_unit (s : I) (b : Bool) (w : Circle) :
    polarCollar p hp n s (w,if b then 1 else -1) =
      (roundedChart p hp n s b).symm (2*((if b then w else w⁻¹ : Circle):ℂ)) := by
  let t : ℝ := if b then 1 else -1
  have ht : t ≠ 0 := by cases b <;> norm_num [t]
  have hside : side t = b := by cases b <;> norm_num [t,side]
  have hr : rad t = 1/2 := by cases b <;> norm_num [rad,t]
  change polarBand p hp n s (w,t) = _
  rw [polarBand_off p hp n s (w,t) ht]
  change (roundedChart p hp n s (side t)).symm (ray (side t) (w,t)) = _
  rw [hside]
  apply congrArg (roundedChart p hp n s b).symm
  change ((rad t:ℂ)*(angle b w:ℂ))⁻¹ = _
  cases b <;> norm_num [angle,hr,mul_comm]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

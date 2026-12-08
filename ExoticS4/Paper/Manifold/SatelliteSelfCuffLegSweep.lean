import ExoticS4.Paper.Manifold.SatelliteSelfCuffLegs

/-!
# The fixed finite satellite legs on the marked self meridians

Radially shorten each radius-one-quarter leg inside the planar pants. On the
resulting native inner wall sweep its height to the middle. The normalized
angular formula extends to the terminal radius and gives the original meridian
or its reverse. Evaluating the annulus at angle one tracks the basing path
(X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube PantsShear

private def legPoint (upper : Bool) (r : ℝ) (w : Circle) : ℂ := bankPuncture upper + (r:ℂ)*w

private theorem leg_dist (upper : Bool) (r : ℝ) (hr : 0 ≤ r) (w : Circle) :
    ‖legPoint upper r w-bankPuncture upper‖ = r := by
  simp [legPoint, abs_of_nonneg hr]

private theorem leg_pants (upper : Bool) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (w : Circle) :
    legPoint upper r w ∈ PantsShear.pants := by
  have he := leg_dist upper r hr.1.le w
  have hn : legPoint upper r w ≠ bankPuncture upper := by
    intro h; rw [h, sub_self, norm_zero] at he; exact hr.1.ne he
  cases upper
  · refine ⟨?_, hn⟩
    intro h
    rw [h] at he
    norm_num [bankPuncture] at he
    linarith [hr.2]
  · refine ⟨hn, ?_⟩
    intro h
    rw [h] at he
    norm_num [bankPuncture] at he
    linarith [hr.2]

private theorem leg_in_bank (upper : Bool) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (hu : r < bankDiskRadius upper c) (w : Circle) : legPoint upper r w ∈ bankImage upper c := by
  have he := leg_dist upper r hr.le w
  refine puncturedDisk_subset_bankImage upper hc ?_ (he.trans_lt hu)
  intro h; rw [h, sub_self, norm_zero] at he; exact hr.ne he

private def blend (t : I) (x y : ℝ) : ℝ := (1-t.val)*x+t.val*y

private theorem blend_mem (t : I) {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    blend t x y ∈ Ioo a b :=
  convex_Ioo _ _ hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private def legInChart (s : I) (b upper : Bool) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    C(Circle, boundaryFaces p hp) :=
  ⟨fun w ↦ (roundedChart p hp n s b).symm (legPoint upper r w),
    (roundedChart p hp n s b).continuousOn_symm.comp_continuous (by unfold legPoint; fun_prop)
      fun w ↦ by rw [roundedChart_target]; exact leg_pants upper hr w⟩

private def radiusSweep (s : I) (b upper : Bool) {r₀ r₁ : ℝ} (h₀ : r₀ ∈ Ioo (0:ℝ) 1) (h₁ : r₁ ∈ Ioo (0:ℝ) 1) :
    (legInChart p hp n s b upper r₀ h₀).Homotopy (legInChart p hp n s b upper r₁ h₁) where
  toFun q := (roundedChart p hp n s b).symm (legPoint upper (blend q.1 r₀ r₁) q.2)
  continuous_toFun := (roundedChart p hp n s b).continuousOn_symm.comp_continuous
    (by unfold legPoint blend; fun_prop) fun q ↦ by rw [roundedChart_target]; exact leg_pants upper (blend_mem q.1 h₀ h₁) q.2
  map_zero_left w := by simp [legInChart, blend]
  map_one_left w := by simp [legInChart, blend]

private def phaseOffset (upper : Bool) (r : ℝ) (w : Circle) : ℂ :=
  (if upper then -1 else 1) + (r:ℂ)*w

private theorem offset_ne (upper : Bool) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (w : Circle) : phaseOffset upper r w ≠ 0 := by
  intro h
  change (if upper then -1 else 1 : ℂ) + (r:ℂ)*w = 0 at h
  have h' : (r:ℂ)*w = -(if upper then -1 else 1 : ℂ) := by linear_combination h
  have he := congrArg norm h'
  cases upper <;> simp [abs_of_nonneg hr.1] at he <;> linarith [hr.2]

private def nativePhase (b upper : Bool) (c : ℂ) (hc : c ≠ 0) (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) (w : Circle) : Circle :=
  let η := circlePhase (phaseOffset upper r w) (offset_ne upper hr w)
  markedAngle b (circlePhase c hc) * (if upper then η / w else w / η)

private theorem phaseFormula (b upper : Bool) (c : ℂ) (hc : c ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (w : Circle) :
    (nativePhase b upper c hc r ⟨hr.1.le,hr.2⟩ w : ℂ) = (bankInverse b upper c (legPoint upper r w)).1 := by
  let z := legPoint upper r w
  have hz : z ≠ 0 := (leg_pants upper hr w).1
  let v := c*(1-z⁻¹)
  have e : v = c*((z-1)/z) := by dsimp [v]; field_simp [hz]
  have h : phase v = phase c * (phase (z-1)/phase z) := by rw [e, phase_mul, phase_div]
  have hphase : (if upper then phase (phaseOffset upper r w)/(w:ℂ) else
      (w:ℂ)/phase (phaseOffset upper r w)) = phase (z-1)/phase z := by
    cases upper
    · change (w:ℂ)/phase (1+(r:ℂ)*w) = phase (1+(r:ℂ)*w-1)/phase (1+(r:ℂ)*w)
      rw [add_sub_cancel_left, phase_pos_mul hr.1]
    · change phase (-1+(r:ℂ)*w)/(w:ℂ) = phase (0+(r:ℂ)*w-1)/phase (0+(r:ℂ)*w)
      rw [zero_add, phase_pos_mul hr.1, sub_eq_neg_add]
  have ha : ((if upper then circlePhase (phaseOffset upper r w) (offset_ne upper ⟨hr.1.le,hr.2⟩ w) / w
      else w / circlePhase (phaseOffset upper r w) (offset_ne upper ⟨hr.1.le,hr.2⟩ w) : Circle) : ℂ) = phase (z-1)/phase z := by
    cases upper <;> exact hphase
  cases b
  · change phase c * _ = v/(‖v‖:ℂ)
    rw [ha]
    exact h.symm
  · change -(phase c) * _ = -v/(‖v‖:ℂ)
    rw [ha, neg_div, neg_mul]
    exact congrArg Neg.neg h.symm

private def endPhase (b upper : Bool) (c : ℂ) (hc : c ≠ 0) : C(Circle, Circle) :=
  ⟨fun w ↦ markedAngle b (circlePhase c hc) * (if upper then (-1:Circle)/w else w),
    by cases upper <;> simp <;> fun_prop⟩

private theorem nativePhase_zero (b upper : Bool) (c : ℂ) (hc : c ≠ 0) (w : Circle) :
    nativePhase b upper c hc 0 (by norm_num) w = endPhase b upper c hc w := by
  cases upper
  · have h : circlePhase (phaseOffset false 0 w) (offset_ne false (by norm_num) w) = 1 :=
      Circle.ext (by simp [circlePhase, phaseOffset, phase])
    change _ * (w / circlePhase _ _) = _ * w
    rw [h, div_one]
  · have h : circlePhase (phaseOffset true 0 w) (offset_ne true (by norm_num) w) = -1 :=
      Circle.ext (by simp [circlePhase, phaseOffset, phase])
    change _ * (circlePhase _ _ / w) = _ * (-1 / w)
    rw [h]

/-- Terminal circle of the self sweep, with the original physical angular parametrization and its rotation. -/
def orientedMeridian (b upper : Bool) : C(Circle, boundaryFaces p hp) :=
  (strandMeridian p hp n b).comp (endPhase b upper (bankScale p hp n b) (bankScale_ne_zero p hp n b))

theorem orientedMeridian_apply (b upper : Bool) (w : Circle) :
    orientedMeridian p hp n b upper w = strandMeridian p hp n b
      (markedAngle b (circlePhase (bankScale p hp n b) (bankScale_ne_zero p hp n b)) *
        (if upper then (-1:Circle)/w else w)) := rfl

private def shrink (r : ℝ) (t : I) := (1-t.val)*r

private theorem shrink_mem {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : I) : shrink r t ∈ Ico (0:ℝ) 1 := by
  refine ⟨mul_nonneg (sub_nonneg.mpr t.property.2) hr.1.le, ?_⟩
  exact (mul_le_of_le_one_left hr.1.le (by linarith [t.property.1])).trans_lt hr.2

private theorem quotientPhase_cont {X : Type*} [TopologicalSpace X] (phaseAtCenter : Circle) (upper : Bool)
    {η w : X → Circle} (hη : Continuous η) (hw : Continuous w) :
    Continuous (fun x ↦ phaseAtCenter * (if upper then η x / w x else w x / η x)) := by
  cases upper
  · exact continuous_const.mul (hw.div' hη)
  · exact continuous_const.mul (hη.div' hw)

private theorem varyingPhase_cont (b upper : Bool) (c : ℂ) (hc : c ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    Continuous (fun q : I × Circle ↦ nativePhase b upper c hc (shrink r q.1) (shrink_mem hr q.1) q.2) := by
  let d : I × Circle → ℂ := fun q ↦ phaseOffset upper (shrink r q.1) q.2
  have hd : Continuous d := by dsimp [d, phaseOffset, shrink]; fun_prop
  let η := fun q : I × Circle ↦ circlePhase (d q) (offset_ne upper (shrink_mem hr q.1) q.2)
  have hη : Continuous η :=
    (contDiffOn_phase.continuousOn.comp_continuous hd (fun q ↦ offset_ne upper (shrink_mem hr q.1) q.2)).subtype_mk _
  exact quotientPhase_cont (markedAngle b (circlePhase c hc)) upper hη continuous_snd

private def nativeHeight (s : I) (b upper : Bool) {r : ℝ} (hr : 0 < r)
    (hu : r < bankDiskRadius upper (bankScale p hp n b)) (w : Circle) : InnerHeight :=
  ⟨(bankInverse b upper (bankScale p hp n b) (legPoint upper r w)).2, by
    obtain ⟨_, t, _, he, _⟩ := chart_symm_bankImage p hp n s b upper (leg_in_bank upper (bankScale_ne_zero p hp n b) hr hu w)
    rw [he]
    exact t.property⟩

private theorem nativeHeight_cont (s : I) (b upper : Bool) {r : ℝ} (hr : 0 < r)
    (hu : r < bankDiskRadius upper (bankScale p hp n b)) : Continuous (nativeHeight p hp n s b upper hr hu) := by
  apply Continuous.subtype_mk
  have hz : Continuous (legPoint upper r) := by unfold legPoint; fun_prop
  have h' (w : Circle) := (bankInverse_smooth b upper (bankScale_ne_zero p hp n b)
    (leg_in_bank upper (bankScale_ne_zero p hp n b) hr hu w).1).continuousAt
  exact continuous_iff_continuousAt.mpr fun w ↦ ((h' w).comp hz.continuousAt).snd

private def wallSweep (s : I) (b upper : Bool) {r : ℝ} (hr : 0 < r)
    (hu : r < bankDiskRadius upper (bankScale p hp n b)) :
    (legInChart p hp n s b upper r ⟨hr, hu.trans (bankDiskRadius_bounds upper (bankScale_ne_zero p hp n b)).2⟩).Homotopy
      (orientedMeridian p hp n b upper) := by
  let c := bankScale p hp n b
  have hc : c ≠ 0 := bankScale_ne_zero p hp n b
  have hR : r ∈ Ioo (0:ℝ) 1 := ⟨hr, hu.trans (bankDiskRadius_bounds upper hc).2⟩
  let h := nativeHeight p hp n s b upper hr hu
  let h' : I × Circle → InnerHeight := fun q ↦ ⟨blend q.1 (h q.2).val (1/2), blend_mem q.1 (h q.2).property (by norm_num)⟩
  have hcont : Continuous h' := by
    apply Continuous.subtype_mk
    have hh : Continuous (fun q : I × Circle ↦ (h q.2).val) :=
      continuous_subtypeVal.comp ((nativeHeight_cont p hp n s b upper hr hu).comp continuous_snd)
    exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst) |>.mul hh).add
      ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)
  let a := fun q : I × Circle ↦ nativePhase b upper c hc (shrink r q.1) (shrink_mem hR q.1) q.2
  refine {toFun := fun q ↦ selfCollar p hp n b (a q, h' q)
          continuous_toFun := (continuous_subtypeVal.comp (selfBandHomeomorph p hp n b).continuous).comp
            ((varyingPhase_cont b upper c hc hR).prodMk hcont)
          map_zero_left := ?_
          map_one_left := ?_}
  · intro w
    have hm := leg_in_bank upper hc hr hu w
    obtain ⟨w', t, _, he, hs⟩ := chart_symm_bankImage p hp n s b upper hm
    change selfCollar p hp n b _ = (roundedChart p hp n s b).symm (legPoint upper r w)
    rw [hs]
    apply congrArg (selfCollar p hp n b)
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · have h₀ : a (0,w) = nativePhase b upper c hc r ⟨hr.le,hR.2⟩ w := by simp [a, shrink]
      rw [h₀]
      exact (phaseFormula b upper c hc hR w).trans (congrArg Prod.fst he)
    · change blend 0 (h w).val (1/2) = _
      simpa [blend, h, nativeHeight] using congrArg Prod.snd he
  · intro w
    change selfCollar p hp n b (a (1,w), h' (1,w)) = strandMeridian p hp n b (endPhase b upper c hc w)
    rw [← selfCollar_mid p hp n b]
    apply congrArg (selfCollar p hp n b)
    refine Prod.ext ?_ (Subtype.ext (by simp [h', blend]))
    simpa [a, shrink] using nativePhase_zero b upper c hc w

/-- The pullback of the fixed finite leg of radius one quarter under the physical rounded chart. -/
def fixedSelfLeg (s : I) (b upper : Bool) : C(Circle, boundaryFaces p hp) :=
  legInChart p hp n s b upper (1/4) (by norm_num)

/-- At the original angular basepoint and every phase this is the finite leg used in the paper. -/
theorem fixedSelfLeg_apply (s : I) (b upper : Bool) (u : I) :
    fixedSelfLeg p hp n s b upper (Circle.expLoop u) =
      (roundedChart p hp n s b).symm (legLoop (if upper then 0 else 1) u) := by
  change (roundedChart p hp n s b).symm (legPoint upper (1/4) (Circle.expLoop u)) = _
  apply congrArg (roundedChart p hp n s b).symm
  cases upper <;> rfl

/-- A physical annulus from the prescribed radius-one-quarter leg to its oriented original middle meridian. -/
def selfLegHomotopy (s : I) (b upper : Bool) :
    (fixedSelfLeg p hp n s b upper).Homotopy (orientedMeridian p hp n b upper) := by
  let R := bankDiskRadius upper (bankScale p hp n b)
  have hR : R ∈ Ioo (0:ℝ) 1 := bankDiskRadius_bounds upper (bankScale_ne_zero p hp n b)
  have hr : R/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hR.1], by linarith [hR.2]⟩
  exact (radiusSweep p hp n s b upper (r₀ := 1/4) (by norm_num) hr).trans
    (wallSweep p hp n s b upper hr.1 (by change R/2 < R; linarith [hR.1]))

/-- The marked basepoint travels along the image of angle one throughout the physical annulus. -/
def selfLegAccess (s : I) (b upper : Bool) :
    Path (fixedSelfLeg p hp n s b upper 1) (orientedMeridian p hp n b upper 1) where
  toFun t := selfLegHomotopy p hp n s b upper (t,1)
  continuous_toFun := (selfLegHomotopy p hp n s b upper).continuous.comp (continuous_id.prodMk continuous_const)
  source' := (selfLegHomotopy p hp n s b upper).map_zero_left 1
  target' := (selfLegHomotopy p hp n s b upper).map_one_left 1

/-- The explicit basing path transports the original oriented strand meridian to the fixed finite leg. -/
theorem selfLeg_based (s : I) (b upper : Bool) :
    PathGroup.conjPath (selfLegAccess p hp n s b upper)
      (pathClass (Circle.expLoop.map (orientedMeridian p hp n b upper).continuous)) =
      pathClass (Circle.expLoop.map (fixedSelfLeg p hp n s b upper).continuous) := by
  let H := selfLegHomotopy p hp n s b upper
  let sq : C(I × I, boundaryFaces p hp) := ⟨fun x ↦ H (x.2, Circle.expLoop x.1),
    H.continuous.comp (continuous_snd.prodMk (Circle.expLoop.continuous.comp continuous_fst))⟩
  apply conjPath_eq_of_homotopic (homotopic_of_square sq _ _ _ _ ?_ ?_ ?_ ?_)
  · intro t; exact (H.map_zero_left _).symm
  · intro t; exact congrArg (fun w : Circle ↦ H (t,w)) Circle.expLoop.target.symm
  · intro t; exact congrArg (fun w : Circle ↦ H (t,w)) Circle.expLoop.source.symm
  · intro t; exact (H.map_one_left _).symm

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

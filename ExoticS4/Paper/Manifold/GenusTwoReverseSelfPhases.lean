import ExoticS4.Paper.Manifold.SatelliteExchangedLegs

/-!
# Reversing the self phases of a genus-two marking

Exchange the two finite ends of each planar pants chart. A height-dependent
half-turn in its self collar matches the original legs at signed levels ±1
and gives literal inversion on the core (X l.652–656, 864–883).
-/

open TauCeti Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.GenusTwoMarking

open Satellite.MarkedSatellite.CutPants
open private exchange_finite finitePoint expLoop_onto from
  ExoticS4.Paper.Manifold.SatelliteExchangedLegs

private abbrev CM := (𝓡 1).prod 𝓘(ℝ,ℝ)

private def turn : (Circle × ℝ) ≃ₘ⟮CM,CM⟯ (Circle × ℝ) where
  toFun p := (Circle.exp (Real.pi*p.2)*p.1⁻¹,-p.2)
  invFun p := (Circle.exp (Real.pi*(-p.2))*p.1⁻¹,-p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := ((contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_snd)).mul
    contMDiff_fst.inv).prodMk contMDiff_snd.neg
  contMDiff_invFun := ((contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_snd.neg)).mul
    contMDiff_fst.inv).prodMk contMDiff_snd.neg

private theorem turn_unit (w : Circle) {t : ℝ} (ht : t = 1 ∨ t = -1) :
    turn (w,t) = (-w⁻¹,-t) := by
  refine Prod.ext ?_ rfl
  apply Circle.ext
  rcases ht with rfl|rfl <;> change (Circle.exp _ : ℂ)*(w⁻¹:Circle) = -((w⁻¹ : Circle):ℂ) <;>
    simp [Circle.coe_exp,Complex.exp_pi_mul_I]

variable (M : GenusTwoMarking)

private def reversedCuff (r : Fin 3) : C(Circle,M.carrier) :=
  if r=2 then M.cuff r else (M.cuff r).comp (Homeomorph.inv Circle).toContinuousMap

private def collar (r : Fin 3) : OpenPartialHomeomorph (Circle × ℝ) M.carrier :=
  if r=2 then M.cuffCollar r else turn.toHomeomorph.transOpenPartialHomeomorph (M.cuffCollar r)

private theorem cuff_range (r : Fin 3) : range (reversedCuff M r) = range (M.cuff r) := by
  by_cases h : r=2
  · simp [reversedCuff,h]
  · simp only [reversedCuff,ite_eq_right h]
    change range (M.cuff r ∘ (Homeomorph.inv Circle)) = _
    rw [range_comp,(Homeomorph.inv Circle).surjective.range_eq,image_univ]

private theorem collar_source (r : Fin 3) : (collar M r).source = univ := by
  by_cases h : r=2 <;> simp [collar,h,Homeomorph.transOpenPartialHomeomorph,M.cuffCollar_source]

private theorem collar_target (r : Fin 3) : (collar M r).target = (M.cuffCollar r).target := by
  by_cases h : r=2 <;> simp [collar,h,Homeomorph.transOpenPartialHomeomorph]

private def pantsChart' (i : Fin 2) :=
  (M.pantsChart i).transHomeomorph exchangeLegs.toHomeomorph

private theorem chart_source (i : Fin 2) : (pantsChart' M i).source = (M.pantsChart i).source := by
  simp [pantsChart',OpenPartialHomeomorph.transHomeomorph]

private theorem chart_mem (z : ℂ) : exchangeLegs z ∈ PantsShear.pants ↔ z ∈ PantsShear.pants := by
  have h₀ : exchangeLegs 0 = 1 := by rw [exchangeLegs_inner (by norm_num)]; ring
  have h₁ : exchangeLegs 1 = 0 := by rw [exchangeLegs_inner (by norm_num)]; ring
  have ha : exchangeLegs z ≠ 0 ↔ z ≠ 1 := by rw [← h₁]; exact exchangeLegs.injective.ne_iff
  have hb : exchangeLegs z ≠ 1 ↔ z ≠ 0 := by rw [← h₀]; exact exchangeLegs.injective.ne_iff
  exact (and_congr ha hb).trans and_comm

private theorem chart_target (i : Fin 2) : (pantsChart' M i).target = PantsShear.pants := by
  rw [pantsChart', OpenPartialHomeomorph.transHomeomorph_target, M.pants_target]
  ext z
  change exchangeLegs.symm z ∈ PantsShear.pants ↔ z ∈ PantsShear.pants
  simpa only [exchangeLegs.apply_symm_apply] using (chart_mem (exchangeLegs.symm z)).symm

private theorem inverse_chart_post (c : OpenPartialHomeomorph M.carrier ℂ) (e : ℂ ≃ₜ ℂ) (z : ℂ) :
    (c.transHomeomorph e).symm (e z) = c.symm z :=
  congrArg c.symm (e.symm_apply_apply z)

private theorem inverse_chart_exchange (i : Fin 2) (z : ℂ) :
    (pantsChart' M i).symm (exchangeLegs z) = (M.pantsChart i).symm z :=
  inverse_chart_post M (M.pantsChart i) exchangeLegs.toHomeomorph z

private theorem exchange_zero_leg (t v : I) (hv : Circle.expLoop v = -Circle.expLoop t) :
    exchangeLegs (PantsShear.legLoop 1 v) = PantsShear.legLoop 0 t := by
  change exchangeLegs (finitePoint false (Circle.expLoop v)) = finitePoint true (Circle.expLoop t)
  rw [exchange_finite,hv,neg_neg]
  rfl

private theorem exchange_one_leg (t v : I) (hv : Circle.expLoop v = -Circle.expLoop t) :
    exchangeLegs (PantsShear.legLoop 0 v) = PantsShear.legLoop 1 t := by
  change exchangeLegs (finitePoint true (Circle.expLoop v)) = finitePoint false (Circle.expLoop t)
  rw [exchange_finite,hv,neg_neg]
  rfl

private theorem finite_zero (i : Fin 2) (t : I) :
    (pantsChart' M i).symm (PantsShear.legLoop 0 t) =
      collar M i.castSucc (Circle.expLoop t,-1) := by
  obtain ⟨v,hv⟩ := expLoop_onto (-(Circle.expLoop t))
  refine (congrArg (pantsChart' M i).symm (exchange_zero_leg t v hv).symm).trans
    ((inverse_chart_exchange M i _).trans ((M.pants_leg_collar i 1 v).trans ?_))
  change M.cuffCollar i.castSucc (Circle.expLoop.symm v,1) = _
  rw [collar,ite_eq_right (show i.castSucc ≠ (2 : Fin 3) from Fin.castSucc_ne_last _)]
  change _ = M.cuffCollar _ (turn _)
  rw [turn_unit _ (Or.inr rfl),StandardMarking.expLoop_reverse,hv,inv_neg,neg_neg]

private theorem finite_one (i : Fin 2) (t : I) :
    (pantsChart' M i).symm (PantsShear.legLoop 1 t) =
      collar M i.castSucc (Circle.expLoop.symm t,1) := by
  obtain ⟨v,hv⟩ := expLoop_onto (-(Circle.expLoop t))
  refine (congrArg (pantsChart' M i).symm (exchange_one_leg t v hv).symm).trans
    ((inverse_chart_exchange M i _).trans ((M.pants_leg_collar i 0 v).trans ?_))
  change M.cuffCollar i.castSucc (Circle.expLoop v,-1) = _
  rw [collar,ite_eq_right (show i.castSucc ≠ (2 : Fin 3) from Fin.castSucc_ne_last _)]
  change _ = M.cuffCollar _ (turn _)
  rw [turn_unit _ (Or.inl rfl),StandardMarking.expLoop_reverse,inv_inv,hv]

private theorem exchange_outer_leg (t : I) :
    exchangeLegs (PantsShear.legLoop 2 t) = PantsShear.legLoop 2 t := by
  apply exchangeLegs_outer
  change 2 ≤ ‖0+(2:ℂ)*(Circle.expLoop (σ t):ℂ)‖
  rw [zero_add,norm_mul,Circle.norm_coe,mul_one]; norm_num

private theorem legs (i : Fin 2) (r : Fin 3) (t : I) :
    (pantsChart' M i).symm (PantsShear.legLoop r t) =
      collar M (pantsLegCuff i r)
        ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
          pantsLegHeight i r) := by
  fin_cases r
  · exact finite_zero M i t
  · exact finite_one M i t
  · exact (congrArg (pantsChart' M i).symm (exchange_outer_leg t).symm).trans
      ((inverse_chart_exchange M i _).trans (M.pants_leg_collar i 2 t))

/-- Given a genus-two marking `M`, reverse the central phase and signed height of both self
collars and exchange the finite pants legs on the same smooth oriented carrier. This relabels the
supplied marking (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def reverseSelfCuffPhases : GenusTwoMarking where
  carrier := M.carrier
  orientation := M.orientation
  euler := M.euler
  cuff := reversedCuff M
  cuff_embedding r := by
    by_cases h : r=2
    · simpa [reversedCuff,h] using M.cuff_embedding r
    · simpa [reversedCuff,h] using (M.cuff_embedding r).comp (Homeomorph.inv Circle).isEmbedding
  cuff_smooth r := by
    by_cases h : r=2
    · simpa [reversedCuff,h] using M.cuff_smooth r
    · simpa [reversedCuff,h] using (M.cuff_smooth r).comp (contMDiff_inv (𝓡 1) ∞)
  cuffCollar := collar M
  cuffCollar_source := collar_source M
  cuffCollar_zero r w := by
    by_cases h : r=2
    · simpa [collar,reversedCuff,h] using M.cuffCollar_zero r w
    · simpa [collar,reversedCuff,h,Homeomorph.transOpenPartialHomeomorph,turn]
        using M.cuffCollar_zero r w⁻¹
  cuffCollar_smooth r := by
    by_cases h : r=2
    · simpa [collar,h] using M.cuffCollar_smooth r
    · simp only [collar,ite_eq_right h]
      exact (M.cuffCollar_smooth r).comp turn.contMDiff.contMDiffOn fun x hx ↦ hx
  cuffCollar_symm_smooth r := by
    by_cases h : r=2
    · simpa [collar,h] using M.cuffCollar_symm_smooth r
    · simp only [collar,ite_eq_right h]
      exact turn.symm.contMDiff.comp_contMDiffOn (M.cuffCollar_symm_smooth r)
  disjoint_cuffCollars := by
    intro r s h
    rw [collar_target,collar_target]; exact M.disjoint_cuffCollars h
  disjoint_cuffs := by
    intro r s h
    rw [cuff_range,cuff_range]
    exact M.disjoint_cuffs h
  pantsChart := pantsChart' M
  pants_target := chart_target M
  pants_smooth i := (chart_source M i).symm ▸
    exchangeLegs.contMDiff.comp_contMDiffOn (M.pants_smooth i)
  pants_symm_smooth i := by
    apply (M.pants_symm_smooth i).comp exchangeLegs.symm.contMDiff.contMDiffOn
    intro x hx
    rw [M.pants_target]
    exact (chart_mem _).mp (by rwa [exchangeLegs.apply_symm_apply,← chart_target M i])
  pants_leg_collar := legs M
  pants_complement := by simp only [chart_source,cuff_range]; exact M.pants_complement
  torusRegion := M.torusRegion
  torusRegion_eq i := by rw [chart_source,cuff_range]; exact M.torusRegion_eq i
  disjoint_torusRegions := M.disjoint_torusRegions
  connected_torusRegion := M.connected_torusRegion
  external_complement := by rw [cuff_range]; exact M.external_complement

/-- Given a genus-two marking `M`, each reversed self cuff uses the inverse of its original circle
parameter (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem reverseSelfCuffPhases_self (i : Fin 2) (w : Circle) :
    M.reverseSelfCuffPhases.cuff i.castSucc w = M.cuff i.castSucc w⁻¹ := by
  fin_cases i <;> rfl

/-- Given a genus-two marking `M`, each reversed self collar reverses the normal coordinate and
composes circle inversion with a height-dependent rotation
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem reverseSelfCuffPhases_selfCollar (i : Fin 2) (w : Circle) (t : ℝ) :
    M.reverseSelfCuffPhases.cuffCollar i.castSucc (w,t) =
      M.cuffCollar i.castSucc (Circle.exp (Real.pi*t)*w⁻¹,-t) := by
  fin_cases i <;> rfl

/-- Given a genus-two marking `M`, the exterior collar retains both its coordinates
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem reverseSelfCuffPhases_externalCollar (q : Circle × ℝ) :
    M.reverseSelfCuffPhases.cuffCollar 2 q = M.cuffCollar 2 q := rfl

/-- Given a genus-two marking `M`, the exterior marked circle retains its original parameter
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem reverseSelfCuffPhases_external (w : Circle) :
    M.reverseSelfCuffPhases.cuff 2 w = M.cuff 2 w := rfl

/-- Given a genus-two marking `M`, each new pants chart covers the same original component
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem reverseSelfCuffPhases_pants_source (i : Fin 2) :
    (M.reverseSelfCuffPhases.pantsChart i).source = (M.pantsChart i).source :=
  chart_source M i

end ExoticS4.KnotBar.GenusTwoMarking

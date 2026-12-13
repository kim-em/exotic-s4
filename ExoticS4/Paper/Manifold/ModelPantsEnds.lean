import ExoticS4.Paper.Manifold.GenusTwoSmooth

/-! # Coordinates for an arbitrary pants leg

The annular attachment of X 1489–1496 uses either side of a cuff independently
of the index of the pants. These maps extend the genus-two coordinates to an
arbitrary Boolean choice of side and direction.
-/

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ModelPants

open StandardMarking

/-- The disk chart on either half of the cuff, with the specified orientation of the leg (X
  1489–1496). -/
noncomputable def cuffToPants (b : Bool) (r : Fin 3) :
    OpenPartialHomeomorph (Circle × ℝ) planarPants :=
  ((legFlip b).toOpenPartialHomeomorph.trans positiveCuffDisk).trans
    (diskToPants r)

theorem cuffToPants_source (b : Bool) (r : Fin 3) :
    (cuffToPants b r).source = {p | 0 < (legFlip b p).2} := by
  ext p
  let q := legFlip b p
  change ((True ∧ 0 < q.2) ∧ cuffDisk q ∈ endDisk) ↔ 0 < q.2
  simp only [true_and]
  exact and_iff_left_of_imp (cuffDisk_mem_endDisk _)

theorem cuffToPants_target (b : Bool) (r : Fin 3) :
    (cuffToPants b r).target = {z : planarPants | endCoord r z ∈ endDisk} := by
  ext z
  change (endCoord r z ∈ endDisk ∧ (endCoord r z ∈ endDisk ∧ True)) ↔ endCoord r z ∈ endDisk
  simp

/-- The attaching graph is the equality of the planar and extended cuff disk coordinates.
Nonvanishing of the planar coordinate excludes the zero slice and the wrong half (X 1489–1496). -/
theorem cuffToPants_eq_iff (b : Bool) (r : Fin 3) (p : Circle × ℝ) (z : planarPants) :
    p ∈ (cuffToPants b r).source ∧ cuffToPants b r p = z ↔
      cuffDisk (legFlip b p) = endCoord r z := by
  classical
  let p' := legFlip b p
  have hg (hp : 0 < p'.2) :
      (cuffToPants b r p : ℂ) = fromEnd r (cuffDisk p') := by
    change ((if h : cuffDisk p' ∈ endDisk then
      ⟨fromEnd r (cuffDisk p'), fromEnd_mem_pants r h⟩ else
      Classical.arbitrary planarPants : planarPants) : ℂ) = _
    rw [dite_eq_left (cuffDisk_mem_endDisk p' hp)]
  rw [cuffToPants_source]
  change (0 < p'.2 ∧ _) ↔ _
  constructor
  · rintro ⟨hp, rfl⟩
    rw [hg hp, endCoord_fromEnd r (cuffDisk_mem_endDisk p' hp)]
  · intro h
    have hp := (cuffDisk_ne_zero_iff p').mp (h ▸ endCoord_ne_zero r z.property)
    refine ⟨hp, Subtype.ext ?_⟩
    rw [hg hp, h, fromEnd_endCoord r z.property]


private noncomputable abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

attribute [local instance] finrank_real_complex_fact'

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ hx := (contDiffAt_inv ℝ hx).contMDiffAt

private theorem contMDiff_legFlip (b : Bool) :
    ContMDiff cuffModel cuffModel ∞ (legFlip b) := by
  cases b
  · exact contMDiff_fst.prodMk contMDiff_snd.neg
  · exact contMDiff_fst.inv.prodMk contMDiff_snd

private theorem legFlip_symm (b : Bool) : (legFlip b).symm = legFlip b := by
  cases b <;> rfl

private theorem cuffDisk_smooth :
    ContMDiffOn cuffModel 𝓘(ℝ, ℂ) ∞ cuffDisk {p | 0 < p.2} := by
  have hc : ContMDiff cuffModel 𝓘(ℝ, ℂ) ∞ (fun p : Circle × ℝ ↦ (p.1 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  have hs : ContMDiffOn cuffModel 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × ℝ ↦ p.2 / (1 + 3 * p.2)) {p | 0 < p.2} := by
    refine contMDiff_snd.contMDiffOn.div₀
      (contMDiff_const.add (contMDiff_const.mul contMDiff_snd)).contMDiffOn ?_
    intro p hp
    have hp' : 0 < p.2 := hp
    exact (show 0 < 1 + 3 * p.2 by linarith).ne'
  refine ((Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hs).mul hc.contMDiffOn).congr ?_
  intro p hp
  change (↑(cuffRadius p.2) : ℂ) * p.1 = _
  rw [cuffRadius, max_eq_left (le_of_lt hp)]
  rfl

private theorem cuffDiskInv_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞ cuffDiskInv endDisk := by
  let D : TopologicalSpace.Opens ℂ := ⟨endDisk, positiveCuffDisk.open_target⟩
  let phase (w : D) : Circle := PantsShear.circlePhase w (norm_pos_iff.mp w.property.1)
  have hphase : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ phase := by
    apply ContMDiff.codRestrict_sphere
    exact PantsShear.contDiffOn_phase.contMDiffOn.comp_contMDiff contMDiff_subtypeVal
      fun w ↦ norm_pos_iff.mp w.property.1
  have hn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (norm : ℂ → ℝ) endDisk :=
    fun w hw ↦ (contDiffAt_norm ℝ (norm_pos_iff.mp hw.1)).contMDiffAt.contMDiffWithinAt
  have hheight := hn.div₀
    (contMDiff_const.contMDiffOn.sub (contMDiff_const.contMDiffOn.mul hn))
    (fun w hw ↦ (show 0 < 1 - 3 * ‖w‖ by linarith [hw.2]).ne')
  intro w hw
  have hphaseAt : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w ↦ (cuffDiskInv w).1) w := by
    rw [← contMDiffAt_subtype_iff (U := D) (x := ⟨w, hw⟩)]
    refine hphase.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    change (if h : (z : ℂ) ≠ 0 then PantsShear.circlePhase z h else 1) = phase z
    rw [dite_eq_left (norm_pos_iff.mp z.property.1)]
  exact hphaseAt.contMDiffWithinAt.prodMk (hheight w hw)

private theorem fromEnd_smooth (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fromEnd r) endDisk := by
  fin_cases r
  · exact contMDiff_id.contMDiffOn
  · exact (contMDiff_id.add contMDiff_const).contMDiffOn
  · exact (contMDiff_const.mul contMDiff_id).contMDiffOn.inv₀
      fun w hw ↦ mul_ne_zero (by norm_num) (norm_pos_iff.mp hw.1)

private theorem endCoord_smooth (r : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : planarPants ↦ endCoord r z) := by
  fin_cases r
  · exact contMDiff_subtypeVal
  · exact contMDiff_subtypeVal.sub contMDiff_const
  · exact (contMDiff_const.mul contMDiff_subtypeVal).inv₀
      fun z : planarPants ↦ mul_ne_zero (by norm_num) z.property.1

theorem cuffToPants_smooth (b : Bool) (r : Fin 3) :
    ContMDiffOn cuffModel 𝓘(ℝ, ℂ) ∞ (cuffToPants b r) (cuffToPants b r).source := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff planarPants]
  let flip := legFlip b
  have hfp : ∀ p ∈ (cuffToPants b r).source, 0 < (flip p).2 := by
    intro q hq
    rwa [cuffToPants_source] at hq
  have hf := cuffDisk_smooth.comp (contMDiff_legFlip _).contMDiffOn hfp
  refine ((fromEnd_smooth r).comp hf (fun q hq ↦ cuffDisk_mem_endDisk _ (hfp q hq))
    |>.congr ?_) p hp
  intro q hq
  let z := cuffToPants b r q
  have h := (cuffToPants_eq_iff b r q z).mp ⟨hq, rfl⟩
  change (z : ℂ) = fromEnd r (cuffDisk (flip q))
  rw [h, fromEnd_endCoord r z.property]

theorem cuffToPants_symm_smooth (b : Bool) (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞ (cuffToPants b r).symm (cuffToPants b r).target := by
  change ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞
    (fun z : planarPants ↦ (legFlip b).symm (cuffDiskInv (endCoord r z))) _
  rw [cuffToPants_target]
  rw [legFlip_symm]
  exact (contMDiff_legFlip _).comp_contMDiffOn
    (cuffDiskInv_smooth.comp (endCoord_smooth r).contMDiffOn fun _ hz ↦ hz)


end ExoticS4.KnotBar.ModelPants

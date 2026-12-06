/-
Smooth charts for the annular collars of the marked bar surface.
-/
import ExoticS4.Paper.Manifold.GenusTwoRegions
import ExoticS4.Paper.Manifold.GenusTwoEuler
import ExoticS4.Paper.Manifold.GenusTwoCuffOrientation
import TauCeti.Geometry.Manifold.Orientation.Glue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# Smooth atlas of the marked bar boundary

The six attaching maps for X l.652–656 are smooth in both directions.
They give an atlas on the compact surface constructed in `GenusTwoSurface`
with the specified annular cuff parametrizations and planar pants coordinates.
-/

open Set Topology Function
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.StandardMarking

attribute [local instance] finrank_real_complex_fact'

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ hx := (contDiffAt_inv ℝ hx).contMDiffAt

/-- The product manifold model for a cuff cylinder. -/
noncomputable abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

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

theorem cuffToPants_smooth (i : Fin 2) (r : Fin 3) :
    ContMDiffOn cuffModel 𝓘(ℝ, ℂ) ∞ (cuffToPants i r) (cuffToPants i r).source := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff planarPants]
  let flip := legFlip (pantsLegReversed i r)
  have hfp : ∀ p ∈ (cuffToPants i r).source, 0 < (flip p).2 := by
    intro q hq
    rwa [cuffToPants_source] at hq
  have hf := cuffDisk_smooth.comp (contMDiff_legFlip _).contMDiffOn hfp
  refine ((fromEnd_smooth r).comp hf (fun q hq ↦ cuffDisk_mem_endDisk _ (hfp q hq))
    |>.congr ?_) p hp
  intro q hq
  let z := cuffToPants i r q
  have h := (cuffToPants_eq_iff i r q z).mp ⟨hq, rfl⟩
  change (z : ℂ) = fromEnd r (cuffDisk (flip q))
  rw [h, fromEnd_endCoord r z.property]

theorem cuffToPants_symm_smooth (i : Fin 2) (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞ (cuffToPants i r).symm (cuffToPants i r).target := by
  change ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞
    (fun z : planarPants ↦ (legFlip (pantsLegReversed i r)).symm (cuffDiskInv (endCoord r z))) _
  rw [cuffToPants_target]
  rw [legFlip_symm]
  exact (contMDiff_legFlip _).comp_contMDiffOn
    (cuffDiskInv_smooth.comp (endCoord_smooth r).contMDiffOn fun _ hz ↦ hz)

private noncomputable def cuffLinearModel :
    (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

private noncomputable def cuffPlaneModel :
    ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ ≃ₘ⟮cuffModel, 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := cuffLinearModel.toEquiv
  contMDiff_toFun := by
    rw [cuffModel, ← modelWithCornersSelf_prod]
    exact cuffLinearModel.contDiff.contMDiff
  contMDiff_invFun := by
    rw [cuffModel, ← modelWithCornersSelf_prod]
    exact cuffLinearModel.symm.contDiff.contMDiff

@[instance_reducible]
private noncomputable def cuffCharted : ChartedSpace ℂ (Circle × ℝ) :=
  cuffPlaneModel.toHomeomorph.chartedSpaceComp _

private noncomputable def cuffBridge :
    letI := cuffCharted
    (Circle × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ), cuffModel⟯ (Circle × ℝ) :=
  cuffPlaneModel.chartedSpaceCompDiffeomorph _

attribute [local instance] cuffCharted

private abbrev MarkingChart := Fin 3 ⊕ Fin 2

private abbrev ChartDomain : MarkingChart → Type
  | .inl _ => Circle × ℝ
  | .inr _ => planarPants

private noncomputable instance chartTop : ∀ j, TopologicalSpace (ChartDomain j)
  | .inl _ => inferInstanceAs (TopologicalSpace (Circle × ℝ))
  | .inr _ => inferInstanceAs (TopologicalSpace planarPants)

private noncomputable instance chartCharted : ∀ j, ChartedSpace ℂ (ChartDomain j)
  | .inl _ => cuffCharted
  | .inr _ => inferInstanceAs (ChartedSpace ℂ planarPants)

private instance chartSmooth : ∀ j, IsManifold 𝓘(ℝ, ℂ) ∞ (ChartDomain j)
  | .inl _ => cuffPlaneModel.isManifold_chartedSpaceComp _
  | .inr _ => inferInstanceAs (IsManifold 𝓘(ℝ, ℂ) ∞ planarPants)

private noncomputable def chartInclusion : (j : MarkingChart) → ChartDomain j → MarkedSurface
  | .inl j => cuffInclusion j
  | .inr i => pantsInclusion i

private theorem chartOpenEmbedding : ∀ j, IsOpenEmbedding (chartInclusion j)
  | .inl j => isOpenEmbedding_cuffInclusion j
  | .inr i => isOpenEmbedding_pantsInclusion i

private theorem chartCover (x : MarkedSurface) : ∃ j p, chartInclusion j p = x := by
  obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := markingGlue) x
  · exact ⟨.inl p.1, p.2, rfl⟩
  · exact ⟨.inr z.1, z.2, rfl⟩

private theorem cuffChart_transition (j : Fin 3) (i : Fin 2) (p : Circle × ℝ)
    (z : planarPants) (h : cuffInclusion j p = pantsInclusion i z) :
    ∃ r, p ∈ (cuffToPants i r).source ∧ cuffToPants i r p = z ∧
      ∀ q ∈ (cuffToPants i r).source, cuffInclusion j q = pantsInclusion i (cuffToPants i r q) := by
  obtain ⟨r, hj, hq⟩ := (cuffInclusion_eq_pantsInclusion j p i z).mp h
  obtain ⟨hp, hz⟩ := (cuffToPants_eq_iff i r p z).mpr hq
  exact ⟨r, hp, hz, fun q hq ↦ (cuffInclusion_eq_pantsInclusion _ _ _ _).mpr
    ⟨r, hj, (cuffToPants_eq_iff _ _ _ _).mp ⟨hq, rfl⟩⟩⟩

private theorem chartsCompatible (a b : MarkingChart) (p : ChartDomain a) (q : ChartDomain b)
    (h : chartInclusion a p = chartInclusion b q) :
    ∃ T : ChartDomain a → ChartDomain b,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T p ∧
        chartInclusion b ∘ T =ᶠ[𝓝 p] chartInclusion a := by
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      have hjk : j = k := congrArg Sigma.fst (OpenGlue.inl_injective h)
      subst k
      exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
    | inr i =>
      obtain ⟨r, hp, -, hq⟩ := cuffChart_transition j i p q h
      let e := cuffToPants i r
      use e
      constructor
      · have hs := (cuffToPants_smooth i r).contMDiffAt (e.open_source.mem_nhds hp)
        exact hs.comp p (cuffBridge.contMDiff p)
      · filter_upwards [e.open_source.mem_nhds hp] with x hx
        exact (hq x hx).symm
  | inr i =>
    cases b with
    | inl j =>
      obtain ⟨r, hq, he, hp⟩ := cuffChart_transition j i q p h.symm
      let e := cuffToPants i r
      have ht : p ∈ e.target := he ▸ e.map_source hq
      use e.symm
      constructor
      · exact cuffBridge.symm.contMDiff.contMDiffAt.comp p
          ((cuffToPants_symm_smooth i r).contMDiffAt (e.open_target.mem_nhds ht))
      · filter_upwards [e.open_target.mem_nhds ht] with x hx
        exact (hp _ (e.map_target hx)).trans (congrArg (pantsInclusion i) (e.right_inv hx))
    | inr j =>
      have hij : i = j := congrArg Sigma.fst (OpenGlue.inr_injective h)
      subst j
      exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩

/-- The smooth atlas obtained from the planar pants and the annular cuff charts. -/
noncomputable instance : ChartedSpace ℂ MarkedSurface :=
  TauCeti.chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover

instance : IsManifold 𝓘(ℝ, ℂ) ∞ MarkedSurface :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover chartsCompatible

/-- The full cuff parametrization is smooth in its original product model. -/
theorem cuffInclusion_smooth (j : Fin 3) :
    ContMDiff cuffModel 𝓘(ℝ, ℂ) ∞ (cuffInclusion j) :=
  (TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover
    chartsCompatible (.inl j)).comp cuffBridge.symm.contMDiff

/-- The cuff coordinatization has its full cylinder as source. -/
noncomputable def markedCuffCollar (j : Fin 3) :
    OpenPartialHomeomorph (Circle × ℝ) MarkedSurface :=
  (isOpenEmbedding_cuffInclusion j).toOpenPartialHomeomorph (cuffInclusion j)

theorem markedCuffCollar_symm_smooth (j : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞ (markedCuffCollar j).symm (markedCuffCollar j).target := by
  rw [show (markedCuffCollar j).target = range (cuffInclusion j) from
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
  have h : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (markedCuffCollar j).symm
      (range (cuffInclusion j)) :=
    TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover
      chartsCompatible (.inl j)
  exact cuffBridge.contMDiff.comp_contMDiffOn h

private noncomputable def pantsInclPartial (i : Fin 2) :
    OpenPartialHomeomorph planarPants MarkedSurface :=
  (isOpenEmbedding_pantsInclusion i).toOpenPartialHomeomorph (pantsInclusion i)

private noncomputable def pantsValPartial : OpenPartialHomeomorph planarPants ℂ :=
  planarPants.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

/-- A full planar pants is a chart of the marked surface. -/
noncomputable def markedPantsChart (i : Fin 2) : OpenPartialHomeomorph MarkedSurface ℂ :=
  (pantsInclPartial i).symm.trans pantsValPartial

theorem markedPantsChart_source (i : Fin 2) :
    (markedPantsChart i).source = range (pantsInclusion i) := by
  simp [markedPantsChart, pantsInclPartial, pantsValPartial]

theorem markedPantsChart_target (i : Fin 2) :
    (markedPantsChart i).target = PantsShear.pants := by
  rw [markedPantsChart, OpenPartialHomeomorph.trans_target]
  have hs : ((pantsInclPartial i).symm).target = univ := rfl
  have ht : pantsValPartial.target = range (Subtype.val : planarPants → ℂ) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  rw [hs, preimage_univ, inter_univ, ht, Subtype.range_coe]
  rfl

theorem markedPantsChart_symm_apply (i : Fin 2) (z : planarPants) :
    (markedPantsChart i).symm z = pantsInclusion i z := by
  change pantsInclPartial i (pantsValPartial.symm (z : ℂ)) = _
  rw [show pantsValPartial.symm (z : ℂ) = z from
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _]
  rfl

theorem markedPantsChart_smooth (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (markedPantsChart i) (markedPantsChart i).source := by
  rw [markedPantsChart_source]
  exact contMDiff_subtypeVal.comp_contMDiffOn
    (TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover
      chartsCompatible (.inr i))

theorem markedPantsChart_symm_smooth (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (markedPantsChart i).symm (markedPantsChart i).target := by
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ pantsValPartial.symm PantsShear.pants := by
    intro z hz
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff planarPants]
    exact contMDiffWithinAt_id.congr_of_mem (fun w hw ↦
      IsOpenEmbedding.toOpenPartialHomeomorph_right_inv (Subtype.val : planarPants → ℂ)
        planarPants.isOpen.isOpenEmbedding_subtypeVal ⟨⟨w, hw⟩, rfl⟩) hz
  rw [markedPantsChart_target]
  exact (TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover
    chartsCompatible (.inr i)).comp_contMDiffOn hv

open scoped unitInterval in
/-- The smooth collar and pants charts realize the boundary marking of X l.652–656,
given a compatible orientation of the resulting surface. -/
noncomputable def standardGenusTwoMarking
    (orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) MarkedSurface (Fin 2)) :
    GenusTwoMarking where
  carrier := MarkedSurface
  orientation := orientation
  euler := euler_markedSurface
  cuff := markedCuff
  cuff_embedding := isEmbedding_markedCuff
  cuff_smooth j := (cuffInclusion_smooth j).comp (contMDiff_id.prodMk contMDiff_const)
  cuffCollar := markedCuffCollar
  cuffCollar_source j := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  cuffCollar_zero _ _ := rfl
  cuffCollar_smooth j := (cuffInclusion_smooth j).contMDiffOn
  cuffCollar_symm_smooth := markedCuffCollar_symm_smooth
  disjoint_cuffCollars := by
    intro j k h
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, he⟩
    exact h (congrArg Sigma.fst (OpenGlue.inl_injective he.symm))
  disjoint_cuffs := disjoint_markedCuffs
  pantsChart := markedPantsChart
  pants_target := markedPantsChart_target
  pants_smooth := markedPantsChart_smooth
  pants_symm_smooth := markedPantsChart_symm_smooth
  pants_leg_collar i r t := by
    rw [show PantsShear.legLoop r t = (pantsLegPoint r t : ℂ) from rfl,
      markedPantsChart_symm_apply]
    exact pantsLegPoint_eq_cuff i r t
  pants_complement := by
    rw [markedPantsChart_source, markedPantsChart_source, ← pants_complement_cuffs]
    ext x
    simp [Fin.exists_fin_two]
  torusRegion := torusRegion
  torusRegion_eq i := by rw [markedPantsChart_source, torusRegion_eq]
  disjoint_torusRegions := disjoint_torusRegions
  connected_torusRegion := connected_torusRegion
  external_complement := external_complement

open TauCeti.Manifold.Orientation

section Cover

variable {ι : Type*} {U : ι → Type*}
  [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace ℂ (U j)]
  [∀ j, IsManifold 𝓘(ℝ, ℂ) 1 (U j)]
  (f : ∀ j, U j → MarkedSurface)
  (hf : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f j))
  (o : ∀ j, TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (U j) (Fin 2))
  (cover : ∀ x, ∃ j p, f j p = x)

private noncomputable def carry (i : ι) (x : U i) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, ℂ) (f i x)) (Fin 2) :=
  Orientation.map (Fin 2) ((hf i x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    ((o i).orientationAt x)

private noncomputable def orientationAtCover (x : MarkedSurface) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, ℂ) x) (Fin 2) :=
  carry f hf o (cover x).choose (cover x).choose_spec.choose

variable (compatible : ∀ i j (x : U i) (y : U j),
  f i x = f j y → carry f hf o i x = carry f hf o j y)

include compatible in
private theorem orientationAtCover_eq (i : ι) (x : U i) :
    orientationAtCover f hf o cover (f i x) = carry f hf o i x := by
  apply compatible
  exact (cover (f i x)).choose_spec.choose_spec

private noncomputable def orientationOfCover :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) MarkedSurface (Fin 2) :=
  TauCeti.Manifold.Orientation.ofVectorBundleOrientation Complex.orientation (by simp)
    ⟨orientationAtCover f hf o cover, fun x ↦ by
      obtain ⟨i, y, rfl⟩ := cover x
      exact (hf i y).eventually_mapOrientation_eq (o i) (orientationAtCover f hf o cover)
        (.of_forall fun z ↦ ⟨(hf i z).mfderivToContinuousLinearEquiv (by simp), rfl,
          (orientationAtCover_eq f hf o cover compatible i z).symm⟩)⟩

end Cover

private instance cuffManifoldOne : IsManifold 𝓘(ℝ, ℂ) 1 (Circle × ℝ) :=
  (cuffPlaneModel.isManifold_chartedSpaceComp (Circle × ℝ)).of_le (by simp)

private instance chartManifoldOne (j : MarkingChart) : IsManifold 𝓘(ℝ, ℂ) 1 (ChartDomain j) :=
  (chartSmooth j).of_le (by simp)

private noncomputable def pieceOrientation : (j : MarkingChart) →
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (ChartDomain j) (Fin 2)
  | .inl _ => cuffOrientation.pullback (cuffBridge.contMDiff.of_le (by simp))
      (cuffBridge.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp)
  | .inr _ => pantsOrientation

private theorem pieceLocalDiffeomorph (j : MarkingChart) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartInclusion j) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding chartOpenEmbedding chartCover
    chartsCompatible j

private theorem carry_agree_cuff_pants (j : Fin 3) (i : Fin 2) (p : Circle × ℝ)
    (z : planarPants) (hpz : cuffInclusion j p = pantsInclusion i z) :
    carry chartInclusion pieceLocalDiffeomorph pieceOrientation (.inl j) p =
      carry chartInclusion pieceLocalDiffeomorph pieceOrientation (.inr i) z := by
  obtain ⟨r, hp, rfl, he⟩ := cuffChart_transition j i p z hpz
  let e := cuffToPants i r
  let g : ChartDomain (.inl j) → ChartDomain (.inr i) := e
  have hpres : IsOrientationPreservingAt (pieceOrientation (.inl j))
      (pieceOrientation (.inr i)) g p := by
    have hB : IsOrientationPreservingAt (pieceOrientation (.inl j)) cuffOrientation
        cuffBridge p :=
      cuffOrientation.isOrientationPreservingAt_pullback
        (cuffBridge.contMDiff.of_le (by simp))
        (cuffBridge.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp) p
    have hs := (cuffToPants_smooth i r).contMDiffAt (e.open_source.mem_nhds hp)
    have hd := hs.mdifferentiableAt (by simp)
    exact (cuffToPants_preserving i r p hp hd).comp hB
  obtain ⟨D, hD, hmap⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hpres
  have htr : chartInclusion (.inr i) ∘ g =ᶠ[𝓝 p] chartInclusion (.inl j) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact (he q hq).symm
  let A : ℂ ≃L[ℝ] ℂ :=
    (pieceLocalDiffeomorph (.inl j) p).mfderivToContinuousLinearEquiv (by simp)
  let B : ℂ ≃L[ℝ] ℂ :=
    (pieceLocalDiffeomorph (.inr i) (g p)).mfderivToContinuousLinearEquiv (by simp)
  let D' : ℂ ≃L[ℝ] ℂ := D
  have hDE : A = D'.trans B := by
    apply ContinuousLinearEquiv.ext
    funext v
    have hmf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartInclusion (.inr i) ∘ g) p : ℂ →L[ℝ] ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartInclusion (.inl j)) p := htr.mfderiv_eq
    rw [mfderiv_comp p ((pieceLocalDiffeomorph (.inr i) (g p)).mdifferentiableAt (by simp))
      (mdifferentiableAt_of_isInvertible_mfderiv ⟨D, hD⟩), ← hD] at hmf
    exact DFunLike.congr_fun hmf.symm v
  let O : Orientation ℝ ℂ (Fin 2) := (pieceOrientation (.inl j)).orientationAt p
  let P : Orientation ℝ ℂ (Fin 2) := (pieceOrientation (.inr i)).orientationAt (g p)
  change _root_.Orientation.map (Fin 2) A.toLinearEquiv O =
    _root_.Orientation.map (Fin 2) B.toLinearEquiv P
  change _root_.Orientation.map (Fin 2) D'.toLinearEquiv O = P at hmap
  rw [hDE, ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans, hmap]


private theorem carry_agree (j k : MarkingChart) (p : ChartDomain j) (z : ChartDomain k)
    (hpz : chartInclusion j p = chartInclusion k z) :
    carry chartInclusion pieceLocalDiffeomorph pieceOrientation j p =
      carry chartInclusion pieceLocalDiffeomorph pieceOrientation k z := by
  cases j with
  | inl j =>
    cases k with
    | inl k =>
      have hjk : j = k := congrArg Sigma.fst (OpenGlue.inl_injective hpz)
      subst k
      obtain rfl := (isOpenEmbedding_cuffInclusion j).injective hpz
      rfl
    | inr i => exact carry_agree_cuff_pants j i p z hpz
  | inr i =>
    cases k with
    | inl j => exact (carry_agree_cuff_pants j i z p hpz.symm).symm
    | inr k =>
      have hik : i = k := congrArg Sigma.fst (OpenGlue.inr_injective hpz)
      subst k
      obtain rfl := (isOpenEmbedding_pantsInclusion i).injective hpz
      rfl

/-- The planar and cuff orientations agree on overlaps of the marked boundary atlas. -/
noncomputable def markedSurfaceOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) MarkedSurface (Fin 2) :=
  orientationOfCover chartInclusion pieceLocalDiffeomorph pieceOrientation chartCover carry_agree

/-- The oriented smooth genus-two boundary with the exact cuff marking of X l.652–656. -/
noncomputable def orientedGenusTwoMarking : GenusTwoMarking :=
  standardGenusTwoMarking markedSurfaceOrientation

end ExoticS4.KnotBar.StandardMarking

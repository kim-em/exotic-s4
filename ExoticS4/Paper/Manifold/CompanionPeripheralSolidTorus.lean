import ExoticS4.Paper.Manifold.CompanionLongitude
import ExoticS4.Paper.Manifold.CompanionTransverseProduct

/-!
# Peripheral coordinates on the whole selected companion tube

The bicollar of the marked half-radius torus covers the whole open original
tube off the knot. The surviving core coordinate extends across the knot
itself and agrees exactly with its original circle parametrization.
-/

open TauCeti Set Topology Metric

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionPeripheral

variable (p : ℕ) (hp : Odd p)

private abbrev T := companionTube (companionKnot p hp)

private abbrev openSolid : Set SolidTorus := {q | ‖(q.1 : ℂ)‖ < 1}

/-- The whole open region of the originally selected peripheral tube. -/
def tubeRegion : Set CompanionSphere := (T p hp).peripheralTube '' openSolid

theorem tubeRegion_isOpen : IsOpen (tubeRegion p hp) :=
  (T p hp).peripheralTube_isNeighborhood.isOpen_image

theorem knot_mem_tubeRegion (z : Circle) : companionKnot p hp z ∈ tubeRegion p hp :=
  (T p hp).peripheralTube_isNeighborhood.range_subset_image (mem_range_self z)

private def openIn (q : openSolid) : CompanionSphere := (T p hp).peripheralTube q.val

private theorem openIn_embedding : IsEmbedding (openIn p hp) :=
  (T p hp).peripheralTube_isNeighborhood.isEmbedding.comp IsEmbedding.subtypeVal

private theorem openIn_range : range (openIn p hp) = tubeRegion p hp := by
  ext x
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.val, q.property, hq⟩,
    fun ⟨q, hq, hx⟩ ↦ ⟨⟨q, hq⟩, hx⟩⟩

private def openTubeChart : openSolid ≃ₜ tubeRegion p hp :=
  (openIn_embedding p hp).toHomeomorph.trans (Homeomorph.setCongr (openIn_range p hp))

/-- The selected original core coordinate, also defined at points of the knot. -/
def coreCoordinate : C(↥(tubeRegion p hp), Circle) :=
  ⟨fun y ↦ ((openTubeChart p hp).symm y).val.2,
    continuous_snd.comp (continuous_subtypeVal.comp (openTubeChart p hp).symm.continuous)⟩

theorem coreCoordinate_apply_openIn (q : openSolid) :
    coreCoordinate p hp (openTubeChart p hp q) = q.val.2 := by
  change ((openTubeChart p hp).symm (openTubeChart p hp q)).val.2 = _
  rw [Homeomorph.symm_apply_apply]

theorem coreCoordinate_knot (z : Circle) :
    coreCoordinate p hp ⟨companionKnot p hp z, knot_mem_tubeRegion p hp z⟩ = z := by
  let q : openSolid := ⟨(0,z), by simp⟩
  have he : openTubeChart p hp q = ⟨companionKnot p hp z, knot_mem_tubeRegion p hp z⟩ :=
    Subtype.ext ((T p hp).peripheralTube_isNeighborhood.apply_zero z)
  rw [← he, coreCoordinate_apply_openIn]

/-- The whole open tube with the physical knot removed. -/
abbrev PuncturedTube := ↥(tubeRegion p hp \ range (companionKnot p hp))

private abbrev peripheralIn := halveBicollar (T p hp).peripheralTube

private theorem peripheralIn_region (q : (Circle × Circle) × ℝ) :
    peripheralIn p hp q ∈ tubeRegion p hp \ range (companionKnot p hp) := by
  let w : SolidTorus := (⟨Real.sigmoid q.2 • (q.1.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.sigmoid_nonneg _), Circle.norm_coe, mul_one]
    exact Real.sigmoid_le_one _⟩, q.1.2)
  change (T p hp).peripheralTube w ∈ tubeRegion p hp \ range (companionKnot p hp)
  have hn : ‖w.1.val‖ = Real.sigmoid q.2 := by
    simp [w, abs_of_nonneg (Real.sigmoid_nonneg _)]
  refine ⟨⟨w, by change ‖w.1.val‖ < 1; rw [hn]; exact Real.sigmoid_lt_one _, rfl⟩, ?_⟩
  rintro ⟨z, hz⟩
  have hw := (T p hp).peripheralTube_isNeighborhood.isEmbedding.injective
    (((T p hp).peripheralTube_isNeighborhood.apply_zero z).trans hz)
  have hz0 : ‖w.1.val‖ = 0 := by rw [← hw]; simp
  exact (Real.sigmoid_pos q.2).ne' (hn.symm.trans hz0)

private theorem peripheralIn_range :
    range (peripheralIn p hp) = tubeRegion p hp \ range (companionKnot p hp) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact peripheralIn_region p hp q
  · rintro ⟨⟨w, hw, rfl⟩, hk⟩
    have hz : w.1.val ≠ 0 := by
      intro h
      have he : w = (0, w.2) := Prod.ext (Subtype.ext h) rfl
      exact hk ⟨w.2, ((T p hp).peripheralTube_isNeighborhood.apply_zero w.2).symm.trans
        (congrArg (T p hp).peripheralTube he).symm⟩
    have hn : ‖w.1.val‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hz, hw⟩
    have ht' : ‖w.1.val‖ ∈ range Real.sigmoid := Real.range_sigmoid.symm ▸ hn
    obtain ⟨t, ht⟩ := ht'
    let u : Circle := ⟨NormedSpace.normalize w.1.val,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩
    refine ⟨((u,w.2),t), congrArg (T p hp).peripheralTube ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change Real.sigmoid t • NormedSpace.normalize w.1.val = w.1.val
      rw [ht, NormedSpace.norm_smul_normalize]
    · rfl

/-- The full punctured selected tube is parametrized by the actual torus bicollar. -/
def puncturedTubeChart : ((Circle × Circle) × ℝ) ≃ₜ PuncturedTube p hp :=
  (T p hp).peripheralTube_isNeighborhood.isBicollar_halveBicollar.isOpenEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (peripheralIn_range p hp))

/-- Inclusion of the punctured selected tube into the geometric companion complement. -/
def includePuncturedTube :
    C(PuncturedTube p hp, ↥((range (companionKnot p hp))ᶜ)) :=
  ContinuousMap.inclusion (sdiff_subset_compl _ _)

/-- The marked zero slice of the punctured tube is the original half-radius torus. -/
theorem puncturedTubeChart_zero (q : Circle × Circle) :
    includePuncturedTube p hp (puncturedTubeChart p hp (q, 0)) = (T p hp).torusInComplement q := by
  apply Subtype.ext
  change halveBicollar (T p hp).peripheralTube (q, 0) = _
  rw [(T p hp).peripheralTube_isNeighborhood.isBicollar_halveBicollar.apply_zero]
  change (T p hp).collaredTube (SolidTorus.boundaryInclusion q) =
    ((T p hp).collaredTube_isNeighborhood.exteriorFrontierHomeomorph q : CompanionSphere)
  rw [IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply]

theorem puncturedTubeChart_coreCoordinate (q : (Circle × Circle) × ℝ) :
    coreCoordinate p hp ⟨(puncturedTubeChart p hp q : CompanionSphere),
      (puncturedTubeChart p hp q).property.1⟩ = q.1.2 := by
  let w : openSolid := ⟨(⟨Real.sigmoid q.2 • (q.1.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.sigmoid_nonneg _), Circle.norm_coe, mul_one]
    exact Real.sigmoid_le_one _⟩, q.1.2), by
    change ‖Real.sigmoid q.2 • (q.1.1 : ℂ)‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (Real.sigmoid_nonneg _), Circle.norm_coe, mul_one]
    exact Real.sigmoid_lt_one _⟩
  have hw : (⟨(puncturedTubeChart p hp q : CompanionSphere),
      (puncturedTubeChart p hp q).property.1⟩ : ↥(tubeRegion p hp)) = openTubeChart p hp w :=
    Subtype.ext rfl
  rw [hw, coreCoordinate_apply_openIn]


/-- The family of original Clifford parallels obtained by changing the transverse phase. -/
def cliffordParallel : C(Circle × ℝ, CompanionSphere) :=
  ⟨fun q ↦ companionTransverseChart p hp (q.1, Circle.exp q.2, cliffordRadius),
    continuous_subtypeVal.comp ((companionTransverseChart p hp).continuous.comp
      (continuous_fst.prodMk ((Circle.exp.continuous.comp continuous_snd).prodMk continuous_const)))⟩

theorem cliffordParallel_zero (z : Circle) : cliffordParallel p hp (z, 0) = companionKnot p hp z := by
  change (companionTransverseChart p hp (z, Circle.exp 0, cliffordRadius) : CompanionSphere) = _
  rw [Circle.exp_zero, companionTransverseChart_core]

/-- All sufficiently close parallels lie in the whole original selected tube, uniformly in
the marked knot parameter. -/
theorem exists_cliffordParallel_mem_tube :
    ∃ ε > 0, ∀ (z : Circle) (θ : ℝ), |θ| < ε → cliffordParallel p hp (z, θ) ∈ tubeRegion p hp := by
  let U := (cliffordParallel p hp) ⁻¹' tubeRegion p hp
  have hU : IsOpen U := (tubeRegion_isOpen p hp).preimage (cliffordParallel p hp).continuous
  have hmem : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨z, θ⟩ ⟨-, hθ⟩
    have hθ0 : θ = 0 := mem_singleton_iff.mp hθ
    subst θ
    change cliffordParallel p hp (z, 0) ∈ tubeRegion p hp
    rw [cliffordParallel_zero]
    exact knot_mem_tubeRegion p hp z
  obtain ⟨V, W, hV, hW, hv, hw, hVW⟩ :=
    generalized_tube_lemma (isCompact_univ (X := Circle)) isCompact_singleton hU hmem
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hW 0 (hw rfl)
  exact ⟨ε, hε, fun z θ hθ ↦ hVW
    ⟨hv (mem_univ z), hb (by simpa [Metric.mem_ball, Real.dist_eq] using hθ)⟩⟩

/-- The core-coordinate reading of a parallel wholly contained in the selected tube. -/
def cliffordParallelCore (θ : ℝ) (hθ : ∀ z : Circle,
    cliffordParallel p hp (z, θ) ∈ tubeRegion p hp) : C(Circle, Circle) :=
  (coreCoordinate p hp).comp
    ⟨fun z ↦ ⟨cliffordParallel p hp (z, θ), hθ z⟩,
      ((cliffordParallel p hp).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- In a uniform close family the core-coordinate map of each parallel is homotopic to
the identity. In particular it has the original positive longitudinal degree. -/
theorem cliffordParallelCore_homotopic_id {ε : ℝ}
    (hε : ∀ (z : Circle) (θ : ℝ), |θ| < ε → cliffordParallel p hp (z, θ) ∈ tubeRegion p hp)
    (θ : ℝ) (hθ : |θ| < ε) :
    (cliffordParallelCore p hp θ (fun z ↦ hε z θ hθ)).Homotopic (ContinuousMap.id Circle) := by
  have hin (q : unitInterval × Circle) : cliffordParallel p hp (q.2, (1 - (q.1 : ℝ)) * θ) ∈
      tubeRegion p hp := by
    apply hε
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr q.1.property.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [q.1.property.1])).trans_lt hθ
  let H : C(unitInterval × Circle, ↥(tubeRegion p hp)) :=
    ⟨fun q ↦ ⟨cliffordParallel p hp (q.2, (1 - (q.1 : ℝ)) * θ), hin q⟩,
      ((cliffordParallel p hp).continuous.comp (continuous_snd.prodMk (by fun_prop))).subtype_mk _⟩
  refine ⟨{
    toContinuousMap := (coreCoordinate p hp).comp H
    map_zero_left := ?_
    map_one_left := ?_
  }⟩
  · intro z
    apply congrArg (coreCoordinate p hp)
    apply Subtype.ext
    change cliffordParallel p hp (z, (1 - (0 : ℝ)) * θ) = cliffordParallel p hp (z, θ)
    norm_num
  · intro z
    have hz : (⟨cliffordParallel p hp (z, (1 - (1 : ℝ)) * θ), hin (1,z)⟩ :
        ↥(tubeRegion p hp)) = ⟨companionKnot p hp z, knot_mem_tubeRegion p hp z⟩ :=
      Subtype.ext (by simp [cliffordParallel_zero])
    exact (congrArg (coreCoordinate p hp) hz).trans (coreCoordinate_knot p hp z)

end ExoticS4.KnotBar.Satellite.CompanionPeripheral

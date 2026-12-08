import ExoticS4.Paper.Manifold.CompanionLongitudeAlgebra
import ExoticS4.Paper.Manifold.CompanionMeridianComparison
import ExoticS4.Paper.Manifold.CompanionPeripheralBasis

/-!
# The preferred longitude in the based companion presentation

The central Clifford parallel sweeps to a nearby parallel inside the selected
tube. The trace of its marked point is the access path used for the transverse
rectangle, so the two comparisons use the same physical basing.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

open CompanionPeripheral

private abbrev classOf {X : Type*} [TopologicalSpace X] {x : X} (q : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)

private theorem phaseNegPi : Circle.exp (-π) = (-1 : Circle) := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

private theorem phase_ne_one {θ : ℝ} (h₁ : -π ≤ θ) (h₂ : θ < 0) : Circle.exp θ ≠ 1 := by
  intro h
  have hh : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    simpa only [Circle.coe_exp, Circle.coe_one] using congrArg (fun q : Circle ↦ (q : ℂ)) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hh
  have hre : θ = (n : ℝ) * (2 * π) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hn' : n < 0 := by
    by_contra! h
    have hc : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    rw [hre] at h₂
    exact (not_lt_of_ge (mul_nonneg hc (by positivity))) h₂
  have hc : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * π), Real.pi_pos]

private theorem parallel_off_core (p : ℕ) (hp : Odd p) (z : Circle)
    {θ : ℝ} (h₁ : -π ≤ θ) (h₂ : θ < 0) :
    cliffordParallel p hp (z, θ) ∉ range (companionKnot p hp) := by
  change (companionTransverseChart p hp (z, Circle.exp θ, cliffordRadius) : CompanionSphere) ∉ _
  rw [companionTransverseChart_mem_knot_iff]
  exact fun h ↦ phase_ne_one h₁ h₂ (congrArg Prod.fst h)

variable (p : ℕ) (hp : Odd p) {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ π)

private def thinParallel : C(Circle, CompanionComplement p hp) :=
  ⟨fun z ↦ ⟨cliffordParallel p hp (z, -δ),
      parallel_off_core p hp z (neg_le_neg hπ) (neg_neg_of_pos hδ)⟩,
    ((cliffordParallel p hp).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

private abbrev sweepAngle (δ : ℝ) (t : I) := (1 - (t : ℝ)) * (-π) + t.val * (-δ)

include hδ hπ in
private theorem sweepAngle_bounds (t : I) : -π ≤ sweepAngle δ t ∧ sweepAngle δ t < 0 := by
  have hnon := mul_nonneg t.property.1 (sub_nonneg.mpr (neg_le_neg hπ))
  have hnon' := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (neg_le_neg hπ))
  constructor
  · dsimp [sweepAngle]
    nlinarith
  · dsimp [sweepAngle]
    nlinarith

private def sweep : (markedFiber p hp).Homotopy (thinParallel p hp hδ hπ) where
  toContinuousMap :=
    ⟨fun q ↦ ⟨cliffordParallel p hp (q.2, sweepAngle δ q.1),
      parallel_off_core p hp q.2
        (sweepAngle_bounds hδ hπ q.1).1 (sweepAngle_bounds hδ hπ q.1).2⟩,
      ((cliffordParallel p hp).continuous.comp
        (continuous_snd.prodMk (by dsimp [sweepAngle]; fun_prop))).subtype_mk _⟩
  map_zero_left z := by
    apply Subtype.ext
    change (companionTransverseChart p hp (z, Circle.exp (sweepAngle δ 0), cliffordRadius) :
      CompanionSphere) = (markedFiber p hp z : CompanionSphere)
    rw [markedFiber_apply, ← companionTransverseChart_annulus]
    rw [show sweepAngle δ 0 = -π by change (1 - 0) * (-π) + 0 * (-δ) = -π; ring,
      phaseNegPi]
  map_one_left z := by
    apply Subtype.ext
    change cliffordParallel p hp (z, sweepAngle δ 1) = cliffordParallel p hp (z, -δ)
    simp [sweepAngle]

set_option backward.isDefEq.respectTransparency false in
private theorem thinParallel_based_eq_fiber {x : CompanionComplement p hp} (A : Path (base p hp) x)
    (hA : ∀ t : I, (A t : CompanionSphere) = cliffordParallel p hp (1, sweepAngle δ t)) :
    ∃ hx : thinParallel p hp hδ hπ 1 = x,
      (fundamentalGroupMulEquivOfPath A).symm
          (FundamentalGroup.mapOfEq (thinParallel p hp hδ hπ) hx (classOf Circle.expLoop)) =
        markedFiberClass p hp := by
  have hx : thinParallel p hp hδ hπ 1 = A 1 := by
    apply Subtype.ext
    rw [hA]
    change cliffordParallel p hp (1, -δ) =
      cliffordParallel p hp (1, sweepAngle δ 1)
    simp [sweepAngle]
  refine ⟨hx.trans A.target, ?_⟩
  have htrace : (sweep p hp hδ hπ).evalAt 1 = A.cast rfl (hx.trans A.target) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (hA t).symm
  have he := (sweep p hp hδ hπ).mapOfEq_eq_fundamentalGroupMulEquivOfPath rfl
    (hx.trans A.target) A htrace (classOf Circle.expLoop)
  rw [he]
  refine ((fundamentalGroupMulEquivOfPath A).symm_apply_apply _).trans ?_
  rw [FundamentalGroup.mapOfEq_rfl]
  apply congrArg (FundamentalGroup.map (markedFiber p hp) 1)
  apply (Circle.fundamentalGroupMulEquiv 1).injective
  simp [classOf, Circle.fundamentalGroupMulEquiv_fromPath, Circle.degree_expLoop]

private theorem mapOfEq_classOf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x : X} {y : Y} (h : f x = y) (q : Path x x) :
    FundamentalGroup.mapOfEq f h (classOf q) = classOf ((q.map f.continuous).cast h.symm h.symm) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl, Path.cast_rfl_rfl, FundamentalGroup.map_fromPath]

private theorem local_region_subset_tube : CompanionTubeLocal.region p hp ⊆ tubeRegion p hp := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨z, hz.1, rfl⟩

private abbrev localIntoTube : C(CompanionTubeLocal.PuncturedRegion p hp, PuncturedTube p hp) :=
  ContinuousMap.inclusion (sdiff_subset_sdiff_left (local_region_subset_tube p hp))

private theorem localIntoTube_base :
    localIntoTube p hp (CompanionTubeLocal.localBase p hp) = tubeBase p hp := by
  apply Subtype.ext
  exact congrArg (fun x : CompanionComplement p hp ↦ x.val) ((CompanionTubeLocal.localBase_in_coreComplement p hp).trans
    (tubeBase_include p hp).symm)

private def thinParallelInTube (hU : ∀ z : Circle,
    cliffordParallel p hp (z, -δ) ∈ tubeRegion p hp) : C(Circle, PuncturedTube p hp) :=
  ⟨fun z ↦ ⟨cliffordParallel p hp (z, -δ), ⟨hU z, (thinParallel p hp hδ hπ z).property⟩⟩,
    ((cliffordParallel p hp).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

private theorem thinParallel_core_degree {ε : ℝ}
    (hε : ∀ (z : Circle) (θ : ℝ), |θ| < ε → cliffordParallel p hp (z, θ) ∈ tubeRegion p hp)
    (hsmall : |-δ| < ε) :
    let f := thinParallelInTube p hp hδ hπ (fun z ↦ hε z (-δ) hsmall)
    Circle.degree ((Circle.expLoop.map f.continuous).map (puncturedCoreCoordinate p hp).continuous) =
      1 := by
  let f := thinParallelInTube p hp hδ hπ (fun z ↦ hε z (-δ) hsmall)
  obtain ⟨H⟩ := cliffordParallelCore_homotopic_id p hp hε (-δ) hsmall
  let F : C(I × I, Circle) := H.toContinuousMap.comp ((ContinuousMap.id I).prodMap Circle.expLoop.toContinuousMap)
  rw [← Circle.degree_expLoop]
  refine Circle.degree_eq_of_homotopy _ _ F (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)
  · exact H.map_zero_left (Circle.expLoop t)
  · exact H.map_one_left (Circle.expLoop t)
  · change H (s, Circle.expLoop 0) = H (s, Circle.expLoop 1)
    rw [Circle.expLoop.source, Circle.expLoop.target]

private theorem degree_basedLoop_map {X : Type} [TopologicalSpace X] {x y : X}
    (f : C(X,Circle)) (a : Path x y) (q : Path y y) :
    Circle.degree ((KnotBar.basedLoop a q).map f.continuous) =
      Circle.degree (q.map f.continuous) := by
  rw [KnotBar.basedLoop, Path.map_trans, Path.map_trans, ← Path.map_symm]
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
  rw [← Circle.angleChange_eq_degree_mul, ← Circle.angleChange_eq_degree_mul,
    Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_symm]
  ring

private theorem transport_back_loop {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path x y) (q : Path y y) :
    (fundamentalGroupMulEquivOfPath a).symm (classOf q) = classOf (KnotBar.basedLoop a q) := by
  rw [fundamentalGroupMulEquivOfPath_symm_apply]
  change FundamentalGroup.fromPath (_ : Path.Homotopic.Quotient x x) = _
  simp only [classOf, KnotBar.basedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

private theorem tubeDegree_basing {y : PuncturedTube p hp} (B : Path (tubeBase p hp) y)
    (q : Path y y) :
    (tubeDegree p hp ((fundamentalGroupMulEquivOfPath B).symm (classOf q))).2 =
      ofAdd (Circle.degree (q.map (puncturedCoreCoordinate p hp).continuous)) := by
  rw [transport_back_loop, tubeDegree_snd, mapOfEq_classOf]
  rw [Circle.fundamentalGroupMulEquiv_fromPath]
  apply congrArg ofAdd
  have he := degree_basedLoop_map (puncturedCoreCoordinate p hp) B q
  exact (Circle.degree_congr _ _ (fun _ ↦ rfl)).trans he

/-- The selected preferred longitude as a based class at the original peripheral torus. -/
def selectedLongitudeClass :
    FundamentalGroup (CompanionComplement p hp)
      (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)) :=
  classOf ((torusCompanionLongitudeLoop p hp).cast
    (CompanionTubeLocal.localBase_in_coreComplement p hp)
    (CompanionTubeLocal.localBase_in_coreComplement p hp))

private theorem tube_inclusion_meridian :
    FundamentalGroup.mapOfEq (includePuncturedTube p hp)
      ((tubeBase_include p hp).trans (CompanionTubeLocal.localBase_in_coreComplement p hp).symm)
      (classOf (meridianLoop p hp)) = selectedMeridianClass p hp := by
  rw [mapOfEq_classOf, selectedMeridianClass, FundamentalGroup.map_fromPath]
  apply congrArg classOf
  apply Path.ext
  funext t
  exact (meridianLoop_include p hp t).trans
    (Subtype.ext (CompanionTubeLocal.localMeridian_coe p hp t)).symm

private theorem tube_inclusion_longitude :
    FundamentalGroup.mapOfEq (includePuncturedTube p hp)
      ((tubeBase_include p hp).trans (CompanionTubeLocal.localBase_in_coreComplement p hp).symm)
      (classOf (preferredLoop p hp)) = selectedLongitudeClass p hp := by
  rw [mapOfEq_classOf, selectedLongitudeClass]
  apply congrArg classOf
  apply Path.ext
  funext t
  exact preferredLoop_include p hp t

set_option backward.isDefEq.respectTransparency false in
private theorem selectedLongitudeClass_abelian {H : Type*} [AddCommGroup H]
    (d : FundamentalGroup (CompanionComplement p hp)
      (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)) →*
        Multiplicative H) :
    d (selectedLongitudeClass p hp) = 1 := by
  let f := FundamentalGroup.mapOfEq (ContinuousMap.id (CompanionComplement p hp))
    (CompanionTubeLocal.localBase_in_coreComplement p hp).symm
  have he := torusCompanionLongitudeLoop_abelian p hp (d.comp f)
  change d (f (classOf (torusCompanionLongitudeLoop p hp))) = 1 at he
  rw [show f (classOf (torusCompanionLongitudeLoop p hp)) = selectedLongitudeClass p hp by
    dsimp [f]
    rw [mapOfEq_classOf, selectedLongitudeClass]
    apply congrArg classOf
    apply Path.ext
    rfl] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- One physical basing reads the original preferred longitude exactly and the original
meridian as the Bézout word up to its orientation. -/
theorem exists_selectedPeripheral_words (p : ℕ) (hp : Odd p) :
    ∃ a : Path (base p hp) (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)),
      let read := (fundamentalGroupMulEquivOfPath a).symm.trans (groupEquiv p hp)
      ((read (selectedMeridianClass p hp) = companionMeridian p ∨
        read (selectedMeridianClass p hp) = (companionMeridian p)⁻¹) ∧
        read (selectedLongitudeClass p hp) = companionLongitude p) := by
  obtain ⟨ε, hε, hthin⟩ := exists_cliffordParallel_mem_tube p hp
  obtain ⟨lo, hi, hlo, hhi, δ, hδ, hπ, hδsmall, hU⟩ := exists_meridianRectangle_inside_of_width
    p hp (CompanionTubeLocal.region p hp) (CompanionTubeLocal.region_isOpen p hp)
      (CompanionTubeLocal.core_mem_region p hp) ε hε
  let A := rectangleAccess p hp lo hlo δ hδ hπ
  let q := meridianRectangle p hp lo hi hlo hhi δ hδ hπ
  have hword : groupEquiv p hp (classOf (KnotBar.basedLoop A q)) = companionMeridian p := by
    have hh := Path.Homotopic.Quotient.eq.2
      (transverseContour_homotopic_basedRectangle p hp lo hi hlo hhi δ hδ hπ)
    exact (congrArg (fun z ↦ groupEquiv p hp (FundamentalGroup.fromPath z)) hh).symm.trans
      (groupEquiv_transverseContour p hp lo hi hlo hhi)
  obtain ⟨s, hm⟩ := exists_selectedMeridian_basing_of_loop p hp q A hU hword
  obtain ⟨hx, hfiber⟩ := thinParallel_based_eq_fiber p hp hδ hπ A
    (rectangleAccess_coe p hp lo hlo δ hδ hπ)
  have hsmall : |-δ| < ε := by simpa [abs_of_pos hδ] using hδsmall
  let P := thinParallelInTube p hp hδ hπ (fun z ↦ hthin z (-δ) hsmall)
  let F := includePuncturedTube p hp
  let i := localIntoTube p hp
  have hB₀ : i (CompanionTubeLocal.localBase p hp) = tubeBase p hp := localIntoTube_base p hp
  have hB₁ : i (localPointOfLoop p hp q hU) = P 1 := by
    apply Subtype.ext
    exact (congrArg Subtype.val hx).symm
  let B := (s.map i.continuous).cast hB₀.symm hB₁.symm
  let a := A.trans (s.symm.map (CompanionTubeLocal.includeLocal p hp).continuous)
  let read := (fundamentalGroupMulEquivOfPath a).symm.trans (groupEquiv p hp)
  let γ := classOf Circle.expLoop
  let Q := Circle.expLoop.map P.continuous
  let g := (fundamentalGroupMulEquivOfPath B).symm (classOf Q)
  have hg : (tubeDegree p hp g).2 = ofAdd (1 : ℤ) := by
    rw [tubeDegree_basing]
    exact congrArg ofAdd (thinParallel_core_degree p hp hδ hπ hthin hsmall)
  obtain ⟨n, hn⟩ := eq_preferred_mul_meridian_zpow p hp g hg
  let e := (tubeBase_include p hp).trans (CompanionTubeLocal.localBase_in_coreComplement p hp).symm
  let j := FundamentalGroup.mapOfEq F e
  have hBG : (B.map F.continuous).cast e.symm hx.symm =
      s.map (CompanionTubeLocal.includeLocal p hp).continuous := by
    ext _
    rfl
  have hFg : j g = fundamentalGroupMulEquivOfPath
      (s.symm.map (CompanionTubeLocal.includeLocal p hp).continuous)
        (FundamentalGroup.mapOfEq (thinParallel p hp hδ hπ) hx γ) := by
    have hc := mapOfEq_fundamentalGroupMulEquivOfPath F e hx B g
    change FundamentalGroup.mapOfEq F hx
      (fundamentalGroupMulEquivOfPath B ((fundamentalGroupMulEquivOfPath B).symm (classOf Q))) = _ at hc
    rw [MulEquiv.apply_symm_apply, hBG] at hc
    have hmap : FundamentalGroup.mapOfEq F hx (classOf Q) =
        FundamentalGroup.mapOfEq (thinParallel p hp hδ hπ) hx γ := by
      have h := FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq
        (show F.comp P = thinParallel p hp hδ hπ by rfl)
        (rfl : P 1 = P 1) hx hx γ
      rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_fromPath] at h
      exact h
    rw [hmap] at hc
    rw [← Path.map_symm, fundamentalGroupMulEquivOfPath_symm, hc]
    exact ((fundamentalGroupMulEquivOfPath
      (s.map (CompanionTubeLocal.includeLocal p hp).continuous)).symm_apply_apply _).symm
  have hFg' : read (j g) = companionFiber p := by
    rw [hFg]
    change groupEquiv p hp ((fundamentalGroupMulEquivOfPath
      (A.trans (s.symm.map (CompanionTubeLocal.includeLocal p hp).continuous))).symm _) = _
    rw [fundamentalGroupMulEquivOfPath_trans]
    change groupEquiv p hp ((fundamentalGroupMulEquivOfPath A).symm
      ((fundamentalGroupMulEquivOfPath (s.symm.map
        (CompanionTubeLocal.includeLocal p hp).continuous)).symm
        (fundamentalGroupMulEquivOfPath (s.symm.map
          (CompanionTubeLocal.includeLocal p hp).continuous) _))) = _
    rw [MulEquiv.symm_apply_apply, hfiber, groupEquiv_markedFiberClass]
  have hrel := congrArg (fun x ↦ read (j x)) hn
  change read (j g) = read (j (classOf (preferredLoop p hp) * classOf (meridianLoop p hp) ^ n)) at hrel
  rw [hFg', map_mul j, map_zpow j, map_mul read, map_zpow read] at hrel
  change companionFiber p =
    read (j (classOf (preferredLoop p hp))) * read (j (classOf (meridianLoop p hp))) ^ n at hrel
  rw [tube_inclusion_meridian, tube_inclusion_longitude] at hrel
  refine ⟨a, hm, companionLongitude_of_fiber_and_abelian p hp n hm ?_ hrel.symm⟩
  exact selectedLongitudeClass_abelian p hp ((companionAbelianization p).comp read.toMonoidHom)

end ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

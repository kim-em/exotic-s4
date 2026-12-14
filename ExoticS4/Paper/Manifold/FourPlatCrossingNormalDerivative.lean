import ExoticS4.Paper.Manifold.FourPlatCrossingCompactMeridian
import ExoticS4.Paper.Manifold.FourPlatLinearMeridianOrientation
import ExoticS4.Paper.Manifold.FourPlatStrandTangent
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative on the selected crossing normal disc

At longitude one, the plotted normal coordinate has the crossing-core tangent
line as its kernel. Its restriction to the half-radius normal disc of the selected
tube therefore has invertible real derivative. The sign of this derivative's
determinant equals the compact crossing meridian degree (X, lines 947–961).
-/

open TauCeti Filter Metric Set Topology Manifold Function
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private abbrev ChartCoordinates := ℂ × ℝ
private abbrev chartRe := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
private abbrev chartIm := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
private abbrev chartHeight := ContinuousLinearMap.snd ℝ ℂ ℝ

/-- The derivative of the literal plotted normal coordinate at the core in
real, imaginary and height coordinates (X, lines 947–955). -/
def crossingPlottedNormalDerivative : ChartCoordinates →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (-chartRe)) + chartHeight.smulRight Complex.I

/-- The derivative sends a displacement to its negative horizontal real part
and its height displacement in the normal plane (X, lines 947–955). -/
theorem crossingPlottedNormalDerivative_apply (v : ℂ × ℝ) :
    crossingPlottedNormalDerivative v = ((-v.1.re : ℝ) : ℂ) + (v.2 : ℂ) * Complex.I := by
  simp [crossingPlottedNormalDerivative, Complex.real_smul]

private theorem hasFDerivAt_crossingRadius :
    HasFDerivAt (fun p : ChartCoordinates ↦ ‖p.1 + 1‖) chartRe 0 := by
  have hRe := (chartRe.hasFDerivAt (x := (0 : ChartCoordinates))).add_const (1 : ℝ)
  have hIm := chartIm.hasFDerivAt (x := (0 : ChartCoordinates))
  have hs : HasFDerivAt (fun p : ChartCoordinates ↦ (p.1.re + 1) ^ 2 + p.1.im ^ 2)
      ((2 : ℝ) • chartRe) 0 := by
    change HasFDerivAt ((fun p : ChartCoordinates ↦ (p.1.re + 1) ^ 2) +
      (fun p : ChartCoordinates ↦ p.1.im ^ 2)) ((2 : ℝ) • chartRe) 0
    simpa [chartRe, chartIm] using (hRe.pow 2).add (hIm.pow 2)
  have h := hs.sqrt (by norm_num)
  have he (v : ChartCoordinates) : ‖v.1 + 1‖ = Real.sqrt ((v.1.re + 1) ^ 2 + v.1.im ^ 2) := by
    have hsquare : (v.1.re + 1) ^ 2 + v.1.im ^ 2 = ‖v.1 + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, add_zero, sq, sq]
    rw [hsquare, Real.sqrt_sq (norm_nonneg _)]
  simpa [smul_smul] using h.congr_of_eventuallyEq (Eventually.of_forall he)

/-- The literal normal coordinate has its indicated real derivative at the
crossing core (X, lines 947–955). -/
theorem hasFDerivAt_crossingPlottedNormal :
    HasFDerivAt crossingPlottedNormal crossingPlottedNormalDerivative 0 := by
  have hRe := Complex.ofRealCLM.hasFDerivAt.comp 0
    (hasFDerivAt_crossingRadius.const_sub (1 : ℝ))
  have hIm := (chartHeight.hasFDerivAt (x := (0 : ChartCoordinates))).smul_const Complex.I
  exact (hRe.add hIm).congr_of_eventuallyEq (Eventually.of_forall
    (fun v ↦ by simp [crossingPlottedNormal, Complex.real_smul]))

private theorem crossingPlottedNormalDerivative_eq_zero {v : ChartCoordinates}
    (h : crossingPlottedNormalDerivative v = 0) : v.1.re = 0 ∧ v.2 = 0 := by
  rw [crossingPlottedNormalDerivative_apply] at h
  constructor
  · simpa [Complex.mul_re] using congrArg Complex.re h
  · simpa [Complex.mul_im] using congrArg Complex.im h

private abbrev axialLine := ContinuousLinearMap.inr ℝ ℂ ℝ
private abbrev normalPlane := (1 / 2 : ℝ) • ContinuousLinearMap.inl ℝ ℂ ℝ

private theorem normalPlane_apply (z : ℂ) : normalPlane z = ((1 / 2 : ℝ) • z, 0) := by
  simp [normalPlane]

private theorem crossingCore_at_one : link 1 1 = chart (0, 0) := by
  change chart (crossing 1) = chart (0, 0)
  simp [crossing]

/-- Given the selected oriented crossing tube in `FourPlat`, at longitude one it has
an invertible full plotted derivative whose domain coordinates are the real and
imaginary normal coordinates followed by the positive axial coordinate
(X, lines 947–961). -/
theorem exists_crossingTube_chartDeriv :
    ∃ (F : ChartCoordinates → ChartCoordinates) (L : ChartCoordinates ≃L[ℝ] ChartCoordinates),
      HasFDerivAt F L.toContinuousLinearMap 0 ∧ F 0 = 0 ∧
      (SolidTorus.coreReading (fun q ↦ (tubes 1 q : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 0]
        fun v ↦ (chart (F v) : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), crossingNormalDisc z = chart (F ((1 / 2 : ℝ) • z, 0))) ∧
      L (0, 1) = (Complex.I, 0) := by
  obtain ⟨G, hG, hcore⟩ := NormalFraming.exists_core_germ (tubes_smooth 1)
  have hbase : G 0 = chart (0, 0) := by
    have hg := (SolidTorus.coreReading_zero (fun q ↦
      (tubes 1 q : EuclideanSpace ℝ (Fin 4)))).symm.trans hcore.eq_of_nhds
    have hz : tubes 1 (0, 1) = G 0 := Subtype.ext hg
    rw [(tubes_isNeighborhood.neighborhood 1).apply_zero, crossingCore_at_one] at hz
    exact hz.symm
  let hχ := chart_isLocalDiffeomorph (0, 0)
  let F := hχ.localInverse ∘ G
  have hχG : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ChartCoordinates) ∞ hχ.localInverse (G 0) :=
    hbase.symm ▸ hχ.localInverse_isLocalDiffeomorphAt
  have hF : IsLocalDiffeomorphAt 𝓘(ℝ, ChartCoordinates) 𝓘(ℝ, ChartCoordinates) ∞ F 0 :=
    hG.comp (hg := hχG)
  let L := hF.mfderivToContinuousLinearEquiv (by simp)
  have hL : HasFDerivAt F L.toContinuousLinearMap 0 := by
    change HasFDerivAt F (mfderiv 𝓘(ℝ, ChartCoordinates) 𝓘(ℝ, ChartCoordinates) F 0) 0
    rw [mfderiv_eq_fderiv]
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hF.contMDiffAt.mdifferentiableAt (by simp))).hasFDerivAt
  have hchart : (fun v ↦ chart (F v)) =ᶠ[𝓝 0] G := by
    have ht := hG.contMDiffAt.continuousAt
    rw [ContinuousAt, hbase] at ht
    exact hχ.localInverse_eventuallyEq_right.comp_tendsto ht
  have hF0 : F 0 = 0 := by
    apply chart_embedding.isEmbedding.injective
    exact (hchart.eq_of_nhds).trans hbase
  refine ⟨F, L, hL, hF0, ?_, ?_, ?_⟩
  · exact hcore.trans (hchart.mono fun _ hv ↦ congrArg Subtype.val hv.symm)
  · have hcont : Tendsto normalPlane (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using normalPlane.continuous.continuousAt.tendsto (x := 0)
    have hball : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      exact mem_closedBall_zero_iff.mp hz
    filter_upwards [hchart.comp_tendsto hcont, hcore.comp_tendsto hcont, hball]
      with z hχz hGz hz
    simp only [Function.comp_apply] at hχz hGz
    rw [← normalPlane_apply, hχz, crossingNormalDisc_apply hz]
    have hn : ‖(normalPlane z).1‖ ≤ 1 := by
      change ‖(1 / 2 : ℝ) • z‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    rw [SolidTorus.coreReading_of_norm_le _ hn] at hGz
    apply Subtype.ext
    rw [← hGz]
    apply congrArg (fun q : SolidTorus ↦ (tubes 1 q : EuclideanSpace ℝ (Fin 4)))
    apply Prod.ext
    · apply Subtype.ext
      rw [SolidTorus.coe_halve_fst]
      change (2 : ℝ)⁻¹ • z = (1 / 2 : ℝ) • z
      rw [one_div]
    · simp [normalPlane]
  · have hcont : Tendsto axialLine (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using axialLine.continuous.continuousAt.tendsto (x := 0)
    have haxis : (fun θ : ℝ ↦ F (axialLine θ)) =ᶠ[𝓝 0]
        fun θ ↦ crossing (Circle.exp θ) := by
      filter_upwards [hchart.comp_tendsto hcont, hcore.comp_tendsto hcont] with θ hχθ hGθ
      simp only [Function.comp_apply] at hχθ hGθ
      apply chart_embedding.isEmbedding.injective
      rw [hχθ]
      rw [SolidTorus.coreReading_of_norm_le _ (by simp [axialLine])] at hGθ
      have hh : tubes 1 (0, Circle.exp θ) = G (axialLine θ) := Subtype.ext hGθ
      rw [(tubes_isNeighborhood.neighborhood 1).apply_zero] at hh
      exact hh.symm
    have hax : HasDerivAt axialLine (0, 1) 0 := by
      simpa [axialLine] using axialLine.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
    have hD := (hL.comp_hasDerivAt 0 hax).congr_of_eventuallyEq haxis.symm
    have hRe := chartRe.hasFDerivAt.comp_hasDerivAt 0 hD
    have hIm := chartIm.hasFDerivAt.comp_hasDerivAt 0 hD
    have hHeight := chartHeight.hasFDerivAt.comp_hasDerivAt 0 hD
    obtain ⟨htRe, htIm, htHeight⟩ := crossingCore_tangent_one
    apply Prod.ext
    · apply Complex.ext
      · exact hRe.unique htRe
      · exact hIm.unique htIm
    · exact hHeight.unique htHeight

/-- Restrict the full plotted derivative to the half-radius normal disc and
apply the derivative of the literal plotted normal coordinate
(X, lines 947–961). -/
def crossingTubeNormalDerivative (L : ChartCoordinates ≃L[ℝ] ChartCoordinates) : ℂ →L[ℝ] ℂ :=
  crossingPlottedNormalDerivative.comp (L.toContinuousLinearMap.comp normalPlane)

/-- The selected normal derivative acts on the two normal coordinates of the
actual tube (X, lines 947–961). -/
theorem crossingTubeNormalDerivative_apply
    (L : ChartCoordinates ≃L[ℝ] ChartCoordinates) (z : ℂ) :
    crossingTubeNormalDerivative L z = crossingPlottedNormalDerivative
      (L ((1 / 2 : ℝ) • z, 0)) := by
  change crossingPlottedNormalDerivative (L (normalPlane z)) = _
  rw [normalPlane_apply]

private theorem normalDerivative_injective (L : ChartCoordinates ≃L[ℝ] ChartCoordinates)
    (htangent : L (0, 1) = (Complex.I, 0)) :
    Injective (crossingTubeNormalDerivative L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let v := L (normalPlane z)
  have ⟨hRe, hHeight⟩ := crossingPlottedNormalDerivative_eq_zero (show
    crossingPlottedNormalDerivative v = 0 from hz)
  have htan : L (0, v.1.im) = v := by
    have hsmul : ((0 : ℂ), v.1.im) = v.1.im • ((0 : ℂ), (1 : ℝ)) := by simp
    rw [hsmul, map_smul, htangent]
    apply Prod.ext
    · apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, hRe]
    · simpa using hHeight.symm
  have hpre : ((0 : ℂ), v.1.im) = normalPlane z := L.injective htan
  have hz' : (1 / 2 : ℝ) • z = 0 := (congrArg Prod.fst hpre).symm
  exact (smul_eq_zero.mp hz').resolve_left (by norm_num)

/-- Given the selected oriented crossing tube in `FourPlat`, the literal plotted
normal on the half-radius tube disc has an invertible real derivative whose
determinant sign equals `crossingCompactMeridianSign` (X, lines 947–961). -/
theorem exists_crossingCompactMeridian_normalDerivative :
    ∃ (F : ChartCoordinates → ChartCoordinates) (L : ChartCoordinates ≃L[ℝ] ChartCoordinates)
      (D : ℂ ≃L[ℝ] ℂ),
      HasFDerivAt F L.toContinuousLinearMap 0 ∧ F 0 = 0 ∧
      (SolidTorus.coreReading (fun q ↦ (tubes 1 q : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 0]
        fun v ↦ (chart (F v) : EuclideanSpace ℝ (Fin 4))) ∧
      L (0, 1) = (Complex.I, 0) ∧ D.toContinuousLinearMap = crossingTubeNormalDerivative L ∧
      (∀ᶠ z in 𝓝 0, crossingNormalDisc z = chart (F ((1 / 2 : ℝ) • z, 0))) ∧
      HasFDerivAt (fun z ↦ crossingPlottedNormal (F ((1 / 2 : ℝ) • z, 0)))
        D.toContinuousLinearMap 0 ∧
      crossingCompactMeridianSign = (↑(SignType.sign D.toLinearEquiv.toLinearMap.det) : ℤ) := by
  obtain ⟨F, L, hL, hF0, hcore, hchart, htangent⟩ := exists_crossingTube_chartDeriv
  let g (z : ℂ) := F ((1 / 2 : ℝ) • z, 0)
  have hg : HasFDerivAt g (L.toContinuousLinearMap.comp normalPlane) 0 := by
    have hL' : HasFDerivAt F L.toContinuousLinearMap (normalPlane 0) := by
      rwa [map_zero]
    exact (hL'.comp 0 (normalPlane.hasFDerivAt (x := (0 : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ congrArg F (normalPlane_apply z).symm)
  have hg0 : g 0 = (0, 0) := by
    change F ((1 / 2 : ℝ) • (0 : ℂ), 0) = (0 : ChartCoordinates)
    rw [smul_zero]
    exact hF0
  let A := crossingTubeNormalDerivative L
  let D := (LinearEquiv.ofInjectiveEndo A.toLinearMap
    (normalDerivative_injective L htangent)).toContinuousLinearEquiv
  have hD : HasFDerivAt (crossingPlottedNormal ∘ g) D.toContinuousLinearMap 0 := by
    have hd : HasFDerivAt crossingPlottedNormal crossingPlottedNormalDerivative (g 0) := by
      rw [hg0]
      exact hasFDerivAt_crossingPlottedNormal
    exact hd.comp 0 hg
  refine ⟨F, L, D, hL, hF0, hcore, htangent, rfl, hchart, hD, ?_⟩
  exact (crossingCompactMeridianSign_eq_linearPhase_degree_of_chart
    hg.continuousAt hg0 hchart D hD).trans (degree_linearMeridianPhase_eq_sign_det D)

end ExoticS4.KnotBar.Satellite.FourPlat

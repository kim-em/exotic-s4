/-
Whole-family projection double points, for GM.3 (F l.599-601).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDoublePoints
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity

/-!
# Projection double points without separated tracks

A single supported ambient linear tilt controls every distinct pair on a compact
space-time track, even arbitrarily close source points. The coefficient derivative
is evaluation on the nonzero ambient difference of the two embedded points.
This is the double-point part of Astra step 2a, for F l.599-601.
The immersion/local-graph argument excludes diagonal accumulation away from
projected rank drops. Rank-drop local finiteness and flag genericity remain open.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- One supported ambient linear tilt; coefficients are arbitrary linear maps
from ambient space to projection space. -/
def projectionTilt (lift : W →L[ℝ] V) (b : ℝ × V → ℝ)
    (T : V →L[ℝ] W) (z : ℝ × V) : V :=
  lift (T (b z • z.2))

/-- The actual projected double-point equation after a common ambient tilt. -/
def projectionTiltDifference (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (e e₁ : ℝ × X → V) (b : ℝ × V → ℝ)
    (z : (ℝ × (X × X)) × (V →L[ℝ] W)) : W :=
  sheetDifference π e e₁ (projectionTilt lift b z.2) z.1

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Joint smoothness of the ambient tilt, including its coefficients. -/
theorem contDiff_projectionTilt (lift : W →L[ℝ] V) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z : (ℝ × V) × (V →L[ℝ] W) => projectionTilt lift b z.2 z.1) :=
  show ContDiff ℝ ∞ (fun z : (ℝ × V) × (V →L[ℝ] W) =>
    lift (z.2 (b z.1 • z.1.2))) from by fun_prop

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Smoothness of the actual difference in source points, time and tilt. -/
theorem contDiff_projectionTiltDifference (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (projectionTiltDifference π lift e e₁ b) :=
  show ContDiff ℝ ∞ (fun z : (ℝ × (X × X)) × (V →L[ℝ] W) =>
    π (e (z.1.1, z.1.2.1) + lift (z.2 (b (z.1.1, e (z.1.1, z.1.2.1)) •
      e (z.1.1, z.1.2.1)))) -
    π (e₁ (z.1.1, z.1.2.2) + lift (z.2 (b (z.1.1, e₁ (z.1.1, z.1.2.2)) •
      e₁ (z.1.1, z.1.2.2))))) from by fun_prop

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- On a common plateau the tilt changes the difference by evaluation on the
actual ambient secant, with no separation hypothesis. -/
theorem projectionTiltDifference_eq (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) (e e₁ : ℝ × X → V) (b : ℝ × V → ℝ)
    (z : ℝ × (X × X)) (h₀ : b (z.1, e (z.1, z.2.1)) = 1)
    (h₁ : b (z.1, e₁ (z.1, z.2.2)) = 1) (T : V →L[ℝ] W) :
    projectionTiltDifference π lift e e₁ b (z, T) =
      π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)) +
        T (e (z.1, z.2.1) - e₁ (z.1, z.2.2)) := by
  simp only [projectionTiltDifference, sheetDifference, projectionTilt, h₀, h₁,
    one_smul, map_add, hlift, map_sub]
  abel

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The coefficient derivative evaluates the tilt on the actual ambient secant. -/
theorem fderiv_projectionTiltDifference_parameter (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (z : ℝ × (X × X))
    (h₀ : b (z.1, e (z.1, z.2.1)) = 1) (h₁ : b (z.1, e₁ (z.1, z.2.2)) = 1)
    (T : V →L[ℝ] W) :
    (fderiv ℝ (projectionTiltDifference π lift e e₁ b) (z, T)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (V →L[ℝ] W)) =
      ContinuousLinearMap.apply ℝ W (e (z.1, z.2.1) - e₁ (z.1, z.2.2)) := by
  rw [← fderiv_slice_right
    ((contDiff_projectionTiltDifference π lift he he₁ hb).differentiable (by simp) (z, T)),
    show (fun S => projectionTiltDifference π lift e e₁ b (z, S)) =
      (fun S : V →L[ℝ] W => π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)) +
        S (e (z.1, z.2.1) - e₁ (z.1, z.2.2))) from
      funext (projectionTiltDifference_eq π lift hlift e e₁ b z h₀ h₁)]
  exact ((ContinuousLinearMap.apply ℝ W
    (e (z.1, z.2.1) - e₁ (z.1, z.2.2))).hasFDerivAt.const_add
      (π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)))).fderiv

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Evaluation on a nonzero ambient secant is onto projection space. -/
theorem surjective_secantEvaluation {d : V} (hd : d ≠ 0) :
    Surjective (ContinuousLinearMap.apply ℝ W d) := by
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ d (norm_ne_zero_iff.mpr hd)
  refine fun w => ⟨φ.smulRight (‖d‖⁻¹ • w), ?_⟩
  simp [hφ, smul_smul, norm_ne_zero_iff.mpr hd]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Actual universal transversality at every distinct pair, even arbitrarily
close pairs. Embeddedness is used only to make the ambient secant nonzero. -/
theorem surjective_fderiv_projectionTiltDifference
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) (z : ℝ × (X × X))
    (h₀ : b (z.1, e (z.1, z.2.1)) = 1) (h₁ : b (z.1, e₁ (z.1, z.2.2)) = 1)
    (hne : e (z.1, z.2.1) ≠ e₁ (z.1, z.2.2)) (T : V →L[ℝ] W) :
    Surjective (fderiv ℝ (projectionTiltDifference π lift e e₁ b) (z, T)) := by
  have h := surjective_secantEvaluation (W := W) (sub_ne_zero.mpr hne)
  exact Surjective.of_comp (g := ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (V →L[ℝ] W))
    (show Surjective ((fderiv ℝ (projectionTiltDifference π lift e e₁ b) (z, T)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (V →L[ℝ] W))) from by
      rwa [fderiv_projectionTiltDifference_parameter π lift hlift he he₁ hb z h₀ h₁ T])

/-- A single finite-dimensional tilt family is universally transverse on any
configuration set whose two tracks lie in the same cutoff plateau. Ambient
distinctness is discharged by embeddedness in the family corollary. -/
theorem dense_regular_projectionTilt
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) {Q : Set (ℝ × (X × X))}
    (h₀ : ∀ z ∈ Q, b (z.1, e (z.1, z.2.1)) = 1)
    (h₁ : ∀ z ∈ Q, b (z.1, e₁ (z.1, z.2.2)) = 1)
    (hne : ∀ z ∈ Q, e (z.1, z.2.1) ≠ e₁ (z.1, z.2.2)) :
    Dense {T | IsRegularParameterOn (projectionTiltDifference π lift e e₁ b)
      (Q ×ˢ univ) 0 T} := by
  apply dense_setOf_isRegularParameterOn (n := ∞)
  · exact fun _ _ _ => (contDiff_projectionTiltDifference π lift he he₁ hb).contDiffAt
  · exact fun z hz _ => surjective_fderiv_projectionTiltDifference π lift hlift he he₁ hb z.1
      (h₀ _ hz.1) (h₁ _ hz.1) (hne _ hz.1) z.2
  · simp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The tilt is compactly supported wherever its scalar cutoff is. -/
theorem compact_projectionTilt (lift : W →L[ℝ] V) {b : ℝ × V → ℝ}
    (hb : HasCompactSupport b) (T : V →L[ℝ] W) :
    HasCompactSupport (projectionTilt lift b T) :=
  show HasCompactSupport (fun z : ℝ × V => lift (T (b z • z.2))) from by
    simpa only [map_smul] using
      (show HasCompactSupport (fun z : ℝ × V => b z • lift (T z.2)) from hb.smul_right)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Exact support control for the actual ambient displacement. -/
theorem support_projectionTilt (lift : W →L[ℝ] V) (b : ℝ × V → ℝ)
    (T : V →L[ℝ] W) : tsupport (projectionTilt lift b T) ⊆ tsupport b :=
  show tsupport (fun z : ℝ × V => lift (T (b z • z.2))) ⊆ tsupport b from by
    simpa only [map_smul] using (tsupport_smul_subset_left b (fun z => lift (T z.2)))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A fixed cutoff gives a coefficient-independent Lipschitz budget, tending to
zero with the operator norm of the tilt. No lower bound on secant length enters. -/
theorem exists_projectionTilt_lipschitz_budget (lift : W →L[ℝ] V)
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ L : ℝ≥0, ∀ T : V →L[ℝ] W,
      LipschitzWith (‖lift‖₊ * (‖T‖₊ * L)) (projectionTilt lift b T) := by
  obtain ⟨L, hL⟩ := (hb.smul contDiff_snd).lipschitzWith_of_hasCompactSupport
    (hbc.smul_right (f' := fun z : ℝ × V => z.2)) (by simp)
  exact ⟨L, fun T => lift.lipschitzWith.comp (T.lipschitzWith.comp hL)⟩

/-- One coefficient works simultaneously for countably many chart-pair cores.
Each core may approach the source diagonal and need not be compact. -/
theorem dense_forall_regular_projectionTilt {ι : Type*} [Countable ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    (e e₁ : ι → ℝ × X → V) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (he₁ : ∀ i, ContDiff ℝ ∞ (e₁ i))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (Q : ι → Set (ℝ × (X × X)))
    (h₀ : ∀ i z, z ∈ Q i → b (z.1, e i (z.1, z.2.1)) = 1)
    (h₁ : ∀ i z, z ∈ Q i → b (z.1, e₁ i (z.1, z.2.2)) = 1)
    (hne : ∀ i z, z ∈ Q i → e i (z.1, z.2.1) ≠ e₁ i (z.1, z.2.2)) :
    Dense {T | ∀ i, IsRegularParameterOn (projectionTiltDifference π lift (e i) (e₁ i) b)
      (Q i ×ˢ univ) 0 T} := by
  borelize (V →L[ℝ] W)
  exact MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.Measure.addHaar)
    (MeasureTheory.ae_all_iff.2 fun i => ae_isRegularParameterOn
      MeasureTheory.Measure.addHaar (n := ∞)
      (fun _ _ _ => (contDiff_projectionTiltDifference π lift (he i) (he₁ i) hb).contDiffAt)
      (fun z hz _ => surjective_fderiv_projectionTiltDifference π lift hlift
        (he i) (he₁ i) hb z.1 (h₀ i _ hz.1) (h₁ i _ hz.1) (hne i _ hz.1) z.2)
      (by simp))

/-- A common supported displacement for an entire countable projection atlas.
The output controls actual sheet differences for every chart-pair core. -/
structure SupportedProjectionAtlasPerturbation {ι : Type*}
    (π : V →L[ℝ] W) (e e₁ : ι → ℝ × X → V)
    (Q : ι → Set (ℝ × (X × X))) (U : Set V) where
  /-- The common actual ambient displacement, smooth in space and movie time. -/
  displacement : ℝ × V → V
  smooth : ContDiff ℝ ∞ displacement
  compact : HasCompactSupport displacement
  support : tsupport displacement ⊆ Ioo 0 1 ×ˢ U
  /-- A uniform Lipschitz bound for the displacement on space-time. -/
  bound : ℝ≥0
  lipschitz : LipschitzWith bound displacement
  small : bound < 1
  transverse : ∀ i z, z ∈ Q i → sheetDifference π (e i) (e₁ i) displacement z = 0 →
    Surjective (fderiv ℝ (sheetDifference π (e i) (e₁ i) displacement) z)

/-- Every chart sees literally the same displacement; all diffeomorphism,
protected-collar and full framed-germ adapters of step 1 therefore apply. -/
def SupportedProjectionAtlasPerturbation.chart {ι : Type*}
    {π : V →L[ℝ] W} {e e₁ : ι → ℝ × X → V}
    {Q : ι → Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedProjectionAtlasPerturbation π e e₁ Q U) (i : ι) :
    SupportedDoubleSheetPerturbation π (e i) (e₁ i) (Q i) U :=
  ⟨P.displacement, P.smooth, P.compact, P.support, P.bound, P.lipschitz, P.small,
    P.transverse i⟩

/-- F l.599-601, double-point component of Astra step 2a. Construct one actual
supported ambient perturbation transverse on all the distinct-point cores of a
countable atlas. The compact track is common, not separated into sheets; the
configuration sets themselves may approach the diagonal and need not be compact.
The Lipschitz bound can be made smaller than any supplied positive budget.

The geometric distinctness hypothesis is discharged by embeddedness in the
family corollary below. No transversality or derivative surjectivity is assumed. -/
theorem exists_supportedProjectionAtlasPerturbation {ι : Type*} [Countable ι]
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    (e e₁ : ι → ℝ × X → V) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (he₁ : ∀ i, ContDiff ℝ ∞ (e₁ i))
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ι → Set (ℝ × (X × X)))
    (h₀ : ∀ i z, z ∈ Q i → (z.1, e i (z.1, z.2.1)) ∈ K)
    (h₁ : ∀ i z, z ∈ Q i → (z.1, e₁ i (z.1, z.2.2)) ∈ K)
    (hne : ∀ i z, z ∈ Q i → e i (z.1, z.2.1) ≠ e₁ i (z.1, z.2.2))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ P : SupportedProjectionAtlasPerturbation π e e₁ Q U, P.bound < ε := by
  obtain ⟨b, hb, -, hbone, hbc, hbs⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one (isOpen_Ioo.prod hU) hKU
  obtain ⟨L, hL⟩ := exists_projectionTilt_lipschitz_budget lift hb hbc
  have hsmall : ∀ᶠ T : V →L[ℝ] W in 𝓝 0, ‖lift‖₊ * (‖T‖₊ * L) < min ε 1 :=
    (show Continuous (fun T : V →L[ℝ] W => ‖lift‖₊ * (‖T‖₊ * L)) from
      continuous_const.mul (continuous_nnNorm.mul_const L)).continuousAt.eventually
        (gt_mem_nhds (by simpa using lt_min hε zero_lt_one))
  obtain ⟨T, hT, hreg⟩ := (hsmall.and_frequently (mem_closure_iff_frequently.mp
    ((dense_forall_regular_projectionTilt π lift hlift e e₁ he he₁ hb Q
      (fun i z hz => (hbone _ (h₀ i z hz)).self_of_nhds)
      (fun i z hz => (hbone _ (h₁ i z hz)).self_of_nhds) hne) 0))).exists
  refine ⟨⟨projectionTilt lift b T,
    (contDiff_projectionTilt lift hb).comp (contDiff_id.prodMk contDiff_const),
    compact_projectionTilt lift hbc T, (support_projectionTilt lift b T).trans hbs,
    _, hL T, lt_of_lt_of_le hT (min_le_right ε 1), fun i z hz hzero => ?_⟩,
    lt_of_lt_of_le hT (min_le_left ε 1)⟩
  simpa only [← fderiv_slice_left
    ((contDiff_projectionTiltDifference π lift (he i) (he₁ i) hb).differentiable
      (by simp) (z, T)), projectionTiltDifference] using
        (isRegularParameterOn_iff.mp (hreg i)) z ⟨hz, mem_univ T⟩ hzero

/-- Applied to coordinate restrictions of an actual embedded family. All chart
pairs share one ambient displacement, including same-sheet near-diagonal pairs.
The whole source stays embedded. The source patches need not be separated. -/
theorem exists_supportedProjectionAtlasPerturbation_embeddedFamily
    {ι : Type*} [Countable ι] [Nonempty ι]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    (A : ℝ → M → V) (hA : ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (A s))
    (c₀ c₁ : ι → X → M)
    (he₀ : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c₀ i z.2)))
    (he₁ : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c₁ i z.2)))
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ι → Set (ℝ × (X × X)))
    (htrack₀ : ∀ i z, z ∈ Q i → (z.1, A z.1 (c₀ i z.2.1)) ∈ K)
    (htrack₁ : ∀ i z, z ∈ Q i → (z.1, A z.1 (c₁ i z.2.2)) ∈ K)
    (hne : ∀ i z, z ∈ Q i → c₀ i z.2.1 ≠ c₁ i z.2.2) :
    ∃ P : SupportedProjectionAtlasPerturbation π
      (fun i z => A z.1 (c₀ i z.2)) (fun i z => A z.1 (c₁ i z.2)) Q U,
      ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞
        (fun x => A s x + P.displacement (s, A s x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨P, -⟩ := exists_supportedProjectionAtlasPerturbation π lift hlift
    (fun i (z : ℝ × X) => A z.1 (c₀ i z.2))
    (fun i (z : ℝ × X) => A z.1 (c₁ i z.2)) he₀ he₁ hU hK hKU Q htrack₀ htrack₁
    (fun i z hz h => hne i z hz ((hA z.1).isEmbedding.injective h)) 1 zero_lt_one
  exact ⟨P, fun s => (P.chart (Classical.choice inferInstance)).embedded_map (hA s) s⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
/-- The space-time projection graph is immersive when its spatial slice
is immersive. Retaining time is essential for a uniform local-graph argument. -/
theorem injective_fderiv_projectionTimeGraph {f : ℝ × X → W} {q : ℝ × X}
    (hf : DifferentiableAt ℝ f q)
    (hinj : Injective (fderiv ℝ (fun x => f (q.1, x)) q.2)) :
    Injective (fderiv ℝ (fun z : ℝ × X => (z.1, f z)) q) := by
  rw [differentiableAt_fst.fderiv_prodMk hf, fderiv_fst, injective_iff_map_eq_zero]
  intro v hv
  have hs : v.1 = 0 := congrArg Prod.fst hv
  have ht0 : (fderiv ℝ f q) v = 0 := congrArg Prod.snd hv
  have ht : fderiv ℝ (fun x => f (q.1, x)) q.2 v.2 = 0 := by
    simpa only [fderiv_slice_right hf, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.prod_apply,
      ← hs, Prod.mk.eta] using ht0
  exact Prod.ext hs (hinj (ht.trans (map_zero _).symm))

omit [FiniteDimensional ℝ W] in
/-- Immersion/local-graph control near the source diagonal, uniform in movie
time. Two sufficiently nearby source points in the same sheet cannot have the
same projected value at the same time. No transversality assumption is used. -/
theorem exists_noDoublePoints_near_immersion {f : ℝ × X → W} (hf : ContDiff ℝ ∞ f)
    (q : ℝ × X) (hinj : Injective (fderiv ℝ (fun x => f (q.1, x)) q.2)) :
    ∃ N : Set (ℝ × X), IsOpen N ∧ q ∈ N ∧
      ∀ s x y, (s, x) ∈ N → (s, y) ∈ N → f (s, x) = f (s, y) → x = y := by
  have hgraph : ContDiff ℝ ∞ (fun z : ℝ × X => (z.1, f z)) := contDiff_fst.prodMk hf
  have hlocal : ∃ N ∈ 𝓝 q, InjOn (fun z : ℝ × X => (z.1, f z)) N := by
    simpa only [nhdsWithin_univ, fderivWithin_univ] using
      (hgraph.contDiffAt.contDiffWithinAt (s := univ)).exists_nhdsWithin_injOn
        (by simp) convex_univ (mem_univ q) uniqueDiffWithinAt_univ
        (by simpa only [fderivWithin_univ] using
          injective_fderiv_projectionTimeGraph (hf.differentiable (by simp) q) hinj)
  obtain ⟨N, hN, hI⟩ := hlocal
  obtain ⟨O, hON, hO, hq⟩ := mem_nhds_iff.mp hN
  exact ⟨O, hO, hq, fun s x y hx hy hxy =>
    congrArg Prod.snd (hI (hON hx) (hON hy) (Prod.ext rfl hxy))⟩

omit [FiniteDimensional ℝ W] in
/-- Off-diagonal double points can accumulate at the source diagonal only over
a projected rank drop. This does not assert local finiteness at rank drops. -/
theorem notMem_closure_doublePoints_of_immersion {f : ℝ × X → W}
    (hf : ContDiff ℝ ∞ f) (q : ℝ × X)
    (hinj : Injective (fderiv ℝ (fun x => f (q.1, x)) q.2)) :
    (q.1, (q.2, q.2)) ∉ closure
      {z : ℝ × (X × X) | z.2.1 ≠ z.2.2 ∧ f (z.1, z.2.1) = f (z.1, z.2.2)} := by
  obtain ⟨N, hN, hq, hno⟩ := exists_noDoublePoints_near_immersion hf q hinj
  have hO : IsOpen {z : ℝ × (X × X) | (z.1, z.2.1) ∈ N ∧ (z.1, z.2.2) ∈ N} :=
    (hN.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (hN.preimage (continuous_fst.prodMk continuous_snd.snd))
  intro hc
  obtain ⟨z, hzN, hzD⟩ := mem_closure_iff.mp hc _ hO ⟨hq, hq⟩
  exact hzD.1 (hno z.1 z.2.1 z.2.2 hzN.1 hzN.2 hzD.2)

end ExoticS4.Movie

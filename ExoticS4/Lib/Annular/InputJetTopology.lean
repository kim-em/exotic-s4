module

public import ExoticS4.Lib.Annular.FramedExterior
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# The topology of the centre jet

For F l.386–393 the target of the centre-and-derivative map is the actual tangent frame
bundle. Evaluating the derivative in one fixed target chart compares that topology with
the defining chart derivatives of the weak Whitney topology on positive inputs.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold Bundle TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

variable {E V H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V K} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

private theorem chartDerivative_eq (f : C^∞⟮I, M; J, N⟯) (x : M) (y : N)
    (hy : f x ∈ (chartAt K y).source) :
    fderivWithin ℝ (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x x) =
      ((trivializationAt V (TangentSpace J) y).continuousLinearMapAt ℝ (f x)).comp
        (mfderiv I J f x) := by
  have hd := fderivWithin_comp_extChartAt_symm (I := I) (f := extChartAt J y ∘ f) x
    (mem_extChartAt_source x)
  rw [fderivWithin_congr_set (extChartAt_target_eventuallyEqSet (I := I) (x := x)),
    ← comp_assoc, hd,
    mfderiv_comp x (mdifferentiableAt_extChartAt hy) (f.contMDiff.mdifferentiableAt (by simp))]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact ContinuousLinearMap.ext fun v => congrArg
    (fun z => mfderiv J 𝓘(ℝ, V) (extChartAt J y) (f x) (mfderiv I J f x z))
    (tangentCoordChange_self (I := I) (mem_extChartAt_source x))

/-- F l.387–390. Evaluation of the derivative on a fixed source frame is continuous
as a map to the total Hom bundle, with the target base point allowed to move. -/
theorem continuous_inputDerivative [LocallyCompactSpace E] (x : M)
    (A : (Fin 3 → ℝ) →L[ℝ] TangentSpace I x) :
    Continuous (fun f : C^∞⟮I, M; J, N⟯ =>
      TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] V) (E := fun y =>
        Trivial N (Fin 3 → ℝ) y →L[ℝ] TangentSpace J y) (f x) ((mfderiv I J f x).comp A)) := by
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [continuousAt_hom_bundle]
  have hb : Continuous (fun f : C^∞⟮I, M; J, N⟯ => f x) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp (continuous_id.prodMk continuous_const)
  refine ⟨hb.continuousAt, ?_⟩
  let z := extChartAt I x x
  have hz : z ∈ (extChartAt I x).target := mem_extChartAt_target x
  have h₀ : f₀ ((extChartAt I x).symm z) ∈ (extChartAt J (f₀ x)).source := by
    simp [z]
  have hlim := tendsto_fderivWithin_extChartAt (f₀ := f₀) (by simp) hz h₀
  let D (f : C^∞⟮I, M; J, N⟯) := fderivWithin ℝ
    (extChartAt J (f₀ x) ∘ f ∘ (extChartAt I x).symm) (extChartAt I x).target z
  have hD : ContinuousAt D f₀ :=
    hlim.comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hz))
  have hh := hD.clm_comp (continuousAt_const (y := A))
  apply hh.congr_of_eventuallyEq
  filter_upwards [(hb.tendsto f₀).eventually ((chartAt K (f₀ x)).open_source.mem_nhds
    (mem_chart_source K (f₀ x)))] with f hf
  simp only [D, z, chartDerivative_eq f x (f₀ x) hf,
    ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.symmL_trivialization]
  rfl

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- F l.386–393. The centre and full derivative of labelled positive balls vary
continuously in the weak Whitney topology, including in a chamber with fixed cuts. -/
theorem continuous_positiveInputJet [FiniteDimensional ℝ V] {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) :
    Continuous (positiveInputJet (n := n) (U := U) (ambient := ambient) frame hframe) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have he : Continuous (fun b : PositiveInputConfiguration n U disc ambient => b.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  apply ((continuous_inputDerivative (J := J) inputDiscOrigin frame.toContinuousLinearMap).comp
    he).congr
  intro b
  have hd := ((Manifold.Orientation.isOrientationPreservingAt_iff disc ambient (b.val i)
    inputDiscOrigin).mp ((b.property.1 i).2.2 inputDiscOrigin)).choose_spec.1
  exact congrArg (fun L => TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] V)
    (E := fun y => Trivial N (Fin 3 → ℝ) y →L[ℝ] TangentSpace J y)
    (b.val i inputDiscOrigin) (ContinuousLinearMap.comp L frame.toContinuousLinearMap)) hd.symm

end ExoticS4.Annular

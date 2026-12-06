module

public import ExoticS4.Lib.Annular.FramedExterior
import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Ambient boundary strata for the local input sections

The support region in F l.315–317 and l.378–398 lies in the interior. Dropping this
hypothesis allows a framed centre to move off the boundary in configuration space.
An ambient diffeomorphism preserves the boundary. The half-space example below tests
this distinction in the weak Whitney local-section predicate itself.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold Bundle TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

variable {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ V] in
private theorem locallyConstant_of_supported {B : Type*} [TopologicalSpace B]
    {U : TopologicalSpace.Opens N} {carries : (N ≃ₘ⟮J, J⟯ N) → B → B → Prop}
    (h : HasSupportedLocalInputMotions B U carries) {α : Type*} (q : B → α)
    (hq : ∀ e b b', carries e b b' → q b' = q b) : IsLocallyConstant q := by
  apply (IsLocallyConstant.iff_eventually_eq q).2
  intro b
  obtain ⟨W, hb, L, Φ, -, -, -, -, -, -, -, ht⟩ := h b
  exact mem_of_superset (W.isOpen.mem_nhds hb) fun b' hb' => hq (Φ ⟨b', hb'⟩ 1) b b' (ht ⟨b', hb'⟩)

/-- F l.393–398. A supported local section forces the ambient boundary stratum of
each framed centre to be locally constant in the configuration space. -/
theorem HasSupportedLinearSections.locallyConstant_interior {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)} {a : TauCeti.Manifold.Orientation J N (Fin 3)}
    (h : HasSupportedLinearSections n U o a) (i : Fin n) :
    IsLocallyConstant (fun b : LinearInputConfiguration n U o a =>
      J.IsInteriorPoint (b.val i).proj) :=
  locallyConstant_of_supported h _ fun e b b' hb =>
    propext ((hb i).choose ▸ ((e.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).symm)

/-- F l.393–398. An ambient transport of parametrized closed balls preserves the
ambient boundary stratum of every point of every labelled ball. -/
theorem HasSupportedBallSections.locallyConstant_interior {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : TauCeti.Manifold.Orientation (𝓡∂ 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)} (h : HasSupportedBallSections n U o a)
    (i : Fin n) (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLocallyConstant (fun b : PositiveInputConfiguration n U o a =>
      J.IsInteriorPoint (b.val i x)) :=
  locallyConstant_of_supported h _ fun e b b' hb =>
    propext (hb i x ▸ ((e.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).symm)

section HalfSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "H₃" => EuclideanHalfSpace 3
private abbrev modelFrame : (Fin 3 → ℝ) ≃L[ℝ] V₃ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

private def halfOrientation (o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)) :
    TauCeti.Manifold.Orientation (𝓡∂ 3) H₃ (Fin 3) :=
  TauCeti.Manifold.Orientation.model
    (_root_.Orientation.map (Fin 3) modelFrame.toLinearEquiv o) (by simp)

private def halfCentre (o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)) (x : H₃) :
    LinearInputConfiguration 1 (⊤ : TopologicalSpace.Opens H₃) o (halfOrientation o) := by
  refine ⟨fun _ => FrameBundle.mk x modelFrame, fun _ => ⟨trivial, ?_⟩,
    fun i j _ => Subsingleton.elim i j⟩
  have h : (FrameBundle.mk x modelFrame :
      FrameBundle ℝ 3 V₃ (TangentSpace (𝓡∂ 3) (M := H₃))).frameEquiv = modelFrame :=
    ContinuousLinearEquiv.ext (funext fun v => FrameBundle.frameEquiv_apply _ v)
  simp only [h, halfOrientation, Manifold.Orientation.orientationAt_model]
  rfl

private theorem continuous_halfCentre (o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)) :
    Continuous (halfCentre o) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun _ => Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  have ht (y : H₃) : (trivializationAt V₃ (TangentSpace (𝓡∂ 3)) x).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ V₃ := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by trivial)]
    exact tangentBundleCore_coordChange_model_space _ _ _
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.symmL_trivialization, ht]
  exact continuousAt_const

/-- Allowing a centre on the ambient boundary makes the unrestricted local-section
assertion false already in arity one in the standard half-space. F l.378–398 keeps the
input configurations in the interior chambers. -/
theorem exists_halfSpace_not_hasSupportedLinearSections
    (o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)) :
    ∃ a : TauCeti.Manifold.Orientation (𝓡∂ 3) H₃ (Fin 3), ¬ HasSupportedLinearSections 1 ⊤ o a := by
  refine ⟨halfOrientation o, fun h => ?_⟩
  have hc := (h.locallyConstant_interior 0).comp_continuous (continuous_halfCentre o)
  obtain ⟨y, hy⟩ := ((𝓡∂ 3).dense_interior_of_finiteDimensional (M := H₃)).nonempty
  have hz : (𝓡∂ 3).IsInteriorPoint (0 : H₃) :=
    (hc.apply_eq_of_preconnectedSpace 0 y).mpr hy
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at hz
  exact lt_irrefl (0 : ℝ) hz

end HalfSpace

end ExoticS4.Annular

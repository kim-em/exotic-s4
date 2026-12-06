/-
Circle parametrizations of the actual spherical carrier (F l.582–586, 590–591).
-/
module

public import ExoticS4.Lib.Movie.LinkOrientation
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.OneDimensional
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Actual connected components of a framed spherical link

Each component carries the open-submanifold atlas inherited from the original
regular-level atlas. The framing/radius kernel orientation is constructed in
`LinkOrientation`; TauCeti's oriented one-manifold theorem then supplies circle
parametrizations without an orientation hypothesis.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

/-- One actual connected component, as an open subset of the original carrier.
The representative lies on this component; no surrogate polygon is introduced. -/
def linkComponent (L : FramedLink) (x : linkSupport L) :
    TopologicalSpace.Opens (linkSupport L) :=
  ⟨connectedComponent x, isOpen_connectedComponent⟩

/-- Each original component is compact in its original subspace topology. -/
instance compactSpace_linkComponent (L : FramedLink) (x : linkSupport L) :
    CompactSpace (linkComponent L x) :=
  isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact

/-- Each original component is connected and nonempty. -/
instance connectedSpace_linkComponent (L : FramedLink) (x : linkSupport L) :
    ConnectedSpace (linkComponent L x) :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

/-- The component inherits the smooth atlas of the actual spherical carrier. -/
@[instance_reducible]
def linkComponentChartedSpace (L : FramedLink) (x : linkSupport L) :
    ChartedSpace (Fin 1 → ℝ) (linkComponent L x) :=
  letI := framedLinkChartedSpace L
  inferInstance

/-- The actual component is a smooth boundaryless one-manifold for this inherited atlas. -/
theorem isManifold_linkComponent (L : FramedLink) (x : linkSupport L) :
    letI := linkComponentChartedSpace L x
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkComponent L x) := by
  exact (letI := framedLinkChartedSpace L
    letI := isManifold_framedLink L
    inferInstance)

/-- The actual ambient inclusion of this original component. -/
def linkComponentInclusion (L : FramedLink) (x : linkSupport L)
    (y : linkComponent L x) : E4 := (y : linkSupport L)

/-- No component atlas changes the original embedding into four-space. -/
theorem isSmoothEmbedding_linkComponent (L : FramedLink) (x : linkSupport L) :
    letI := linkComponentChartedSpace L x
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞ (linkComponentInclusion L x) := by
  exact (letI := framedLinkChartedSpace L
    letI := isManifold_framedLink L
    (isSmoothEmbedding_framedLink L).comp_subtypeVal (linkComponent L x))

/-- F l.582–586: TauCeti supplies an oriented circle parametrization of this
actual component once a manifold orientation on it is provided. The existence
of that orientation is constructed below from `linkOrientation`. -/
theorem exists_circleParametrization_of_orientation (L : FramedLink) (x : linkSupport L)
    (o : letI := linkComponentChartedSpace L x
      TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ) (linkComponent L x) (Fin 1)) :
    letI := linkComponentChartedSpace L x
    letI := isManifold_linkComponent L x
    ∃ e : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ (linkComponent L x),
      e 1 = ⟨x, mem_connectedComponent⟩ ∧
        ∀ z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt circleOrientation o e z := by
  exact (letI := linkComponentChartedSpace L x
    letI := isManifold_linkComponent L x
    exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt o
      ⟨x, mem_connectedComponent⟩)

/-- The orientation on an original component is pulled back along its open inclusion. -/
def linkComponentOrientation (L : FramedLink) (x : linkSupport L) :
    letI := linkComponentChartedSpace L x
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ) (linkComponent L x) (Fin 1) :=
  letI := framedLinkChartedSpace L
  letI := isManifold_framedLink L
  letI := linkComponentChartedSpace L x
  letI := isManifold_linkComponent L x
  (linkOrientation L).pullback (contMDiff_subtypeVal :
    ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) 1
      (Subtype.val : linkComponent L x → linkSupport L))
    (fun y => (isLocalDiffeomorph_subtype_val (n := 1) y).isInvertible_mfderiv one_ne_zero)
    (by simp)

/-- F l.582–586: every actual component admits a positively oriented smooth circle
parametrization through its specified original point. The orientation is constructed
from the original framing/radius equation; none is supplied as a hypothesis. -/
theorem exists_circleParametrization (L : FramedLink) (x : linkSupport L) :
    letI := linkComponentChartedSpace L x
    letI := isManifold_linkComponent L x
    ∃ e : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ (linkComponent L x),
      e 1 = ⟨x, mem_connectedComponent⟩ ∧
        ∀ z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt circleOrientation
          (linkComponentOrientation L x) e z :=
  exists_circleParametrization_of_orientation L x (linkComponentOrientation L x)

end ExoticS4.Movie

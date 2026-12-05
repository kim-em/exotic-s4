/-
Closed smooth four-manifolds, bundled, and the standard four-sphere.
-/
module

public import Mathlib
public import TauCeti.Geometry.Manifold.Orientation.Basic

/-!
# Closed smooth four-manifolds

`ClosedSmooth4` bundles the hypotheses of Mathlib's formulation of the smooth Poincaré
conjecture (`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`), together with
compactness and connectedness. Orientations are those of
`TauCeti.Manifold.Orientation`.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff

/-- The model space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard four-sphere, as in Mathlib's `PoincareConjecture.lean`. -/
abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

/-- A closed (compact, connected, Hausdorff, without boundary) smooth four-manifold. -/
structure ClosedSmooth4 where
  /-- The underlying type. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace E4 carrier]
  [smooth : IsManifold (𝓡 4) ∞ carrier]

attribute [instance] ClosedSmooth4.top ClosedSmooth4.t2 ClosedSmooth4.compact
  ClosedSmooth4.connected ClosedSmooth4.charted ClosedSmooth4.smooth

instance : CoeSort ClosedSmooth4 Type := ⟨ClosedSmooth4.carrier⟩

namespace ClosedSmooth4

/-- An orientation of a closed smooth four-manifold. -/
abbrev Orientation (X : ClosedSmooth4) : Type :=
  TauCeti.Manifold.Orientation (𝓡 4) X.carrier (Fin 4)

/-- A diffeomorphism of closed smooth four-manifolds. -/
abbrev Diffeo (X Y : ClosedSmooth4) : Type := X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y.carrier

end ClosedSmooth4

/-- The standard four-sphere as a `ClosedSmooth4`. -/
noncomputable def standardS4 : ClosedSmooth4 where
  carrier := S4
  connected := by
    have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    exact Subtype.connectedSpace (isConnected_sphere h 0 zero_le_one)

end ExoticS4

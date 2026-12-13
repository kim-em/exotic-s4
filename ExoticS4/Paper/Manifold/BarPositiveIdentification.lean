import ExoticS4.Paper.Manifold.BarRelativeStabilization
import ExoticS4.Paper.Manifold.SmoothPlanarHandlebody
import TauCeti.Geometry.Manifold.Orientation.Preserving

/-! # Smooth identification with a positive handlebody

For X 1512–1522 the smooth planar handlebody can be compared with the
positive side of any supplied splitting. Smoothness is expressed by local
ambient diffeomorphisms, since `S.positive` has only its subspace topology.
This defines maps, not a new notion of handlebody or an existence assertion.
The unrounded face-prism exterior has no smooth structure supplied yet.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar

/-- The standard orientation of the ambient three-space of the planar
handlebody (X 1489–1496). -/
def PlanarHandlebody.ambientOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (Fin 3) :=
  TauCeti.Manifold.Orientation.model
    (((Complex.basisOneI.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).orientation) (by simp [Module.finrank_prod])

/-- An orientation-preserving smooth identification of the existing planar
genus-`g` handlebody with the positive side of a relative splitting.
Its boundary map is the restriction of its point map, not an unrelated
surface diffeomorphism (X 1512–1522). Local ambient extensions specify
smoothness up to the boundary in both directions. -/
structure PlanarPositiveDiffeomorph {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSplitting H g) where
  /-- The map of the whole handlebodies. -/
  toHomeomorph : PlanarHandlebody.Solid g ≃ₜ S.positive
  /-- Its smooth boundary restriction. -/
  boundary : (𝓡∂ 3).boundary (PlanarHandlebody.Solid g) ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯
    S.surface.carrier
  boundary_eq : ∀ x, (toHomeomorph x.val).val = S.surface.incl (boundary x)
  /-- Local smooth orientation-preserving ambient extensions. -/
  local_extension : ∀ x : PlanarHandlebody.Solid g,
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) H.carrier,
      x.val ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        PlanarHandlebody.ambientOrientation H.orientation e x.val ∧
      ∀ y : PlanarHandlebody.Solid g, y.val ∈ e.source →
        (toHomeomorph y).val = e y.val

/-- The actual induced homomorphism, including the basepoint path with
the convention `Cη(γ) = η · γ · η⁻¹` (X 1512–1522). -/
def PlanarPositiveDiffeomorph.basedMap {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSplitting H g} (F : PlanarPositiveDiffeomorph S)
    {v : PlanarHandlebody.Solid g} {w : S.positive} (η : Path w (F.toHomeomorph v)) :
    PathGroup (PlanarHandlebody.Solid g) v →* PathGroup S.positive w :=
  (PathGroup.conjPath η).toMonoidHom.comp
    (PathGroup.map ⟨F.toHomeomorph, F.toHomeomorph.continuous⟩ v)

/-- The point map into the actual bar, used for transported cuff paths
(X 1512–1522). -/
def PlanarPositiveDiffeomorph.placedMap {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSplitting H g} (F : PlanarPositiveDiffeomorph S) :
    C(PlanarHandlebody.Solid g, H.carrier) :=
  (ContinuousMap.subtypeVal S.positive).comp F.toHomeomorph.toContinuousMap

/-- The based ambient inclusion after the smooth identification
(X 1512–1522). -/
def PlanarPositiveDiffeomorph.basedAmbientMap {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSplitting H g} (F : PlanarPositiveDiffeomorph S)
    {v : PlanarHandlebody.Solid g} {w : S.positive}
    (δ : Path H.basepoint w.val) (η : Path w (F.toHomeomorph v)) :
    PathGroup (PlanarHandlebody.Solid g) v →* PathGroup H.carrier H.basepoint :=
  (PathGroup.conjPath δ).toMonoidHom.comp
    ((S.positiveInclusion w.property).comp (F.basedMap η))

end ExoticS4.KnotBar

module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Sphere

/-! # A two-sided tubular neighborhood of a parametrized surface circle -/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff
namespace ExoticS4.External.DiffTop

/-- Hirsch, *Differential Topology*, Chapter 4, §5, Theorem 5.2 (tubular
neighborhoods), applied in the open surface `U`. The orientations of the
curve and surface orient the normal line, hence trivialize it. The zero
section keeps the given parametrization (X l.1619–1624). -/
theorem exists_surfaceCircle_collar {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (_o : TauCeti.Manifold.Orientation (𝓡 2) S (Fin 2))
    (d : C(Circle, S)) (_he : IsEmbedding d) (_hs : ContMDiff (𝓡 1) (𝓡 2) ∞ d)
    (_hi : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z))
    (U : Set S) (_hU : IsOpen U) (_hd : range d ⊆ U) :
    ∃ c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (Circle × ℝ) S ∞,
      c.source = univ ∧ c.target ⊆ U ∧ ∀ z : Circle, c (z, 0) = d z := by
  sorry

end ExoticS4.External.DiffTop

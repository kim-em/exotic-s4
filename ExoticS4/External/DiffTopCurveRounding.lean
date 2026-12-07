module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Basic

/-! # Relative rounding of a four-corner curve in a smooth surface -/

public noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.External.DiffTop

/-- The open parameter interval of an edge of the curve (X l.1619–1624). -/
abbrev edgeInterior : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- Restrict a closed parametrized arc to its regular open part (X l.1619–1624). -/
def edgeInteriorMap {S : Type*} [TopologicalSpace S] (γ : C(I,S)) (t : edgeInterior) : S :=
  γ ⟨t.val,t.property.1.le,t.property.2.le⟩

/-- Surface-curve application of the graph smoothing construction in C. T. C. Wall,
*Differential Topology*, §2.6, immediately after Proposition 2.6.4 (p. 62).
Used at X l.1619–1624.
The embedded circle is covered by four arcs with regular smooth interiors. At each
vertex the curve is carried into the two coordinate axes by a local diffeomorphism.
In a sufficiently small disk its two incident arms occupy two distinct half axes.
Round adjacent half axes by a smooth graph over the diagonal, interpolating from
the absolute value and keeping the ends fixed. Opposite half axes already form a line.
The disks can be chosen inside the four supplied neighborhoods. The resulting compact
smooth circle admits a smooth regular parametrization in the original orientation
(Milnor, *Topology from the Differentiable Viewpoint*, Appendix, classification of
one-manifolds). Any orientation-preserving change of circle parameter is isotopic to
the identity. The exterior equality is therefore on images throughout the isotopy. -/
theorem exists_round_fourCornerCircle {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (c : C(Circle,S)) (hc : IsEmbedding c)
    (v : Bool × Bool → S) (hv : Function.Injective v) (hvertices : range v ⊆ range c)
    (γ : Bool × Bool → C(I,S)) (hemb : ∀ i, IsEmbedding (γ i))
    (hcover : range c = ⋃ i, range (γ i))
    (hends : ∀ i, γ i 0 ∈ range v ∧ γ i 1 ∈ range v)
    (hreg : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (edgeInteriorMap (γ i)))
    (himm : ∀ i t, Function.Injective (mfderiv 𝓘(ℝ) (𝓡 2) (edgeInteriorMap (γ i)) t))
    (hcross : ∀ i, ∃ f : S → Circle × Circle,
      IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ f (v i) ∧
      ∀ᶠ q in 𝓝[range c] (v i), (f q).1 = (f (v i)).1 ∨ (f q).2 = (f (v i)).2)
    (U : Bool × Bool → Opens S) (hU : ∀ i, v i ∈ U i)
    (hdisj : Pairwise fun i j => Disjoint (U i : Set S) (U j)) :
    ∃ d : C(Circle,S), IsEmbedding d ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z)) ∧
      ∃ H : c.Homotopy d, ∀ t : I, IsEmbedding (fun z => H (t,z)) ∧
        range (fun z => H (t,z)) \ (⋃ i, (U i : Set S)) = range c \ (⋃ i, (U i : Set S)) := by
  sorry

end ExoticS4.External.DiffTop

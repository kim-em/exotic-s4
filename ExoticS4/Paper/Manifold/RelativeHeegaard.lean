module

public import ExoticS4.Paper.Manifold.BarHeegaard
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-! # Relative Heegaard splittings before attaching the boundary handle

The compact smooth manifold with boundary is the knot exterior, rather than the
whole bar (X l.1445–1451, 3421–3425). The boundary genus is a parameter, so that
the negative complete disk system has `g - b` disks for boundary genus `b`.
-/

@[expose] public section

open Set Topology Metric TauCeti
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

variable (M : Type) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A closed oriented genus-`g` surface embedded in the intrinsic interior of
the compact three-manifold (X l.1445–1448). -/
structure RelativeHeegaardSurface (g : ℕ) where
  /-- The underlying closed surface. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  /-- An orientation of the splitting surface. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) carrier (Fin 2)
  euler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ carrier
    (2 - 2 * (g : ℤ))
  /-- The actual inclusion into the compact three-manifold. -/
  incl : C(carrier, M)
  embedding : IsEmbedding incl
  incl_smooth : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ incl
  incl_immersive : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) incl p)
  range_interior : range incl ⊆ (𝓡∂ 3).interior M

attribute [instance] RelativeHeegaardSurface.top RelativeHeegaardSurface.t2
  RelativeHeegaardSurface.compact RelativeHeegaardSurface.connected
  RelativeHeegaardSurface.charted RelativeHeegaardSurface.smooth

variable {M}

/-- Smooth co-core disks with pairwise disjoint product neighborhoods on one
side of the exterior splitting (X l.1445–1451). -/
structure RelativeHeegaardDiskSystem {g : ℕ} (S : RelativeHeegaardSurface M g)
    (side : Set M) (n : ℕ) where
  /-- Product neighborhoods extending each closed co-core thickening. -/
  disk : Fin n → OpenPartialHomeomorph (ℂ × ℝ) M
  source_contains : ∀ i, closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ (disk i).source
  disk_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) ∞ (disk i) (disk i).source
  disk_symm_smooth : ∀ i,
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) ∞ (disk i).symm (disk i).target
  disk_subset : ∀ i, disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ side
  disk_disjoint : Pairwise fun i j ↦ Disjoint
    (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (disk j '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
  meets_surface : ∀ i,
    (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ range S.incl =
      disk i '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
  nonseparating : ∀ i,
    IsConnected (S.incl ⁻¹' (disk i '' (sphere (0 : ℂ) 1 ×ˢ {0})))ᶜ

/-- Cutting the thickened disks retains their two end disks (X l.1445–1451). -/
noncomputable def RelativeHeegaardDiskSystem.cutSide {g n : ℕ} {S : RelativeHeegaardSurface M g}
    {side : Set M} (D : RelativeHeegaardDiskSystem S side n) : Set M :=
  side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)

variable (M)

/-- A relative Heegaard splitting with the entire intrinsic boundary on the
negative side. Frontiers are relative to `M`, so the intrinsic boundary is not
part of the negative side's frontier in `M` (X l.1445–1448, 3421–3425). -/
structure RelativeHeegaardSplitting (b g : ℕ) where
  /-- The common boundary of the two sides in the intrinsic interior. -/
  surface : RelativeHeegaardSurface M g
  /-- The positive genus-`g` handlebody. -/
  positive : Set M
  /-- The negative compression body containing the entire original boundary. -/
  negative : Set M
  positive_closed : IsClosed positive
  negative_closed : IsClosed negative
  covers : positive ∪ negative = univ
  meets : positive ∩ negative = range surface.incl
  boundary_negative : (𝓡∂ 3).boundary M ⊆ negative
  positive_frontier : frontier positive = range surface.incl
  negative_frontier : frontier negative = range surface.incl
  /-- The complete system of `g` positive co-cores. -/
  positiveDisks : RelativeHeegaardDiskSystem surface positive g
  /-- The complete system of `g - b` negative co-cores. -/
  negativeDisks : RelativeHeegaardDiskSystem surface negative (g - b)
  /-- Complete positive compression gives a three-ball. -/
  positiveComplete : positiveDisks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Complete negative compression gives the original boundary times an interval. -/
  negativeComplete : negativeDisks.cutSide ≃ₜ ((𝓡∂ 3).boundary M × I)
  negative_boundary : ∀ p : negativeDisks.cutSide,
    p.val ∈ (𝓡∂ 3).boundary M ↔ (negativeComplete p).2 = 0

variable {M}

/-- The positive handlebody misses the original boundary of the exterior
(X l.1445–1451). This follows from the common splitting surface lying in
the intrinsic interior and the full boundary lying on the negative side. -/
theorem RelativeHeegaardSplitting.positive_disjoint_boundary {b g : ℕ}
    (S : RelativeHeegaardSplitting M b g) :
    Disjoint S.positive ((𝓡∂ 3).boundary M) := by
  exact disjoint_left.mpr fun x hx hb ↦
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp hb
      (S.surface.range_interior (S.meets ▸ ⟨hx, S.boundary_negative hb⟩))

end ExoticS4.KnotBar

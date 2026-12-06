/-
Relative Heegaard splittings and embedded pants on a marked bar, X l.1445–1503.
-/
module

public import ExoticS4.Paper.Manifold.KnotBarPiece
/-!
# Heegaard markings of a bar factor

The compact piece of a collared factor carries the splitting, compressing disks and cuffs
used by Proposition 3.4 of X. The cuff classes retain their base paths for the comparison
with the bar group.
-/

@[expose] public section

open Set Topology Metric
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

/-- The compact factor cut off at the marked zero slice of the collar (X l.649–656). -/
def CollaredGenusTwoEnd.closedPiece (H : CollaredGenusTwoEnd) : Set H.carrier :=
  (H.collar '' {p : H.boundary.carrier × ℝ | 0 < p.2})ᶜ

/-- A closed oriented genus-`g` surface smoothly embedded in the interior of the compact bar
factor. The Euler characteristic is that of the actual singular chain complex (X l.1456–1461). -/
structure BarHeegaardSurface (H : CollaredGenusTwoEnd) (g : ℕ) where
  /-- The underlying splitting surface. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  /-- An orientation of the splitting surface. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) carrier (Fin 2)
  euler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ carrier (2 - 2 * (g : ℤ))
  /-- The embedding into the bar factor. -/
  incl : C(carrier, H.carrier)
  embedding : IsEmbedding incl
  incl_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ incl
  incl_immersive : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) incl p)
  range_subset : range incl ⊆ interior H.closedPiece

attribute [instance] BarHeegaardSurface.top BarHeegaardSurface.t2 BarHeegaardSurface.compact
  BarHeegaardSurface.connected BarHeegaardSurface.charted BarHeegaardSurface.smooth

/-- A complete disk system on one side of a Heegaard surface (X l.1459–1461, 1477–1480).
A disk is the middle slice of an embedded thickening `D² × [-1,1]`. Its lateral annulus is on
the splitting surface. Cutting out the thickened disks leaves a ball on the positive side,
or a product with the boundary on the negative side. -/
structure BarDiskSystem {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSurface H g)
    (side : Set H.carrier) (n : ℕ) where
  /-- Product charts extending the closed disk thickenings. -/
  disk : Fin n → OpenPartialHomeomorph (ℂ × ℝ) H.carrier
  source_contains : ∀ i, (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ (disk i).source
  disk_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (disk i) (disk i).source
  disk_symm_smooth : ∀ i,
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (disk i).symm (disk i).target
  disk_subset : ∀ i, disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ side
  disk_disjoint : Pairwise fun i j ↦ Disjoint
    (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (disk j '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
  meets_surface : ∀ i, (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ range S.incl =
    disk i '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
  nonseparating : ∀ i, IsConnected (S.incl ⁻¹' (disk i '' (sphere (0 : ℂ) 1 ×ˢ {0})))ᶜ

/-- The cut-open side retains the two end disks of each thickening. -/
noncomputable def BarDiskSystem.cutSide {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} {side : Set H.carrier} {n : ℕ}
    (D : BarDiskSystem S side n) : Set H.carrier :=
  side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- A relative Heegaard splitting of `H` with all of its marked boundary on the negative side.
The embedded complete disk systems realize a handlebody and a compression body, respectively
(X l.1445–1461, 1477–1480). -/
structure BarHeegaardSplitting (H : CollaredGenusTwoEnd) (g : ℕ) where
  /-- The shared surface of the two compression bodies. -/
  surface : BarHeegaardSurface H g
  /-- The positive handlebody inside the bar factor. -/
  positive : Set H.carrier
  /-- The negative compression body inside the bar factor. -/
  negative : Set H.carrier
  positive_closed : IsClosed positive
  negative_closed : IsClosed negative
  covers : positive ∪ negative = H.closedPiece
  meets : positive ∩ negative = range surface.incl
  boundary_negative : range H.boundaryMap ⊆ negative
  positive_frontier : frontier positive = range surface.incl
  negative_frontier : frontier negative = range surface.incl ∪ range H.boundaryMap
  /-- The complete disk system of the positive handlebody. -/
  positiveDisks : BarDiskSystem surface positive g
  /-- The complete disk system of the negative compression body. -/
  negativeDisks : BarDiskSystem surface negative (g - 2)
  /-- Cutting all positive disks leaves a three-ball. -/
  positive_complete : positiveDisks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Cutting all negative disks leaves a product on the marked boundary. -/
  negative_complete : negativeDisks.cutSide ≃ₜ (H.boundary.carrier × I)
  negative_boundary : ∀ p : negativeDisks.cutSide,
    p.val ∈ range H.boundaryMap ↔ (negative_complete p).2 = 0

/-- Actual cuffs and complementary smooth pants, with the indicated leg on the specified side of
the corresponding cuff collar (X l.1456–1464 and 1490–1496). -/
structure BarPantsDecomposition {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSurface H g) (legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)) where
  /-- The parametrized central circles of the cuff collars. -/
  cuff : Fin (3 * g - 3) → C(Circle, S.carrier)
  /-- Disjoint smooth annular neighborhoods of the cuffs. -/
  cuffCollar : Fin (3 * g - 3) → OpenPartialHomeomorph (Circle × ℝ) S.carrier
  collar_source : ∀ e, (cuffCollar e).source = univ
  collar_zero : ∀ e u, cuffCollar e (u, 0) = cuff e u
  collar_smooth : ∀ e, ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
    (cuffCollar e) (cuffCollar e).source
  collar_symm_smooth : ∀ e, ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (cuffCollar e).symm (cuffCollar e).target
  collars_disjoint : Pairwise fun e f ↦ Disjoint (cuffCollar e).target (cuffCollar f).target
  /-- The parametrizations of the complementary open pants. -/
  chart : Fin (2 * g - 2) → OpenPartialHomeomorph S.carrier ℂ
  chart_target : ∀ P, (chart P).target = PantsShear.pants
  chart_smooth : ∀ P, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chart P) (chart P).source
  chart_symm_smooth : ∀ P, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chart P).symm (chart P).target
  charts_disjoint : Pairwise fun P Q ↦ Disjoint (chart P).source (chart Q).source
  complement_eq : (⋃ P, (chart P).source) = (⋃ e, range (cuff e))ᶜ
  /-- The positive or negative side of the collar used by each leg. -/
  side : Fin (2 * g - 2) → Fin 3 → Bool
  /-- Whether the leg parameter runs opposite to the cuff parameter. -/
  reversed : Fin (2 * g - 2) → Fin 3 → Bool
  leg_collar : ∀ P r t, (chart P).symm (PantsShear.legLoop r t) =
    cuffCollar (legs P r)
      ((if reversed P r then Circle.expLoop.symm t else Circle.expLoop t),
        (if side P r then 1 else -1 : ℝ))
  both_sides : ∀ e b, ∃! p : Fin (2 * g - 2) × Fin 3, legs p.1 p.2 = e ∧ side p.1 p.2 = b
  /-- A basing path from the bar basepoint to each embedded cuff. -/
  tail : ∀ e, Path H.basepoint (S.incl (cuff e 1))

/-- Read the actual loop with its tail in the bar's path-order fundamental group. -/
noncomputable def BarPantsDecomposition.cuffClass {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : BarPantsDecomposition S legs) (e : Fin (3 * g - 3)) : PathGroup H.carrier H.basepoint :=
  let loop := (Circle.expLoop.map (D.cuff e).continuous).map S.incl.continuous
  pathClass (((D.tail e).trans loop).trans (D.tail e).symm)

end ExoticS4.KnotBar

import ExoticS4.Paper.Manifold.BarHeegaardFreeGroup
import ExoticS4.Paper.Manifold.KnotBarPantsRefinement

/-! # Stabilization to an admissible knot-bar genus

Combine relative stabilization with the arbitrary-genus triangulations of
X 1500–1504. The target is `max 27 (h + 7)`. The complete positive disk
system supplies the initial free basis by van Kampen. Any already placed
framed ribbons are preserved. Planar-graph pants and surgery ribbons still
require a geometric construction.
-/

open Set Metric

namespace ExoticS4.KnotBar

/-- The empty family permits stabilization before any surgery ribbon has
been placed (X 1502–1504). -/
def BarSurfaceRibbons.empty {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSurface H g) :
    BarSurfaceRibbons S 0 where
  annulus := Fin.elim0
  source_contains := fun a => Fin.elim0 a
  smooth := fun a => Fin.elim0 a
  symm_smooth := fun a => Fin.elim0 a
  disjoint := fun {a} => Fin.elim0 a

/-- Stabilize a supplied based positive handlebody to the smallest genus of
the pants family admitting seven reserved new generators (X 1500–1504,
1513–1522). All geometric and based comparisons are retained in the result;
this does not identify its positive handlebody with a planar-graph exterior. -/
theorem exists_targetKnotBarStabilization {H : CollaredGenusTwoEnd} {g r : ℕ}
    (S : BarHeegaardSplitting H g) (v : H.carrier) (hv : v ∈ S.positive)
    (basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩)
    (R : BarSurfaceRibbons S.surface r) :
    ∃ n k : ℕ, Pants.genus n = max 27 (g + 7) ∧ g + k = max 27 (g + 7) ∧
      Fintype.card Satellite.BarGenerator ≤ k ∧
      Nonempty (BarRelativeStabilization S v hv basis R k) := by
  obtain ⟨n, k, hn, hk, hseven⟩ :=
    (Pants.stabilization_genus_iff g (max 27 (g + 7))).mpr le_rfl
  exact ⟨n, k, hn, hk, hseven,
    External.DiffTop.exists_barRelativeStabilization S v hv basis R k⟩

/-- Choose initial splittings and actual positive points on both marked knot
bars using relative Heegaard existence. Given their positive free bases and
already placed ribbons, relative stabilization reaches the parameterized
pants genera with at least seven new handles (X 1500–1504, 1513–1522).
The quantification over bases is conditional: it is not basis existence. -/
theorem exists_initialKnotBarSplittings_with_stabilizations {B : BarGroups}
    (bar : (i : Fin 2) → MarkedBarSpace B i.castSucc) :
    ∃ g : Fin 2 → ℕ, ∃ s : (i : Fin 2) → BarHeegaardSplitting (bar i).space (g i),
      ∃ v : (i : Fin 2) → (s i).positive,
        (∀ i, 2 ≤ g i) ∧ ∀ (i : Fin 2) (r : ℕ)
          (basis : FreeGroup (Fin (g i)) ≃* PathGroup (s i).positive (v i))
          (R : BarSurfaceRibbons (s i).surface r),
          ∃ n k : ℕ, Pants.genus n = max 27 (g i + 7) ∧ g i + k = max 27 (g i + 7) ∧
            Fintype.card Satellite.BarGenerator ≤ k ∧
            Nonempty (BarRelativeStabilization (s i) (v i).val (v i).property basis R k) := by
  obtain ⟨g, s, hs⟩ := exists_initialKnotBarSplittings bar
  exact ⟨g, s, fun i => (s i).positivePoint, fun i => (hs i).1,
    fun i _ basis R => exists_targetKnotBarStabilization (s i)
      (s i).positivePoint.val (s i).positivePoint.property basis R⟩

/-- Every initial splitting has a dual free basis and hence admits the target
stabilization, without a supplied basis hypothesis (X 1477–1480, 1500–1504).
The only admission used here is relative stabilization itself. -/
theorem exists_targetKnotBarStabilization_with_dualBasis
    {H : CollaredGenusTwoEnd} {g r : ℕ} (S : BarHeegaardSplitting H g)
    (R : BarSurfaceRibbons S.surface r) :
    ∃ basis : FreeGroup (Fin g) ≃* PathGroup S.positive S.positivePoint,
      (∀ i, basis (FreeGroup.of i) = S.positiveDualLoop i) ∧
      ∃ n k : ℕ, Pants.genus n = max 27 (g + 7) ∧ g + k = max 27 (g + 7) ∧
        Fintype.card Satellite.BarGenerator ≤ k ∧
        Nonempty (BarRelativeStabilization S S.positivePoint.val
          S.positivePoint.property basis R k) := by
  obtain ⟨basis, hb⟩ := S.exists_positiveFreeBasis_dual
  exact ⟨basis, hb, exists_targetKnotBarStabilization S S.positivePoint.val
    S.positivePoint.property basis R⟩

/-- Choose actual initial splittings and their proved dual free bases on
both marked knot bars. Relative stabilization then reaches the required
pants genus with at least seven new generators for any already placed
ribbons (X 1477–1480, 1500–1504, 1513–1522). -/
theorem exists_initialKnotBarSplittings_with_free_stabilizations {B : BarGroups}
    (bar : (i : Fin 2) → MarkedBarSpace B i.castSucc) :
    ∃ g : Fin 2 → ℕ, ∃ s : (i : Fin 2) → BarHeegaardSplitting (bar i).space (g i),
      ∃ basis : (i : Fin 2) → FreeGroup (Fin (g i)) ≃*
        PathGroup (s i).positive (s i).positivePoint,
        (∀ i, 2 ≤ g i) ∧ (∀ i j, basis i (FreeGroup.of j) = (s i).positiveDualLoop j) ∧
        ∀ (i : Fin 2) (r : ℕ) (R : BarSurfaceRibbons (s i).surface r),
          ∃ n k : ℕ, Pants.genus n = max 27 (g i + 7) ∧ g i + k = max 27 (g i + 7) ∧
            Fintype.card Satellite.BarGenerator ≤ k ∧
            Nonempty (BarRelativeStabilization (s i) (s i).positivePoint.val
              (s i).positivePoint.property (basis i) R k) := by
  obtain ⟨g, s, hs⟩ := exists_initialKnotBarSplittings bar
  choose basis hb using fun i => (s i).exists_positiveFreeBasis_dual
  exact ⟨g, s, basis, fun i => (hs i).1, hb, fun i _ R =>
    exists_targetKnotBarStabilization (s i) (s i).positivePoint.val
      (s i).positivePoint.property (basis i) R⟩

/-- The initial splitting reaches an actual member of the pants genus
family without a basis or ribbon hypothesis (X 1500–1504). Constructing
smooth planar-graph meridian pants on this surface is the next step. -/
theorem exists_targetKnotBarSplitting {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSplitting H g) :
    ∃ n : ℕ, Pants.genus n = max 27 (g + 7) ∧
      Nonempty (BarHeegaardSplitting H (Pants.genus n)) := by
  obtain ⟨basis, _, n, k, hn, hk, _, ⟨T⟩⟩ :=
    exists_targetKnotBarStabilization_with_dualBasis S (BarSurfaceRibbons.empty S.surface)
  exact ⟨n, hn, ⟨(hk.trans hn.symm) ▸ T.splitting (Fin.last k)⟩⟩

end ExoticS4.KnotBar

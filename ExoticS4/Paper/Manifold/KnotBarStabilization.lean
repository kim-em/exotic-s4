import ExoticS4.Paper.Manifold.KnotBarInitialSplitting
import ExoticS4.Paper.Manifold.KnotBarPantsRefinement

/-! # Stabilization to an admissible knot-bar genus

Combine relative stabilization with the arbitrary-genus triangulations of
X 1500–1504. The target is `max 27 (h + 7)`. An initial positive free basis
and any already placed framed ribbons are supplied explicitly. This module
does not construct that initial basis, planar-graph pants or surgery ribbons.
-/

open Set Metric

namespace ExoticS4.KnotBar

/-- An actual point of the positive handlebody, obtained from its complete
compression to a ball (X 1477–1480). No choice of free basis is made. -/
noncomputable def BarHeegaardSplitting.positivePoint
    {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSplitting H g) : S.positive :=
  let p := S.positiveComplete.symm ⟨0, mem_closedBall_self zero_le_one⟩
  ⟨p.val, p.property.1⟩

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

end ExoticS4.KnotBar

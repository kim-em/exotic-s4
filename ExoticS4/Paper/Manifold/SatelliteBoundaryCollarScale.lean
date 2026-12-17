import ExoticS4.Paper.Manifold.SatelliteAnnulusCollar
import Mathlib.Topology.Algebra.GroupWithZero

/-! # Scaling the physical collar of the satellite exterior

Positive rescaling of the inward normal coordinate leaves every point of
the original boundary fixed (X l.1445–1451, 3421–3425). The scale is a
positive unit of the nonnegative reals, so it introduces no new existence
hypothesis.
-/

open Set Topology Filter
open scoped NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

variable (p : ℕ) (hp : Odd p) (δ : ℝ≥0ˣ)

/-- The physical exterior collar with its normal coordinate multiplied
by a positive scale (X l.1445–1451). -/
@[irreducible] def scaledKnotBoundaryCollar : C((Circle × Circle) × ℝ≥0, Exterior p hp) :=
  (knotBoundaryCollar p hp).comp
    ((Homeomorph.refl (Circle × Circle)).prodCongr
      (Homeomorph.mulLeft₀ (δ : ℝ≥0) δ.ne_zero)).toContinuousMap

/-- Positive normal scaling preserves the open embedding of the entire
physical collar (X l.1445–1451). -/
theorem scaledKnotBoundaryCollar_isOpenEmbedding :
    IsOpenEmbedding (scaledKnotBoundaryCollar p hp δ) := by
  simpa only [scaledKnotBoundaryCollar, ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap]
    using (knotBoundaryCollar_isOpenEmbedding p hp).comp
    ((Homeomorph.refl (Circle × Circle)).prodCongr
      (Homeomorph.mulLeft₀ (δ : ℝ≥0) δ.ne_zero)).isOpenEmbedding

/-- The scaled collar has the same original boundary parametrization,
pointwise at depth zero (X l.1445–1451). -/
@[simp] theorem scaledKnotBoundaryCollar_zero (q : Circle × Circle) :
    scaledKnotBoundaryCollar p hp δ (q, 0) = knotBoundary p hp q := by
  simpa [scaledKnotBoundaryCollar] using knotBoundaryCollar_zero p hp q

/-- Every neighborhood of the boundary contains a full scaled collar of
closed normalized depth two (X l.1445–1451, 3421–3425). -/
theorem exists_scaledKnotBoundaryCollar_subset {U : Set (Exterior p hp)}
    (hU : IsOpen U) (hb : range (knotBoundary p hp) ⊆ U) :
    ∃ δ : ℝ≥0ˣ, ∀ (q : Circle × Circle) (t : ℝ≥0), t ≤ 2 →
      scaledKnotBoundaryCollar p hp δ (q, t) ∈ U := by
  obtain ⟨u, v, _, hv, hu, hzero, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (Circle × Circle)))
    (isCompact_singleton (x := (0 : ℝ≥0)))
    (hU.preimage (knotBoundaryCollar p hp).continuous)
    (fun q hq ↦ show knotBoundaryCollar p hp (q.1, q.2) ∈ U from by
      simpa only [mem_singleton_iff.mp hq.2, knotBoundaryCollar_zero] using
        hb (mem_range_self q.1))
  obtain ⟨ε, hε, hεv⟩ := NNReal.nhds_zero_basis.mem_iff.mp
    (hv.mem_nhds (hzero (mem_singleton _)))
  refine ⟨Units.mk0 (ε / 4) (ne_of_gt (by positivity)), fun q t ht ↦ ?_⟩
  simp only [scaledKnotBoundaryCollar, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    Units.val_mk0]
  refine huv ⟨hu (mem_univ q), hεv ?_⟩
  change (ε / 4) * t < ε
  nlinarith

end ExoticS4.KnotBar.Satellite.MarkedSatellite

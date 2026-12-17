import ExoticS4.Paper.Manifold.SatelliteBoundaryCollarScale
import TauCeti.Topology.Homotopy.Isotopy.Extend

/-! # Extending boundary isotopies through the physical exterior collar

A topological ambient isotopy of the boundary torus extends through a
small physical collar, fixing its complement. Smoothness is needed only
near the surface and co-core neighborhoods, which can be kept outside the
closed collar (X l.1445–1451, 3421–3425, 3532–3541).
-/

open Set Topology TauCeti
open scoped NNReal unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

/-- Time one at the original boundary, fading to time zero by collar
depth one (X l.1445–1451). -/
def boundaryIsotopyTime : C(ℝ≥0, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one (1 - (t : ℝ)),
    continuous_projIcc.comp (continuous_const.sub continuous_subtypeVal)⟩

/-- The boundary receives the final map of the isotopy (X l.1445–1451). -/
@[simp] theorem boundaryIsotopyTime_zero : boundaryIsotopyTime 0 = 1 := by
  simp [boundaryIsotopyTime, projIcc]

/-- No motion remains at depths at least one (X l.1445–1451). -/
theorem boundaryIsotopyTime_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    boundaryIsotopyTime t = 0 := by
  exact projIcc_of_le_left zero_le_one (sub_nonpos.mpr ht)

variable (p : ℕ) (hp : Odd p) (δ : ℝ≥0ˣ)

/-- The closed collar up to normalized depth one is compact. It will
contain the support of the boundary-isotopy extension (X l.1445–1451). -/
def closedBoundaryIsotopyCollar : Set (Exterior p hp) :=
  scaledKnotBoundaryCollar p hp δ '' (univ ×ˢ Iic (1 : ℝ≥0))

/-- Compactness of the boundary torus makes the closed collar compact
(X l.1445–1451). -/
theorem closedBoundaryIsotopyCollar_compact :
    IsCompact (closedBoundaryIsotopyCollar p hp δ) := by
  exact (isCompact_univ.prod (show IsCompact (Iic (1 : ℝ≥0)) from by
    simpa only [← Icc_bot, bot_eq_zero] using
      (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) 1)))).image
    (scaledKnotBoundaryCollar p hp δ).continuous

private def collarBoundaryIsotopy (Φ : AmbientIsotopy (Circle × Circle)) :
    AmbientIsotopy ((Circle × Circle) × ℝ≥0) where
  toFun z := (Φ.toContinuousMap (z.1 * boundaryIsotopyTime z.2.2, z.2.1), z.2.2)
  continuous_toFun := by fun_prop
  isHomeomorph_total' := by
    exact (show (I × ((Circle × Circle) × ℝ≥0)) ≃ₜ
      (I × ((Circle × Circle) × ℝ≥0)) from
      { toFun z := (z.1, Φ.toContinuousMap (z.1 * boundaryIsotopyTime z.2.2, z.2.1), z.2.2)
        invFun z := (z.1, Φ.symm.toContinuousMap (z.1 * boundaryIsotopyTime z.2.2, z.2.1), z.2.2)
        left_inv z := Prod.ext rfl (Prod.ext (Φ.symm_apply_apply_slice _ _) rfl)
        right_inv z := Prod.ext rfl (Prod.ext (Φ.apply_symm_apply_slice _ _) rfl)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }).isHomeomorph
  map_zero_left' z := by simp

private theorem collarBoundaryIsotopy_fixed (Φ : AmbientIsotopy (Circle × Circle))
    (s : I) (z : (Circle × Circle) × ℝ≥0) (hz : 1 ≤ z.2) :
    (collarBoundaryIsotopy Φ).toContinuousMap (s, z) = z := by
  simp [collarBoundaryIsotopy, boundaryIsotopyTime_of_one_le hz]

/-- Extend the entire boundary ambient isotopy through the physical
collar. Every time slice fixes all points outside its closed depth-one
part; the depth is unchanged throughout (X l.1445–1451, 3532–3541). -/
theorem exists_boundaryAmbientIsotopyExtension (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ Ψ : AmbientIsotopy (Exterior p hp),
      (∀ s q t, Ψ.toContinuousMap (s, scaledKnotBoundaryCollar p hp δ (q, t)) =
        scaledKnotBoundaryCollar p hp δ
          (Φ.toContinuousMap (s * boundaryIsotopyTime t, q), t)) ∧
      ∀ s x, x ∉ closedBoundaryIsotopyCollar p hp δ → Ψ.toContinuousMap (s, x) = x := by
  obtain ⟨Ψ, hΨ, hfix⟩ :=
    (scaledKnotBoundaryCollar_isOpenEmbedding p hp δ).exists_ambientIsotopy_extend
      (closedBoundaryIsotopyCollar_compact p hp δ).isClosed (image_subset_range _ _)
      (collarBoundaryIsotopy Φ) (fun s z hz ↦ collarBoundaryIsotopy_fixed Φ s z
        (le_of_not_ge fun ht ↦ hz ⟨z, ⟨mem_univ _, ht⟩, rfl⟩))
  exact ⟨Ψ, fun s q t ↦ hΨ s (q, t), hfix⟩

/-- Extend a topological boundary isotopy by the identity beyond closed
normalized depth one. The formula at every collar depth is explicit; no
smoothness of the boundary isotopy is required (X l.1445–1451). -/
theorem exists_boundaryIsotopyExtension (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ F : Exterior p hp ≃ₜ Exterior p hp,
      (∀ q t, F (scaledKnotBoundaryCollar p hp δ (q, t)) =
        scaledKnotBoundaryCollar p hp δ
          (Φ.toContinuousMap (boundaryIsotopyTime t, q), t)) ∧
      ∀ x ∉ closedBoundaryIsotopyCollar p hp δ, F x = x := by
  obtain ⟨Ψ, hΨ, hfix⟩ := exists_boundaryAmbientIsotopyExtension p hp δ Φ
  exact ⟨Ψ.finalHomeomorph, fun q t ↦ by
    simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, one_mul]
      using hΨ 1 q t, fun x hx ↦ by
    simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      using hfix 1 x hx⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite

import ExoticS4.Paper.Manifold.SatelliteHeegaardFootMatching
import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso
import TauCeti.Topology.Homotopy.Isotopy.Alexander
import TauCeti.Geometry.Manifold.InvarianceOfDomain

/-! # Shrinking the selected lower disks on the boundary torus

Preliminary supported disk motions for the boundary-handle construction
(X l.1445–1451). The selected products retain their original smooth upper
disks. A shrinking motion alone does not identify the lower disks with
the absorbed handle feet.
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

private theorem bounded_displacement (ρ : ℂ ≃ₜ ℂ) (R : ℝ)
    (hfix : ∀ x, R ≤ ‖x‖ → ρ x = x) :
    ∃ c : ℝ, ∀ x, ‖ρ x - x‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (ρ.continuous.sub continuous_id).continuousOn
  exact ⟨max c 0, fun x ↦ if hx : ‖x‖ ≤ R then
    (hc x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
    else (by simpa only [hfix x (le_of_not_ge hx), sub_self, norm_zero]
      using (le_max_right c 0))⟩

private theorem alexander_fixed (ρ : ℂ ≃ₜ ℂ) (c R : ℝ)
    (hc : ∀ x, ‖ρ x - x‖ ≤ c) (hR : 0 ≤ R)
    (hfix : ∀ x, R ≤ ‖x‖ → ρ x = x) (t : I) {x : ℂ} (hx : R ≤ ‖x‖) :
    (ρ.alexanderIsotopy c hc).toContinuousMap (t, x) = x := by
  by_cases ht : t = 0
  · simpa only [ht] using (ρ.alexanderIsotopy c hc).map_zero_left x
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
      (fun he ↦ ht (Subtype.ext he.symm))
    rw [ρ.alexanderIsotopy_apply_of_ne_zero c hc ht, hfix,
      smul_inv_smul₀ htpos.ne']
    simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
      inv_mul_eq_div] using (le_div_iff₀ htpos).mpr
        ((mul_le_mul_of_nonneg_left t.property.2 hR).trans (by simpa using hx))

/-- Shrink an entire compact subset of a Euclidean open subset of the torus
into a prescribed neighborhood of the coordinate origin, by an ambient
isotopy supported in that open subset (X l.1445–1451). -/
theorem exists_torusDiskShrink {θ : ℂ → Circle × Circle}
    (hθ : IsOpenEmbedding θ) {C U : Set (Circle × Circle)}
    (hC : IsCompact C) (hCθ : C ⊆ range θ) (hU : IsOpen U) (h0 : θ 0 ∈ U) :
    ∃ Φ : AmbientIsotopy (Circle × Circle), ∃ K : Set (Circle × Circle),
      IsCompact K ∧ K ⊆ range θ ∧ Φ.final '' C ⊆ U ∧
      ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  obtain ⟨r, hr, hCr⟩ :=
    ((hθ.isInducing.isCompact_preimage_iff hCθ).mpr hC).isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp
    (hθ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds h0))
  obtain ⟨ρ, hfix, hρ⟩ := exists_homeomorph_mapsTo_closedBall (E := ℂ) (r := r)
    (half_pos hδ)
  obtain ⟨c, hc⟩ := bounded_displacement ρ (2 * r) hfix
  have hK : IsCompact (θ '' closedBall 0 (2 * r)) :=
    (isCompact_closedBall _ _).image hθ.continuous
  obtain ⟨Φ, hΦ, hΦfix⟩ := hθ.exists_ambientIsotopy_extend hK.isClosed
    (image_subset_range _ _) (ρ.alexanderIsotopy c hc)
    (fun t x hx ↦ alexander_fixed ρ c (2 * r) hc (by positivity) hfix t
      (le_of_not_ge fun hn ↦ hx ⟨x, mem_closedBall_zero_iff.mpr hn, rfl⟩))
  refine ⟨Φ, θ '' closedBall 0 (2 * r), hK, image_subset_range _ _, ?_, hΦfix⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, rfl⟩ := hCθ hy
  rw [AmbientIsotopy.final_apply, hΦ, ← AmbientIsotopy.final_apply,
    Homeomorph.alexanderIsotopy_final]
  exact hδU ((closedBall_subset_ball (half_lt_self hδ))
    (hρ (mem_closedBall_zero_iff.mpr (hCr z hy))))

/-- Two complete disks with disjoint Euclidean open neighborhoods can be
shrunk independently by one torus ambient isotopy. Both neighborhoods
contain their entire supports (X l.1445–1451). -/
theorem exists_torusTwoDiskShrink {θ₀ θ₁ : ℂ → Circle × Circle}
    (hθ₀ : IsOpenEmbedding θ₀) (hθ₁ : IsOpenEmbedding θ₁)
    (hdis : Disjoint (range θ₀) (range θ₁))
    {C₀ C₁ U₀ U₁ : Set (Circle × Circle)}
    (hC₀ : IsCompact C₀) (hC₁ : IsCompact C₁)
    (hCθ₀ : C₀ ⊆ range θ₀) (hCθ₁ : C₁ ⊆ range θ₁)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (h₀ : θ₀ 0 ∈ U₀) (h₁ : θ₁ 0 ∈ U₁) :
    ∃ Φ : AmbientIsotopy (Circle × Circle),
      Φ.final '' C₀ ⊆ U₀ ∧ Φ.final '' C₁ ⊆ U₁ ∧
      ∀ t x, x ∉ range θ₀ ∪ range θ₁ → Φ.toContinuousMap (t, x) = x :=
  let ⟨Φ₀, K₀, _, hK₀, hmove₀, hfix₀⟩ := exists_torusDiskShrink hθ₀ hC₀ hCθ₀
    (hU₀.inter hθ₀.isOpen_range) ⟨h₀, mem_range_self 0⟩
  let ⟨Φ₁, K₁, _, hK₁, hmove₁, hfix₁⟩ := exists_torusDiskShrink hθ₁ hC₁ hCθ₁
    hU₁ h₁
  have hfix₀' : ∀ t x, x ∉ range θ₀ → Φ₀.toContinuousMap (t, x) = x :=
    fun t x hx ↦ hfix₀ t x (fun h ↦ hx (hK₀ h))
  have hfix₁' : ∀ t x, x ∉ range θ₁ → Φ₁.toContinuousMap (t, x) = x :=
    fun t x hx ↦ hfix₁ t x (fun h ↦ hx (hK₁ h))
  ⟨Φ₀.trans Φ₁,
    fun _ ⟨x, hx, he⟩ ↦ he ▸
      have hm := hmove₀ (mem_image_of_mem Φ₀.final hx)
      have hf : Φ₁.final (Φ₀.final x) = Φ₀.final x :=
        hfix₁' 1 _ (fun h ↦ disjoint_left.mp hdis hm.2 h)
      (show (Φ₀.trans Φ₁).final x ∈ U₀ from by
        simpa only [AmbientIsotopy.final_trans, hf] using hm.1),
    fun _ ⟨x, hx, he⟩ ↦ he ▸
      have hf : Φ₀.final x = x :=
        hfix₀' 1 x (fun h ↦ disjoint_left.mp hdis h (hCθ₁ hx))
      (show (Φ₀.trans Φ₁).final x ∈ U₁ from by
        simpa only [AmbientIsotopy.final_trans, hf] using
          hmove₁ (mem_image_of_mem Φ₁.final hx)),
    fun t x hx ↦ (AmbientIsotopy.trans_apply Φ₀ Φ₁ (t, x)).trans
      ((congrArg (fun y ↦ Φ₁.toContinuousMap (t, y))
        (hfix₀' t x (fun h ↦ hx (Or.inl h)))).trans
          (hfix₁' t x (fun h ↦ hx (Or.inr h))))⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

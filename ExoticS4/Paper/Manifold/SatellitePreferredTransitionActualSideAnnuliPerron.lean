import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusPlanar
import TauCeti.Geometry.Manifold.Instances.Cylinder

/-!
# Perron barriers for the actual side annuli

The annuli between the actual outer levels and the selected horizontal latitudes
give bounded planar domains with a barrier at every boundary point
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Manifold Metric Set TauCeti Topology
open scoped unitInterval ContDiff Manifold Pointwise

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder

private theorem isConnected_image_interior_sideAnnulus {K : Set Cylinder}
    (F : (Circle × I) ≃ₜ K) {p : Cylinder → ℂ} (hp : Continuous p) :
    IsConnected (p '' interior K) := by
  let g (z : Circle × I) := p (F z).val
  have hg : Continuous g := hp.comp (continuous_subtypeVal.comp F.continuous)
  have himage : g '' (univ ×ˢ Ioo (0 : I) 1) = p '' interior K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(F z).val, (mem_interior_sideAnnulus_iff F z).2 hz.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      let z := F.symm ⟨x, interior_subset hx⟩
      have hz : (F z).val = x := congrArg Subtype.val (F.apply_symm_apply _)
      exact ⟨z, ⟨mem_univ _, (mem_interior_sideAnnulus_iff F z).1 (hz ▸ hx)⟩, congrArg p hz⟩
  rw [← himage]
  exact (isConnected_univ.prod (isConnected_Ioo (by norm_num))).image g hg.continuousOn

/-- Given radii `0 < R < L`, an open embedding `E` of the cuff buffer fixing the zero level, and
smooth embeddings of the two outer circles `±R`, exponential polar coordinates send the interiors
of the two actual side annuli to bounded connected open sets with Perron barriers at every frontier
point, with closure equal to the image of the compact annulus and frontier equal to the disjoint
union of the outer level image and the circle of radius `exp d`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualSideAnnuli_perronBarriers
    {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hSmooth : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ f : CylinderEmbedding,
      ∀ w, f w = preferredTransitionCuffCoordinates E (w, s * R)) :
    let C := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ C '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ C '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ K : Set Cylinder, IsCompact K ∧
          K ⊆ E '' {q : preferredTransitionCuffBuffer L | s * q.val.2 ∈ Ioc 0 R} ∧
          (∀ q ∈ K, d ≤ (s * orientation) * q.2) ∧
          ∃ F : (Circle × I) ≃ₜ K,
            (∀ w, (F (w, 0)).val = C (w, s * R)) ∧
            (∀ w, (F (w, 1)).val = (w, (s * orientation) * d)) ∧
            let P := fun q : Cylinder ↦ Real.exp ((s * orientation) * q.2) • (q.1 : ℂ)
            let Ω := P '' interior K
            let A := range (fun w : Circle ↦ P (C (w, s * R)))
            let B := sphere (0 : ℂ) (Real.exp d)
            IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ closure Ω = P '' K ∧
              frontier Ω = A ∪ B ∧ Disjoint A B ∧
              ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w := by
  intro C
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, hannuli⟩ :=
    exists_preferredTransition_actualSideAnnuli_smoothBoundary hR hRL hE hE₀ hSmooth
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦ ?_⟩
  obtain ⟨K, hcompact, hsub, hdepth, F, hF₀, hF₁, depth, ρ, U, hρK, hρzero, hρreg,
    hU, hfront, hzero, hone, hinterior, hregular⟩ := hannuli s hs
  refine ⟨K, hcompact, hsub, hdepth, F, hF₀, hF₁, ?_⟩
  intro p Ω A B
  have hsquare : (s * orientation) * (s * orientation) = 1 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num
  have hsign : s * orientation ≠ 0 := by
    intro he
    rw [he, zero_mul] at hsquare
    exact zero_ne_one hsquare
  let P := signedSideAnnulusPolar (s * orientation) hsign
  have hP : (fun q ↦ (P q : ℂ)) = p := funext (coe_signedSideAnnulusPolar_apply _ _)
  have hp : Continuous p := hP ▸ (isOpenEmbedding_sideAnnulusPolar P).continuous
  have hgeom := sideAnnulusPolar_perronGeometry P F hρK hρzero
    (fun x hx ↦ (hregular x (hfront hx)).2)
  rw [hP] at hgeom
  obtain ⟨hopen, hbounded, hclosure, hfrontier, hdisjoint, hbarriers⟩ := hgeom
  have hA : range (fun w : Circle ↦ p (F (w, 0)).val) = A := by
    simp only [A, C, hF₀]
  have hlatitude (w : Circle) : p (F (w, 1)).val = Real.exp d • (w : ℂ) := by
    rw [hF₁]
    change Real.exp ((s * orientation) * ((s * orientation) * d)) • (w : ℂ) = _
    rw [← mul_assoc, hsquare, one_mul]
  have hB : range (fun w : Circle ↦ p (F (w, 1)).val) = B := by
    simp only [B, hlatitude, range_exp_smul_circle]
  exact ⟨hopen, hbounded, isConnected_image_interior_sideAnnulus F hp, hclosure,
    hA ▸ hB ▸ hfrontier, hA ▸ hB ▸ hdisjoint, hbarriers⟩

end ExoticS4.KnotBar.Satellite

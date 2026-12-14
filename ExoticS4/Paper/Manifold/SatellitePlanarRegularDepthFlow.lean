import ExoticS4.Paper.Manifold.SatellitePlanarRegularDepthTransfer
import ExoticS4.Paper.Manifold.SatelliteAnnularRegularDepthFlow

/-!
# Smooth products of the planar side annuli

A planar scalar with regular interior levels and positive inward derivatives
gives a smooth product of the original closed annulus with the prescribed
boundary parametrizations (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Manifold Set TauCeti Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder

/-- Given a homeomorphism `F` from the standard annulus onto `K` restricting to the smooth
embeddings `f` and `g`, a nonzero polar parameter `t`, a planar scalar `U` continuous on
`closure Ω`, smooth and regular with values in `(0, 1)` on `Ω = p '' interior K`, equal to `0`
on `p ∘ f` and `1` on `p ∘ g`, and a continuous extension `D` of `fderiv ℝ U` to `closure Ω`
with positive inward derivatives along collars, there is a smooth embedding of `Circle × I`
onto `K` restricting pointwise to `f` and `g`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_smoothProduct_of_planarDifferential
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) (f g : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w)
    (t : ℝ) (ht : t ≠ 0) (U : ℂ → ℝ) (D : ℂ → (ℂ →L[ℝ] ℝ)) :
    let p : Cylinder → ℂ := fun q ↦ (signedSideAnnulusPolar t ht q : ℂ)
    let Ω := p '' interior K
    ContinuousOn U (closure Ω) →
    ContDiffOn ℝ ∞ U Ω →
    MapsTo U Ω (Ioo 0 1) →
    (∀ z ∈ Ω, fderiv ℝ U z ≠ 0) →
    (∀ w, U (p (f w)) = 0) →
    (∀ w, U (p (g w)) = 1) →
    ContinuousOn D (closure Ω) →
    (∀ z ∈ Ω, D z = fderiv ℝ U z) →
    HasPositivePlanarInwardDerivatives K f g p D →
    ∃ P : SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) CylinderModel ∞ (Circle × I) Cylinder,
      range P = K ∧ (∀ w, P (w, 0) = f w) ∧ ∀ w, P (w, 1) = g w := by
  intro p Ω hc hsmooth hrange hregular hzero hone hDcont hDagree hpositive
  have hK : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  have hclosure : closure Ω = p '' K :=
    (sideAnnulusPolar_closure_frontier (signedSideAnnulusPolar t ht) hK F).1
  obtain ⟨O, depth, hKO, hband, hcompact, hzero', hone', hregular'⟩ :=
    exists_sideAnnulus_regularDepth_of_planarDifferential F f g hf hg t ht U D
      hclosure hc hsmooth hrange hregular hzero hone hDcont hDagree hpositive
  exact exists_sideAnnulus_smoothProductOfRegularDepth F f g hf hg O depth
    hKO hband hcompact hzero' hone' (fun x _ ↦ hregular' x)

end ExoticS4.KnotBar.Satellite

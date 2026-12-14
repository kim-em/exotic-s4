import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusPlanar
import ExoticS4.Paper.Manifold.SatelliteSideAnnulusCollarProduct
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Smooth planar collars of the compact side annulus

Exponential polar coordinates carry the disjoint smooth inward collars of
the preferred transition cylinder to the plane. The annular product agrees
with them on closed intervals adjoining its two boundary circles
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Manifold Set TauCeti Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder
private abbrev Bicollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞
private abbrev PlanarBicollar :=
  PartialDiffeomorph CylinderModel 𝓘(ℝ, ℂ) Cylinder ℂ ∞

/-- Exponential polar coordinates after scaling the cylinder depth
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def sideAnnulusPolar (a : ℝ) (p : Circle × ℝ) : ℂ :=
  Real.exp (a * p.2) • (p.1 : ℂ)

/-- Signed polar coordinates embed the cylinder in the punctured plane
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem sideAnnulusPolar_isOpenEmbedding {a : ℝ} (ha : a ≠ 0) :
    IsOpenEmbedding (sideAnnulusPolar a) :=
  isOpenEmbedding_sideAnnulusPolar (signedSideAnnulusPolar a ha)

private def planarCollar {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) (b : Bicollar) : PlanarBicollar :=
  let scale := (LinearEquiv.smulOfNeZero ℝ ℝ s hs).toContinuousLinearEquiv.toDiffeomorph
  let rescale := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr scale
  let j := PartialDiffeomorph.subtypeVal 𝓘(ℝ, ℂ) ∞ (puncturedSpace ℂ)
    ⟨⟨1, mem_puncturedSpace.mpr one_ne_zero⟩⟩
  ((rescale.toPartialDiffeomorph.trans b).trans
    (signedSideAnnulusPolar a ha).toPartialDiffeomorph).trans j

set_option backward.isDefEq.respectTransparency false in
private theorem planarCollar_source {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) (b : Bicollar)
    (hb : b.source = univ) : (planarCollar ha hs b).source = univ := by
  simp [planarCollar]
  simp [hb]

private theorem planarCollar_apply {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) (b : Bicollar)
    (w : Circle) (t : ℝ) : planarCollar ha hs b (w, t) = sideAnnulusPolar a (b (w, s * t)) :=
  coe_signedSideAnnulusPolar_apply a ha _

/-- Given a homeomorphism `F` from `Circle × I` onto `K` restricting to smooth boundary
embeddings `f` and `g`, and a nonzero polar scale `a`, the image `A = sideAnnulusPolar a '' K`
admits a product homeomorphism `G` and two global smooth planar bicollars `c₀`, `c₁` matching
`G` near the two boundary circles and realizing `sideAnnulusPolar a ∘ f` and
`sideAnnulusPolar a ∘ g` at `0` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_planarSideAnnulus_collarProduct {K : Set Cylinder} (F : (Circle × I) ≃ₜ K)
    (f g : CylinderEmbedding) (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w)
    {a : ℝ} (ha : a ≠ 0) :
    let A := sideAnnulusPolar a '' K
    ∃ G : (Circle × I) ≃ₜ A, ∃ c₀ c₁ : PlanarBicollar,
      c₀.source = univ ∧ c₁.source = univ ∧
      (∀ w t, c₀ (w, t) ∈ A ↔ 0 ≤ t) ∧ (∀ w t, c₁ (w, t) ∈ A ↔ 0 ≤ t) ∧
      (∀ w, c₀ (w, 0) = sideAnnulusPolar a (f w)) ∧
      (∀ w, c₁ (w, 0) = sideAnnulusPolar a (g w)) ∧
      (∀ w (t : I), t.val ≤ 1 / 4 → (G (w, t)).val = c₀ (w, t.val)) ∧
      ∀ w (t : I), 1 / 2 ≤ t.val → (G (w, t)).val = c₁ (w, 1 - t.val) := by
  obtain ⟨b₀, b₁, hs₀, hs₁, hdis, h₀, h₁, hK₀, hK₁⟩ :=
    exists_sideAnnulus_inwardBicollars F f g hf hg
  have hb (b : Bicollar) (hs : b.source = univ) : IsOpenEmbedding b :=
    b.toOpenPartialHomeomorph.isOpenEmbedding hs
  have hbmem (b : Bicollar) (hs : b.source = univ) (p : Cylinder) :
      b p ∈ b.target := b.map_source (hs.symm ▸ mem_univ p)
  have hside (b : Bicollar) (hs : b.source = univ)
      (hK : ∀ x ∈ b.target, x ∈ K ↔ 0 ≤ (b.symm x).2) (w : Circle) (t : ℝ) :
      b (w, t) ∈ K ↔ 0 ≤ t := by
    rw [hK _ (hbmem b hs _)]
    have he : b.symm (b (w, t)) = (w, t) := b.left_inv (hs.symm ▸ mem_univ _)
    rw [he]
  have hd : Disjoint (range b₀) (range b₁) := hdis.mono
    (range_subset_iff.mpr (hbmem b₀ hs₀)) (range_subset_iff.mpr (hbmem b₁ hs₁))
  obtain ⟨P, hP₀, hP₁⟩ :=
    exists_sideAnnulus_collarProduct F (hb b₀ hs₀) (hb b₁ hs₁) hd
      (hside b₀ hs₀ hK₀) (hside b₁ hs₁ hK₁)
      (fun w ↦ (hf w).trans (h₀ w).symm) (fun w ↦ (hg w).trans (h₁ w).symm)
  let G := P.trans ((sideAnnulusPolar_isOpenEmbedding ha).isEmbedding.homeomorphImage K)
  refine ⟨G, planarCollar ha (by norm_num : (4 : ℝ) ≠ 0) b₀,
    planarCollar ha (by norm_num : (2 : ℝ) ≠ 0) b₁,
    planarCollar_source ha _ b₀ hs₀, planarCollar_source ha _ b₁ hs₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w t
    rw [planarCollar_apply, (sideAnnulusPolar_isOpenEmbedding ha).injective.mem_set_image,
      hside b₀ hs₀ hK₀, mul_nonneg_iff_of_pos_left (by norm_num)]
  · intro w t
    rw [planarCollar_apply, (sideAnnulusPolar_isOpenEmbedding ha).injective.mem_set_image,
      hside b₁ hs₁ hK₁, mul_nonneg_iff_of_pos_left (by norm_num)]
  · intro w
    rw [planarCollar_apply, mul_zero, h₀]
  · intro w
    rw [planarCollar_apply, mul_zero, h₁]
  · intro w t ht
    exact (congrArg (sideAnnulusPolar a) (hP₀ w t ht)).trans
      (planarCollar_apply ha _ b₀ _ _).symm
  · intro w t ht
    exact (congrArg (sideAnnulusPolar a) (hP₁ w t ht)).trans
      (planarCollar_apply ha _ b₁ _ _).symm

end ExoticS4.KnotBar.Satellite

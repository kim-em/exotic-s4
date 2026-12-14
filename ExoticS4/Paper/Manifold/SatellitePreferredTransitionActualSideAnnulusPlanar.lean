import ExoticS4.Paper.Manifold.ExteriorCone
import ExoticS4.Paper.Manifold.SatelliteSideAnnulusBoundary
import TauCeti.Geometry.Manifold.Instances.Cylinder

/-!
# Planar domains of the actual side annuli

Exponential polar coordinates take a compact annulus in the preferred
transition cylinder to the closure of a bounded planar domain. The two
parametrized boundary circles give the two disjoint parts of its frontier,
and the regular sublevel defining function gives a Perron barrier at
every frontier point (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Manifold Metric Set TauCeti Topology
open scoped unitInterval ContDiff Manifold Pointwise

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDepth := C^∞⟮CylinderModel, Cylinder; 𝓘(ℝ), ℝ⟯
private abbrev PlanarCoordinates :=
  Cylinder ≃ₘ⟮CylinderModel, 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ

attribute [local instance] finrank_real_complex_fact'

/-- Exponential polar coordinates in signed depth identify the cuff cylinder
with the punctured plane (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def signedSideAnnulusPolar (t : ℝ) (ht : t ≠ 0) :
    Cylinder ≃ₘ⟮CylinderModel, 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ :=
  let scale := (LinearEquiv.smulOfNeZero ℝ ℝ t ht).toContinuousLinearEquiv.toDiffeomorph
  ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr scale).trans
    (sphereProdRealDiffeomorph (n := 1) (V := ℂ))

/-- In the planar coordinates of X, §2.2, lines 652–656, and §2.4, lines 864–883,
the signed depth is the logarithm of the radius. -/
theorem coe_signedSideAnnulusPolar_apply (t : ℝ) (ht : t ≠ 0) (q : Cylinder) :
    (signedSideAnnulusPolar t ht q : ℂ) = Real.exp (t * q.2) • (q.1 : ℂ) :=
  rfl

/-- The latitude of signed depth `d` maps to the circle of radius `exp d`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem range_exp_smul_circle (d : ℝ) :
    range (fun w : Circle ↦ Real.exp d • (w : ℂ)) = sphere (0 : ℂ) (Real.exp d) := by
  change range ((fun z : ℂ ↦ Real.exp d • z) ∘ (Subtype.val : Circle → ℂ)) = _
  rw [range_comp, Subtype.range_coe, Set.image_smul]
  change Real.exp d • sphere (0 : ℂ) 1 = _
  simpa [Real.norm_of_nonneg (Real.exp_pos d).le] using
    (_root_.smul_sphere (Real.exp d) (0 : ℂ) zero_le_one)

/-- The planar projection of cylinder coordinates is an open embedding
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem isOpenEmbedding_sideAnnulusPolar (P : PlanarCoordinates) :
    IsOpenEmbedding (fun x ↦ (P x : ℂ)) :=
  (puncturedSpace ℂ).isOpen.isOpenEmbedding_subtypeVal.comp P.toHomeomorph.isOpenEmbedding

/-- In the planar coordinates of the cylinder, the image of the interior
is the interior of the image (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem interior_sideAnnulusPolar_image (P : PlanarCoordinates) (K : Set Cylinder) :
    let p : Cylinder → ℂ := fun x ↦ (P x : ℂ)
    interior (p '' K) = p '' interior K := by
  intro p
  have hp := isOpenEmbedding_sideAnnulusPolar P
  apply Subset.antisymm _ (hp.isOpenMap.image_interior_subset K)
  intro z hz
  obtain ⟨x, _, rfl⟩ := interior_subset hz
  have hx : x ∈ p ⁻¹' interior (p '' K) := hz
  rw [hp.isOpenMap.preimage_interior_eq_interior_preimage hp.continuous,
    hp.injective.preimage_image] at hx
  exact mem_image_of_mem p hx

/-- Given planar coordinates `P` of the cylinder and a compact annulus `K` parametrized by `F`,
the planar image of `interior K` has closure `p '' K` and frontier `p '' frontier K`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem sideAnnulusPolar_closure_frontier (P : PlanarCoordinates)
    {K : Set Cylinder} (hK : IsCompact K) (F : (Circle × I) ≃ₜ K) :
    let p : Cylinder → ℂ := fun x ↦ (P x : ℂ)
    let Ω := p '' interior K
    closure Ω = p '' K ∧ frontier Ω = p '' frontier K := by
  intro p Ω
  have hp := isOpenEmbedding_sideAnnulusPolar P
  have hclosure : closure Ω = p '' K := by
    apply Subset.antisymm (closure_minimal (image_mono interior_subset)
      (hK.image hp.continuous).isClosed)
    calc
      p '' K = p '' closure (interior K) := congrArg (p '' ·) (closure_interior_sideAnnulus F).symm
      _ ⊆ closure Ω := image_closure_subset_closure_image hp.continuous
  have hopen : IsOpen Ω := hp.isOpenMap _ isOpen_interior
  refine ⟨hclosure, ?_⟩
  rw [hopen.frontier_eq, hclosure, hK.isClosed.frontier_eq, image_sdiff hp.injective]

/-- Given planar coordinates `P` of the cylinder and a compact set `K` cut out as the
nonpositive sublevel of a smooth function `ρ` whose zero locus is `frontier K` with nonzero
differential on `frontier K`, the planar image of `interior K` admits a smooth regular defining
function near each frontier point (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_planar_regularDefiningFunction (P : PlanarCoordinates)
    {K : Set Cylinder} (hK : IsCompact K) {ρ : CylinderDepth}
    (hsub : K = ρ ⁻¹' Iic 0) (hzero : ρ ⁻¹' {0} = frontier K)
    (hregular : ∀ q ∈ frontier K, mfderiv CylinderModel 𝓘(ℝ) ρ q ≠ 0) :
    let p : Cylinder → ℂ := fun x ↦ (P x : ℂ)
    let Ω := p '' interior K
    ∀ z ∈ frontier Ω, ∃ f : ℂ → ℝ, ContDiffAt ℝ ∞ f z ∧ f z = 0 ∧
      fderiv ℝ f z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, w ∈ Ω ↔ f w < 0 := by
  intro p Ω z hz
  have hp := isOpenEmbedding_sideAnnulusPolar P
  have hopen : IsOpen Ω := hp.isOpenMap _ isOpen_interior
  have hzK : z ∈ p '' K :=
    closure_minimal (image_mono interior_subset) (hK.image hp.continuous).isClosed hz.1
  obtain ⟨q, hqK, rfl⟩ := hzK
  have hq : q ∈ frontier K := ⟨subset_closure hqK, fun h ↦
    hz.2 (hopen.interior_eq.symm ▸ mem_image_of_mem p h)⟩
  have hint (x : Cylinder) : x ∈ interior K ↔ ρ x < 0 := by
    rw [← closure_sdiff_frontier K, hK.isClosed.closure_eq, ← hzero, hsub]
    simp only [mem_sdiff, mem_preimage, mem_Iic, mem_singleton_iff]
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2, fun h ↦ ⟨h.le, h.ne⟩⟩
  let g : puncturedSpace ℂ → ℝ := ρ ∘ P.symm
  let f : ℂ → ℝ := (Subtype.val : puncturedSpace ℂ → ℂ).extend g (fun _ ↦ 0)
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g := ρ.contMDiff.comp P.symm.contMDiff
  have hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f (p q) :=
    (hg (P q)).extend_subtypeVal _
  have hp' : ContMDiff CylinderModel 𝓘(ℝ, ℂ) ∞ p :=
    contMDiff_subtypeVal.comp P.contMDiff
  have hfρ (x : Cylinder) : f (p x) = ρ x := by
    change (Subtype.val : puncturedSpace ℂ → ℂ).extend g (fun _ ↦ 0) (P x) = ρ x
    rw [Subtype.val_injective.extend_apply]
    exact congrArg ρ (P.symm_apply_apply x)
  have hρq : q ∈ ρ ⁻¹' ({0} : Set ℝ) := hzero.symm ▸ hq
  refine ⟨f, hf.contDiffAt, (hfρ q).trans hρq, ?_, ?_⟩
  · intro hdf
    apply hregular q hq
    have hcomp : f ∘ p = ρ := funext hfρ
    rw [← hcomp, mfderiv_comp q (hf.mdifferentiableAt (by simp))
      ((hp' q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hdf]
    exact ContinuousLinearMap.zero_comp _
  · filter_upwards [(puncturedSpace ℂ).isOpen.mem_nhds (P q).property] with w hw
    let y : puncturedSpace ℂ := ⟨w, hw⟩
    let x := P.symm y
    have hpx : p x = w := congrArg Subtype.val (P.apply_symm_apply y)
    rw [← hpx, hfρ, ← hint]
    exact ⟨fun ⟨x', hx', h⟩ ↦ hp.injective h ▸ hx', mem_image_of_mem p⟩

/-- Given planar coordinates `P` of the cylinder, an annular parametrization `F : Circle × I ≃ₜ K`,
and a smooth regular defining function `ρ` for `K`, the planar image of `interior K` is bounded and
open, its closure is the image of `K`, its frontier is the disjoint union of the two prescribed
boundary circles, and every frontier point admits a Perron barrier (X, §2.2, lines 652–656, and
§2.4, lines 864–883). -/
theorem sideAnnulusPolar_perronGeometry (P : PlanarCoordinates)
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) {ρ : CylinderDepth}
    (hsub : K = ρ ⁻¹' Iic 0) (hzero : ρ ⁻¹' {0} = frontier K)
    (hregular : ∀ q ∈ frontier K, mfderiv CylinderModel 𝓘(ℝ) ρ q ≠ 0) :
    let p : Cylinder → ℂ := fun q ↦ (P q : ℂ)
    let Ω := p '' interior K
    let A := range (fun w : Circle ↦ p (F (w, 0)).val)
    let B := range (fun w : Circle ↦ p (F (w, 1)).val)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure Ω = p '' K ∧
      frontier Ω = A ∪ B ∧ Disjoint A B ∧
      ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w := by
  intro p Ω A B
  have hp := isOpenEmbedding_sideAnnulusPolar P
  have hopen : IsOpen Ω := hp.isOpenMap _ isOpen_interior
  have hcompact : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  have hcompact' : IsCompact (p '' K) := hcompact.image hp.continuous
  obtain ⟨hclosure, hfront⟩ := sideAnnulusPolar_closure_frontier P hcompact F
  refine ⟨hopen, hcompact'.isBounded.subset (image_mono interior_subset), hclosure, ?_, ?_, ?_⟩
  · rw [hfront, frontier_sideAnnulus F, image_union, ← range_comp, ← range_comp]
    rfl
  · apply disjoint_left.mpr
    rintro z ⟨u, hu⟩ ⟨v, hv⟩
    have h := F.injective (Subtype.ext (hp.injective (hu.trans hv.symm)))
    exact zero_ne_one (congrArg Prod.snd h)
  · intro z hz
    obtain ⟨f, hf, hf₀, hf', hlt⟩ :=
      exists_planar_regularDefiningFunction P hcompact hsub hzero hregular z hz
    exact ExoticS4.exists_isBarrier_of_hasFDerivAt hopen
      (hf.differentiableAt (by simp)).hasFDerivAt hf'
      (hlt.mono fun _ h hw ↦ hf₀.symm ▸ h.mp hw)

end ExoticS4.KnotBar.Satellite

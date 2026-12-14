import ExoticS4.Lib.Topology.RegularDepthFlow
import ExoticS4.Paper.Manifold.SatelliteGlobalGraphCollar
import ExoticS4.Paper.Manifold.SatelliteSmoothAnnularProductDepthFlowPhase
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Smooth products of the closed bands of regular annular depths

Given a compact regular depth band with smoothly parametrized boundary circles,
the normalized flow from the lower circle parametrizes the entire band. A
homeomorphism from the standard annulus realizing both parametrizations gives
a homotopy from the upper phase to the identity. Interpolating angular lifts
then realizes both parametrizations by a smooth product
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Annulus := Circle × unitInterval
private abbrev AnnulusModel := (𝓡 1).prod (𝓡∂ 1)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder
private abbrev AnnulusEmbedding := SmoothEmbedding AnnulusModel CylinderModel ∞ Annulus Cylinder

private theorem exists_annulusDiffeomorph_of_boundaryDegrees
    (e₀ e₁ : CircleDiff) (h₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (h₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1) :
    ∃ D : Annulus ≃ₘ⟮AnnulusModel, AnnulusModel⟯ Annulus,
      (∀ w, D (w, 0) = (e₀ w, 0)) ∧ ∀ w, D (w, 1) = (e₁ w, 1) := by
  obtain ⟨L₀, hL₀, hdeck₀, hpos₀, he₀⟩ := exists_smooth_angular_lift e₀ h₀
  obtain ⟨L₁, hL₁, hdeck₁, hpos₁, he₁⟩ := exists_smooth_angular_lift e₁ h₁
  have hA : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hB : ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hAp : Periodic (fun _ : ℝ ↦ (0 : ℝ)) 1 := fun _ ↦ rfl
  have hBp : Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1 := fun _ ↦ rfl
  let D := graphCollarCylinderDiffeomorph hA hB (fun _ ↦ zero_lt_one) hL₀ hL₁
    hpos₀ hpos₁ hdeck₀ hdeck₁ hAp hBp
  have hD (q : Cylinder) : (D q).2 = q.2 := by
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    change (D (cylinderProjection p)).2 = p.2
    dsimp only [D]
    rw [graphCollarCylinderDiffeomorph_projection]
    simp [cylinderProjection, graphCollarLift]
  have hDs (q : Cylinder) : (D.symm q).2 = q.2 := by
    simpa only [Diffeomorph.apply_symm_apply] using (hD (D.symm q)).symm
  let i : Annulus → Cylinder := fun p ↦ (p.1, p.2)
  have hi : ContMDiff AnnulusModel CylinderModel ∞ i :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  let R : Annulus ≃ₘ⟮AnnulusModel, AnnulusModel⟯ Annulus :=
    { toEquiv :=
        { toFun := fun p ↦ ((D (i p)).1, p.2)
          invFun := fun p ↦ ((D.symm (i p)).1, p.2)
          left_inv := fun p ↦ by
            have he : i ((D (i p)).1, p.2) = D (i p) := Prod.ext rfl (hD (i p)).symm
            refine Prod.ext ?_ rfl
            change (D.symm (i ((D (i p)).1, p.2))).1 = p.1
            rw [he, Diffeomorph.symm_apply_apply]
          right_inv := fun p ↦ by
            have he : i ((D.symm (i p)).1, p.2) = D.symm (i p) := Prod.ext rfl (hDs (i p)).symm
            refine Prod.ext ?_ rfl
            change (D (i ((D.symm (i p)).1, p.2))).1 = p.1
            rw [he, Diffeomorph.apply_symm_apply] }
      contMDiff_toFun := (D.contMDiff.comp hi).fst.prodMk contMDiff_snd
      contMDiff_invFun := (D.symm.contMDiff.comp hi).fst.prodMk contMDiff_snd }
  refine ⟨R, ?_, ?_⟩
  · intro w
    obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
    have hw : w = unitAngle p.1 := (congrArg Prod.fst hp).symm
    subst w
    have h := (graphCollarCylinderDiffeomorph_exterior hA hB (fun _ ↦ zero_lt_one)
      hL₀ hL₁ hpos₀ hpos₁ hdeck₀ hdeck₁ hAp hBp p.1 0).1 le_rfl
    exact Prod.ext ((congrArg Prod.fst h).trans (he₀ _)) rfl
  · intro w
    obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 1)
    have hw : w = unitAngle p.1 := (congrArg Prod.fst hp).symm
    subst w
    have h := (graphCollarCylinderDiffeomorph_exterior hA hB (fun _ ↦ zero_lt_one)
      hL₀ hL₁ hpos₀ hpos₁ hdeck₀ hdeck₁ hAp hBp p.1 1).2 le_rfl
    exact Prod.ext ((congrArg Prod.fst h).trans (he₁ _)) rfl

private theorem annulusUpperPhase_degree_one
    {K : Set Cylinder} (F : Annulus ≃ₜ K) (P : AnnulusEmbedding) (hrange : range P = K)
    (e : CircleDiff) (h₀ : ∀ w, P (w, 0) = (F (w, 0)).val)
    (h₁ : ∀ w, P (e w, 1) = (F (w, 1)).val) :
    e.toHomeomorph.toContinuousMap.circleDegree = 1 := by
  let A : unitInterval × Circle → K :=
    fun p ↦ ⟨P (e p.2, p.1), hrange ▸ mem_range_self (e p.2, p.1)⟩
  have hA : Continuous A :=
    (P.contMDiff.continuous.comp
      ((e.contMDiff.continuous.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
  have hHom : e.toHomeomorph.toContinuousMap.Homotopic (ContinuousMap.id Circle) := by
    refine ⟨{ toFun := fun p ↦ (F.symm (A p)).1
              continuous_toFun := (F.symm.continuous.comp hA).fst
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro w
      have he : A (0, w) = F (e w, 0) := Subtype.ext (h₀ (e w))
      change (F.symm (A (0, w))).1 = e w
      rw [he, Homeomorph.symm_apply_apply]
    · intro w
      have he : A (1, w) = F (w, 1) := Subtype.ext (h₁ w)
      change (F.symm (A (1, w))).1 = w
      rw [he, Homeomorph.symm_apply_apply]
  exact hHom.circleDegree_eq.trans ContinuousMap.circleDegree_id

/-- Given a homeomorphism `F` from the standard annulus onto `K` restricting to the smooth
embeddings `f` and `g`, and a smooth depth on a neighborhood of `K` with compact regular
band `[0, 1]` projecting onto `K` and endpoint levels projecting onto `range f` and `range g`
respectively, there is a smooth embedding of the annulus with image `K` restricting
pointwise to `f` and `g` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_smoothProductOfRegularDepth
    {K : Set Cylinder} (F : Annulus ≃ₜ K) (f g : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w)
    (O : Opens Cylinder) (depth : C^∞⟮CylinderModel, O; 𝓘(ℝ), ℝ⟯)
    (hKO : K ⊆ (O : Set Cylinder)) (hband : Subtype.val '' (depth ⁻¹' Icc 0 1) = K)
    (hcompact : IsCompact (depth ⁻¹' Icc 0 1))
    (h₀ : Subtype.val '' (depth ⁻¹' {0}) = range f)
    (h₁ : Subtype.val '' (depth ⁻¹' {1}) = range g)
    (hregular : ∀ x ∈ depth ⁻¹' Icc 0 1, mfderiv CylinderModel 𝓘(ℝ) depth x ≠ 0) :
    ∃ P : AnnulusEmbedding,
      range P = K ∧ (∀ w, P (w, 0) = f w) ∧ ∀ w, P (w, 1) = g w := by
  let fO := f.codRestrict O (fun w ↦ hKO (hf w ▸ (F (w, 0)).property))
  let gO := g.codRestrict O (fun w ↦ hKO (hg w ▸ (F (w, 1)).property))
  have hlower : range fO = depth ⁻¹' {0} := by
    apply (image_injective.mpr Subtype.val_injective)
    rw [← range_comp]
    exact h₀.symm
  have hupper : range gO = depth ⁻¹' {1} := by
    apply (image_injective.mpr Subtype.val_injective)
    rw [← range_comp]
    exact h₁.symm
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  obtain ⟨φ, hφ, hadvance⟩ := of_forall_riemannianBundle (I := CylinderModel) (M := O)
    (p := ∃ φ : Flow ℝ O,
      ContMDiff (𝓘(ℝ).prod CylinderModel) CylinderModel ∞ (fun p : ℝ × O ↦ φ p.1 p.2) ∧
      ∀ x t, depth x ∈ Icc 0 1 → depth x + t ∈ Icc 0 1 → depth (φ t x) = depth x + t)
    (by
      intro _ _
      exact exists_normalizedDepthFlow depth.contMDiff hcompact hregular)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by
    simp [Module.finrank_prod]
  have hdepth (w : Circle) (t : unitInterval) :
      depth (φ ((1 - 0) * (t : ℝ)) (fO w)) = 0 + (1 - 0) * (t : ℝ) := by
    have hw : depth (fO w) = 0 := hlower.subset (mem_range_self w)
    simpa only [hw, sub_zero, one_mul, zero_add] using
      hadvance (fO w) (t : ℝ) (hw.symm ▸ left_mem_Icc.mpr zero_le_one)
        (by simpa only [hw, zero_add] using t.property)
  have hback (x : O) (hx : x ∈ depth ⁻¹' Icc 0 1) :
      depth (φ (0 - depth x) x) = 0 := by
    apply (hadvance x (0 - depth x) hx ?_).trans
    · simp
    · simp
  have hbackUpper (w : Circle) : φ (-(1 - 0)) (gO w) ∈ range fO := by
    have hw : depth (gO w) = 1 := hupper.subset (mem_range_self w)
    have hwBand : gO w ∈ depth ⁻¹' Icc 0 1 := by simp [hw]
    rw [hlower]
    exact mem_singleton_iff.mpr (by simpa only [hw, neg_sub] using hback (gO w) hwBand)
  let P := smoothAnnularProductOfDepthFlow φ hφ depth fO zero_lt_one hdim hdepth
  let Q : AnnulusEmbedding := SmoothEmbedding.ofIsSmoothEmbedding
    (Subtype.val ∘ P) ((isSmoothEmbedding_subtypeVal_comp_iff (U := O)).mpr P.isSmoothEmbedding)
  have hQ : range Q = K := by
    change range (Subtype.val ∘ P) = K
    rw [range_comp,
      range_smoothAnnularProductOfDepthFlow φ hφ depth fO zero_lt_one hdim hdepth hlower hback,
      hband]
  have hQ₀ (w : Circle) : Q (w, 0) = f w :=
    congrArg Subtype.val
      (smoothAnnularProductOfDepthFlow_zero φ hφ depth fO zero_lt_one hdim hdepth w)
  have hQ₁ : range g = range (fun w : Circle ↦ Q (w, 1)) := by
    have he := range_smoothAnnularProductOfDepthFlow_one φ hφ depth fO zero_lt_one hdim hdepth
      hupper hbackUpper
    have he' := congrArg (fun s : Set O ↦ Subtype.val '' s) he.symm
    rw [← range_comp, ← range_comp] at he'
    exact he'
  let e := smoothAnnularProductUpperPhase Q g hQ₁
  have he (w : Circle) : Q (e w, 1) = g w := smoothAnnularProductUpperPhase_apply Q g hQ₁ w
  have hdeg := annulusUpperPhase_degree_one F Q hQ e
    (fun w ↦ (hQ₀ w).trans (hf w).symm) (fun w ↦ (he w).trans (hg w).symm)
  let eid := Diffeomorph.refl (𝓡 1) Circle ∞
  obtain ⟨D, hD₀, hD₁⟩ := exists_annulusDiffeomorph_of_boundaryDegrees eid e
    ContinuousMap.circleDegree_id hdeg
  refine ⟨Q.compDiffeomorph D, (Q.range_compDiffeomorph D).trans hQ, ?_, ?_⟩
  · intro w
    rw [SmoothEmbedding.compDiffeomorph_apply, hD₀, hQ₀]
    rfl
  · intro w
    rw [SmoothEmbedding.compDiffeomorph_apply, hD₁, he]

end ExoticS4.KnotBar.Satellite

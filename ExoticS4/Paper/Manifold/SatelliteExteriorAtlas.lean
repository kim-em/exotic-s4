import ExoticS4.Paper.Manifold.SatelliteCompanionSeam
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Deriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma
import TauCeti.Geometry.Manifold.Boundary.BicollarSide

/-!
# Smooth atlases on the actual satellite constituent exteriors

The logistic radial bicollar used by the half-radius construction is a smooth
local diffeomorphism in the larger normal chart. This controls the transitions
between the ambient sphere charts and the boundary charts of the compact exteriors.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite

namespace NormalFraming

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

private def radial (r : ℝ) (hr : 0 < r) (t : ℝ) : Manifold.Cone.radiusDomain :=
  ⟨r * Real.sigmoid t, mul_pos hr (Real.sigmoid_pos t)⟩

private theorem radial_local (r : ℝ) (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (radial r hr) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ r * Real.sigmoid t) :=
    contDiff_const.mul (contDiff_sigmoid.of_le le_top)
  have hd := isLocalDiffeomorph_of_deriv_ne_zero hc (by simp) (fun t ↦ by
    rw [deriv_const_mul _ (Real.hasDerivAt_sigmoid t).differentiableAt,Real.deriv_sigmoid]
    exact (mul_pos hr (mul_pos (Real.sigmoid_pos t) (sub_pos.mpr (Real.sigmoid_lt_one t)))).ne')
  exact fun t ↦ IsLocalDiffeomorphAt.of_comp_left
    (e := radial r hr) (f := (Subtype.val : Manifold.Cone.radiusDomain → ℝ)) (hd t)
    (isLocalDiffeomorph_subtype_val _) (hc.continuous.subtype_mk _).continuousAt

private theorem polar_local (r : ℝ) (hr : 0 < r) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ ↦ (r * Real.sigmoid p.2) • (p.1 : ℂ)) := by
  let d := radialPolarDiffeomorph (n := 1) (V := ℂ)
  have he (v) : ((d v).val : ℂ) = (v.1 : ℝ) • (v.2 : ℂ) := coe_radialPolarDiffeomorph_apply v
  let sw := Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ) Circle ℝ ∞
  let k := Prod.map (radial r hr) (id : Circle → Circle)
  have hk := (radial_local r hr).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph)
  have h : (fun p : Circle × ℝ ↦ (r * Real.sigmoid p.2) • (p.1 : ℂ)) =
      (Subtype.val : puncturedSpace ℂ → ℂ) ∘ d ∘ k ∘ sw := by
    funext p
    exact (he (k (sw p))).symm
  rw [h]
  exact fun p ↦ (((sw.isLocalDiffeomorph p).comp (hg := hk _)).comp (hg := d.isLocalDiffeomorph _)).comp
    (hg := isLocalDiffeomorph_subtype_val _)

private def permute :
    ((Circle × Circle) × ℝ) ≃ₘ⟮((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ),(𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ))⟯ Circle × Circle × ℝ :=
  ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).prodCongrOfModels (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).trans
    (Diffeomorph.prodAssocOfModels (𝓡 1) (𝓡 1) 𝓘(ℝ) Circle Circle ℝ ∞)

/-- The physical bicollar of the half-radius tube is a smooth local diffeomorphism
in the ambient sphere, with its exact logistic depth and original meridian and longitude. -/
theorem SmoothParametrization.halveBicollar_local {Φ : SolidTorus → CompanionSphere} (h : SmoothParametrization Φ) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (halveBicollar Φ) := by
  obtain ⟨δ,hδ,V,e,he⟩ := h
  let k (q : (Circle × Circle) × ℝ) : discDomain δ :=
    closedDisc δ hδ (⟨Real.sigmoid q.2 • (q.1.1 : ℂ),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (Real.sigmoid_pos _).le,Circle.norm_coe,mul_one]
      exact Real.sigmoid_le_one _⟩,q.1.2)
  have hkval : (Subtype.val : discDomain δ → Circle × ℂ) ∘ k =
      Prod.map (id : Circle → Circle) (fun p : Circle × ℝ ↦ (δ/2 * Real.sigmoid p.2) • (p.1 : ℂ)) ∘ permute := by
    funext q
    exact Prod.ext rfl (smul_smul _ _ _)
  have hk : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ k := by
    have H := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph).prodMap (polar_local (δ/2) (by positivity))
    have hc : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ ((Subtype.val : discDomain δ → Circle × ℂ) ∘ k) := by
      rw [hkval]
      exact fun q ↦ (permute.isLocalDiffeomorph q).comp (hg := H _)
    exact fun q ↦ IsLocalDiffeomorphAt.of_comp_left (hc q) (isLocalDiffeomorph_subtype_val _)
      (continuous_induced_rng.mpr hc.contMDiff.continuous).continuousAt
  have hΦ : halveBicollar Φ = (Subtype.val : V → CompanionSphere) ∘ e ∘ k := by
    funext q
    exact he _
  rw [hΦ]
  exact fun q ↦ ((hk q).comp (hg := e.isLocalDiffeomorph _)).comp (hg := isLocalDiffeomorph_subtype_val _)

private theorem halveBicollar_torus {Φ : SolidTorus → CompanionSphere} (h : SmoothParametrization Φ) :
    letI := torusChartedSpace
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (halveBicollar Φ) := by
  let := torusChartedSpace
  let d := prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) ∞
  have hd := d.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  exact fun q ↦ (hd q).comp (hg := h.halveBicollar_local _)

end NormalFraming

namespace FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private theorem collars_local :
    letI := torusChartedSpace
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun p : (Σ _ : Fin 2, Circle × Circle) × ℝ ↦ halveBicollar (tubes p.1.1) (p.1.2,p.2)) := by
  let := torusChartedSpace
  change ∀ p : (Σ _ : Fin 2, Circle × Circle) × ℝ, IsLocalDiffeomorphAt _ _ ∞ _ p
  rintro ⟨⟨i,q⟩,t⟩
  let j := Prod.map (Sigma.mk (β := fun _ : Fin 2 ↦ Circle × Circle) i) (id : ℝ → ℝ)
  have hj := (isLocalDiffeomorph_sigmaMk (I := 𝓡 2) (n := ∞)
    (M := fun _ : Fin 2 ↦ Circle × Circle) i).prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.of_comp_right (e := j) (x := (q,t))
    (f := fun p : (Σ _ : Fin 2, Circle × Circle) × ℝ ↦ halveBicollar (tubes p.1.1) (p.1.2,p.2))
    (NormalFraming.halveBicollar_torus (tubes_smooth i) (q,t)) (hj _)

/-- The given compact four-plat exterior atlas is smooth up to both boundary tori. -/
instance exteriorIsManifold : IsManifold (𝓡∂ 3) ∞ Exterior := by
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  apply IsBicollar.isManifold_sideChartedSpace
  exact collars_local

/-- The inclusion of the compact four-plat exterior into its native sphere is smooth
up to the two boundary tori. -/
theorem exteriorInSphere_smooth : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : Exterior → CompanionSphere) := by
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  apply IsBicollar.contMDiff_subtypeVal_sideChartedSpace
  exact collars_local.contMDiff

end FourPlat

namespace MarkedSatellite

/-- The companion side of the satellite uses the charted exterior of its actual chosen tube. -/
instance companionChartedSpace (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace 3) (Companion p hp) :=
  (companionTube (companionKnot p hp)).peripheralTube_isNeighborhood.exteriorChartedSpace

/-- The compact companion exterior has smooth transitions up to its peripheral torus. -/
instance companionIsManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ 3) ∞ (Companion p hp) := by
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  apply IsBicollar.isManifold_sideChartedSpace
  exact NormalFraming.halveBicollar_torus (companionTube (companionKnot p hp)).peripheralTube_smooth

/-- The inclusion of the compact companion exterior into the knot sphere is smooth
up to the marked peripheral torus. -/
theorem companionInSphere_smooth (p : ℕ) (hp : Odd p) :
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : Companion p hp → CompanionSphere) := by
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  apply IsBicollar.contMDiff_subtypeVal_sideChartedSpace
  exact (NormalFraming.halveBicollar_torus (companionTube (companionKnot p hp)).peripheralTube_smooth).contMDiff

namespace CompanionSeam

private theorem markedRadial_local {Φ : SolidTorus → CompanionSphere} (h : NormalFraming.SmoothParametrization Φ)
    (A : (Circle × Circle) ≃ₜ (Circle × Circle))
    (hA : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ A ∧
      ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ A.symm) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun q : (Circle × Circle) × ℝ ↦ halveBicollar Φ (A q.1,q.2)) := by
  let d : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1),(𝓡 1).prod (𝓡 1)⟯ Circle × Circle :=
    { toEquiv := A.toEquiv, contMDiff_toFun := hA.1, contMDiff_invFun := hA.2 }
  exact fun q ↦ (d.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q).comp
    (hg := h.halveBicollar_local _)

/-- The marked ambient collar used by the link half of the companion seam is a local
diffeomorphism in its actual angular coordinates. -/
theorem crossingBicollar_local :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun q : (Circle × Circle) × ℝ ↦ halveBicollar (FourPlat.tubes 1) (FourPlat.crossingCoordinates q.1,q.2)) :=
  markedRadial_local (FourPlat.tubes_smooth 1) FourPlat.crossingCoordinates crossingCoordinates_smooth

/-- The meridian-longitude exchange used by the companion half gives a smooth ambient
bicollar with its original signed depth. -/
theorem companionBicollar_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
      (companionTube (companionKnot p hp)).satelliteBicollar :=
  markedRadial_local (companionTube (companionKnot p hp)).peripheralTube_smooth _
    (companionCoordinates_smooth p hp)

end CompanionSeam

end MarkedSatellite

end ExoticS4.KnotBar.Satellite

import ExoticS4.Paper.Manifold.SatelliteExteriorTransition

/-!
# Compatibility of the physical satellite corner charts

The signed interior and rounded endpoint charts use one angular coordinate and
a half-plane. Polar coordinates realize this product as an open part of the
standard three-dimensional half-space.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

private def linearPlane : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp) : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)).toDiffeomorph

private def polarPlane (q : Circle × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  linearPlane (sphereProdRealDiffeomorph (n := 1) q).val

private theorem polarPlane_local : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ polarPlane := fun q ↦
  ((sphereProdRealDiffeomorph (n := 1)).isLocalDiffeomorph q).comp
    (hg := (isLocalDiffeomorph_subtype_val _).comp (hg := linearPlane.isLocalDiffeomorph _))

private def standardCorner (q : CornerSpace) : EuclideanHalfSpace 3 :=
  EuclideanHalfSpace.collarDiffeomorph (k := ∞) 2 (polarPlane q.1,q.2)

private theorem standardCorner_local : IsLocalDiffeomorph CornerModel (𝓡∂ 3) ∞ standardCorner := fun q ↦
  ((polarPlane_local.prodMap (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph) q).comp
    (hg := (EuclideanHalfSpace.collarDiffeomorph (k := ∞) 2).isLocalDiffeomorph _)

private theorem standardCorner_injective : Injective standardCorner := by
  intro x y he
  have h := (EuclideanHalfSpace.collarDiffeomorph (k := ∞) 2).injective he
  exact Prod.ext ((sphereProdRealDiffeomorph (n := 1)).injective
    (Subtype.ext (linearPlane.injective (congrArg Prod.fst h)))) (congrArg (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1 ↦ z.2) h)

/-- The angular half-plane model as an open domain of the ordinary half-space. -/
def cornerDomain : Opens (EuclideanHalfSpace 3) :=
  ⟨range standardCorner,standardCorner_local.isOpenMap.isOpen_range⟩

/-- Smooth standard half-space coordinates on the entire angular half-plane. -/
def cornerDiffeomorph : CornerSpace ≃ₘ⟮CornerModel,𝓡∂ 3⟯ cornerDomain := by
  let g : CornerSpace → cornerDomain := fun q ↦ ⟨standardCorner q,mem_range_self q⟩
  have hg : IsLocalDiffeomorph CornerModel (𝓡∂ 3) ∞ g := fun q ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : cornerDomain → EuclideanHalfSpace 3))
      (e := g) (standardCorner_local q) (isLocalDiffeomorph_subtype_val _)
      (standardCorner_local.contMDiff.continuous.subtype_mk _).continuousAt
  exact hg.diffeomorphOfBijective ⟨fun _ _ h ↦ standardCorner_injective (congrArg Subtype.val h),
    fun ⟨_,q,hq⟩ ↦ ⟨q,Subtype.ext hq⟩⟩

private def unpack (q : CornerSpace) : Circle × ℝ × ℝ := (q.1.1,planePosition q)

private theorem unpack_smooth : ContMDiff CornerModel ambientModel ∞ unpack :=
  (contMDiff_fst.comp contMDiff_fst).prodMk planePosition_smooth

private def pack (z : Circle × ℝ × ℝ) : CornerSpace := ((z.1,z.2.1),EuclideanHalfSpace.normalRay z.2.2)

private theorem pack_smooth : ContMDiffOn ambientModel CornerModel ∞ pack {z | 0 ≤ z.2.2} := by
  apply ContMDiffOn.prodMk
  · exact contMDiff_fst.contMDiffOn.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd).contMDiffOn
  exact EuclideanHalfSpace.contMDiffOn_normalRay.comp
    (contDiff_snd.contMDiff.comp contMDiff_snd).contMDiffOn (fun _ hz ↦ hz)

private theorem pack_unpack (q : CornerSpace) : pack (unpack q) = q :=
  Prod.ext rfl (EuclideanHalfSpace.normalRay_normalCoord q.2)

private theorem unpack_middle (p : ℕ) (hp : Odd p) {x : Bar p hp}
    (hx : x ∈ (typedChart p hp none).source) :
    unpack (typedChart p hp none x) = interiorChart p hp x := by
  exact Prod.ext rfl (Prod.ext rfl (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (le_of_lt hx.2)))

private theorem unpack_endpoint (p : ℕ) (hp : Odd p) (u : Bool) (x : Bar p hp) :
    unpack (typedChart p hp (some u) x) = includeModel (chart p hp u x) := by
  exact Prod.ext rfl (Prod.ext rfl (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (chart p hp u x).2.2.property))

private theorem middle_change (p : ℕ) (hp : Odd p) (u : Bool) :
    ContMDiffOn CornerModel CornerModel ∞
      ((typedChart p hp none).symm.trans (typedChart p hp (some u)))
      ((typedChart p hp none).symm.trans (typedChart p hp (some u))).source := by
  let e := (typedChart p hp none).symm.trans (typedChart p hp (some u))
  have hs {y} (hy : y ∈ e.source) : unpack y ∈ (changeChart p hp u).source := by
    exact ⟨hy.1.2,hy.2.1⟩
  have he {y} (hy : y ∈ e.source) : unpack (e y) = includeModel (changeChart p hp u (unpack y)) :=
    unpack_endpoint p hp u _
  apply ContMDiffOn.congr _ (fun y hy ↦ (pack_unpack (e y)).symm.trans (congrArg pack (he hy)))
  exact pack_smooth.comp ((transition_smooth p hp u).comp unpack_smooth.contMDiffOn (fun _ ↦ hs))
    (fun y _ ↦ (changeChart p hp u (unpack y)).2.2.property)

private theorem middle_change_symm (p : ℕ) (hp : Odd p) (u : Bool) :
    ContMDiffOn CornerModel CornerModel ∞
      ((typedChart p hp (some u)).symm.trans (typedChart p hp none))
      ((typedChart p hp (some u)).symm.trans (typedChart p hp none)).source := by
  let e := (typedChart p hp (some u)).symm.trans (typedChart p hp none)
  have hs {y} (hy : y ∈ e.source) : unpack y ∈ includeModel '' (changeChart p hp u).target :=
    ⟨smoothCornerCoordinates.symm y,⟨hy.1.2,hy.2.1⟩,rfl⟩
  have he {y} (hy : y ∈ e.source) : unpack (e y) = (changeCoordinates u).symm (unpack y) :=
    (unpack_middle p hp hy.2).trans (transition_symm_apply p hp u (smoothCornerCoordinates.symm y) ⟨hy.1.2,hy.2.1⟩)
  apply ContMDiffOn.congr _ (fun y hy ↦ (pack_unpack (e y)).symm.trans (congrArg pack (he hy)))
  exact pack_smooth.comp ((transition_symm_smooth p hp u).comp unpack_smooth.contMDiffOn (fun _ ↦ hs))
    (fun y hy ↦ by change 0 ≤ ((changeCoordinates u).symm (unpack y)).2.2; rw [← he hy]; exact (e y).2.property)

private theorem endpoint_height (p : ℕ) (hp : Odd p) (u : Bool) (b : Block)
    (hx : toBar p hp b ∈ (typedChart p hp (some u)).source) :
    |if u then 1-height b else height b| < 1/4 := by
  let q := chart p hp u (toBar p hp b)
  have he : (q.2.1,(q.2.2 : ℝ)) = plane u (normal b,height b) :=
    congrArg Prod.snd (chart_coordinates p hp u b hx.1)
  have h : |if u then 1-((plane u).symm (q.2.1,(q.2.2 : ℝ))).2 else ((plane u).symm (q.2.1,(q.2.2 : ℝ))).2| < 1/4 := ((chart p hp u).map_source hx.1).1.2
  rwa [he, Homeomorph.symm_apply_apply] at h

private theorem distinct_endpoints (p : ℕ) (hp : Odd p) :
    Disjoint (typedChart p hp (some false)).source (typedChart p hp (some true)).source := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨b,rfl,-⟩ := typedChart_representation p hp _ x hx
  have h0 := abs_lt.mp (endpoint_height p hp false b hx)
  have h1 := abs_lt.mp (endpoint_height p hp true b hy)
  change -(1/4) < height b ∧ height b < 1/4 at h0
  change -(1/4) < 1-height b ∧ 1-height b < 1/4 at h1
  linarith

/-- Given two distinct endpoints of the strand tube product, their boundary chart
sources are disjoint (Paper X, §2.4, lines 857–863). -/
theorem disjoint_typedChart_endpoint_sources (p : ℕ) (hp : Odd p) {u v : Bool}
    (hne : u ≠ v) :
    Disjoint (typedChart p hp (some u)).source (typedChart p hp (some v)).source := by
  cases u <;> cases v
  · exact (hne rfl).elim
  · exact distinct_endpoints p hp
  · exact (distinct_endpoints p hp).symm
  · exact (hne rfl).elim

/-- All signed annulus charts are smoothly compatible on their actual overlaps. -/
theorem typedChart_compatible (p : ℕ) (hp : Odd p) (i j : Option Bool) :
    ContMDiffOn CornerModel CornerModel ∞ ((typedChart p hp i).symm.trans (typedChart p hp j))
      ((typedChart p hp i).symm.trans (typedChart p hp j)).source := by
  by_cases he : i = j
  · subst j
    exact contMDiff_id.contMDiffOn.congr fun y hy ↦ (typedChart p hp i).right_inv hy.1
  cases i with
  | none => cases j with
            | none => exact (he rfl).elim
            | some u => exact middle_change p hp u
  | some u =>
    cases j with
    | none => exact middle_change_symm p hp u
    | some v =>
      have hd := disjoint_typedChart_endpoint_sources p hp (fun h : u = v ↦ he (congrArg some h))
      exact fun _ hy ↦ (disjoint_left.mp hd ((typedChart p hp (some u)).map_target hy.1) hy.2).elim

end ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint

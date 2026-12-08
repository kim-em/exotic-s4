import ExoticS4.Paper.Manifold.SatelliteExteriorAtlas
import TauCeti.Geometry.Manifold.Boundary.BicollarSide

/-!
# Native ambient charts of the compact satellite exteriors

Away from the marked torus, the chart chosen by the bicollar side construction
is an ambient chart followed by the smooth parametrization of the open half-space.
This identifies its smooth structure with that of the native sphere there.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite

namespace ExteriorComparison

private theorem interiorEmbedding_local (n : ℕ) :
    IsLocalDiffeomorph (𝓡 (n+1)) (𝓡∂ (n+1)) ∞ (EuclideanHalfSpace.interiorEmbedding n) := by
  let e := (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _
  let d : PartialDiffeomorph (𝓡 (n+1)) (𝓡∂ (n+1)) _ _ ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (EuclideanHalfSpace.contMDiff_interiorEmbedding n).contMDiffOn
      contMDiffOn_invFun := by
        change ContMDiffOn (𝓡∂ (n+1)) (𝓡 (n+1)) ∞ e.symm e.target
        rw [show e.target = range (EuclideanHalfSpace.interiorEmbedding n) by apply IsOpenEmbedding.toOpenPartialHomeomorph_target,EuclideanHalfSpace.range_interiorEmbedding]
        exact EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm n }
  exact fun v ↦ isLocalDiffeomorphAt_of_eqOn (Φ := d) (x := v) (mem_univ _) fun _ _ ↦ rfl

open private TauCeti.IsBicollar.sideChart TauCeti.IsBicollar.interiorChart
  TauCeti.IsBicollar.interiorChart_apply TauCeti.IsBicollar.mem_interiorChart_source
  from TauCeti.Geometry.Manifold.Boundary.BicollarSide

/-- At every point off the boundary mark of a smooth bicollar side, the inclusion in
the ambient manifold is a local diffeomorphism for the actual side charted space. -/
theorem sideInclusion_local {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 (n+1)) ∞ M]
    {f : N → M} {b : N × ℝ → M} {C : Set M} (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (ho : IsOpen (C \ range f)) (x : C) :
    letI := hb.sideChartedSpace (n := n) hC ho
    IsManifold (𝓡∂ (n+1)) ∞ C → x ∈ (𝓡∂ (n+1)).interior C →
      IsLocalDiffeomorphAt (𝓡∂ (n+1)) (𝓡 (n+1)) ∞ (Subtype.val : C → M) x := by
  let := hb.sideChartedSpace (n := n) hC ho
  intro hS hx
  rw [hb.interior_sideChartedSpace hC ho] at hx
  let A := chartAt (EuclideanHalfSpace (n+1)) x
  let B := chartAt (EuclideanSpace ℝ (Fin (n+1))) (x : M)
  let d := EuclideanHalfSpace.interiorEmbedding n
  have ha : A = TauCeti.IsBicollar.interiorChart (n := n) ho x hx := by
    change TauCeti.IsBicollar.sideChart hb hC ho x = _
    rw [TauCeti.IsBicollar.sideChart,dite_eq_right hx]
  have hi : IsLocalDiffeomorphAt (𝓡∂ (n+1)) (𝓡∂ (n+1)) ∞
      ((d ∘ B) ∘ (Subtype.val : C → M)) x := by
    apply isLocalDiffeomorphAt_of_eqOn (Φ := A.toPartialDiffeomorph (IsManifold.chart_mem_maximalAtlas x)) (mem_chart_source _ _)
    intro y hy
    change d (B (y : M)) = A y
    change y ∈ A.source at hy
    rw [ha] at hy ⊢
    exact (TauCeti.IsBicollar.interiorChart_apply ho x hx
      (TauCeti.IsBicollar.mem_interiorChart_source ho x hx hy).1).symm
  have hB := B.isLocalDiffeomorphAt_of_mem_maximalAtlas
    (I := 𝓡 (n+1)) (n := ∞) (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  exact IsLocalDiffeomorphAt.of_comp_left hi (hB.comp (hg := interiorEmbedding_local n _)) continuous_subtypeVal.continuousAt

/-- The intrinsic link-exterior interior is locally identified with the ambient knot
sphere by its actual inclusion. -/
theorem linkInSphere_local (x : FourPlat.Exterior) (hx : x ∈ (𝓡∂ 3).interior FourPlat.Exterior) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : FourPlat.Exterior → CompanionSphere) x := by
  let := torusChartedSpace
  apply sideInclusion_local
  · exact FourPlat.exteriorIsManifold
  · exact hx

/-- The same native comparison for the selected compact companion exterior. -/
theorem companionInSphere_local (p : ℕ) (hp : Odd p) (x : MarkedSatellite.Companion p hp)
    (hx : x ∈ (𝓡∂ 3).interior (MarkedSatellite.Companion p hp)) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : MarkedSatellite.Companion p hp → CompanionSphere) x := by
  let := torusChartedSpace
  apply sideInclusion_local
  · exact MarkedSatellite.companionIsManifold p hp
  · exact hx

private theorem positive_avoids_closedTube {X : Type*} [TopologicalSpace X] {k : Circle → X}
    {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood k Φ) (u : Circle × Circle) {t : ℝ} (ht : 0 < t) :
    halveBicollar Φ (u,t) ∉ range (Φ ∘ SolidTorus.halve) := by
  rintro ⟨q,hq⟩
  have hh := h.isEmbedding.injective hq
  have hc : ‖(SolidTorus.halve q).1.val‖ = ‖Real.sigmoid t • (u.1 : ℂ)‖ :=
    congrArg (fun x : SolidTorus ↦ ‖x.1.val‖) hh
  have hq' := mem_closedBall_zero_iff.mp q.1.property
  change ‖(2⁻¹ : ℝ) • (q.1 : ℂ)‖ = _ at hc
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.sigmoid_pos _).le,
    Circle.norm_coe,mul_one] at hc
  have hlt := Real.sigmoid_strictMono ht
  rw [Real.sigmoid_zero] at hlt
  linarith

/-- All strictly positive depths in the actual marked peripheral cylinders. -/
def positiveDomain : Opens ((Circle × Circle) × ℝ) := ⟨{q | 0 < q.2}, isOpen_lt continuous_const continuous_snd⟩

private abbrev crossingRadial (q : (Circle × Circle) × ℝ) :=
  halveBicollar (FourPlat.tubes 1) (FourPlat.crossingCoordinates q.1,q.2)

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.CompanionSeam.link_mem
  from ExoticS4.Paper.Manifold.SatelliteCompanionSeam

/-- The positive marked crossing-cylinder half in the native link exterior. -/
def linkPositive (q : positiveDomain) : FourPlat.Exterior :=
  ⟨crossingRadial q.val,(ExoticS4.KnotBar.Satellite.MarkedSatellite.CompanionSeam.link_mem q.val).mpr q.property.le⟩

/-- The positive marked companion-cylinder half in the native companion exterior. -/
def companionPositive (p : ℕ) (hp : Odd p) (q : positiveDomain) : MarkedSatellite.Companion p hp :=
  ⟨(companionTube (companionKnot p hp)).satelliteBicollar q.val,
   ((companionTube (companionKnot p hp)).satelliteBicollar_mem_exterior_iff q.val).mpr q.property.le⟩

/-- The positive crossing cylinder lies in the intrinsic interior, including avoidance
of the other four-plat boundary torus. -/
theorem linkPositive_interior (q : positiveDomain) : linkPositive q ∈ (𝓡∂ 3).interior FourPlat.Exterior := by
  rw [FourPlat.tubes_isNeighborhood.interior_exteriorChartedSpace]
  intro hx
  obtain ⟨i,⟨a,ha⟩⟩ := mem_iUnion.mp hx
  by_cases hi : i = 1
  · subst i
    exact positive_avoids_closedTube (FourPlat.tubes_isNeighborhood.neighborhood 1) _ q.property ⟨a,ha⟩
  · exact (FourPlat.tubes_isNeighborhood.pairwiseDisjoint_range hi).ne_of_mem
      (mem_range_self (SolidTorus.halve a)) (range_halveBicollar_subset _ (mem_range_self _)) ha

/-- The positive companion cylinder lies outside its closed half-radius tube. -/
theorem companionPositive_interior (p : ℕ) (hp : Odd p) (q : positiveDomain) :
    companionPositive p hp q ∈ (𝓡∂ 3).interior (MarkedSatellite.Companion p hp) := by
  let T := companionTube (companionKnot p hp)
  rw [T.peripheralTube_isNeighborhood.interior_exteriorChartedSpace]
  exact positive_avoids_closedTube T.peripheralTube_isNeighborhood _ q.property

/-- The positive crossing half of the signed seam cylinder is a local diffeomorphism
into the original smooth link exterior with boundary. -/
theorem linkPositive_local : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ linkPositive := by
  intro q
  apply IsLocalDiffeomorphAt.of_comp_left (K := 𝓡 3) (f := (Subtype.val : FourPlat.Exterior → CompanionSphere))
    (e := linkPositive)
  · exact (isLocalDiffeomorph_subtype_val q).comp (hg := MarkedSatellite.CompanionSeam.crossingBicollar_local _)
  · exact linkInSphere_local _ (linkPositive_interior q)
  · exact ((MarkedSatellite.CompanionSeam.crossingBicollar_local.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _).continuousAt

/-- The positive companion half, with the original exchanged meridian and longitude,
is a local diffeomorphism into the selected compact companion exterior. -/
theorem companionPositive_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ (companionPositive p hp) := by
  intro q
  apply IsLocalDiffeomorphAt.of_comp_left (K := 𝓡 3) (f := (Subtype.val : MarkedSatellite.Companion p hp → CompanionSphere))
    (e := companionPositive p hp)
  · exact (isLocalDiffeomorph_subtype_val q).comp (hg := MarkedSatellite.CompanionSeam.companionBicollar_local p hp _)
  · exact companionInSphere_local p hp _ (companionPositive_interior p hp q)
  · exact (((MarkedSatellite.CompanionSeam.companionBicollar_local p hp).contMDiff.continuous.comp
      continuous_subtypeVal).subtype_mk _).continuousAt

end ExteriorComparison

end ExoticS4.KnotBar.Satellite

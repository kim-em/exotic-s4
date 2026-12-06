import ExoticS4.Paper.Manifold.FourPlatCrossingCoverMarking
import TauCeti.AlgebraicTopology.FundamentalGroup.ComplSingleton
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# The plotted complement computes the spherical group

The inverse stereographic projection misses a single point of the spherical
link complement. Deleting this point preserves the marked fundamental group
used for the crossing cover of X Figure 4 (l.947–955).
-/

open Set Topology TopologicalSpace Metric TauCeti Manifold

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private abbrev Ambient := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private def complementPole : LinkComplement :=
  ⟨north, by
    intro h
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
    have hr : north ∈ range chart := by
      fin_cases i
      · exact ⟨strand z, hz⟩
      · exact ⟨crossing z, hz⟩
    exact (range_chart ▸ hr) rfl⟩

private def chartWithoutPole : C(ChartLinkComplement, ↥({complementPole}ᶜ : Set LinkComplement)) :=
  ⟨fun z ↦ ⟨chartIntoSphereComplement z, fun h ↦
    (range_chart ▸ (mem_range_self z.val : chart z.val ∈ range chart))
      (congrArg Subtype.val h)⟩, chartIntoSphereComplement.continuous.subtype_mk _⟩

private theorem chartWithoutPole_embedding : IsEmbedding chartWithoutPole := by
  apply (IsEmbedding.subtypeVal.of_comp_iff).mp
  change IsEmbedding chartIntoSphereComplement
  apply (IsEmbedding.subtypeVal.of_comp_iff).mp
  exact chart_embedding.isEmbedding.comp IsEmbedding.subtypeVal

private theorem chartWithoutPole_surjective : Function.Surjective chartWithoutPole := by
  intro x
  have hx : (x.val : Ambient) ∈ ({north}ᶜ : Set Ambient) := by
    change (x.val : Ambient) ≠ north
    exact fun h ↦ x.property (Subtype.ext (show (x.val : Ambient) = complementPole.val from h))
  obtain ⟨z, hz⟩ := range_chart.symm ▸ hx
  have hz' : z ∈ ChartLinkComplement := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact x.val.property (mem_iUnion_of_mem 0 ⟨u, (congrArg chart hu).trans hz⟩)
    · exact x.val.property (mem_iUnion_of_mem 1 ⟨u, (congrArg chart hu).trans hz⟩)
  exact ⟨⟨z, hz'⟩, Subtype.ext (Subtype.ext hz)⟩

private def chartWithoutPoleHomeomorph :
    ChartLinkComplement ≃ₜ ↥({complementPole}ᶜ : Set LinkComplement) :=
  chartWithoutPole_embedding.toHomeomorphOfSurjective chartWithoutPole_surjective

private theorem linkComplement_open : IsOpen LinkComplement := by
  have h := isClosed_iUnion_of_finite fun i : Fin 2 ↦
    (isCompact_range (link.component i).isSmoothEmbedding.contMDiff.continuous).isClosed
  exact h.isOpen_compl

/-- The plotted crossing cover computes the group of the full spherical link
complement, with the inclusion-induced basepoint (X l.947–955). -/
theorem chartIntoSphereComplement_pi1_bijective (x : ChartLinkComplement) :
    Function.Bijective (FundamentalGroup.map chartIntoSphereComplement x) := by
  let O : Opens Ambient := ⟨LinkComplement, linkComplement_open⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) LinkComplement :=
    show ChartedSpace (EuclideanSpace ℝ (Fin 3)) O from inferInstance
  let : PerfectSpace LinkComplement := ChartedSpace.perfectSpace
    (H := EuclideanSpace ℝ (Fin 3))
  let : PathConnectedSpace ChartLinkComplement := chartLinkComplement_pathConnected
  have hc : IsConnected ({complementPole}ᶜ : Set LinkComplement) := by
    exact (isPathConnected_iff_pathConnectedSpace.mpr
      (chartWithoutPole_surjective.pathConnectedSpace chartWithoutPole.continuous)).isConnected
  let : ConnectedSpace LinkComplement := connectedSpace_iff_univ.mpr
    (((dense_compl_singleton complementPole).closure_eq) ▸ hc.closure)
  have hk := fundamentalGroup_map_subtypeVal_compl_singleton_bijective
    (E := EuclideanSpace ℝ (Fin 3))
    (by norm_num [← Module.finrank_eq_rank, finrank_euclideanSpace_fin])
    complementPole (chartWithoutPole x)
  have he :
      Function.Bijective (FundamentalGroup.map chartWithoutPoleHomeomorph.toContinuousMap x) := by
    have hfun : ⇑(FundamentalGroup.map chartWithoutPoleHomeomorph.toContinuousMap x) =
        ⇑(FundamentalGroup.homeomorphMulEquiv chartWithoutPoleHomeomorph x) := by
      funext p
      rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]
    rw [hfun]
    exact (FundamentalGroup.homeomorphMulEquiv chartWithoutPoleHomeomorph x).bijective
  rw [show chartIntoSphereComplement = (ContinuousMap.subtypeVal _).comp
    chartWithoutPoleHomeomorph.toContinuousMap by rfl, FundamentalGroup.map_comp]
  exact hk.comp he

end

end ExoticS4.KnotBar.Satellite.FourPlat

module

public import ExoticS4.Lib.Movie.BallCharts
import ExoticS4.Lib.Movie.LocalGraphPasting
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Extending supported motions through a parametrized ball

The parametrization of a filling chart is controlled only on a neighbourhood
of the closed unit ball (F l.589–598). Restrict both maps to their common
open chart before extending by identity outside the compact support.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric TauCeti Topology
open scoped Manifold ContDiff

/-- Extend a coordinate motion supported in a compact subset of the region
where β is an injective smooth chart. This retains its action at every
time, including on the transition shell (F l.589–601). -/
theorem exists_motion_in_ballChart {X : ClosedSmooth4}
    {β : E4 → X} {U : TopologicalSpace.Opens E4} (hinj : InjOn β U)
    (hlocal : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t z, z ∈ U → Φ (t, β z) = β (Λ (t, z))) ∧
      ∀ t x, x ∉ β '' K → Φ (t, x) = x :=
  let χ := fun z : U => β z
  have hc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ χ :=
    fun z => (isLocalDiffeomorph_subtype_val z).comp (hg := hlocal z z.property)
  have he : IsOpenEmbedding χ := hc.isLocalHomeomorph.isOpenEmbedding_of_injective
    (fun x y h => Subtype.ext (hinj x.property y.property h))
  let KU := (Subtype.val : U → E4) ⁻¹' K
  have hpre : Subtype.val '' KU = K := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hKU]
  have hcompact : IsCompact KU := IsEmbedding.subtypeVal.isCompact_iff.mpr (hpre.symm ▸ hK)
  let ⟨ΛU, hΛU⟩ := exists_diffeotopy_restrictOpen Λ U hKU hfix
  let ⟨Φ, hΦ, hout⟩ := Diffeotopy.exists_extend_of_isCompact hc he ΛU hcompact
    (fun t z hz => Subtype.ext ((hΛU t z).trans (hfix t z hz)))
  ⟨Φ, fun t z hz => (hΦ t ⟨z, hz⟩).trans (congrArg β (hΛU t ⟨z, hz⟩)),
    fun t x hx => hout t x (fun ⟨z, hz, hzx⟩ => hx ⟨z, hz, hzx⟩)⟩

end ExoticS4.Movie

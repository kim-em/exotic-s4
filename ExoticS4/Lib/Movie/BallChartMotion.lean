module

public import ExoticS4.Lib.Movie.BallCharts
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

section Restriction

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "J" => 𝓘(ℝ, D)

/-- A diffeotopy supported inside an open chart restricts to that chart. -/
theorem exists_diffeotopy_restrictOpen (Λ : Diffeotopy J ∞ D)
    (U : TopologicalSpace.Opens D) {K : Set D} (hKU : K ⊆ U)
    (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ ΛU : Diffeotopy J ∞ U, ∀ t z, (ΛU (t, z) : D) = Λ (t, (z : D)) := by
  have hmap (t : unitInterval) (z : U) : Λ (t, (z : D)) ∈ U := by
    by_contra hn
    have hsame := hfix t (Λ (t, (z : D))) (fun hk => hn (hKU hk))
    have he := congrArg (fun y => Λ.symm (t, y)) hsame
    rw [Λ.symm_apply_mk_apply, Λ.symm_apply_mk_apply] at he
    exact hn (he.symm ▸ z.property)
  have hmapInv (t : unitInterval) (z : U) : Λ.symm (t, (z : D)) ∈ U := by
    by_contra hn
    have hsame := hfix t (Λ.symm (t, (z : D))) (fun hk => hn (hKU hk))
    rw [Λ.apply_mk_symm_apply] at hsame
    exact hn (hsame ▸ z.property)
  let w (p : unitInterval × U) : unitInterval × D := (p.1, p.2.val)
  have hw : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ w :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)
  let φ (p : unitInterval × U) : U := ⟨Λ (w p), hmap p.1 p.2⟩
  let ψ (p : unitInterval × U) : U := ⟨Λ.symm (w p), hmapInv p.1 p.2⟩
  have hφ : ContMDiff ((𝓡∂ 1).prod J) J ∞ φ :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (Λ.contMDiff.comp hw)
  have hψ : ContMDiff ((𝓡∂ 1).prod J) J ∞ ψ :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (Λ.symm.contMDiff.comp hw)
  let d : (unitInterval × U) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯ (unitInterval × U) :=
    { toEquiv := ⟨fun p => (p.1, φ p), fun p => (p.1, ψ p),
        fun p => Prod.ext rfl (Subtype.ext (Λ.symm_apply_mk_apply p.1 (p.2 : D))),
        fun p => Prod.ext rfl (Subtype.ext (Λ.apply_mk_symm_apply p.1 (p.2 : D)))⟩
      contMDiff_toFun := contMDiff_fst.prodMk hφ
      contMDiff_invFun := contMDiff_fst.prodMk hψ }
  exact ⟨⟨d, fun _ => rfl, fun z => Subtype.ext (Λ.apply_zero (z : D))⟩, fun _ _ => rfl⟩

end Restriction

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

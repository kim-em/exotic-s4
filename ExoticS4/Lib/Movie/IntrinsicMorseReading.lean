/-
Exact-height framed Morse readings from intrinsic slabs (F l.583–598).
-/
module

public import ExoticS4.Lib.Movie.MorseGraphReading
public import ExoticS4.Lib.Movie.RelativeTube
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# Intrinsic Morse readings

Use the filling's defining function as the ordered normal coordinate in a
tube around the continued sheet. Compose the tube's base coordinate with
the intrinsic slab chart. The height on the zero fibre is the intrinsic
Morse function in these coordinates, so the parameter-dependent Morse
normalization applies to the original defining function.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.RegularContinuation

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology

variable {S : SurfaceData E4} {hole : Set E4} (C : RegularContinuation S hole)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open MorseModel (Domain FramedGraphPlacement Kind)

/-- F l.583–598. The original ordered normal coordinates can be extended
over the intrinsic chart of an elementary slab. The zero fibre inherits
the slab's critical point and its Morse index. -/
theorem exists_intrinsicNormalCoordinates (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V)
    {a b : ℝ} :
    letI := C.chartedSpace
    let h : C.sheet.carrier → ℝ := fun p => (A p.val).1
    ∀ D : ElementaryMorseSlab 𝓘(ℝ, Fin 2 → ℝ) h a b,
      ∀ W : Set (SlabSpace V), IsOpen W → A D.point.val ∈ W →
      ∃ φ : OpenPartialHomeomorph (SlabSpace V) (E2 × Domain),
        A D.point.val ∈ φ.source ∧ φ.source ⊆ W ∧ φ (A D.point.val) = (0, 0) ∧
        ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        (∀ p ∈ φ.source, (φ p).1 = S.f (A.symm p)) ∧
        let g : Domain → ℝ := fun v => (φ.symm (0, v)).1
        IsNondegenerateCriticalPoint g 0 ∧
          morseIndex g 0 = manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) h D.point := by
  let := C.chartedSpace
  let := C.isManifold
  intro h D W hW hxW
  let : Nonempty C.sheet.carrier := ⟨D.point⟩
  obtain ⟨U, Φ, htarget, hnormal, hcore⟩ := C.exists_framedCoordinates
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ≃L[ℝ] Domain :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Domain, Module.finrank_prod])).toContinuousLinearEquiv
  let κ := D.chart.trans e.toDiffeomorph.toPartialDiffeomorph
  have hk : D.point ∈ κ.source := by
    simpa [κ, PartialDiffeomorph.trans_toPartialEquiv] using D.mem_source
  have hk0 : κ D.point = 0 := by
    simp [κ, PartialDiffeomorph.trans_toPartialEquiv, D.centered]
  have h0 : (0 : Domain) ∈ κ.target := hk0 ▸ κ.map_source hk
  have hκinv : κ.symm 0 = D.point := hk0 ▸ κ.left_inv hk
  have hU : Nonempty U := ⟨Φ.symm (D.point, 0)⟩
  have hC : Nonempty C.domain := ⟨(Φ.symm (D.point, 0) : C.domain)⟩
  let swap := (Diffeomorph.prodComm 𝓘(ℝ, E2) 𝓘(ℝ, Domain) E2 Domain ∞).toPartialDiffeomorph
  let j := swap.trans (κ.symm.prod (Diffeomorph.refl 𝓘(ℝ, E2) E2 ∞).toPartialDiffeomorph)
  let ιU := PartialDiffeomorph.subtypeVal (𝓡 4) ∞ U hU
  let ιC := PartialDiffeomorph.subtypeVal (𝓡 4) ∞ C.domain hC
  let ψ := (j.trans Φ.symm).trans ((ιU.trans ιC).trans A.toPartialDiffeomorph)
  have hψ_source (v : Domain) (hv : v ∈ κ.target) : ((0 : E2), v) ∈ ψ.source := by
    simp [ψ, j, swap, ιU, ιC, PartialDiffeomorph.trans_toPartialEquiv, hv, htarget]
  have hj (p : E2 × Domain) : j p = (κ.symm p.2, p.1) := by
    simp [j, swap, PartialDiffeomorph.trans_toPartialEquiv]
  have hψ (p : E2 × Domain) : ψ p = A (Φ.symm (κ.symm p.2, p.1) : C.domain) := by
    simp [ψ, ιU, ιC, PartialDiffeomorph.trans_toPartialEquiv, hj]
  have hψ_core (v : Domain) : ψ (0, v) = A (κ.symm v).val :=
    (hψ (0, v)).trans (congrArg A (hcore (κ.symm v)))
  have hψ0 : ψ (0, 0) = A D.point.val := (hψ_core 0).trans (congrArg (fun p => A p.val) hκinv)
  have hx : A D.point.val ∈ ψ.target := hψ0 ▸ ψ.map_source (hψ_source 0 h0)
  let φ := ψ.symm.toOpenPartialHomeomorph.restrOpen W hW
  have hxφ : A D.point.val ∈ φ.source := ⟨hx, hxW⟩
  have hφ0 : φ (A D.point.val) = (0, 0) := hψ0 ▸ ψ.left_inv (hψ_source 0 h0)
  refine ⟨φ, hxφ, inter_subset_right, hφ0, ?_, ?_, ?_, ?_⟩
  · have hs := (contMDiffOn_prod_iff _).mp
      (contMDiffOn_prod_modelWithCornersSelf_iff.mp ψ.symm.contMDiffOn)
    exact (hs.1.contDiffOn.prodMk hs.2.contDiffOn).mono inter_subset_left
  · have hs := (contMDiffOn_prod_iff _).mp
      (contMDiffOn_prod_modelWithCornersSelf_iff.mp ψ.contMDiffOn)
    exact (hs.1.contDiffOn.prodMk hs.2.contDiffOn).mono inter_subset_left
  · intro p hp
    have hφp : φ p ∈ ψ.source := (φ.map_source hp).1
    have ht : (κ.symm (φ p).2, (φ p).1) ∈ Φ.target := hj (φ p) ▸ hφp.1.2
    have he : ψ (φ p) = p := φ.left_inv hp
    have hf : S.f (A.symm (ψ (φ p))) = (φ p).1 := by
      simpa only [hψ, A.symm_apply_apply] using hnormal _ ht
    exact hf.symm.trans (congrArg (S.f ∘ A.symm) he)
  · have hheight : (fun v : Domain => (φ.symm (0, v)).1) = h ∘ κ.symm :=
      funext fun v => congrArg Prod.fst (hψ_core v)
    dsimp only
    rw [hheight]
    have hl := κ.symm.isLocalDiffeomorphAt 𝓘(ℝ, Domain) 𝓘(ℝ, Fin 2 → ℝ) ∞ h0
    have hn := (hl.isManifoldNondegenerateCriticalPoint_comp_iff (by simp) (f := h)).mpr
      (hκinv.symm ▸ D.nondegenerate)
    have hi := hl.manifoldMorseIndex_comp (by simp)
      (hκinv.symm ▸ D.nondegenerate.contMDiffAt) (hκinv.symm ▸ D.critical)
    refine ⟨?_, ?_⟩
    · simpa only [isManifoldNondegenerateCriticalPoint_iff, extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, comp_id, id_eq] using hn
    · rw [hκinv] at hi
      simpa only [manifoldMorseIndex_def (I := 𝓘(ℝ, Domain)), extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, comp_id, id_eq] using hi

/-- F l.583–598. Place the cup, saddle or cap of an intrinsic Morse slab
in a hole-free reading window. The placement retains the original height,
carrier and ordered defining equation, including off-sheet normal values. -/
theorem exists_intrinsicFramedGraphPlacement
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) {a b : ℝ} :
    letI := C.chartedSpace
    let h : C.sheet.carrier → ℝ := fun p => (A p.val).1
    ∀ D : ElementaryMorseSlab 𝓘(ℝ, Fin 2 → ℝ) h a b,
      ∀ W : Set (SlabSpace V), IsOpen W → A D.point.val ∈ W →
        (∀ p ∈ W, A.symm p ∉ hole) →
        ∃ (kind : Kind) (G : FramedGraphPlacement kind (S.map A.toEquiv) (A D.point.val)),
          kind.index = manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) h D.point ∧
          G.chart.source ⊆ W ∩ Prod.fst ⁻¹' Ioo a b := by
  let := C.chartedSpace
  intro h D W hW hxW hclear
  let x := A D.point.val
  let O := W ∩ Prod.fst ⁻¹' Ioo a b
  have hO : IsOpen O := hW.inter (isOpen_Ioo.preimage continuous_fst)
  have hxO : x ∈ O := ⟨hxW, D.height_mem⟩
  obtain ⟨φ, hxφ, hsub, hcenter, hφ, hφinv, hN, hMorse, hIndex⟩ :=
    C.exists_intrinsicNormalCoordinates A D O hO hxO
  have hcenter' : φ x = (0, 0) := hcenter
  have hx0 : (S.map A.toEquiv).f x = 0 := by
    change S.f (A.symm (A D.point.val)) = 0
    rw [A.symm_apply_apply]
    exact D.point.property.2
  have hdomain : IsOpen (A.symm ⁻¹' (C.domain : Set E4)) :=
    C.domain.isOpen.preimage A.symm.continuous
  have hxD : x ∈ A.symm ⁻¹' (C.domain : Set E4) := by
    change A.symm (A D.point.val) ∈ C.domain
    rw [A.symm_apply_apply]
    exact D.point.property.1
  have hnear : ∀ᶠ p in 𝓝 x, p ∈ A.symm ⁻¹' (C.domain : Set E4) :=
    hdomain.mem_nhds hxD
  have hwin : ∀ᶠ p in 𝓝 x, p ∈ W := hW.mem_nhds hxW
  have hzero : ∀ᶠ p in 𝓝 x, p ∈ (S.map A.toEquiv).carrier ↔ (S.map A.toEquiv).f p = 0 :=
    (hnear.and hwin).mono fun p hp => by
      change p ∈ A '' S.carrier ↔ S.f (A.symm p) = 0
      have hcarrier : p ∈ A '' S.carrier ↔ A.symm p ∈ S.carrier :=
        ⟨fun ⟨y, hy, he⟩ => he ▸ (A.symm_apply_apply y).symm ▸ hy,
          fun hy => ⟨A.symm p, hy, A.apply_symm_apply p⟩⟩
      exact hcarrier.trans ((C.carrier_iff _).trans
        ⟨fun h => h.2.1, fun h => ⟨hp.1, h, hclear p hp.2⟩⟩)
  have hcrit : fderiv ℝ (fun v => (φ.symm ((φ x).1, v)).1) (φ x).2 = 0 := by
    rw [hcenter']
    exact hMorse.fderiv_eq_zero
  have hH : (fderiv ℝ (fderiv ℝ (fun v => (φ.symm ((φ x).1, v)).1)) (φ x).2).IsInvertible := by
    rw [hcenter']
    exact hMorse.isInvertible
  obtain ⟨kind, G, hkind, hg⟩ := MorseModel.exists_framedGraphPlacement_of_coordinates
    (S.map A.toEquiv) φ hxφ hφ hφinv hN hcrit hH hx0 hzero
  rw [hcenter'] at hkind
  exact ⟨kind, G, hkind.trans hIndex, hg.trans hsub⟩

end ExoticS4.Movie.RegularContinuation

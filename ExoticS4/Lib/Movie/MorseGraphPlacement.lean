/-
Placing framed Morse graphs at the original movie height (F l.582–598).
-/
module

public import ExoticS4.Lib.Movie.MorsePlacedCore
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Exact-height Morse graph placement

A movie height with no ambient critical points at the event forces its
normal-fibre critical-value function to have a nonzero derivative. Read that
function as the first of two local coordinates on the ordered normal space.
Then the usual cup, saddle or cap graph sits at the actual height, and the
inverse normal chart reads the original ordered defining values off the graph.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology Manifold

private theorem height_at_zero (kind : Kind) : height kind (0 : Domain) = 0 := by
  cases kind <;> simp [height]

private theorem hasFDerivAt_height_zero (kind : Kind) :
    HasFDerivAt (𝕜 := ℝ) (height kind) 0 (0 : Domain) := by
  let dx := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Domain))
  let dy := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Domain))
  cases kind
  · change HasFDerivAt ((fun p : Domain => p.1 ^ 2) + fun p => p.2 ^ 2) 0 0
    simpa using (dx.pow 2).add (dy.pow 2)
  · change HasFDerivAt ((Prod.fst : Domain → ℝ) * Prod.snd) 0 0
    simpa using dx.mul dy
  · change HasFDerivAt (-((fun p : Domain => p.1 ^ 2) + fun p => p.2 ^ 2)) 0 0
    simpa using ((dx.pow 2).add (dy.pow 2)).neg

private theorem exists_normalValueChart {c : E2 → ℝ} {U : Set E2}
    (hU : IsOpen U) (h0U : 0 ∈ U) (hc : ContDiffOn ℝ ∞ c U)
    (hne : fderiv ℝ c 0 ≠ 0) :
    ∃ σ : OpenPartialHomeomorph E2 (ℝ × ℝ), 0 ∈ σ.source ∧
      σ 0 = (c 0, 0) ∧ (∀ n, (σ n).1 = c n) ∧
      ContDiffOn ℝ ∞ σ σ.source ∧ ContDiffOn ℝ ∞ σ.symm σ.target := by
  let L := fderiv ℝ c 0
  obtain ⟨q, e, he⟩ := exists_isInvertible_prod_ker_of_surjective
    (ContinuousLinearMap.surjective_iff_ne_zero.mpr (show L ≠ 0 from hne))
  have hk : Module.finrank ℝ L.ker = 1 := by
    have hr : 2 = 1 + Module.finrank ℝ L.ker := by
      simpa only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] using
        e.toLinearEquiv.finrank_eq
    omega
  let k : L.ker ≃L[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq _ _ (hk.trans (Module.finrank_self ℝ).symm)).toContinuousLinearEquiv
  let C := e.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr k)
  let g : E2 → ℝ × ℝ := fun n => (c n, k (q n))
  have hg : ContDiffOn ℝ ∞ g U := hc.prodMk (k.contDiff.comp q.contDiff).contDiffOn
  have heq : (C : E2 →L[ℝ] ℝ × ℝ) = L.prod ((k : L.ker →L[ℝ] ℝ).comp q) := by
    apply ContinuousLinearMap.ext
    intro n
    change ((e n).1, k (e n).2) = (L n, k (q n))
    rw [show e n = (L n, q n) from congrArg (fun M : E2 →L[ℝ] ℝ × L.ker => M n) he]
  have hd : HasFDerivAt g (C : E2 →L[ℝ] ℝ × ℝ) 0 :=
    heq.symm ▸ (((hc.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (k.hasFDerivAt.comp 0 q.hasFDerivAt))
  obtain ⟨σ, hσ, hσ0, hσU, hσinv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hU h0U (by simp) hd.fderiv.symm
  exact ⟨σ, hσ0, by simp [hσ, g], fun n => congrArg Prod.fst (congrFun hσ n),
    hσ.symm ▸ hg.mono hσU, hσinv⟩

/-- F l.583–598. The ambient graph reads the full ordered normal value by
inverting the chart of the critical-value function in the two normal
coordinates of the translated quadratic graph. -/
def graphDefiningMap (kind : Kind) (σ : OpenPartialHomeomorph E2 (ℝ × ℝ))
    (p : Ambient) : E2 :=
  σ.symm (p.1 - height kind p.2.1, p.2.2)

private theorem graphDefiningMap_eq_zero_iff (kind : Kind)
    (σ : OpenPartialHomeomorph E2 (ℝ × ℝ)) (h0 : 0 ∈ σ.source) {t : ℝ}
    (ht : σ 0 = (t, 0)) {p : Ambient}
    (hp : (p.1 - height kind p.2.1, p.2.2) ∈ σ.target) :
    graphDefiningMap kind σ p = 0 ↔ p.1 = t + height kind p.2.1 ∧ p.2.2 = 0 := by
  rw [graphDefiningMap, ← σ.left_inv h0, σ.symm.injOn.eq_iff hp (σ.map_source h0)]
  rw [ht, Prod.mk.injEq, sub_eq_iff_eq_add]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : SlabSpace V → E2} {x : SlabSpace V}

/-- F l.583–598. Put a normalized event into the actual ambient height
coordinates. The placed graph has the frozen quadratic carrier, translated
to its actual event height. The smooth placement transports the complete
original ordered defining map on an open domain. -/
theorem exists_exactHeightGraphPlacement (kind : Kind)
    (K : MorseHeightChart Prod.fst N x 2 kind.index) (hzero : N x = 0) :
    ∃ (σ : OpenPartialHomeomorph E2 (ℝ × ℝ))
      (Φ : OpenPartialHomeomorph (SlabSpace V) Ambient),
      x ∈ Φ.source ∧ Φ.source ⊆ K.chart.source ∧ Φ x = (x.1, 0, 0) ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ContDiffOn ℝ ∞ (graphDefiningMap kind σ) Φ.target ∧
      (∀ z ∈ Φ.source, (Φ z).1 = z.1 ∧ graphDefiningMap kind σ (Φ z) = N z) ∧
      ∀ p ∈ Φ.target,
        graphDefiningMap kind σ p = 0 ↔ p.1 = x.1 + height kind p.2.1 ∧ p.2.2 = 0 := by
  obtain ⟨ψ, hsource, hcenter, hψ, hψinv, hvalues⟩ := exists_coreCoordinates kind K
  have hx : x ∈ ψ.source := hsource.symm ▸ K.mem_source
  have hψ0 : ψ x = (0, 0) := hcenter.trans (congrArg (·, (0 : Domain)) hzero)
  have hψ00 : ((0 : E2), (0 : Domain)) ∈ ψ.target := hψ0 ▸ ψ.map_source hx
  let U := (fun n : E2 => (n, (0 : Domain))) ⁻¹' ψ.target
  have hU : IsOpen U := ψ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hc : ContDiffOn ℝ ∞ K.criticalValue U :=
    ((contDiff_fst.comp_contDiffOn hψinv).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hn => hn)).congr fun n hn =>
      have hr := ψ.right_inv hn
      have hv := hvalues (ψ.symm (n, 0)) (ψ.map_target hn)
      (by simpa only [Function.comp_apply, id_eq, ← hv.1, hr, height_at_zero, add_zero]
        using hv.2.symm)
  have hne : fderiv ℝ K.criticalValue 0 ≠ 0 := by
    intro hz
    have hψd := ((hψ.contDiffAt (ψ.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
    have hcd : HasFDerivAt (𝕜 := ℝ) K.criticalValue 0 (ψ x).1 := by
      simpa only [hψ0, hz] using ((hc.contDiffAt
        (hU.mem_nhds hψ00)).differentiableAt (by simp)).hasFDerivAt
    have hqd : HasFDerivAt (𝕜 := ℝ) (height kind) 0 (ψ x).2 := by
      simpa only [hψ0] using hasFDerivAt_height_zero kind
    have hlocal : (Prod.fst : SlabSpace V → ℝ) =ᶠ[𝓝 x]
        fun z => K.criticalValue (ψ z).1 + height kind (ψ z).2 :=
      (show ∀ᶠ z in 𝓝 x, z ∈ ψ.source from ψ.open_source.mem_nhds hx).mono fun z hz =>
        (hvalues z hz).2.trans (congrArg (K.criticalValue · + height kind (ψ z).2)
          (hvalues z hz).1.symm)
    have hd : HasFDerivAt (𝕜 := ℝ) (Prod.fst : SlabSpace V → ℝ) 0 x := by
      simpa only [zero_comp, zero_add] using
        (((hcd.comp x hψd.fst).add (hqd.comp x hψd.snd)).congr_of_eventuallyEq hlocal)
    exact zero_ne_one (congrArg (fun L : SlabSpace V →L[ℝ] ℝ => L (1, 0))
      (hd.fderiv.symm.trans (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv))
  obtain ⟨σ, hσ0, hσcenter, hσfirst, hσ, hσinv⟩ := exists_normalValueChart hU hψ00 hc hne
  let θ := σ.prod (OpenPartialHomeomorph.refl Domain)
  let Λ : ((ℝ × ℝ) × Domain) ≃ₜ Ambient :=
    (Homeomorph.prodComm _ _).trans (tube kind).toHomeomorph
  let Φ := (ψ.trans θ).transHomeomorph Λ
  have hΦx : x ∈ Φ.source := ⟨hx,
    show ψ x ∈ θ.source from hψ0.symm ▸ ⟨hσ0, mem_univ _⟩⟩
  have hθ : ContDiffOn ℝ ∞ θ θ.source :=
    (hσ.comp (contDiffOn_fst : ContDiffOn ℝ ∞ Prod.fst θ.source)
      (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have hθinv : ContDiffOn ℝ ∞ θ.symm θ.target :=
    (hσinv.comp (contDiffOn_fst : ContDiffOn ℝ ∞ Prod.fst θ.target)
      (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have hΛ : ContDiff ℝ ∞ Λ :=
    (tube kind).contMDiff.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  have hΛinv : ContDiff ℝ ∞ Λ.symm :=
    (contDiff_snd.prodMk contDiff_fst).comp (tube kind).symm.contMDiff.contDiff
  have hΦ : ContDiffOn ℝ ∞ Φ Φ.source :=
    hΛ.comp_contDiffOn (hθ.comp (hψ.mono inter_subset_left) inter_subset_right)
  have hΦinv : ContDiffOn ℝ ∞ Φ.symm Φ.target :=
    (hψinv.comp (hθinv.mono inter_subset_left) inter_subset_right).comp hΛinv.contDiffOn
      (fun _ hp => hp)
  have hΦapply (z : SlabSpace V) :
      Φ z = ((σ (ψ z).1).1 + height kind (ψ z).2, (ψ z).2, (σ (ψ z).1).2) := rfl
  let read (p : Ambient) := (p.1 - height kind p.2.1, p.2.2)
  have hread (z : SlabSpace V) : read (Φ z) = σ (ψ z).1 := by
    rw [hΦapply]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  have htarget : MapsTo read Φ.target σ.target := fun p hp => by
    rw [← Φ.right_inv hp, hread]
    exact σ.map_source (Φ.map_target hp).2.1
  have hreadSmooth : ContDiff ℝ ∞ read :=
    (contDiff_fst.sub ((smooth_height kind).comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hvalue : K.criticalValue 0 = x.1 := by
    simpa only [hzero] using K.center_value
  refine ⟨σ, Φ, hΦx, fun _ hz => hsource ▸ hz.1, ?_, hΦ, hΦinv,
    hσinv.comp hreadSmooth.contDiffOn htarget, ?_, ?_⟩
  · simp only [hΦapply, hψ0, hσcenter, height_at_zero,
      add_zero, hvalue]
  · intro z hz
    exact ⟨by simp only [hΦapply, hσfirst, hvalues z hz.1],
      ((congrArg σ.symm (hread z)).trans (σ.left_inv hz.2.1)).trans (hvalues z hz.1).1⟩
  · exact fun p hp => graphDefiningMap_eq_zero_iff kind σ hσ0 (hσcenter.trans
      (congrArg (·, (0 : ℝ)) hvalue)) (htarget hp)

/-- F l.583–598. The translated quadratic clip, restricted to the open target
of its placement chart, with the full ordered normal map. -/
def framedGraph (kind : Kind) (σ : OpenPartialHomeomorph E2 (ℝ × ℝ)) (t : ℝ)
    (region : Set Ambient) : SurfaceData Ambient :=
  ⟨{p | p ∈ region ∧ p.1 = t + height kind p.2.1 ∧ p.2.2 = 0}, graphDefiningMap kind σ⟩

/-- F l.583–598. A local reference graph with its placement of an actual
framed zero germ in the original movie height. -/
structure FramedGraphPlacement (kind : Kind) (S : SurfaceData (SlabSpace V))
    (x : SlabSpace V) where
  /-- The normal coordinate change records the critical-value function. -/
  normalChart : OpenPartialHomeomorph E2 (ℝ × ℝ)
  /-- The comparison from the actual ambient coordinates to the graph. -/
  chart : OpenPartialHomeomorph (SlabSpace V) Ambient
  mem_source : x ∈ chart.source
  center : chart x = (x.1, 0, 0)
  smooth : ContDiffOn ℝ ∞ chart chart.source
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target
  smooth_normal : ContDiffOn ℝ ∞ (framedGraph kind normalChart x.1 chart.target).f chart.target
  reads : ∀ z ∈ chart.source, (chart z).1 = z.1 ∧
    (z ∈ S.carrier ↔ chart z ∈ (framedGraph kind normalChart x.1 chart.target).carrier) ∧
    (framedGraph kind normalChart x.1 chart.target).f (chart z) = S.f z

/-- F l.583–598. An actual hole-free framed zero germ with a normalized
Morse chart has a placed reference clip. The placement matches the original
carrier and all normal values through its open domain, at the original
heights. -/
theorem exists_framedGraphPlacement (kind : Kind) (S : SurfaceData (SlabSpace V))
    (K : MorseHeightChart Prod.fst S.f x 2 kind.index) (hx0 : S.f x = 0)
    (hzero : ∀ᶠ z in 𝓝 x, z ∈ S.carrier ↔ S.f z = 0) :
    ∃ G : FramedGraphPlacement kind S x, G.chart.source ⊆ K.chart.source := by
  obtain ⟨σ, Φ, hx, hsub, hcenter, hs, ht, hf, hnormal, hgraph⟩ :=
    exists_exactHeightGraphPlacement kind K hx0
  obtain ⟨U, hUzero, hU, hxU⟩ := mem_nhds_iff.mp hzero
  let φ := Φ.restrOpen U hU
  refine ⟨⟨σ, φ, ⟨hx, hxU⟩, hcenter,
    hs.mono inter_subset_left, ht.mono inter_subset_left, hf.mono inter_subset_left, ?_⟩,
    fun _ hz => hsub hz.1⟩
  intro z hz
  have hn := hnormal z hz.1
  have he := hgraph (Φ z) (Φ.map_source hz.1)
  have hzGraph := (hUzero hz.2).trans ((congrArg (· = 0) hn.2).symm.to_iff.trans he)
  exact ⟨hn.1, ⟨fun hzS => ⟨φ.map_source hz, hzGraph.mp hzS⟩,
    fun hzG => hzGraph.mpr hzG.2⟩, hn.2⟩

/-- F l.583–598. Construct the placed reference core from the actual
normal coordinates and Morse data of the zero fibre. The Morse index
selects among cup, saddle and cap. No normalized ambient chart is needed as
an input. -/
theorem exists_framedGraphPlacement_of_coordinates (S : SurfaceData (SlabSpace V))
    (φ : OpenPartialHomeomorph (SlabSpace V) (E2 × Domain)) (hx : x ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφinv : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hN : ∀ z ∈ φ.source, (φ z).1 = S.f z)
    (hcrit : fderiv ℝ (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v ↦ (φ.symm ((φ x).1, v)).1)) (φ x).2).IsInvertible)
    (hx0 : S.f x = 0) (hzero : ∀ᶠ z in 𝓝 x, z ∈ S.carrier ↔ S.f z = 0) :
    ∃ (kind : Kind) (G : FramedGraphPlacement kind S x),
      kind.index = TauCeti.morseIndex (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2 ∧
      G.chart.source ⊆ φ.source := by
  let n := TauCeti.morseIndex (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2
  have hdim : Module.finrank ℝ Domain = 2 := by simp [Domain, Module.finrank_prod]
  have hn : n ≤ 2 := hdim ▸ TauCeti.morseIndex_le_finrank
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  obtain ⟨kind, hk⟩ : ∃ kind : Kind, kind.index = n :=
    hn'.elim (fun h => ⟨.birth, h.symm⟩)
      (fun h => h.elim (fun h => ⟨.saddle, h.symm⟩) (fun h => ⟨.death, h.symm⟩))
  obtain ⟨K, hsub, _⟩ := exists_morseHeightChart_of_coordinates φ hx hφ hφinv hN
    contDiff_fst.contDiffOn hcrit hH
  let Fits (d i : ℕ) := ∃ L : MorseHeightChart Prod.fst S.f x d i, L.chart.source ⊆ φ.source
  have hFits : Fits (Module.finrank ℝ Domain) n := ⟨K, hsub⟩
  obtain ⟨K', hsub'⟩ : Fits 2 kind.index := (congrArg₂ Fits hdim hk.symm) ▸ hFits
  obtain ⟨G, hG⟩ := exists_framedGraphPlacement kind S K' hx0 hzero
  exact ⟨kind, G, hk, hG.trans hsub'⟩

end ExoticS4.Movie.MorseModel

/-
Projection and open-chart adapters for supported perturbations (GM.3, F l.599-601).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDiagonal
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Adapters from actual projection and surface atlas data

A surjective finite-dimensional projection has a constructed continuous linear
right inverse. Open-domain smooth coordinate restrictions can be globalized near
compact cores, preserving their full local germs. These adapters remove two
supplied inputs of `ProjectionDiagonal.lean`; they do not assert flag genericity.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- A continuous linear splitting constructed from projection surjectivity. -/
def projectionLift (π : V →L[ℝ] W) (hπ : Surjective π) : W →L[ℝ] V :=
  (ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hπ).rightInverse

omit [FiniteDimensional ℝ V] in
/-- No supplied splitting or derivative-surjectivity input is needed. -/
theorem projectionLift_rightInverse (π : V →L[ℝ] W) (hπ : Surjective π) :
    RightInverse (projectionLift π hπ) π :=
  (ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hπ).rightInverse_rightInverse

/-- F l.599-601: the double-point atlas perturbation only needs a surjective
projection. Its continuous linear splitting is constructed, not supplied. -/
theorem exists_supportedProjectionAtlasPerturbation_of_surjective
    {ι : Type*} [Countable ι] (π : V →L[ℝ] W) (hπ : Surjective π)
    (e e₁ : ι → ℝ × X → V) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (he₁ : ∀ i, ContDiff ℝ ∞ (e₁ i))
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ι → Set (ℝ × (X × X)))
    (h₀ : ∀ i z, z ∈ Q i → (z.1, e i (z.1, z.2.1)) ∈ K)
    (h₁ : ∀ i z, z ∈ Q i → (z.1, e₁ i (z.1, z.2.2)) ∈ K)
    (hne : ∀ i z, z ∈ Q i → e i (z.1, z.2.1) ≠ e₁ i (z.1, z.2.2))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ P : SupportedProjectionAtlasPerturbation π e e₁ Q U, P.bound < ε :=
  exists_supportedProjectionAtlasPerturbation π (projectionLift π hπ)
    (projectionLift_rightInverse π hπ) e e₁ he he₁ hU hK hKU Q h₀ h₁ hne ε hε

omit [FiniteDimensional ℝ V] in
/-- An open-domain smooth map admits a global smooth extension agreeing on a
neighborhood of each point of a compact core. Full jets, not just values, agree. -/
theorem exists_contDiff_extension_near_compact {f : X → V} {O C : Set X}
    (hf : ContDiffOn ℝ ∞ f O) (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ g : X → V, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x ∈ C, g =ᶠ[𝓝 x] f := by
  obtain ⟨b, hb, -, hbone, hbc, hbs⟩ :=
    hC.exists_contDiff_cutoff_eventuallyEq_one hO hCO
  refine ⟨fun x => b x • f x,
    hf.contDiff_smul_of_tsupport_subset hO hb.contDiffOn hbs, hbc.smul_right, ?_⟩
  exact fun x hx => (hbone x hx).mono fun y hy => by simp only [hy, one_smul]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
/-- The actual chart restriction of a jointly smooth embedded family is smooth
on its open coordinate domain. No separately supplied smooth restriction is needed. -/
theorem contDiffOn_family_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ, X) ∞ M]
    {A : ℝ × M → V}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, X)) 𝓘(ℝ, V) ∞ A) (p : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => A (z.1, (chartAt X p).symm z.2))
      (univ ×ˢ (chartAt X p).target) := by
  have h := hA.comp_contMDiffOn (contMDiffOn_fst.prodMk
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, X)) (x := p)).comp (s := univ ×ˢ (chartAt X p).target) contMDiffOn_snd
      (fun _ hz => hz.2)))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] in
/-- Local source-coordinate agreement preserves the full actual projected
double-point equation near the configuration, including all derivatives. -/
theorem sheetDifference_eventuallyEq
    (π : V →L[ℝ] W) {e e₁ f f₁ : ℝ × X → V}
    (u : ℝ × V → V) (z : ℝ × (X × X))
    (h₀ : e =ᶠ[𝓝 (z.1, z.2.1)] f) (h₁ : e₁ =ᶠ[𝓝 (z.1, z.2.2)] f₁) :
    sheetDifference π e e₁ u =ᶠ[𝓝 z] sheetDifference π f f₁ u := by
  exact ((h₀.comp_tendsto (continuous_fst.prodMk continuous_snd.fst).continuousAt).and
    (h₁.comp_tendsto (continuous_fst.prodMk continuous_snd.snd).continuousAt)).mono
      fun q hq => by
        simp only [Function.comp_apply] at hq
        simp only [sheetDifference, hq.1, hq.2]

/-- Reuse a common ambient perturbation on original open-domain restrictions
whose germs agree with the smooth extensions used to construct it. -/
def SupportedProjectionAtlasPerturbation.congr {ι : Type*}
    {π : V →L[ℝ] W} {e e₁ f f₁ : ι → ℝ × X → V}
    {Q : ι → Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedProjectionAtlasPerturbation π e e₁ Q U)
    (h₀ : ∀ i z, z ∈ Q i → e i =ᶠ[𝓝 (z.1, z.2.1)] f i)
    (h₁ : ∀ i z, z ∈ Q i → e₁ i =ᶠ[𝓝 (z.1, z.2.2)] f₁ i) :
    SupportedProjectionAtlasPerturbation π f f₁ Q U := by
  refine ⟨P.displacement, P.smooth, P.compact, P.support, P.bound, P.lipschitz, P.small, ?_⟩
  exact fun i z hz hzero =>
    let h := sheetDifference_eventuallyEq π P.displacement z (h₀ i z hz) (h₁ i z hz)
    (h.fderiv_eq (𝕜 := ℝ)) ▸ P.transverse i z hz (h.self_of_nhds.trans hzero)

/-- F l.599-601: one supported perturbation for countably many open-domain
coordinate restrictions. Only local smoothness near supplied compact source
cores is needed; global extensions and their derivative agreement are constructed. -/
theorem exists_supportedProjectionAtlasPerturbation_open
    {ι : Type*} [Countable ι] (π : V →L[ℝ] W) (hπ : Surjective π)
    (e e₁ : ι → ℝ × X → V) (O O₁ C C₁ : ι → Set (ℝ × X))
    (he : ∀ i, ContDiffOn ℝ ∞ (e i) (O i))
    (he₁ : ∀ i, ContDiffOn ℝ ∞ (e₁ i) (O₁ i))
    (hO : ∀ i, IsOpen (O i)) (hO₁ : ∀ i, IsOpen (O₁ i))
    (hC : ∀ i, IsCompact (C i)) (hC₁ : ∀ i, IsCompact (C₁ i))
    (hCO : ∀ i, C i ⊆ O i) (hCO₁ : ∀ i, C₁ i ⊆ O₁ i)
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ι → Set (ℝ × (X × X)))
    (hsource₀ : ∀ i z, z ∈ Q i → (z.1, z.2.1) ∈ C i)
    (hsource₁ : ∀ i z, z ∈ Q i → (z.1, z.2.2) ∈ C₁ i)
    (htrack₀ : ∀ i z, z ∈ Q i → (z.1, e i (z.1, z.2.1)) ∈ K)
    (htrack₁ : ∀ i z, z ∈ Q i → (z.1, e₁ i (z.1, z.2.2)) ∈ K)
    (hne : ∀ i z, z ∈ Q i → e i (z.1, z.2.1) ≠ e₁ i (z.1, z.2.2))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ P : SupportedProjectionAtlasPerturbation π e e₁ Q U, P.bound < ε := by
  choose g hg hgc heq using fun i =>
    exists_contDiff_extension_near_compact (he i) (hO i) (hC i) (hCO i)
  choose g₁ hg₁ hgc₁ heq₁ using fun i =>
    exists_contDiff_extension_near_compact (he₁ i) (hO₁ i) (hC₁ i) (hCO₁ i)
  have h₀ : ∀ i z, z ∈ Q i → g i (z.1, z.2.1) = e i (z.1, z.2.1) :=
    fun i z hz => (heq i _ (hsource₀ i z hz)).self_of_nhds
  have h₁ : ∀ i z, z ∈ Q i → g₁ i (z.1, z.2.2) = e₁ i (z.1, z.2.2) :=
    fun i z hz => (heq₁ i _ (hsource₁ i z hz)).self_of_nhds
  obtain ⟨P, hP⟩ := exists_supportedProjectionAtlasPerturbation_of_surjective π hπ
    g g₁ hg hg₁ hU hK hKU Q
    (fun i z hz => (h₀ i z hz).symm ▸ htrack₀ i z hz)
    (fun i z hz => (h₁ i z hz).symm ▸ htrack₁ i z hz)
    (fun i z hz h => hne i z hz ((h₀ i z hz).symm.trans (h.trans (h₁ i z hz)))) ε hε
  exact ⟨P.congr (fun i z hz => heq i _ (hsource₀ i z hz))
    (fun i z hz => heq₁ i _ (hsource₁ i z hz)), hP⟩

/-- F l.599-601: apply supported double-point transversality directly to the
standard atlas of a jointly smooth embedded family. Neither a splitting nor
smooth Euclidean coordinate extensions are supplied. Compact chart cores and a
common active ambient track still encode where perturbation is allowed. -/
theorem exists_supportedProjectionAtlasPerturbation_charts
    {ι : Type*} [Countable ι] [Nonempty ι]
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ, X) ∞ M]
    (A : ℝ → M → V)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, X)) 𝓘(ℝ, V) ∞
      (fun z : ℝ × M => A z.1 z.2))
    (hEmb : ∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ (A s))
    (p₀ p₁ : ι → M) (π : V →L[ℝ] W) (hπ : Surjective π)
    (C C₁ : ι → Set (ℝ × X))
    (hC : ∀ i, IsCompact (C i)) (hC₁ : ∀ i, IsCompact (C₁ i))
    (hCO : ∀ i, C i ⊆ univ ×ˢ (chartAt X (p₀ i)).target)
    (hCO₁ : ∀ i, C₁ i ⊆ univ ×ˢ (chartAt X (p₁ i)).target)
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ι → Set (ℝ × (X × X)))
    (hsource₀ : ∀ i z, z ∈ Q i → (z.1, z.2.1) ∈ C i)
    (hsource₁ : ∀ i z, z ∈ Q i → (z.1, z.2.2) ∈ C₁ i)
    (htrack₀ : ∀ i z, z ∈ Q i →
      (z.1, A z.1 ((chartAt X (p₀ i)).symm z.2.1)) ∈ K)
    (htrack₁ : ∀ i z, z ∈ Q i →
      (z.1, A z.1 ((chartAt X (p₁ i)).symm z.2.2)) ∈ K)
    (hne : ∀ i z, z ∈ Q i →
      (chartAt X (p₀ i)).symm z.2.1 ≠ (chartAt X (p₁ i)).symm z.2.2)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ P : SupportedProjectionAtlasPerturbation π
      (fun i z => A z.1 ((chartAt X (p₀ i)).symm z.2))
      (fun i z => A z.1 ((chartAt X (p₁ i)).symm z.2)) Q U,
      P.bound < ε ∧ ∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞
        (fun x => A s x + P.displacement (s, A s x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨P, hP⟩ := exists_supportedProjectionAtlasPerturbation_open π hπ
    (fun i (z : ℝ × X) => A z.1 ((chartAt X (p₀ i)).symm z.2))
    (fun i (z : ℝ × X) => A z.1 ((chartAt X (p₁ i)).symm z.2))
    (fun i => univ ×ˢ (chartAt X (p₀ i)).target)
    (fun i => univ ×ˢ (chartAt X (p₁ i)).target) C C₁
    (fun i => contDiffOn_family_chart hA (p₀ i))
    (fun i => contDiffOn_family_chart hA (p₁ i))
    (fun i => isOpen_univ.prod (chartAt X (p₀ i)).open_target)
    (fun i => isOpen_univ.prod (chartAt X (p₁ i)).open_target)
    hC hC₁ hCO hCO₁ hU hK hKU Q hsource₀ hsource₁ htrack₀ htrack₁
    (fun i z hz h => hne i z hz ((hEmb z.1).isEmbedding.injective h)) ε hε
  exact ⟨P, hP, fun s => (P.chart (Classical.choice inferInstance)).embedded_map (hEmb s) s⟩

end ExoticS4.Movie

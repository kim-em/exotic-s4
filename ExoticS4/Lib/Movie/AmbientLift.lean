/-
Controlled ambient extensions for GM.2 (F l.587-598).
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.Geometry.Manifold.Morse.Generic.Relative
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Supported ambient lifts

Extend compactly supported data from a locally compact boundaryless embedded manifold inside a
prescribed ambient open set. Fixed vector-valued extensions give quantitative
control of every scalar covector perturbation. These analytic constructions do
not classify surface projections or elementary movie events.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology NNReal TauCeti.ManifoldWeakWhitney

variable {E H M V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LocallyCompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- F l.587-598: compactly supported smooth data extend along the entire embedding,
with compact ambient support in any open set containing their original support.
In particular the extension vanishes near every protected exterior point. -/
theorem exists_supportedAmbientExtension
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hc : HasCompactSupport f)
    {U : Set V} (hU : IsOpen U) (hs : e '' tsupport f ⊆ U) :
    ∃ G : V → F, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      tsupport G ⊆ U ∧ G ∘ e = f := by
  classical
  obtain ⟨L, hL, hsupport, -⟩ := exists_compact_between hc.isCompact isOpen_univ
    (subset_univ _)
  obtain ⟨W, hW, hWe⟩ := he.isEmbedding.isInducing.isOpen_iff.mp
    (isOpen_interior : IsOpen (interior L))
  obtain ⟨G, hGe, -, -⟩ :=
    (SmoothEmbedding.ofIsSmoothEmbedding e he).exists_contMDiffMap_extension_hasCompactSupport
      ⟨f, hf⟩ hL isOpen_univ (subset_univ _)
  obtain ⟨χ, hχ, hχone, hχc, hχs, -⟩ :=
    (hc.isCompact.image he.isEmbedding.continuous).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, V) (hU.inter hW)
      (fun y ⟨x, hx, hxy⟩ => ⟨hs ⟨x, hx, hxy⟩,
        hxy ▸ (hWe.symm ▸ hsupport hx : x ∈ e ⁻¹' W)⟩)
  refine ⟨fun y => χ y • G y, (hχ.smul G.contMDiff).contDiff, hχc.smul_right,
    (tsupport_smul_subset_left χ G).trans (hχs.trans inter_subset_left),
    funext fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (congrArg (fun t : ℝ => t • G (e x))
      (hχone.self_of_nhdsSet (e x) ⟨x, hx, rfl⟩)).trans
        ((one_smul ℝ (G (e x))).trans (by
          simpa only [SmoothEmbedding.coe_ofIsSmoothEmbedding, comp_apply,
            ContMDiffMap.coeFn_mk] using hGe (interior_subset (hsupport hx))))
  · by_cases hy : e x ∈ tsupport χ
    · have hxL : x ∈ L := interior_subset (hWe ▸ (hχs hy).2 : x ∈ interior L)
      simpa only [SmoothEmbedding.ofIsSmoothEmbedding_apply, comp_apply,
        ContMDiffMap.coeFn_mk, image_eq_zero_of_notMem_tsupport hx, smul_zero] using
          congrArg (fun z : F => χ (e x) • z) (hGe hxL)
    · simp only [comp_apply, image_eq_zero_of_notMem_tsupport hy, zero_smul,
        image_eq_zero_of_notMem_tsupport hx]

/-- F l.587-598: one fixed vector-valued ambient extension controls every
covector perturbation. Its Lipschitz constant is bounded by `‖a‖ * L`, so it
can be made arbitrarily small by choosing the coefficient `a` small. -/
theorem exists_controlledAmbientCovectors
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hc : HasCompactSupport f)
    {U : Set V} (hU : IsOpen U) (hs : e '' tsupport f ⊆ U) :
    ∃ B : V → F, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ U ∧
      B ∘ e = f ∧ ∃ L : ℝ≥0, ∀ a : F →L[ℝ] ℝ,
        LipschitzWith (‖a‖₊ * L) (a ∘ B) := by
  obtain ⟨B, hB, hBc, hBs, hBe⟩ := exists_supportedAmbientExtension he hf hc hU hs
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hBc hB (by simp)
  exact ⟨B, hB, hBc, hBs, hBe, L, fun a => a.lipschitzWith.comp hL⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- F l.587-598: a local Morse perturbation with an arbitrarily small ambient
Lipschitz bound and support in the allowed open region. -/
theorem exists_smallAmbientMorsePatch
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    {U : Set V} (hU : IsOpen U) (c : M) (hc : e c ∈ U) :
    ∃ W : Set M, IsOpen W ∧ c ∈ W ∧
      ∀ (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (A : Set M), IsCompact A → IsMorseOn I f A →
      ∀ ε : ℝ≥0, 0 < ε → ∃ δ : V → ℝ, ∃ k : ℝ≥0,
        ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ U ∧
        LipschitzWith k δ ∧ k < ε ∧
        IsMorseOn I (fun x => f x + δ (e x)) (A ∪ W) := by
  obtain ⟨β, -, hβU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.mp
    ((hU.preimage he.isEmbedding.continuous).mem_nhds hc)
  obtain ⟨B, hB, hBc, hBs, hBe, L, hL⟩ := exists_controlledAmbientCovectors he
    (β.bumpCovector (n := ⊤) (ContinuousLinearMap.id ℝ E)).contMDiff
    (β.hasCompactSupport_bumpCovector _) hU
    (image_subset_iff.mpr fun x hx => hβU (β.tsupport_bumpCovector_subset _ hx))
  refine ⟨(chartAt H c).source ∩ interior {x | β x = 1},
    (chartAt H c).open_source.inter isOpen_interior,
    ⟨mem_chart_source H c, mem_interior_iff_mem_nhds.mpr β.eventuallyEq_one⟩,
    fun f A hA hfA ε hε => ?_⟩
  let W := (chartAt H c).source ∩ interior {x | β x = 1}
  let φ := extChartAt I c
  have hfamily : Continuous (fun a : E →L[ℝ] ℝ => f - β.bumpCovector (n := ⊤) a) :=
    continuous_const.sub ((β.bumpCovectorCLM (n := ⊤)).continuous.congr
      β.bumpCovectorCLM_apply)
  have ht : Tendsto (fun a : E →L[ℝ] ℝ => f - β.bumpCovector (n := ⊤) a)
      (𝓝 0) (𝓝 f) := by
    simpa only [← β.bumpCovectorCLM_apply, map_zero, sub_zero] using hfamily.tendsto 0
  have hnearA : ∀ᶠ a : E →L[ℝ] ℝ in 𝓝 0,
      ∀ x ∈ A, x ∈ criticalPoints I (f - β.bumpCovector (n := ⊤) a) →
        IsManifoldNondegenerateCriticalPoint I (f - β.bumpCovector (n := ⊤) a) x :=
    ht
      (eventually_forall_isManifoldNondegenerateCriticalPoint (by simp) hA
        (isMorseOn_iff_criticalPoints.mp hfA).2)
  have hsmall : ∀ᶠ a : E →L[ℝ] ℝ in 𝓝 0, ‖a‖₊ * L < ε :=
    (continuous_nnNorm.mul_const L).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  have hWeq : φ '' W = φ.target ∩ φ.symm ⁻¹' W :=
    φ.image_eq_target_inter_inv_preimage (by
      simpa only [φ, extChartAt_source] using (inter_subset_left : W ⊆ (chartAt H c).source))
  have hWopen : IsOpen (φ '' W) := hWeq ▸
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c)
      ((chartAt H c).open_source.inter isOpen_interior)
  have hfW : ContDiffOn ℝ 2 (f ∘ φ.symm) (φ '' W) :=
    ((contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm c))).of_le (by simp)).mono
        (hWeq ▸ inter_subset_left)
  obtain ⟨a, ⟨haA, haSmall⟩, haW⟩ := ((hnearA.and hsmall).and_frequently
    (mem_closure_iff_frequently.mp
      ((dense_setOfPred_hasNondegenerateCriticalPointsOn_sub hWopen hfW) 0))).exists
  let g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := f - β.bumpCovector (n := ⊤) a
  have hg : (fun x => f x + -a (B (e x))) = g :=
    funext fun x => by
      simpa [g, sub_eq_add_neg, comp_apply] using
          congrArg (fun z : E => f x + -a z) (congrFun hBe x)
  refine ⟨fun y => -a (B y), ‖a‖₊ * L, (a.contDiff.comp hB).neg,
    (hBc.comp_left (map_zero a)).neg,
    (tsupport_comp_subset (neg_zero : -(0 : ℝ) = 0) (a ∘ B)).trans
      ((tsupport_comp_subset (map_zero a) B).trans hBs),
    (hL a).neg, haSmall, hg.symm ▸ ?_⟩
  refine isMorseOn_iff_criticalPoints.mpr ⟨g.contMDiff.contMDiffOn,
    fun x hx hxc => hx.elim (fun hxA => haA x hxA hxc) (fun hxW => ?_)⟩
  have hloc {z : E} (hz : z ∈ φ '' W) :
      (fun w => (f ∘ φ.symm) w - a w) =ᶠ[𝓝 z] g ∘ φ.symm :=
    Filter.Eventually.mono (hWopen.mem_nhds hz) fun w hw => by
      simp only [g, ContMDiffMap.coe_sub, Pi.sub_apply, comp_apply,
        SmoothBumpFunction.bumpCovector_apply]
      rw [interior_subset (hWeq ▸ hw : w ∈ φ.target ∩ φ.symm ⁻¹' W).2.2,
        one_smul, show extChartAt I c = φ from rfl,
        φ.right_inv (hWeq ▸ hw : w ∈ φ.target ∩ φ.symm ⁻¹' W).1]
  have hcrit : fderiv ℝ (g ∘ φ.symm) (φ x) = 0 :=
    (show (chartAt H c).extend I = φ from rfl) ▸
      (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
        (IsManifold.chart_mem_maximalAtlas c :
          chartAt H c ∈ IsManifold.maximalAtlas I 1 M) hxW.1).mp
            (mem_criticalPoints.mp hxc)
  exact (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas c :
      chartAt H c ∈ IsManifold.maximalAtlas I 2 M) hxW.1).mpr
        ((show φ = (chartAt H c).extend I from rfl) ▸
          (hasNondegenerateCriticalPointsOn_iff.mp haW (mem_image_of_mem φ hxW)
            ((hloc (mem_image_of_mem φ hxW)).fderiv_eq.trans hcrit)
              ).congr_of_eventuallyEq (hloc (mem_image_of_mem φ hxW)))

/-- F l.587-598: a compact part of an embedded boundaryless manifold admits a
Morse perturbation with arbitrarily small ambient Lipschitz constant. It fixes
the exterior of `U` and preserves Morse nondegeneracy on the compact set `A`. -/
theorem exists_smallAmbientMorseOn_union
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {U : Set V} (hU : IsOpen U)
    {K A : Set M} (hK : IsCompact K) (hKU : K ⊆ e ⁻¹' U)
    (hA : IsCompact A) (hfA : IsMorseOn I f A)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ δ : V → ℝ, ∃ k : ℝ≥0, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧
      tsupport δ ⊆ U ∧ LipschitzWith k δ ∧ k < ε ∧
      IsMorseOn I (fun x => f x + δ (e x)) (A ∪ K) := by
  classical
  choose W hWo hcW hW using fun x : K =>
    exists_smallAmbientMorsePatch he hU (x : M) (hKU x.property)
  obtain ⟨t, hKt⟩ := hK.elim_finite_subcover W hWo fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hcW ⟨x, hx⟩⟩
  obtain ⟨L, hLc, hLW, hKL⟩ := hK.finite_compact_cover t W (fun x _ => hWo x) hKt
  suffices hs : ∀ s : Finset K, ∃ δ : V → ℝ, ∃ k : ℝ≥0,
      ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ U ∧
      LipschitzWith k δ ∧ k < ε ∧
      IsMorseOn I (fun x => f x + δ (e x)) (A ∪ ⋃ x ∈ s, L x) by
    exact hKL ▸ hs t
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, contDiff_const, by simp [HasCompactSupport], by simp,
      LipschitzWith.const 0, hε, by simpa using hfA⟩
  | insert x s _ ih =>
    obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ := ih
    let g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
      ⟨fun y => f y + δ (e y), f.contMDiff.add (hδ.contMDiff.comp he.isImmersion.contMDiff)⟩
    obtain ⟨η, l, hη, hηc, hηs, hηlip, hl, hm'⟩ := hW x g
      (A ∪ ⋃ y ∈ s, L y)
      (hA.union (s.finite_toSet.isCompact_biUnion fun y _ => hLc y)) hm
      (ε - k) (tsub_pos_iff_lt.mpr hk)
    refine ⟨δ + η, k + l, hδ.add hη, hδc.add hηc,
      (tsupport_add δ η).trans (union_subset hδs hηs), hδlip.add hηlip,
      (lt_tsub_iff_left_of_le hk.le).mp hl, ?_⟩
    simpa only [g, ContMDiffMap.coeFn_mk, Pi.add_apply, add_assoc,
      Finset.set_biUnion_insert, union_assoc, union_left_comm, union_comm] using
        hm'.mono (union_subset_union_right (A ∪ ⋃ y ∈ s, L y) (hLW x))

/-- F l.587-598: a compact portion of a possibly noncompact continued sheet admits
an arbitrarily small supported ambient Morse increment relative to its protected
exterior. No cap of the source or boundary atlas on the compact portion is assumed.
The height must already be Morse where that portion meets the protected exterior. -/
theorem exists_smallRelativeAmbientMorseOn
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {K : Set M} (hK : IsCompact K)
    {U : Set V} (hU : IsOpen U) (hfKC : IsMorseOn I f (K \ e ⁻¹' U))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ δ : V → ℝ, ∃ k : ℝ≥0, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧
      tsupport δ ⊆ U ∧ LipschitzWith k δ ∧ k < ε ∧
      IsMorseOn I (fun x => f x + δ (e x)) K := by
  obtain ⟨Q, hQ, hCQ, hfQ⟩ :=
    hfKC.exists_isOpen_superset (.of_forall fun _ => f.contMDiff.contMDiffAt)
  obtain ⟨O, hO, hCO, hOQ⟩ :=
    (hK.diff (hU.preimage he.isEmbedding.continuous)).exists_isOpen_closure_subset
      (hQ.mem_nhdsSet.mpr hCQ)
  have hKU : K \ O ⊆ e ⁻¹' U :=
    fun x hx => not_not.mp fun hn => hx.2 (hCO ⟨hx.1, hn⟩)
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallAmbientMorseOn_union he f hU (hK.diff hO) hKU
      (hK.inter_right isClosed_closure) (hfQ.mono (inter_subset_right.trans hOQ)) ε hε
  exact ⟨δ, k, hδ, hδc, hδs, hδlip, hk,
    hm.mono fun x hx => (Classical.em (x ∈ O)).elim
      (fun hxO => Or.inl ⟨hx, subset_closure hxO⟩) (fun hxO => Or.inr ⟨hx, hxO⟩)⟩

/-- F l.587-598: construct a compactly supported ambient Morse increment with
any prescribed positive Lipschitz bound. The original height must already be
Morse on the protected exterior. The source here is compact and boundaryless;
no assertion about the boundary strata of ball/cut surfaces is inferred. -/
theorem exists_smallRelativeAmbientMorse [CompactSpace M]
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {U : Set V} (hU : IsOpen U)
    (hfC : IsMorseOn I f (e ⁻¹' U)ᶜ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ δ : V → ℝ, ∃ k : ℝ≥0, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧
      tsupport δ ⊆ U ∧ LipschitzWith k δ ∧ k < ε ∧
      IsMorse I (fun x => f x + δ (e x)) := by
  obtain ⟨Q, hQ, hCQ, hfQ⟩ :=
    hfC.exists_isOpen_superset (.of_forall fun _ => f.contMDiff.contMDiffAt)
  obtain ⟨O, hO, hCO, hOQ⟩ :=
    (((hU.preimage he.isEmbedding.continuous).isClosed_compl).isCompact
      ).exists_isOpen_closure_subset (hQ.mem_nhdsSet.mpr hCQ)
  have hKU : univ \ O ⊆ e ⁻¹' U :=
    fun x hx => not_not.mp fun hn => hx.2 (hCO hn)
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallAmbientMorseOn_union he f hU (isCompact_univ.diff hO) hKU
      isClosed_closure.isCompact (hfQ.mono hOQ) ε hε
  exact ⟨δ, k, hδ, hδc, hδs, hδlip, hk, isMorseOn_univ.mp
    (hm.mono fun x _ => (Classical.em (x ∈ O)).elim
      (fun hx => Or.inl (subset_closure hx)) (fun hx => Or.inr ⟨mem_univ x, hx⟩))⟩

end ExoticS4.Movie

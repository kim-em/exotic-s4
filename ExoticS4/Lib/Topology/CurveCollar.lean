/-
Fixing a smooth collar of the endpoints of a neat curve: depth normalization,
horizontal straightening, and assembly of the weak homotopy equivalence.
-/
module

public import ExoticS4.Lib.Topology.CurveCollarSetup
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Fixing a smooth collar of the endpoints of a neat curve

This file completes the proof that for a compact neat curve `ref : NeatCurve M N` with nonempty
boundary in a compact 3-manifold `N` and a smooth collar `c : SmoothCollar 0 ∞ M`, the inclusion
of neat curves agreeing with `ref` on the closed half-collar `c(∂M × [0, 1/2])` into
`ref.FixedEnds` is a weak homotopy equivalence
(`ExoticS4.CurveCollar.isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty`).

Using the infrastructure in `ExoticS4.Lib.Topology.CurveCollarSetup`, we prove:
1. Compact-family 1D depth normalization on `M` (Step B1).
2. Compact-family horizontal graph straightening in `cw` and `∂N` charts (Step B2).
3. Assembly of the weak homotopy equivalence via `GenLoop` and `homotopyEquiv_collarFixedSet`.
-/

@[expose] public noncomputable section

namespace ExoticS4.CurveCollar

open Set Function Filter Topology Bundle Manifold TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold Topology Topology.Homotopy unitInterval ContinuousMap
  TauCeti.ManifoldWeakWhitney

/-! ### Step B1: Compact-family 1D depth normalization on `M` -/

section DepthNormalization

/-- The constant `C^∞` map `X → F` with value `v`. -/
def constContMDiffMap {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) : C^∞⟮IM, X; 𝓘(ℝ, F), F⟯ :=
  ⟨fun _ : X ↦ v, contMDiff_const⟩

/-- Constant maps `X → F` depend continuously on the constant value `v : F` in the weak Whitney
topology. -/
theorem continuous_constMap_manifoldWeakWhitney
    {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (constContMDiffMap (IM := IM) (X := X) (F := F)) :=
  (contMDiff_fst : ContMDiff (𝓘(ℝ, F).prod IM) 𝓘(ℝ, F) ∞
    (Prod.fst : F × X → F)).continuous_manifoldWeakWhitney

/-- Differentiating a continuous family of `C^∞` maps on `normalIioOpens r` yields a continuous
family of `C^∞` maps on `normalIioOpens r`. -/
theorem continuous_deriv_normalIio_infty {r : ℝ} (hr : 0 < r) {P : Type*} [TopologicalSpace P]
    {f f' : P → C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯} (hf : Continuous f)
    (hff' : ∀ p (t : normalIioOpens r),
      HasDerivWithinAt (realOfNormalIio hr (f p)) (f' p t) (Ico 0 r) (t.val.val 0)) :
    Continuous f' := by
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x k hk
  let fk : P → C^((k + 1 : ℕ) : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ ⟨f p, (f p).contMDiff.of_le (by simp)⟩
  let f'k : P → C^(k : ℕ∞ω)⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ ⟨f' p, (f' p).contMDiff.of_le (by simp)⟩
  have hfk : Continuous fk :=
    (ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney
      (n₁ := ∞) (n₂ := ((k + 1 : ℕ) : ℕ∞ω)) (by simp)).comp hf
  have hf'k : Continuous f'k := continuous_deriv_normalIio hr hfk hff'
  have hchart := (ContMDiffMap.continuous_chartIteratedFDeriv (n := (k : ℕ∞ω))
    x k le_rfl).comp hf'k
  exact hchart.congr fun p ↦ ContinuousMap.ext fun z ↦ by
    rw [Function.comp_apply, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    rfl

/-- A `C^∞` map `ϕ : normalIioOpens 1 → ℝ` with `ϕ 0 = 0`, strictly positive derivative everywhere,
and `ϕ t = t` for `t ≥ 7 / 8` defines a diffeomorphism of `normalIioOpens 1`. -/
theorem diffeomorph_normalIio_of_deriv_pos
    {ϕ ϕ' : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯}
    (hϕ0 : ϕ (normalIioOpensZero one_pos) = 0)
    (hϕ_deriv : ∀ t : normalIioOpens 1,
      HasDerivWithinAt (realOfNormalIio one_pos ϕ) (ϕ' t) (Ico 0 1) (t.val.val 0))
    (hϕ'_pos : ∀ t : normalIioOpens 1, 0 < ϕ' t)
    (hϕ_id : ∀ t : normalIioOpens 1, 7 / 8 ≤ (t.val.val 0 : ℝ) → ϕ t = t.val.val 0) :
    (∀ t : normalIioOpens 1, 0 ≤ ϕ t ∧ ϕ t < 1) ∧
    ∃ e : normalIioOpens 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ normalIioOpens 1,
      ∀ (t : normalIioOpens 1) (hlt : ϕ t < 1), e t = mkNormalIio (ϕ t) hlt := by
  have hϕ_at_0 : realOfNormalIio one_pos ϕ 0 = 0 := by
    simp only [realOfNormalIio, one_pos, ↓reduceDIte]
    rw [show mkNormalIioR 1 one_pos 0 one_pos = normalIioOpensZero one_pos from
      mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])]
    exact hϕ0
  have hϕ_id_real {x : ℝ} (hx7 : 7 / 8 ≤ x) (hx1 : x < 1) :
      realOfNormalIio one_pos ϕ x = x := by
    simp only [realOfNormalIio, hx1, ↓reduceDIte]
    have h := hϕ_id (mkNormalIioR 1 one_pos x hx1) (by
      rw [mkNormalIioR_coord one_pos (by linarith) hx1]; exact hx7)
    rwa [mkNormalIioR_coord one_pos (by linarith) hx1] at h
  have hϕ'_ge_exists : ∃ c₀ > 0, ∀ t : normalIioOpens 1, c₀ ≤ ϕ' t := by
    have hcont' : ContinuousOn (realOfNormalIio one_pos ϕ') (Icc 0 (7 / 8)) :=
      (contDiffOn_realOfNormalIio one_pos ϕ').continuousOn.mono
        fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 7 / 8)).exists_isMinOn
      ⟨0, by norm_num, by norm_num⟩ hcont'
    have hx₀_lt : x₀ < 1 := by linarith [hx₀.2]
    have hc₁ : 0 < realOfNormalIio one_pos ϕ' x₀ := by
      simp only [realOfNormalIio, hx₀_lt, ↓reduceDIte]
      exact hϕ'_pos _
    have hϕ'_one {t : normalIioOpens 1} (ht : 7 / 8 < t.val.val 0) : ϕ' t = 1 := by
      have ht1 : t.val.val 0 < 1 := mem_normalIioOpens.1 t.property
      have hd1 := hϕ_deriv t
      have hnhds : Ioo (7 / 8 : ℝ) 1 ∈ 𝓝[Ico 0 1] (t.val.val 0) :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨ht, ht1⟩)
      have heq : realOfNormalIio one_pos ϕ =ᶠ[𝓝[Ico 0 1] (t.val.val 0)] id := by
        filter_upwards [hnhds] with x hx
        exact hϕ_id_real hx.1.le hx.2
      have hd2 : HasDerivWithinAt (realOfNormalIio one_pos ϕ) 1 (Ico 0 1) (t.val.val 0) :=
        (hasDerivWithinAt_id (t.val.val 0) (Ico 0 1)).congr_of_eventuallyEq heq
          (hϕ_id_real ht.le ht1)
      have hu := uniqueDiffOn_Ico 0 1 _ ⟨t.val.property, ht1⟩
      exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)
    refine ⟨min (realOfNormalIio one_pos ϕ' x₀) 1, lt_min hc₁ zero_lt_one, fun t ↦ ?_⟩
    by_cases ht : t.val.val 0 ≤ 7 / 8
    · have hle : realOfNormalIio one_pos ϕ' x₀ ≤ realOfNormalIio one_pos ϕ' (t.val.val 0) :=
        hmin ⟨t.val.property, ht⟩
      have hval : realOfNormalIio one_pos ϕ' (t.val.val 0) = ϕ' t := by
        simp only [realOfNormalIio, mem_normalIioOpens.1 t.property, ↓reduceDIte]
        congr 1; exact mkNormalIioR_eq_of_coord rfl
      rw [hval] at hle
      exact le_trans (min_le_left _ _) hle
    · rw [hϕ'_one (lt_of_not_ge ht)]
      exact min_le_right _ _
  obtain ⟨c₀, hc₀, hϕ'_ge⟩ := hϕ'_ge_exists
  have hmvt_abs {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) :=
    mvt_abs_of_deriv_ge_normalIio one_pos hϕ_deriv hϕ'_ge ha hb
  have hmono : StrictMonoOn (realOfNormalIio one_pos ϕ) (Ico 0 1) := by
    intro a ha b hb hab
    have hcont : ContinuousOn (realOfNormalIio one_pos ϕ) (Icc a b) :=
      (contDiffOn_realOfNormalIio one_pos ϕ).continuousOn.mono
        fun w hw ↦ ⟨le_trans ha.1 hw.1, lt_of_le_of_lt hw.2 hb.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont (fun w hw ↦ ?_)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    have hwI : w ∈ Ico 0 1 := ⟨le_trans ha.1 (interior_subset hw).1,
      lt_of_le_of_lt (interior_subset hw).2 hb.2⟩
    have hd := hϕ_deriv (mkNormalIioR 1 one_pos w hwI.2)
    rw [mkNormalIioR_coord one_pos hwI.1 hwI.2] at hd
    have hd' := hd.hasDerivAt (Ico_mem_nhds
      (lt_of_le_of_lt ha.1 (by rw [interior_Icc] at hw; exact hw.1))
      (lt_trans (by rw [interior_Icc] at hw; exact hw.2) hb.2))
    rw [hd'.deriv]
    exact hϕ'_pos _
  have hϕ_bounds (t : normalIioOpens 1) : 0 ≤ ϕ t ∧ ϕ t < 1 := by
    have htI : t.val.val 0 ∈ Ico 0 1 := ⟨t.val.property, mem_normalIioOpens.1 t.property⟩
    have hval : realOfNormalIio one_pos ϕ (t.val.val 0) = ϕ t := by
      simp only [realOfNormalIio, htI.2, ↓reduceDIte]
      congr 1; exact mkNormalIioR_eq_of_coord rfl
    rw [← hval]
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le htI.1 with h0 | hpos
      · rw [← h0, hϕ_at_0]
      · exact (hϕ_at_0 ▸ hmono ⟨le_rfl, one_pos⟩ htI hpos).le
    · by_cases h7 : t.val.val 0 < 7 / 8
      · have hlt := hmono htI ⟨by norm_num, by norm_num⟩ h7
        rw [hϕ_id_real le_rfl (by norm_num)] at hlt
        linarith
      · rw [hϕ_id_real (le_of_not_gt h7) htI.2]
        exact htI.2
  have hex (s : ℝ) (hs : s ∈ Ico 0 1) : ∃ a ∈ Ico (0 : ℝ) 1, realOfNormalIio one_pos ϕ a = s := by
    by_cases h7 : 7 / 8 ≤ s
    · exact ⟨s, hs, hϕ_id_real h7 hs.2⟩
    · have hcont : ContinuousOn (realOfNormalIio one_pos ϕ) (Icc 0 (7 / 8)) :=
        (contDiffOn_realOfNormalIio one_pos ϕ).continuousOn.mono
          fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
      have hmem : s ∈ Icc (realOfNormalIio one_pos ϕ 0) (realOfNormalIio one_pos ϕ (7 / 8)) :=
        ⟨by rw [hϕ_at_0]; exact hs.1,
         by rw [hϕ_id_real le_rfl (by norm_num)]; exact le_of_not_ge h7⟩
      obtain ⟨a, ha, haeq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 7 / 8) hcont hmem
      exact ⟨a, ⟨ha.1, by linarith [ha.2]⟩, haeq⟩
  let uRaw (s : normalIioOpens 1) : ℝ :=
    Classical.choose (hex (s.val.val 0) ⟨s.val.property, mem_normalIioOpens.1 s.property⟩)
  have huRaw_mem (s : normalIioOpens 1) : uRaw s ∈ Ico (0 : ℝ) 1 :=
    (Classical.choose_spec (hex (s.val.val 0) ⟨s.val.property, mem_normalIioOpens.1 s.property⟩)).1
  have huRaw_eq (s : normalIioOpens 1) : realOfNormalIio one_pos ϕ (uRaw s) = s.val.val 0 :=
    (Classical.choose_spec (hex (s.val.val 0) ⟨s.val.property, mem_normalIioOpens.1 s.property⟩)).2
  have huR_mem {x : ℝ} (hx : x ∈ Ico 0 1) : realOfNormalIio one_pos uRaw x ∈ Ico 0 1 := by
    simp only [realOfNormalIio, hx.2, ↓reduceDIte]
    exact huRaw_mem _
  have huR_ϕ {x : ℝ} (hx : x ∈ Ico 0 1) :
      realOfNormalIio one_pos ϕ (realOfNormalIio one_pos uRaw x) = x := by
    have hval : realOfNormalIio one_pos uRaw x = uRaw (mkNormalIioR 1 one_pos x hx.2) := by
      simp only [realOfNormalIio, hx.2, ↓reduceDIte]
    rw [hval, huRaw_eq, mkNormalIioR_coord one_pos hx.1 hx.2]
  have huR_cont : ContinuousOn (realOfNormalIio one_pos uRaw) (Ico 0 1) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨c₀ * ε, mul_pos hc₀ hε, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hmvt_abs (huR_mem hy) (huR_mem hx)
    rw [huR_ϕ hy, huR_ϕ hx] at h1
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hdist) hc₀.le
  have huR_deriv {x : ℝ} (hx : x ∈ Ico 0 1) :
      HasDerivWithinAt (realOfNormalIio one_pos uRaw)
        (realOfNormalIio one_pos ϕ' (realOfNormalIio one_pos uRaw x))⁻¹ (Ico 0 1) x := by
    set a := realOfNormalIio one_pos uRaw x
    have ha : a ∈ Ico 0 1 := huR_mem hx
    set d := realOfNormalIio one_pos ϕ' a
    have hd_pos : 0 < d := by
      simp only [d, realOfNormalIio, ha.2, ↓reduceDIte]
      exact hϕ'_pos _
    have hzd : HasDerivWithinAt (realOfNormalIio one_pos ϕ) d (Ico 0 1) a := by
      have h := hϕ_deriv (mkNormalIioR 1 one_pos a ha.2)
      rw [mkNormalIioR_coord one_pos ha.1 ha.2] at h
      simpa only [d, realOfNormalIio, ha.2, ↓reduceDIte] using h
    rw [hasDerivWithinAt_iff_tendsto_slope] at hzd ⊢
    have hu_tend : Tendsto (realOfNormalIio one_pos uRaw)
        (𝓝[Ico 0 1 \ {x}] x) (𝓝[Ico 0 1 \ {a}] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(huR_cont x hx).mono sdiff_subset, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine ⟨huR_mem hy.1, fun heq ↦ hy.2 ?_⟩
      have h1 := congrArg (realOfNormalIio one_pos ϕ) heq
      rwa [huR_ϕ hy.1, huR_ϕ hx] at h1
    refine ((hzd.comp hu_tend).inv₀ hd_pos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply, a, slope_def_field, huR_ϕ hy.1, huR_ϕ hx, inv_div]
  have huR_smooth : ContDiffOn ℝ ∞ (realOfNormalIio one_pos uRaw) (Ico 0 1) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero => simpa using huR_cont
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 1)]
      refine ⟨fun x hx ↦ (huR_deriv hx).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
      refine ContDiffOn.congr ?_ fun x hx ↦
        (huR_deriv hx).derivWithin (uniqueDiffOn_Ico 0 1 x hx)
      have hcomp : ContDiffOn ℝ (k : ℕ∞ω)
          (fun x ↦ realOfNormalIio one_pos ϕ' (realOfNormalIio one_pos uRaw x)) (Ico 0 1) :=
        ((contDiffOn_realOfNormalIio one_pos ϕ').of_le (by simp)).comp ih (fun x hx ↦ huR_mem hx)
      exact hcomp.inv fun x hx ↦ by
        have hmem := huR_mem hx
        rw [realOfNormalIio]
        simp only [hmem.2, ↓reduceDIte]
        exact (hϕ'_pos _).ne'
  let u : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯ :=
    ⟨uRaw, contMDiff_of_contDiffOn_realOfNormalIio one_pos huR_smooth⟩
  obtain ⟨gF, _, hgF⟩ := continuous_mkNormalIioR_manifoldWeakWhitney (P := Unit) one_pos
    (f := fun _ ↦ ϕ) continuous_const (fun _ t ↦ (hϕ_bounds t).1) (fun _ t ↦ (hϕ_bounds t).2)
  obtain ⟨gI, _, hgI⟩ := continuous_mkNormalIioR_manifoldWeakWhitney (P := Unit) one_pos
    (f := fun _ ↦ u) continuous_const (fun _ s ↦ (huRaw_mem s).1) (fun _ s ↦ (huRaw_mem s).2)
  refine ⟨hϕ_bounds, ⟨{
    toFun := gF ()
    invFun := gI ()
    left_inv := fun t ↦ by
      rw [hgF () t, hgI ()]
      apply mkNormalIioR_eq_of_coord
      have h1 := huRaw_eq (mkNormalIioR 1 one_pos (ϕ t) (hϕ_bounds t).2)
      rw [mkNormalIioR_coord one_pos (hϕ_bounds t).1 (hϕ_bounds t).2] at h1
      have htI : t.val.val 0 ∈ Ico 0 1 := ⟨t.val.property, mem_normalIioOpens.1 t.property⟩
      have h2 : realOfNormalIio one_pos ϕ (t.val.val 0) = ϕ t := by
        simp only [realOfNormalIio, htI.2, ↓reduceDIte]
        congr 1; exact mkNormalIioR_eq_of_coord rfl
      exact hmono.injOn (huRaw_mem _) htI (h1.trans h2.symm)
    right_inv := fun s ↦ by
      rw [hgI () s, hgF ()]
      apply mkNormalIioR_eq_of_coord
      have h1 : realOfNormalIio one_pos ϕ (u s) = s.val.val 0 := huRaw_eq s
      have hlt : u s < 1 := (huRaw_mem s).2
      simpa only [realOfNormalIio, hlt, ↓reduceDIte] using h1
    contMDiff_toFun := (gF ()).contMDiff
    contMDiff_invFun := (gI ()).contMDiff }, fun t hlt ↦ ?_⟩⟩
  change gF () t = mkNormalIio (ϕ t) hlt
  rw [hgF () t]
  exact Subtype.ext rfl

/-- Lift a single family of per-endpoint 1D collar diffeomorphisms supported in `[0, 7/8]` to a
global diffeomorphism of `M` that equals `id` outside the closed collar `c(∂M × [0, 7/8])`. -/
theorem liftCollarSingleDiffeomorph
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    (c : SmoothCollar 0 ∞ M)
    (e1d : ↥((𝓡∂ 1).boundary M) → normalIioOpens 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ normalIioOpens 1)
    (he1d_id : ∀ x (t : normalIioOpens 1), 7 / 8 ≤ (t.val.val 0 : ℝ) → e1d x t = t) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M,
      (∀ x (t : normalIioOpens 1), Φ (c (x, t)) = c (x, e1d x t)) ∧
      (∀ y : M, y ∉ c '' {q : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 | q.2.val.val 0 ≤ 7 / 8} →
        Φ y = y) := by
  classical
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := discreteTopology_boundary_one (M := M)
  have he1d_symm_id (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1)
      (ht : 7 / 8 ≤ (t.val.val 0 : ℝ)) : (e1d x).symm t = t := by
    apply (e1d x).injective
    change e1d x ((e1d x).symm t) = e1d x t
    rw [(e1d x).apply_symm_apply, he1d_id x t ht]
  let K : Set M := c '' {q : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 | q.2.val.val 0 ≤ 7 / 8}
  have hKclosed : IsClosed K := (isCompact_collarClosed c (7 / 8) (by norm_num)).isClosed
  let Uout : TopologicalSpace.Opens M := ⟨Kᶜ, hKclosed.isOpen_compl⟩
  have hsymm_c (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) :
      c.diffeomorphOpensRange.symm ⟨c (x, t), c.apply_mem_opensRange (x, t)⟩ = (x, t) := by
    apply c.diffeomorphOpensRange.injective
    change c.diffeomorphOpensRange (c.diffeomorphOpensRange.symm _) = _
    rw [c.diffeomorphOpensRange.apply_symm_apply]
    exact Subtype.ext (c.coe_diffeomorphOpensRange_apply (x, t)).symm
  have hmem_eq {y : M} (hy : y ∈ c.opensRange) :
      c (c.diffeomorphOpensRange.symm ⟨y, hy⟩) = y := by
    calc c (c.diffeomorphOpensRange.symm ⟨y, hy⟩)
        = (c.diffeomorphOpensRange (c.diffeomorphOpensRange.symm ⟨y, hy⟩) : M) :=
          (c.coe_diffeomorphOpensRange_apply _).symm
      _ = y := congrArg Subtype.val (c.diffeomorphOpensRange.apply_symm_apply ⟨y, hy⟩)
  let toRaw (y : M) : M :=
    if hy : y ∈ c.opensRange then
      let q := c.diffeomorphOpensRange.symm ⟨y, hy⟩
      c (q.1, e1d q.1 q.2)
    else y
  let invRaw (y : M) : M :=
    if hy : y ∈ c.opensRange then
      let q := c.diffeomorphOpensRange.symm ⟨y, hy⟩
      c (q.1, (e1d q.1).symm q.2)
    else y
  have hto_collar (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) :
      toRaw (c (x, t)) = c (x, e1d x t) := by
    have hmem : c (x, t) ∈ c.opensRange := c.apply_mem_opensRange (x, t)
    simp only [toRaw, hmem, ↓reduceDIte, hsymm_c]
  have hinv_collar (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) :
      invRaw (c (x, t)) = c (x, (e1d x).symm t) := by
    have hmem : c (x, t) ∈ c.opensRange := c.apply_mem_opensRange (x, t)
    simp only [invRaw, hmem, ↓reduceDIte, hsymm_c]
  have hto_out {y : M} (hy : y ∈ Uout) : toRaw y = y := by
    by_cases hmem : y ∈ c.opensRange
    · obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q, c q = y := ⟨_, hmem_eq hmem⟩
      have ht : 7 / 8 ≤ (t.val.val 0 : ℝ) := by
        by_contra hlt; exact hy ⟨(x, t), le_of_not_ge hlt, rfl⟩
      rw [hto_collar, he1d_id x t ht]
    · simp only [toRaw, hmem, ↓reduceDIte]
  have hinv_out {y : M} (hy : y ∈ Uout) : invRaw y = y := by
    by_cases hmem : y ∈ c.opensRange
    · obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q, c q = y := ⟨_, hmem_eq hmem⟩
      have ht : 7 / 8 ≤ (t.val.val 0 : ℝ) := by
        by_contra hlt; exact hy ⟨(x, t), le_of_not_ge hlt, rfl⟩
      rw [hinv_collar, he1d_symm_id x t ht]
    · simp only [invRaw, hmem, ↓reduceDIte]
  have hsmooth_patch (f1d : ↥((𝓡∂ 1).boundary M) → normalIioOpens 1 → normalIioOpens 1)
      (hf_sm : ∀ x, ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (f1d x))
      (F : M → M) (hF_c : ∀ x t, F (c (x, t)) = c (x, f1d x t))
      (hF_o : ∀ y ∈ Uout, F y = y) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ F := by
    intro y₀
    by_cases hy : y₀ ∈ c.opensRange
    · set q₀ := c.diffeomorphOpensRange.symm ⟨y₀, hy⟩
      have hsub : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun z : c.opensRange ↦ F z) ⟨y₀, hy⟩ := by
        let G : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 → M := fun q ↦ c (q₀.1, f1d q₀.1 q.2)
        have hG : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ G :=
          c.contMDiff.comp (contMDiff_const.prodMk ((hf_sm q₀.1).comp contMDiff_snd))
        refine ((hG.comp c.diffeomorphOpensRange.symm.contMDiff) ⟨y₀, hy⟩).congr_of_eventuallyEq ?_
        have hnhds : c.diffeomorphOpensRange.symm ⁻¹' ({q₀.1} ×ˢ univ) ∈
            𝓝 (⟨y₀, hy⟩ : c.opensRange) :=
          ((isOpen_discrete {q₀.1}).prod isOpen_univ).preimage
            c.diffeomorphOpensRange.symm.contMDiff.continuous |>.mem_nhds ⟨rfl, mem_univ _⟩
        filter_upwards [hnhds] with z hz
        have hz1 : (c.diffeomorphOpensRange.symm z).1 = q₀.1 := hz.1
        have hcz : c (c.diffeomorphOpensRange.symm z) = z := hmem_eq z.property
        change F z = c (q₀.1, f1d q₀.1 (c.diffeomorphOpensRange.symm z).2)
        have hqeq : c (c.diffeomorphOpensRange.symm z) =
            c (q₀.1, (c.diffeomorphOpensRange.symm z).2) := by rw [← hz1]
        rw [← hcz, hqeq]
        exact hF_c _ _
      exact ((isLocalDiffeomorph_subtype_val ⟨y₀, hy⟩).contMDiffAt_comp_iff le_rfl).1 hsub
    · have hyU : y₀ ∈ Uout := by rintro ⟨q, -, rfl⟩; exact hy (c.apply_mem_opensRange q)
      exact (contMDiff_id y₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Uout.isOpen.mem_nhds hyU) fun y hy' ↦ hF_o y hy')
  refine ⟨{
    toFun := toRaw
    invFun := invRaw
    left_inv := fun y ↦ by
      by_cases hy : y ∈ c.opensRange
      · obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q, c q = y := ⟨_, hmem_eq hy⟩
        rw [hto_collar, hinv_collar, (e1d x).symm_apply_apply]
      · simp only [toRaw, invRaw, hy, ↓reduceDIte]
    right_inv := fun y ↦ by
      by_cases hy : y ∈ c.opensRange
      · obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q, c q = y := ⟨_, hmem_eq hy⟩
        rw [hinv_collar, hto_collar, (e1d x).apply_symm_apply]
      · simp only [toRaw, invRaw, hy, ↓reduceDIte]
    contMDiff_toFun := hsmooth_patch (fun x ↦ e1d x) (fun x ↦ (e1d x).contMDiff)
      toRaw hto_collar (fun _ hy ↦ hto_out hy)
    contMDiff_invFun := hsmooth_patch (fun x ↦ (e1d x).symm) (fun x ↦ (e1d x).symm.contMDiff)
      invRaw hinv_collar (fun _ hy ↦ hinv_out hy) }, hto_collar, fun _ hy ↦ hto_out hy⟩

/-- Lift a continuous family of per-endpoint 1D collar diffeomorphisms supported in `[0, 7/8]` to a
continuous family of global diffeomorphisms of `M` fixing `∂M`. -/
theorem liftCollarFamilyDiffeomorph
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    (c : SmoothCollar 0 ∞ M) {P : Type*} [TopologicalSpace P]
    (ϕ ϕ' : ↥((𝓡∂ 1).boundary M) → P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯)
    (hϕ_cont : ∀ x, Continuous (ϕ x))
    (hϕ0 : ∀ x p, ϕ x p (normalIioOpensZero one_pos) = 0)
    (hϕ_deriv : ∀ x p (t : normalIioOpens 1),
      HasDerivWithinAt (realOfNormalIio one_pos (ϕ x p)) (ϕ' x p t) (Ico 0 1) (t.val.val 0))
    (hϕ'_pos : ∀ x p (t : normalIioOpens 1), 0 < ϕ' x p t)
    (hϕ_id : ∀ x p (t : normalIioOpens 1), 7 / 8 ≤ (t.val.val 0 : ℝ) → ϕ x p t = t.val.val 0) :
    ∃ Φ : P → M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M,
      Continuous (fun p ↦ (Φ p).toContMDiffMap) ∧
      (∀ p x (t : normalIioOpens 1),
        ∃ hlt : ϕ x p t < 1, Φ p (c (x, t)) = c (x, mkNormalIio (ϕ x p t) hlt)) ∧
      (∀ p (x : ↥((𝓡∂ 1).boundary M)), Φ p x = x) ∧
      (∀ p, (∀ x (t : normalIioOpens 1), ϕ x p t = t.val.val 0) → ∀ y : M, Φ p y = y) := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := discreteTopology_boundary_one (M := M)
  have h1d (x : ↥((𝓡∂ 1).boundary M)) (p : P) :=
    diffeomorph_normalIio_of_deriv_pos (hϕ0 x p) (hϕ_deriv x p) (hϕ'_pos x p) (hϕ_id x p)
  let e1d (x : ↥((𝓡∂ 1).boundary M)) (p : P) :
      normalIioOpens 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ normalIioOpens 1 :=
    Classical.choose (h1d x p).2
  have he1d_apply (x : ↥((𝓡∂ 1).boundary M)) (p : P) (t : normalIioOpens 1)
      (hlt : ϕ x p t < 1) : e1d x p t = mkNormalIio (ϕ x p t) hlt :=
    Classical.choose_spec (h1d x p).2 t hlt
  have he1d_id (x : ↥((𝓡∂ 1).boundary M)) (p : P) (t : normalIioOpens 1)
      (ht : 7 / 8 ≤ (t.val.val 0 : ℝ)) : e1d x p t = t := by
    rw [he1d_apply x p t ((h1d x p).1 t).2]
    exact mkNormalIio_eq_of_coord (hϕ_id x p t ht)
  have hsingle (p : P) := liftCollarSingleDiffeomorph c (fun x ↦ e1d x p) (fun x ↦ he1d_id x p)
  let Φ (p : P) : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M := Classical.choose (hsingle p)
  have hΦ_collar (p : P) (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) :
      Φ p (c (x, t)) = c (x, e1d x p t) := (Classical.choose_spec (hsingle p)).1 x t
  let K : Set M := c '' {q : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 | q.2.val.val 0 ≤ 7 / 8}
  have hKclosed : IsClosed K := (isCompact_collarClosed c (7 / 8) (by norm_num)).isClosed
  let Uout : TopologicalSpace.Opens M := ⟨Kᶜ, hKclosed.isOpen_compl⟩
  have hΦ_out (p : P) {y : M} (hy : y ∈ Uout) : Φ p y = y :=
    (Classical.choose_spec (hsingle p)).2 y hy
  have hΦ_cont : Continuous (fun p ↦ (Φ p).toContMDiffMap) := by
    let cov : Option ↥((𝓡∂ 1).boundary M) → TopologicalSpace.Opens M
      | none => Uout
      | some x => ⟨c '' ({x} ×ˢ univ), by
          have h1 : IsOpen (c.diffeomorphOpensRange '' ({x} ×ˢ (univ : Set (normalIioOpens 1)))) :=
            c.diffeomorphOpensRange.toHomeomorph.isOpenMap _
              ((isOpen_discrete {x}).prod isOpen_univ)
          have h2 : IsOpen (Subtype.val '' (c.diffeomorphOpensRange '' ({x} ×ˢ univ))) :=
            c.opensRange.isOpen.isOpenMap_subtypeVal _ h1
          have heq : Subtype.val '' (c.diffeomorphOpensRange '' ({x} ×ˢ univ)) =
              c '' ({x} ×ˢ univ) := by
            ext y
            constructor
            · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
              exact ⟨q, hq, (c.coe_diffeomorphOpensRange_apply q).symm⟩
            · rintro ⟨q, hq, rfl⟩
              exact ⟨c.diffeomorphOpensRange q, ⟨q, hq, rfl⟩, c.coe_diffeomorphOpensRange_apply q⟩
          rwa [heq] at h2⟩
    refine continuous_manifoldWeakWhitney_of_forall_continuous_restrict cov (fun y ↦ ?_) fun i ↦ ?_
    · by_cases hy : y ∈ c.opensRange
      · set q := c.diffeomorphOpensRange.symm ⟨y, hy⟩
        refine ⟨some q.1, ⟨q, ⟨rfl, mem_univ _⟩, ?_⟩⟩
        calc c q = (c.diffeomorphOpensRange q : M) := (c.coe_diffeomorphOpensRange_apply q).symm
          _ = y := congrArg Subtype.val (c.diffeomorphOpensRange.apply_symm_apply ⟨y, hy⟩)
      · exact ⟨none, by rintro ⟨q, -, rfl⟩; exact hy (c.apply_mem_opensRange q)⟩
    · cases i with
      | none =>
        have hconst : (fun p : P ↦ ((Φ p).toContMDiffMap).restrict Uout) =
            fun _ ↦ ⟨Subtype.val, contMDiff_subtypeVal⟩ := by
          funext p; apply ContMDiffMap.ext; intro y
          rw [ContMDiffMap.restrict_apply]
          exact hΦ_out p y.property
        rw [hconst]
        exact continuous_const
      | some x =>
        obtain ⟨gx, hgx_cont, hgx_eq⟩ := continuous_mkNormalIioR_manifoldWeakWhitney one_pos
          (hϕ_cont x) (fun p t ↦ ((h1d x p).1 t).1) (fun p t ↦ ((h1d x p).1 t).2)
        let projT : C^∞⟮𝓡∂ 1, cov (some x); 𝓡∂ 1, normalIioOpens 1⟯ :=
          ⟨fun z ↦ (c.diffeomorphOpensRange.symm ⟨z.val, by
            rcases z.property with ⟨q, -, hq⟩; rw [← hq]; exact c.apply_mem_opensRange q⟩).2,
           fun z ↦ by
             have h1 : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
                 (fun w : cov (some x) ↦ (⟨w.val, by
                   rcases w.property with ⟨q, -, hq⟩; rw [← hq]; exact c.apply_mem_opensRange q⟩ :
                   c.opensRange)) := fun w ↦
               (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
                 (U := c.opensRange) _ univ w).mp (contMDiff_subtypeVal w)
             exact (contMDiff_snd.comp (c.diffeomorphOpensRange.symm.contMDiff.comp h1)) z⟩
        let cx : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓡∂ 1, M⟯ :=
          ⟨fun t ↦ c (x, t), c.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩
        have hcomp := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney cx).comp
          (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
            (hgx_cont.prodMk (continuous_const (y := projT))))
        refine hcomp.congr fun p ↦ ContMDiffMap.ext fun z ↦ ?_
        rcases z.property with ⟨⟨x', t⟩, ⟨hx', -⟩, hct⟩
        have hx'_eq : x' = x := hx'
        rw [hx'_eq] at hct
        rw [ContMDiffMap.restrict_apply]
        change c (x, gx p (projT z)) = Φ p z.val
        have hproj : projT z = t := by
          have hmem : z.val ∈ c.opensRange := hct ▸ c.apply_mem_opensRange (x, t)
          have hsymm : c.diffeomorphOpensRange.symm ⟨z.val, hmem⟩ = (x, t) := by
            apply c.diffeomorphOpensRange.injective
            change c.diffeomorphOpensRange (c.diffeomorphOpensRange.symm ⟨z.val, hmem⟩) = _
            rw [c.diffeomorphOpensRange.apply_symm_apply]
            exact Subtype.ext (by
              change z.val = (c.diffeomorphOpensRange (x, t) : M)
              rw [c.coe_diffeomorphOpensRange_apply, hct])
          exact congrArg Prod.snd hsymm
        rw [hproj, hgx_eq p t, ← hct, hΦ_collar, he1d_apply x p t ((h1d x p).1 t).2]
        exact congrArg (fun u ↦ c (x, u)) (Subtype.ext rfl)
  refine ⟨Φ, hΦ_cont, fun p x t ↦ ⟨((h1d x p).1 t).2, ?_⟩, fun p x ↦ ?_, fun p hid y ↦ ?_⟩
  · rw [hΦ_collar, he1d_apply x p t ((h1d x p).1 t).2]
  · have hx : c (x, normalIioOpensZero one_pos) = x := c.apply_zero x
    rw [← hx, hΦ_collar, he1d_apply x p _ ((h1d x p).1 _).2]
    exact congrArg (fun u ↦ c (x, u))
      (mkNormalIio_eq_of_coord (by rw [hϕ0 x p, coe_normalIioOpensZero]; rfl))
  · by_cases hy : y ∈ c.opensRange
    · obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q, c q = y := by
        refine ⟨c.diffeomorphOpensRange.symm ⟨y, hy⟩, ?_⟩
        calc c (c.diffeomorphOpensRange.symm ⟨y, hy⟩)
            = (c.diffeomorphOpensRange (c.diffeomorphOpensRange.symm ⟨y, hy⟩) : M) :=
              (c.coe_diffeomorphOpensRange_apply _).symm
          _ = y := congrArg Subtype.val (c.diffeomorphOpensRange.apply_symm_apply ⟨y, hy⟩)
      rw [hΦ_collar, he1d_apply x p t ((h1d x p).1 t).2]
      exact congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord (hid x t))
    · exact hΦ_out p (by rintro ⟨q, -, rfl⟩; exact hy (c.apply_mem_opensRange q))

/-- For a `C^∞` map `z : normalIioOpens r → ℝ`, its manifold differential at `0` evaluated on
`coordToE1 1` equals the 1D right-derivative of `realOfNormalIio hr z` at `0`. -/
theorem mfderiv_normalIioOpens_zero_eq_realDeriv {r : ℝ} (hr : 0 < r)
    (z : C^∞⟮𝓡∂ 1, normalIioOpens r; 𝓘(ℝ), ℝ⟯) {d : ℝ}
    (hd : HasDerivWithinAt (realOfNormalIio hr z) d (Ico 0 r) 0) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) z (normalIioOpensZero hr) (coordToE1 1) : ℝ) = d := by
  let t₀ : normalIioOpens r := normalIioOpensZero hr
  let T := (extChartAt (𝓡∂ 1) t₀).target
  have h0T : coordToE1 0 ∈ T := by
    dsimp only [T]; rw [extChartAt_normalIioOpens_target]; exact ⟨le_rfl, hr⟩
  have hext0 : extChartAt (𝓡∂ 1) t₀ t₀ = coordToE1 0 := by
    ext i; fin_cases i
    rw [TopologicalSpace.Opens.extChartAt_apply]
    simp [extChartAt, t₀, coe_normalIioOpensZero]
  have hdz_eq : mfderiv (𝓡∂ 1) 𝓘(ℝ) z t₀ =
      fderivWithin ℝ (z ∘ (extChartAt (𝓡∂ 1) t₀).symm) T (coordToE1 0) := by
    rw [(z.contMDiff.mdifferentiableAt (by simp)).mfderiv]
    have hcomp_eq : (extChartAt 𝓘(ℝ) (z t₀) ∘ z ∘ (extChartAt (𝓡∂ 1) t₀).symm) =
        z ∘ (extChartAt (𝓡∂ 1) t₀).symm := rfl
    change fderivWithin ℝ (extChartAt 𝓘(ℝ) (z t₀) ∘ z ∘ (extChartAt (𝓡∂ 1) t₀).symm)
      (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) t₀ t₀) = _
    have hUopen : IsOpen {v : EuclideanSpace ℝ (Fin 1) | v 0 < r} :=
      isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
    have hUmem : {v : EuclideanSpace ℝ (Fin 1) | v 0 < r} ∈ 𝓝 (coordToE1 0) :=
      hUopen.mem_nhds (by simpa using hr)
    have hTeq : range (𝓡∂ 1) ∩ {v : EuclideanSpace ℝ (Fin 1) | v 0 < r} = T := by
      dsimp only [T]; rw [extChartAt_normalIioOpens_target]
      ext v
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨a, ha⟩, h2⟩ ↦ ⟨ha ▸ a.property, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨⟨v, h1⟩, rfl⟩, h2⟩⟩
    rw [hcomp_eq, hext0, ← hTeq, fderivWithin_inter hUmem]
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ) z t₀ (coordToE1 1) : ℝ) = d
  rw [hdz_eq]
  have hzc : ContDiffOn ℝ ∞ (z ∘ (extChartAt (𝓡∂ 1) t₀).symm) T :=
    (z.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm t₀)).contDiffOn
  have hfd : HasFDerivWithinAt (z ∘ (extChartAt (𝓡∂ 1) t₀).symm)
      (fderivWithin ℝ (z ∘ (extChartAt (𝓡∂ 1) t₀).symm) T (coordToE1 0)) T (coordToE1 0) :=
    (hzc.differentiableOn (by simp) _ h0T).hasFDerivWithinAt
  have hcomp := hfd.comp 0 coordToE1.toContinuousLinearMap.hasFDerivWithinAt
    (fun a (ha : a ∈ Ico 0 r) ↦ by
      dsimp only [T]; rw [extChartAt_normalIioOpens_target]; exact ⟨ha.1, ha.2⟩)
  have hd0 : HasDerivWithinAt ((z ∘ (extChartAt (𝓡∂ 1) t₀).symm) ∘ coordToE1)
      (fderivWithin ℝ (z ∘ (extChartAt (𝓡∂ 1) t₀).symm) T (coordToE1 0) (coordToE1 1))
      (Ico 0 r) 0 := by
    simpa [ContinuousLinearMap.comp_apply] using hcomp.hasDerivWithinAt
  have hd1 : HasDerivWithinAt (realOfNormalIio hr z)
      (fderivWithin ℝ (z ∘ (extChartAt (𝓡∂ 1) t₀).symm) T (coordToE1 0) (coordToE1 1))
      (Ico 0 r) 0 :=
    hd0.congr (fun a ha ↦ realOfNormalIio_eq_comp_extChartAt_symm hr z t₀ ha)
      (realOfNormalIio_eq_comp_extChartAt_symm hr z t₀ ⟨le_rfl, hr⟩)
  have hu := uniqueDiffOn_Ico 0 r 0 ⟨le_rfl, hr⟩
  exact (hd1.derivWithin hu).symm.trans (hd.derivWithin hu)

/-- The collar ray `t ↦ c (x, incl t)` has nonzero tangent vector at `t = 0`. -/
theorem mfderiv_collarRay_ne_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M]
    (c : SmoothCollar 0 ∞ M) (x : ↥((𝓡∂ 1).boundary M))
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hle : normalIioOpens t₁ ≤ normalIioOpens 1) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (fun t : normalIioOpens t₁ ↦ c (x, TopologicalSpace.Opens.inclusion hle t))
      (normalIioOpensZero ht₁) (coordToE1 1) ≠ 0 := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let t₀ : normalIioOpens t₁ := normalIioOpensZero ht₁
  let incl : normalIioOpens t₁ → normalIioOpens 1 := TopologicalSpace.Opens.inclusion hle
  have hincl_loc : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ incl := isLocalDiffeomorph_inclusion hle
  have hpair_sm : ContMDiff (𝓡∂ 1) ((𝓡 0).prod (𝓡∂ 1)) ∞
      (fun t : normalIioOpens t₁ ↦ (x, incl t)) := contMDiff_const.prodMk hincl_loc.contMDiff
  have hcomp := mfderiv_comp t₀ (c.contMDiff.mdifferentiableAt (by simp))
    (hpair_sm.mdifferentiableAt (by simp))
  have hval := congrArg (fun M ↦ M (coordToE1 1)) hcomp
  change mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun t ↦ c (x, incl t)) t₀ (coordToE1 1) =
    mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) c (x, incl t₀)
      (mfderiv (𝓡∂ 1) ((𝓡 0).prod (𝓡∂ 1)) (fun t ↦ (x, incl t)) t₀ (coordToE1 1)) at hval
  rw [hval]
  intro h0
  have hcinv := (c.isLocalDiffeomorph (x, incl t₀)).isInvertible_mfderiv (by simp)
  have hz := hcinv.injective (h0.trans (mfderiv _ _ c _).map_zero.symm)
  rw [mfderiv_prodMk mdifferentiableAt_const
    (hincl_loc.contMDiff.mdifferentiableAt (by simp))] at hz
  have h2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) incl t₀ (coordToE1 1) = 0 := congrArg Prod.snd hz
  have h10 := (hincl_loc t₀).isInvertible_mfderiv (by simp) |>.injective
    (h2.trans (mfderiv (𝓡∂ 1) (𝓡∂ 1) incl t₀).map_zero.symm)
  have h01 : (1 : ℝ) = 0 := by
    have h := congrArg (fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0) h10
    change (1 : ℝ) = (0 : ℝ) at h
    exact h
  norm_num at h01

/-- Along the collar normal ray `η t = cw.diffeomorphOpensRange (yB, t)`, the `cw`-depth has
manifold differential `1` on `coordToE1 1` at `t = 0`. -/
theorem mfderiv_depthCw_normalRay_eq_one
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (cw : SmoothCollar 2 ∞ N) (yB : ↥((𝓡∂ 3).boundary N)) :
    (mfderiv (𝓡∂ 3) 𝓘(ℝ) (fun q : cw.opensRange ↦ (cw.diffeomorphOpensRange.symm q).2.val.val 0)
      (cw.diffeomorphOpensRange (yB, normalIioOpensZero one_pos))
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) (fun t : normalIioOpens 1 ↦ cw.diffeomorphOpensRange (yB, t))
        (normalIioOpensZero one_pos) (coordToE1 1)) : ℝ) = (1 : ℝ) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let depthCw : cw.opensRange → ℝ := fun q ↦ (cw.diffeomorphOpensRange.symm q).2.val.val 0
  have hdepthCw_sm : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ depthCw :=
    (((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
      (ModelWithCorners.contMDiff (𝓡∂ 1))).comp contMDiff_subtypeVal).comp
      (contMDiff_snd.comp cw.diffeomorphOpensRange.symm.contMDiff)
  let η : normalIioOpens 1 → cw.opensRange := fun t ↦ cw.diffeomorphOpensRange (yB, t)
  have hη_sm : ContMDiff (𝓡∂ 1) (𝓡∂ 3) ∞ η :=
    cw.diffeomorphOpensRange.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  let depthη : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯ :=
    ⟨depthCw ∘ η, hdepthCw_sm.comp hη_sm⟩
  have hderiv_η :
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) depthη (normalIioOpensZero one_pos) (coordToE1 1) : ℝ) = (1 : ℝ) := by
    refine mfderiv_normalIioOpens_zero_eq_realDeriv one_pos depthη ?_
    refine (hasDerivWithinAt_id (0 : ℝ) (Ico 0 1)).congr (fun s hs ↦ ?_) ?_
    · simp only [realOfNormalIio, hs.2, ↓reduceDIte]
      change (cw.diffeomorphOpensRange.symm
        (cw.diffeomorphOpensRange (yB, mkNormalIioR 1 one_pos s hs.2))).2.val.val 0 = s
      rw [cw.diffeomorphOpensRange.symm_apply_apply]
      exact mkNormalIioR_coord one_pos hs.1 hs.2
    · simp only [realOfNormalIio, one_pos, ↓reduceDIte]
      change (cw.diffeomorphOpensRange.symm
        (cw.diffeomorphOpensRange (yB, mkNormalIioR 1 one_pos 0 one_pos))).2.val.val 0 = 0
      rw [cw.diffeomorphOpensRange.symm_apply_apply]
      exact mkNormalIioR_coord one_pos le_rfl one_pos
  have hcomp := congrArg (fun M ↦ (M (coordToE1 1) : ℝ))
    (mfderiv_comp (normalIioOpensZero one_pos)
      (hdepthCw_sm.mdifferentiableAt (by simp)) (hη_sm.mdifferentiableAt (by simp)))
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ) depthη (normalIioOpensZero one_pos) (coordToE1 1) : ℝ) =
    (mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw (η (normalIioOpensZero one_pos))
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) η (normalIioOpensZero one_pos) (coordToE1 1)) : ℝ) at hcomp
  exact hcomp.symm.trans hderiv_η

/-- For a neat curve `f : NeatCurve M N`, the derivative of its `cw`-depth along `c(x, ·)` at
`t = 0` is strictly positive. -/
theorem deriv_depth_pos_at_boundary
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (f : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    (x : ↥((𝓡∂ 1).boundary M)) {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁1 : t₁ ≤ 1)
    (hf_in : ∀ t : normalIioOpens t₁,
      f.val (c (x, mkNormalIio (t.val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) ht₁1))) ∈ cw.opensRange)
    {z : C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯}
    (hz_eq : ∀ t : normalIioOpens t₁,
      z t = (cw.diffeomorphOpensRange.symm ⟨f.val (c (x,
        mkNormalIio (t.val.val 0) (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) ht₁1))),
        hf_in t⟩).2.val.val 0)
    {d : ℝ} (hd : HasDerivWithinAt (realOfNormalIio ht₁ z) d (Ico 0 t₁) 0) :
    0 < d := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let t₀ : normalIioOpens t₁ := normalIioOpensZero ht₁
  have hxN : (𝓡∂ 3).IsBoundaryPoint (f.val x) := (f.property.2.1 x).2 x.property
  let yB : ↥((𝓡∂ 3).boundary N) := ⟨f.val x, hxN⟩
  have hle_opens : normalIioOpens t₁ ≤ normalIioOpens 1 := fun u hu ↦
    mem_normalIioOpens.2 (lt_of_lt_of_le (mem_normalIioOpens.1 hu) ht₁1)
  let incl : normalIioOpens t₁ → normalIioOpens 1 := TopologicalSpace.Opens.inclusion hle_opens
  have hincl_eq (t : normalIioOpens t₁) :
      incl t = mkNormalIio (t.val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) ht₁1) :=
    (mkNormalIio_eq_of_coord rfl).symm
  have hincl_zero : incl t₀ = normalIioOpensZero one_pos :=
    Subtype.ext (by simp [incl, t₀, coe_normalIioOpensZero])
  have hc0 : c (x, incl t₀) = x := by rw [hincl_zero, c.apply_zero]
  have hy_mem : f.val x ∈ cw.opensRange := by
    change yB.val ∈ cw.opensRange; rw [← cw.apply_zero yB]; exact cw.apply_mem_opensRange _
  let y : cw.opensRange := ⟨f.val x, hy_mem⟩
  have hz0 : z t₀ = 0 := by
    rw [hz_eq t₀]
    have hpt : (⟨f.val (c (x, mkNormalIio (t₀.val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 t₀.property) ht₁1))), hf_in t₀⟩ : cw.opensRange) =
        cw.diffeomorphOpensRange (yB, normalIioOpensZero one_pos) := by
      apply Subtype.ext
      change f.val (c (x, _)) = (cw.diffeomorphOpensRange (yB, normalIioOpensZero one_pos) : N)
      rw [← hincl_eq t₀, hc0, cw.coe_diffeomorphOpensRange_apply, cw.apply_zero]
    rw [hpt, cw.diffeomorphOpensRange.symm_apply_apply]
    simp [coe_normalIioOpensZero]
  have hz_at_0 : realOfNormalIio ht₁ z 0 = 0 := by
    simp only [realOfNormalIio, ht₁, ↓reduceDIte]
    rw [show mkNormalIioR t₁ ht₁ 0 ht₁ = t₀ from
      mkNormalIioR_eq_of_coord (by simp [t₀, coe_normalIioOpensZero])]
    exact hz0
  have hd_nonneg : 0 ≤ d := by
    have htend := (hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 (fun s (hs : s ∈ Ioo 0 t₁) ↦ ⟨⟨hs.1.le, hs.2⟩, hs.1.ne'⟩))
    have : (𝓝[Ioo 0 t₁] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo ht₁.ne]; exact ⟨le_rfl, ht₁.le⟩)
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, hz_at_0, sub_zero, sub_zero]
    have hnonneg : 0 ≤ realOfNormalIio ht₁ z s := by
      simp only [realOfNormalIio, hs.2, ↓reduceDIte, hz_eq]
      exact (cw.diffeomorphOpensRange.symm _).2.val.property
    exact div_nonneg hnonneg hs.1.le
  refine lt_of_le_of_ne hd_nonneg fun hd0 ↦ ?_
  subst hd0
  let depthCw : cw.opensRange → ℝ := fun q ↦ (cw.diffeomorphOpensRange.symm q).2.val.val 0
  have hdepthCw_sm : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ depthCw :=
    (((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
      (ModelWithCorners.contMDiff (𝓡∂ 1))).comp contMDiff_subtypeVal).comp
      (contMDiff_snd.comp cw.diffeomorphOpensRange.symm.contMDiff)
  let eO : TangentSpace (𝓡∂ 3) y ≃L[ℝ] TangentSpace (𝓡∂ 3) (f.val x) :=
    (isLocalDiffeomorph_subtype_val (U := cw.opensRange) y).mfderivToContinuousLinearEquiv
      (n := ∞) (by simp)
  let L : TangentSpace (𝓡∂ 3) (f.val x) →L[ℝ] ℝ :=
    (mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw y).comp eO.symm.toContinuousLinearMap
  have hL_comp_val (v : TangentSpace (𝓡∂ 3) y) :
      L (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : cw.opensRange → N) y v) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw y v := by
    have heOv : eO v = mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : cw.opensRange → N) y v := rfl
    change mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw y (eO.symm _) = _
    rw [← heOv, eO.symm_apply_apply]
  have hL_bd (w : TangentSpace (𝓡 2) yB) :
      L (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N) yB w) = 0 := by
    let ιB : ↥((𝓡∂ 3).boundary N) → cw.opensRange :=
      fun b ↦ cw.diffeomorphOpensRange (b, normalIioOpensZero one_pos)
    have hιB_sm : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ ιB :=
      cw.diffeomorphOpensRange.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hιB_val : (Subtype.val : cw.opensRange → N) ∘ ιB = Subtype.val := by
      funext b; simp [ιB, cw.coe_diffeomorphOpensRange_apply, cw.apply_zero]
    have hιB_yB : ιB yB = y := Subtype.ext (by
      change (cw.diffeomorphOpensRange (yB, normalIioOpensZero one_pos) : N) = f.val x
      rw [cw.coe_diffeomorphOpensRange_apply, cw.apply_zero])
    have hcomp_zero : depthCw ∘ ιB = fun _ ↦ (0 : ℝ) := by
      funext b; simp [depthCw, ιB, coe_normalIioOpensZero]
    have h1 : mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N) yB w =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : cw.opensRange → N) (ιB yB)
          (mfderiv (𝓡 2) (𝓡∂ 3) ιB yB w) := by
      rw [← hιB_val, mfderiv_comp yB ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
        (hιB_sm.mdifferentiableAt (by simp))]; rfl
    have h2 : mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw (ιB yB) (mfderiv (𝓡 2) (𝓡∂ 3) ιB yB w) = 0 := by
      have h3 : mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw (ιB yB) (mfderiv (𝓡 2) (𝓡∂ 3) ιB yB w) =
          mfderiv (𝓡 2) 𝓘(ℝ) (depthCw ∘ ιB) yB w := by
        rw [mfderiv_comp yB (hdepthCw_sm.mdifferentiableAt (by simp))
          (hιB_sm.mdifferentiableAt (by simp))]; rfl
      rw [h3, hcomp_zero, mfderiv_const]; rfl
    rw [h1, hιB_yB, hL_comp_val, ← hιB_yB]; exact h2
  have hL_curve (v : TangentSpace (𝓡∂ 1) (x : M)) :
      L (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val x v) = 0 := by
    have hincl_loc : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ incl :=
      isLocalDiffeomorph_inclusion hle_opens
    let γ : normalIioOpens t₁ → M := fun t ↦ c (x, incl t)
    have hγ_sm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ γ :=
      c.contMDiff.comp (contMDiff_const.prodMk hincl_loc.contMDiff)
    let fγ : normalIioOpens t₁ → cw.opensRange := fun t ↦ ⟨f.val (γ t), by
      simpa only [γ, hincl_eq t] using hf_in t⟩
    have hfγ_sm : ContMDiff (𝓡∂ 1) (𝓡∂ 3) ∞ fγ := fun t ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := cw.opensRange) _ univ t).mp
        ((f.val.contMDiff.comp hγ_sm) t)
    have hfγ_t₀ : fγ t₀ = y := Subtype.ext (by change f.val (c (x, incl t₀)) = f.val x; rw [hc0])
    have hz_comp : (z : normalIioOpens t₁ → ℝ) = depthCw ∘ fγ := by
      funext t
      rw [hz_eq t]
      dsimp only [Function.comp_apply, depthCw]
      have hpt : (⟨f.val (c (x, mkNormalIio (t.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) ht₁1))), hf_in t⟩ : cw.opensRange) =
          fγ t := Subtype.ext (by change f.val (c (x, mkNormalIio _ _)) = f.val (c (x, incl t))
                                  rw [hincl_eq t])
      rw [hpt]
    have hdz0 : (mfderiv (𝓡∂ 1) 𝓘(ℝ) z t₀ (coordToE1 1) : ℝ) = 0 :=
      mfderiv_normalIioOpens_zero_eq_realDeriv ht₁ z hd
    have hL_dir : L (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val x
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) γ t₀ (coordToE1 1))) = 0 := by
      have ha : mfderiv (𝓡∂ 1) (𝓡∂ 3) (f.val ∘ γ) t₀ (coordToE1 1) =
          mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val (γ t₀) (mfderiv (𝓡∂ 1) (𝓡∂ 1) γ t₀ (coordToE1 1)) := by
        rw [mfderiv_comp t₀ (f.val.contMDiff.mdifferentiableAt (by simp))
          (hγ_sm.mdifferentiableAt (by simp))]; rfl
      have hb : mfderiv (𝓡∂ 1) (𝓡∂ 3) ((Subtype.val : cw.opensRange → N) ∘ fγ) t₀ (coordToE1 1) =
          mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : cw.opensRange → N) (fγ t₀)
            (mfderiv (𝓡∂ 1) (𝓡∂ 3) fγ t₀ (coordToE1 1)) := by
        rw [mfderiv_comp t₀ ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
          (hfγ_sm.mdifferentiableAt (by simp))]; rfl
      have h1 : mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val x (mfderiv (𝓡∂ 1) (𝓡∂ 1) γ t₀ (coordToE1 1)) =
          mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : cw.opensRange → N) y
            (mfderiv (𝓡∂ 1) (𝓡∂ 3) fγ t₀ (coordToE1 1)) := by
        have hγ0 : γ t₀ = x := hc0
        rw [← hγ0, ← ha]
        change mfderiv (𝓡∂ 1) (𝓡∂ 3) ((Subtype.val : cw.opensRange → N) ∘ fγ) t₀ (coordToE1 1) = _
        rw [hb, hfγ_t₀]
      rw [h1]
      have h3 : mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw (fγ t₀) (mfderiv (𝓡∂ 1) (𝓡∂ 3) fγ t₀ (coordToE1 1)) =
          mfderiv (𝓡∂ 1) 𝓘(ℝ) z t₀ (coordToE1 1) := by
        rw [hz_comp, mfderiv_comp t₀ (hdepthCw_sm.mdifferentiableAt (by simp))
          (hfγ_sm.mdifferentiableAt (by simp))]; rfl
      exact (hL_comp_val _).trans (by rw [← hfγ_t₀, h3]; exact hdz0)
    have hw_ne : mfderiv (𝓡∂ 1) (𝓡∂ 1) γ t₀ (coordToE1 1) ≠ 0 :=
      mfderiv_collarRay_ne_zero c x ht₁ hle_opens
    let w₀ : TangentSpace (𝓡∂ 1) (x : M) := mfderiv (𝓡∂ 1) (𝓡∂ 1) γ t₀ (coordToE1 1)
    let wE : EuclideanSpace ℝ (Fin 1) := w₀
    let vE : EuclideanSpace ℝ (Fin 1) := v
    have hw₀_coord : wE 0 ≠ 0 := by
      intro h0
      apply hw_ne
      change wE = (0 : EuclideanSpace ℝ (Fin 1))
      ext i; fin_cases i; exact h0
    have hv_smul : v = (vE 0 / wE 0) • w₀ := by
      change vE = (vE 0 / wE 0) • wE
      ext i; fin_cases i; simp [div_mul_cancel₀ _ hw₀_coord]
    rw [hv_smul, map_smul, map_smul, hL_dir, smul_zero]
  have hL_zero (v : TangentSpace (𝓡∂ 3) (f.val x)) : L v = 0 := by
    have hv : v ∈ (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val x).toLinearMap.range ⊔
        (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N) yB).toLinearMap.range := by
      rw [f.property.2.2 x hxN]; trivial
    rcases Submodule.mem_sup.1 hv with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [map_add]
    change L (mfderiv (𝓡∂ 1) (𝓡∂ 3) f.val x a) +
      L (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N) yB b) = 0
    rw [hL_curve a, hL_bd b, add_zero]
  have hη0 : cw.diffeomorphOpensRange (yB, normalIioOpensZero one_pos) = y := Subtype.ext (by
    change (cw.diffeomorphOpensRange (yB, normalIioOpensZero one_pos) : N) = f.val x
    rw [cw.coe_diffeomorphOpensRange_apply, cw.apply_zero])
  have h1 := mfderiv_depthCw_normalRay_eq_one cw yB
  rw [hη0] at h1
  let v₀ : TangentSpace (𝓡∂ 3) y :=
    mfderiv (𝓡∂ 1) (𝓡∂ 3) (fun t : normalIioOpens 1 ↦ cw.diffeomorphOpensRange (yB, t))
      (normalIioOpensZero one_pos) (coordToE1 1)
  have h1' : (mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw y v₀ : ℝ) = (1 : ℝ) := h1
  have h0 : (mfderiv (𝓡∂ 3) 𝓘(ℝ) depthCw y v₀ : ℝ) = (0 : ℝ) :=
    (hL_comp_val v₀).symm.trans (hL_zero _)
  have h10 : (1 : ℝ) = (0 : ℝ) := h1'.symm.trans h0
  exact one_ne_zero h10

/-- Uniform collar width `t₀ ∈ (0, 1/2]` on which a compact family of fixed-end neat curves maps
into `cw.opensRange`. -/
theorem exists_collar_range_width
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (F : C(P, ref.FixedEnds)) :
    ∃ (t₀ : ℝ) (_ : 0 < t₀) (_ : t₀ ≤ 1 / 2),
      ∀ p (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens t₀),
        (F p).val.val (c (x, mkNormalIio (t.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) (by linarith)))) ∈ cw.opensRange := by
  classical
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let _ : Finite ↥((𝓡∂ 1).boundary M) := (finite_boundary_one (M := M)).to_subtype
  let _ : Fintype ↥((𝓡∂ 1).boundary M) := Fintype.ofFinite _
  have hF_eval : Continuous (fun q : P × M ↦ (F q.1).val.val q.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      ((continuous_subtypeVal.comp (continuous_subtypeVal.comp F.continuous)).prodMap continuous_id)
  have hex_t₀ (x : ↥((𝓡∂ 1).boundary M)) : ∃ r > 0, r ≤ 1 / 2 ∧
      ∀ p (t : normalIioOpens 1), (t.val.val 0 : ℝ) < r →
        (F p).val.val (c (x, t)) ∈ cw.opensRange := by
    have hcont : Continuous (fun q : P × normalIioOpens 1 ↦ (F q.1).val.val (c (x, q.2))) :=
      hF_eval.comp (continuous_fst.prodMk
        (c.contMDiff.continuous.comp (continuous_const.prodMk continuous_snd)))
    have hopen : IsOpen {q : P × normalIioOpens 1 | (F q.1).val.val (c (x, q.2)) ∈ cw.opensRange} :=
      cw.opensRange.isOpen.preimage hcont
    have hsub : (univ : Set P) ×ˢ {normalIioOpensZero one_pos} ⊆
        {q : P × normalIioOpens 1 | (F q.1).val.val (c (x, q.2)) ∈ cw.opensRange} := by
      rintro ⟨p, t⟩ ⟨-, rfl⟩
      have hpt : (F p).val.val (c (x, normalIioOpensZero one_pos)) = ref.val x := by
        rw [c.apply_zero]; exact (F p).property x.property
      change (F p).val.val (c (x, normalIioOpensZero one_pos)) ∈ cw.opensRange
      rw [hpt]
      have hcw0 := cw.apply_zero ⟨ref.val x, (ref.property.2.1 x).2 x.property⟩
      change (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ : ↥((𝓡∂ 3).boundary N)).val ∈
        cw.opensRange
      rw [← hcw0]; exact cw.apply_mem_opensRange _
    obtain ⟨U, V, _, hVopen, hUuniv, hV0, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
    have hVnhds : normalRay ⁻¹' (Subtype.val '' V) ∈ 𝓝 (0 : ℝ) := by
      have hV' : IsOpen (Subtype.val '' V : Set (EuclideanHalfSpace 1)) :=
        (normalIioOpens 1).isOpen.isOpenMap_subtypeVal _ hVopen
      refine (hV'.preimage continuous_normalRay).mem_nhds ⟨normalIioOpensZero one_pos, hV0 rfl, ?_⟩
      apply Subtype.ext; ext i; fin_cases i
      simp [coe_normalIioOpensZero]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hVnhds
    refine ⟨min r (1 / 2), lt_min hr_pos (by norm_num), min_le_right _ _, fun p t ht ↦ ?_⟩
    have hball : t.val.val 0 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.val.property]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    have htV : t ∈ V := by
      rcases hr_sub hball with ⟨u, huV, hu_eq⟩
      have hut : u = t := Subtype.ext (by
        rw [hu_eq]; apply Subtype.ext; ext i; fin_cases i
        exact normalRay_coe_apply_of_nonneg t.val.property)
      exact hut ▸ huV
    exact hUV (a := (p, t)) ⟨hUuniv (mem_univ p), htV⟩
  let r₀ (x : ↥((𝓡∂ 1).boundary M)) : ℝ := Classical.choose (hex_t₀ x)
  have hr₀_pos (x) : 0 < r₀ x := (Classical.choose_spec (hex_t₀ x)).1
  have hr₀_spec (x) := (Classical.choose_spec (hex_t₀ x)).2.2
  let t₀ : ℝ := Finset.inf' (insert (1 / 2 : ℝ) (Finset.image r₀ Finset.univ))
    (Finset.insert_nonempty _ _) id
  have ht₀ : 0 < t₀ := by
    rw [Finset.lt_inf'_iff]; intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · norm_num
    · rcases Finset.mem_image.1 ha' with ⟨x, -, rfl⟩; exact hr₀_pos x
  have ht₀_half : t₀ ≤ 1 / 2 := Finset.inf'_le id (Finset.mem_insert_self _ _)
  refine ⟨t₀, ht₀, ht₀_half, fun p x t ↦ ?_⟩
  have ht_lt : t.val.val 0 < r₀ x := lt_of_lt_of_le (mem_normalIioOpens.1 t.property)
    (Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
  refine hr₀_spec x p _ ?_
  rwa [mkNormalIio_coord t.val.property]

/-- Uniform positive lower bound on a continuous compact family of functions on `normalIioOpens t₀`
that are strictly positive at `t = 0`. -/
theorem exists_slope_lower_bound {t₀ : ℝ} (ht₀ : 0 < t₀)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {g : P → C^∞⟮𝓡∂ 1, normalIioOpens t₀; 𝓘(ℝ), ℝ⟯}
    (hg_cont : Continuous g) (hg_pos : ∀ p, 0 < g p (normalIioOpensZero ht₀)) :
    ∃ r > 0, r ≤ t₀ ∧ ∃ c > 0, ∀ p (t : normalIioOpens t₀), (t.val.val 0 : ℝ) < r → c ≤ g p t := by
  by_cases hP : IsEmpty P
  · exact ⟨t₀, ht₀, le_rfl, 1, zero_lt_one, fun p ↦ isEmptyElim p⟩
  · have : Nonempty P := not_isEmpty_iff.1 hP
    have hg_eval : Continuous (fun q : P × normalIioOpens t₀ ↦ g q.1 q.2) :=
      ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp (hg_cont.prodMap continuous_id)
    have hg_0_cont : Continuous (fun p : P ↦ g p (normalIioOpensZero ht₀)) :=
      hg_eval.comp (continuous_id.prodMk (continuous_const (y := normalIioOpensZero ht₀)))
    obtain ⟨p₀, -, hp₀_min⟩ := isCompact_univ.exists_isMinOn
      (f := fun p : P ↦ g p (normalIioOpensZero ht₀)) Set.univ_nonempty hg_0_cont.continuousOn
    let c : ℝ := g p₀ (normalIioOpensZero ht₀) / 2
    have hc : 0 < c := half_pos (hg_pos p₀)
    have hopen : IsOpen {q : P × normalIioOpens t₀ | c < g q.1 q.2} :=
      isOpen_lt continuous_const hg_eval
    have hsub : (univ : Set P) ×ˢ {normalIioOpensZero ht₀} ⊆
        {q : P × normalIioOpens t₀ | c < g q.1 q.2} := by
      rintro ⟨p, t⟩ ⟨-, rfl⟩
      have hle : g p₀ (normalIioOpensZero ht₀) ≤ g p (normalIioOpensZero ht₀) :=
        hp₀_min (mem_univ p)
      dsimp only [mem_ofPred_eq, c]; linarith [hg_pos p₀]
    obtain ⟨U, V, _, hVopen, hUuniv, hV0, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
    have hVnhds : normalRay ⁻¹' (Subtype.val '' V) ∈ 𝓝 (0 : ℝ) := by
      have hV' : IsOpen (Subtype.val '' V : Set (EuclideanHalfSpace 1)) :=
        (normalIioOpens t₀).isOpen.isOpenMap_subtypeVal _ hVopen
      refine (hV'.preimage continuous_normalRay).mem_nhds ⟨normalIioOpensZero ht₀, hV0 rfl, ?_⟩
      apply Subtype.ext; ext i; fin_cases i
      simp [coe_normalIioOpensZero]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hVnhds
    refine ⟨min r t₀, lt_min hr_pos ht₀, min_le_right _ _, c, hc, fun p t ht ↦ ?_⟩
    have hball : t.val.val 0 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.val.property]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    have htV : t ∈ V := by
      rcases hr_sub hball with ⟨u, huV, hu_eq⟩
      have hut : u = t := Subtype.ext (by
        rw [hu_eq]; apply Subtype.ext; ext i; fin_cases i
        exact normalRay_coe_apply_of_nonneg t.val.property)
      exact hut ▸ huV
    exact (hUV (a := (p, t)) ⟨hUuniv (mem_univ p), htV⟩).le

/-- For a compact family of neat curves with fixed endpoints, there exist uniform collar width
`t₁ ∈ (0, 1/2]` and lower slope bound `c₀ > 0` on which the `cw`-depth maps are defined, smooth,
continuous in `C^∞`, and have derivative bounded below by `c₀`. -/
theorem exists_depth_tube_bounds
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    (hcw : ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t))
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (F : C(P, ref.FixedEnds)) :
    ∃ (t₁ c₀ : ℝ) (ht₁ : 0 < t₁) (ht₁_half : t₁ ≤ 1 / 2) (_ : 0 < c₀)
      (z z' : ↥((𝓡∂ 1).boundary M) → P → C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯),
      (∀ x, Continuous (z x)) ∧ (∀ x, Continuous (z' x)) ∧
      (∀ p x (t : normalIioOpens t₁),
        (F p).val.val (c (x, mkNormalIio (t.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) (by linarith)))) ∈ cw.opensRange) ∧
      (∀ p x (t : normalIioOpens t₁) (hmem : (F p).val.val (c (x, mkNormalIio (t.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) (by linarith)))) ∈ cw.opensRange),
        z x p t = (cw.diffeomorphOpensRange.symm ⟨_, hmem⟩).2.val.val 0) ∧
      (∀ p x, z x p (normalIioOpensZero ht₁) = 0) ∧
      (∀ p x (t : normalIioOpens t₁),
        HasDerivWithinAt (realOfNormalIio ht₁ (z x p)) (z' x p t) (Ico 0 t₁) (t.val.val 0)) ∧
      (∀ p x (t : normalIioOpens t₁), c₀ ≤ z' x p t) ∧
      (∀ p, F p ∈ collarFixedSet ref c (1 / 2) →
        ∀ x (t : normalIioOpens t₁), z x p t = t.val.val 0) := by
  classical
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let _ : Finite ↥((𝓡∂ 1).boundary M) := (finite_boundary_one (M := M)).to_subtype
  let _ : Fintype ↥((𝓡∂ 1).boundary M) := Fintype.ofFinite _
  obtain ⟨t₀, ht₀, ht₀_half, ht₀_in⟩ := exists_collar_range_width ref c cw F
  let depthCw : C^∞⟮𝓡∂ 3, cw.opensRange; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun q ↦ (cw.diffeomorphOpensRange.symm q).2.val.val 0,
     (((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
       (ModelWithCorners.contMDiff (𝓡∂ 1))).comp contMDiff_subtypeVal).comp
       (contMDiff_snd.comp cw.diffeomorphOpensRange.symm.contMDiff)⟩
  have hle₀ : normalIioOpens t₀ ≤ normalIioOpens 1 := fun u hu ↦
    mem_normalIioOpens.2 (lt_of_lt_of_le (mem_normalIioOpens.1 hu) (by linarith))
  let cx₀ (x : ↥((𝓡∂ 1).boundary M)) : C^∞⟮𝓡∂ 1, normalIioOpens t₀; 𝓡∂ 1, M⟯ :=
    ⟨fun t ↦ c (x, TopologicalSpace.Opens.inclusion hle₀ t),
     c.contMDiff.comp (contMDiff_const.prodMk (isLocalDiffeomorph_inclusion hle₀).contMDiff)⟩
  have hcx₀_eq (x) (t : normalIioOpens t₀) :
      cx₀ x t = c (x, mkNormalIio (t.val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) (by linarith))) :=
    congrArg (fun u ↦ c (x, u)) (mkNormalIio_eq_of_coord rfl).symm
  let z₀ (x : ↥((𝓡∂ 1).boundary M)) (p : P) : C^∞⟮𝓡∂ 1, normalIioOpens t₀; 𝓘(ℝ), ℝ⟯ :=
    depthCw.comp (((F p).val.val.comp (cx₀ x)).codRestrictOpens cw.opensRange fun t ↦ by
      change (F p).val.val (cx₀ x t) ∈ cw.opensRange; rw [hcx₀_eq]; exact ht₀_in p x t)
  have hz₀_cont (x : ↥((𝓡∂ 1).boundary M)) : Continuous (z₀ x) := by
    have hcomp : Continuous (fun p : P ↦ (F p).val.val.comp (cx₀ x)) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((continuous_subtypeVal.comp (continuous_subtypeVal.comp F.continuous)).prodMk
          (continuous_const (y := cx₀ x)))
    exact (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
      (𝓡∂ 1) (normalIioOpens t₀) cw.opensRange depthCw).comp
      (hcomp.subtype_mk fun p t ↦ by
        change (F p).val.val (cx₀ x t) ∈ cw.opensRange; rw [hcx₀_eq]; exact ht₀_in p x t)
  have hz₀_apply (x) (p) (t : normalIioOpens t₀) :
      z₀ x p t = (cw.diffeomorphOpensRange.symm
        ⟨(F p).val.val (c (x, mkNormalIio (t.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) (by linarith)))),
          ht₀_in p x t⟩).2.val.val 0 := by
    change (cw.diffeomorphOpensRange.symm
      (((F p).val.val.comp (cx₀ x)).codRestrictOpens cw.opensRange _ t)).2.val.val 0 = _
    have hsub : (((F p).val.val.comp (cx₀ x)).codRestrictOpens cw.opensRange (fun s ↦ by
        change (F p).val.val (cx₀ x s) ∈ cw.opensRange; rw [hcx₀_eq]; exact ht₀_in p x s) t) =
        ⟨(F p).val.val (c (x, mkNormalIio (t.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 t.property) (by linarith)))), ht₀_in p x t⟩ :=
      Subtype.ext (by
        rw [ContMDiffMap.coe_codRestrictOpens_apply, ContMDiffMap.comp_apply, hcx₀_eq])
    rw [hsub]
  obtain ⟨z₀', hz₀'_deriv⟩ :
      ∃ z₀' : ↥((𝓡∂ 1).boundary M) → P → C^∞⟮𝓡∂ 1, normalIioOpens t₀; 𝓘(ℝ), ℝ⟯,
        ∀ x p (t : normalIioOpens t₀),
          HasDerivWithinAt (realOfNormalIio ht₀ (z₀ x p)) (z₀' x p t) (Ico 0 t₀) (t.val.val 0) :=
    ⟨fun x p ↦ Classical.choose (exists_deriv_normalIio_infty ht₀ (z₀ x p)),
     fun x p ↦ Classical.choose_spec (exists_deriv_normalIio_infty ht₀ (z₀ x p))⟩
  have hz₀'_cont (x : ↥((𝓡∂ 1).boundary M)) : Continuous (z₀' x) :=
    continuous_deriv_normalIio_infty ht₀ (hz₀_cont x) (hz₀'_deriv x)
  have hex_t₁ (x : ↥((𝓡∂ 1).boundary M)) := exists_slope_lower_bound ht₀ (hz₀'_cont x) fun p ↦ by
    have hd := hz₀'_deriv x p (normalIioOpensZero ht₀)
    have h0 : (normalIioOpensZero ht₀).val.val 0 = 0 := by simp [coe_normalIioOpensZero]
    rw [h0] at hd
    exact deriv_depth_pos_at_boundary (F p).val c cw x ht₀ (by linarith) (ht₀_in p x)
      (hz₀_apply x p) hd
  let r₁ (x : ↥((𝓡∂ 1).boundary M)) : ℝ := Classical.choose (hex_t₁ x)
  have hr₁_pos (x) : 0 < r₁ x := (Classical.choose_spec (hex_t₁ x)).1
  let c₁ (x : ↥((𝓡∂ 1).boundary M)) : ℝ := Classical.choose (Classical.choose_spec (hex_t₁ x)).2.2
  have hc₁_pos (x) : 0 < c₁ x :=
    (Classical.choose_spec (Classical.choose_spec (hex_t₁ x)).2.2).1
  have hc₁_spec (x) :=
    (Classical.choose_spec (Classical.choose_spec (hex_t₁ x)).2.2).2
  let t₁ : ℝ := Finset.inf' (insert t₀ (Finset.image r₁ Finset.univ))
    (Finset.insert_nonempty _ _) id
  let c₀ : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.image c₁ Finset.univ))
    (Finset.insert_nonempty _ _) id
  have ht₁ : 0 < t₁ := by
    rw [Finset.lt_inf'_iff]; intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact ht₀
    · rcases Finset.mem_image.1 ha' with ⟨x, -, rfl⟩; exact hr₁_pos x
  have ht₁_le_t₀ : t₁ ≤ t₀ := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have ht₁_half : t₁ ≤ 1 / 2 := ht₁_le_t₀.trans ht₀_half
  have hc₀ : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]; intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact zero_lt_one
    · rcases Finset.mem_image.1 ha' with ⟨x, -, rfl⟩; exact hc₁_pos x
  have hle₁ : normalIioOpens t₁ ≤ normalIioOpens t₀ := fun u hu ↦
    mem_normalIioOpens.2 (lt_of_lt_of_le (mem_normalIioOpens.1 hu) ht₁_le_t₀)
  let ι₁ : C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓡∂ 1, normalIioOpens t₀⟯ :=
    ⟨TopologicalSpace.Opens.inclusion hle₁, (isLocalDiffeomorph_inclusion hle₁).contMDiff⟩
  let z (x : ↥((𝓡∂ 1).boundary M)) (p : P) : C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯ :=
    (z₀ x p).comp ι₁
  let z' (x : ↥((𝓡∂ 1).boundary M)) (p : P) : C^∞⟮𝓡∂ 1, normalIioOpens t₁; 𝓘(ℝ), ℝ⟯ :=
    (z₀' x p).comp ι₁
  refine ⟨t₁, c₀, ht₁, ht₁_half, hc₀, z, z', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((hz₀_cont x).prodMk (continuous_const (y := ι₁)))
  · intro x
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((hz₀'_cont x).prodMk (continuous_const (y := ι₁)))
  · intro p x t
    exact ht₀_in p x (ι₁ t)
  · intro p x t hmem
    rw [ContMDiffMap.comp_apply, hz₀_apply x p (ι₁ t)]
    rfl
  · intro p x
    rw [ContMDiffMap.comp_apply, hz₀_apply x p (ι₁ (normalIioOpensZero ht₁))]
    have h0 : mkNormalIio ((ι₁ (normalIioOpensZero ht₁)).val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 (ι₁ (normalIioOpensZero ht₁)).property)
          (by linarith)) = normalIioOpensZero one_pos :=
      mkNormalIio_eq_of_coord (by simp [ι₁, coe_normalIioOpensZero])
    have hpt : (F p).val.val (c (x, mkNormalIio ((ι₁ (normalIioOpensZero ht₁)).val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 (ι₁ (normalIioOpensZero ht₁)).property)
          (by linarith)))) = ref.val x := by
      rw [h0, c.apply_zero]; exact (F p).property x.property
    have hsub : (⟨(F p).val.val (c (x, mkNormalIio ((ι₁ (normalIioOpensZero ht₁)).val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 (ι₁ (normalIioOpensZero ht₁)).property)
          (by linarith)))), ht₀_in p x (ι₁ (normalIioOpensZero ht₁))⟩ : cw.opensRange) =
        cw.diffeomorphOpensRange (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩,
          normalIioOpensZero one_pos) := Subtype.ext (by
      change (F p).val.val _ = (cw.diffeomorphOpensRange _ : N)
      rw [hpt, cw.coe_diffeomorphOpensRange_apply, cw.apply_zero])
    rw [hsub, cw.diffeomorphOpensRange.symm_apply_apply]
    simp [coe_normalIioOpensZero]
  · intro p x t
    have hd := (hz₀'_deriv x p (ι₁ t)).mono
      (fun u (hu : u ∈ Ico 0 t₁) ↦ ⟨hu.1, lt_of_lt_of_le hu.2 ht₁_le_t₀⟩)
    refine hd.congr (fun u hu ↦ ?_) ?_
    · have hu0 : u < t₀ := lt_of_lt_of_le hu.2 ht₁_le_t₀
      simp only [realOfNormalIio, hu.2, hu0, ↓reduceDIte]
      change z₀ x p (ι₁ (mkNormalIioR t₁ ht₁ u hu.2)) = z₀ x p (mkNormalIioR t₀ ht₀ u hu0)
      rfl
    · have ht1' : (ι₁ t).val.val 0 < t₁ := mem_normalIioOpens.1 t.property
      have ht0' : (ι₁ t).val.val 0 < t₀ := lt_of_lt_of_le ht1' ht₁_le_t₀
      simp only [realOfNormalIio, ht1', ht0', ↓reduceDIte]
      change z₀ x p (ι₁ (mkNormalIioR t₁ ht₁ ((ι₁ t).val.val 0) ht1')) =
        z₀ x p (mkNormalIioR t₀ ht₀ ((ι₁ t).val.val 0) ht0')
      rfl
  · intro p x t
    have hc_le : c₀ ≤ c₁ x :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have ht_lt : (ι₁ t).val.val 0 < r₁ x :=
      lt_of_lt_of_le (mem_normalIioOpens.1 t.property)
        (Finset.inf'_le id (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    exact hc_le.trans (hc₁_spec x p (ι₁ t) ht_lt)
  · intro p hp x t
    rw [ContMDiffMap.comp_apply, hz₀_apply x p (ι₁ t)]
    have ht_half : t.val.val 0 ≤ 1 / 2 := (mem_normalIioOpens.1 t.property).le.trans ht₁_half
    have hpt : (F p).val.val (c (x, mkNormalIio ((ι₁ t).val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 (ι₁ t).property) (by linarith)))) =
        cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩,
          mkNormalIio (t.val.val 0) (lt_of_lt_of_le (mem_normalIioOpens.1 t.property)
            (by linarith))) := by
      change (F p).val.val (c (x, mkNormalIio (t.val.val 0) _)) = _
      have h1 := hp x (mkNormalIio (t.val.val 0) (lt_of_lt_of_le (mem_normalIioOpens.1 t.property)
        (by linarith))) (by rw [mkNormalIio_coord t.val.property]; exact ht_half)
      rw [h1]
      exact hcw x _ (by rw [mkNormalIio_coord t.val.property]; linarith)
    have hsub : (⟨(F p).val.val (c (x, mkNormalIio ((ι₁ t).val.val 0)
        (lt_of_lt_of_le (mem_normalIioOpens.1 (ι₁ t).property) (by linarith)))),
        ht₀_in p x (ι₁ t)⟩ : cw.opensRange) =
        cw.diffeomorphOpensRange (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩,
          mkNormalIio (t.val.val 0) (lt_of_lt_of_le (mem_normalIioOpens.1 t.property)
            (by linarith))) := Subtype.ext (by
      change (F p).val.val _ = (cw.diffeomorphOpensRange _ : N)
      rw [hpt, cw.coe_diffeomorphOpensRange_apply])
    rw [hsub, cw.diffeomorphOpensRange.symm_apply_apply, mkNormalIio_coord t.val.property]

/-- Auxiliary global upper bound `M_ρ ≥ 1` for `normBump (1 / 2) (7 / 8)`. -/
theorem exists_normBump_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, normBump (1 / 2) (7 / 8) (by norm_num) t ≤ M := by
  let ρ := normBump (1 / 2) (7 / 8) (by norm_num)
  have hcont : Continuous ρ := (contDiff_normBump (by norm_num)).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 7 / 8)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 1, le_max_right B 1, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (1 / 2 : ℝ) (7 / 8)
  · have h := hB t ht
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  · have hzero : ρ t = 0 := normBump_eq_zero (by norm_num) (by
      by_contra h; push Not at h; exact ht ⟨h.1.le, h.2.le⟩)
    change ρ t ≤ max B 1
    rw [hzero]
    exact le_trans zero_le_one (le_max_right B 1)

/-- Cutoff of a positive derivative family `u'` on `[0, s₀)` to `1` on `[a, 1)`. -/
theorem build_g0_cutoff_family {s₀ a δ₁ : ℝ} (hs₀ : 0 < s₀) (_hs₀_half : s₀ ≤ 1 / 2)
    (_hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < a) (ha_lt : a < s₀)
    {P : Type*} [TopologicalSpace P]
    {u' : P → C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯}
    (hu' : Continuous u')
    (hu'_pos : ∀ p (s : normalIioOpens s₀), 0 < u' p s) :
    ∃ g₀ : P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯,
      Continuous g₀ ∧
      (∀ p (t : normalIioOpens 1), a ≤ t.val.val 0 → g₀ p t = 1) ∧
      (∀ p (t : normalIioOpens 1) (ht : t.val.val 0 < s₀),
        g₀ p t = smoothCutoff δ₁ a (t.val.val 0) *
          u' p (mkNormalIioR s₀ hs₀ (t.val.val 0) ht) +
          (1 - smoothCutoff δ₁ a (t.val.val 0))) ∧
      (∀ p (t : normalIioOpens 1), 0 < g₀ p t) := by
  classical
  have hcoord_sm : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : normalIioOpens 1 ↦ (t.val.val 0 : ℝ)) :=
    ((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
      (ModelWithCorners.contMDiff (𝓡∂ 1))).comp contMDiff_subtypeVal
  let g₀Raw (p : P) (t : normalIioOpens 1) : ℝ :=
    if h : t.val.val 0 < s₀ then
      smoothCutoff δ₁ a (t.val.val 0) * u' p (mkNormalIioR s₀ hs₀ (t.val.val 0) h) +
        (1 - smoothCutoff δ₁ a (t.val.val 0))
    else 1
  have hg₀_eq_one (p : P) (t : normalIioOpens 1) (ht : a ≤ t.val.val 0) : g₀Raw p t = 1 := by
    by_cases h : t.val.val 0 < s₀
    · simp only [g₀Raw, h, ↓reduceDIte, smoothCutoff_eq_zero hδ₁_lt ht, zero_mul, sub_zero,
        zero_add]
    · simp only [g₀Raw, h, ↓reduceDIte]
  let U₁ : TopologicalSpace.Opens (normalIioOpens 1) :=
    ⟨{t : normalIioOpens 1 | t.val.val 0 < s₀},
     isOpen_lt hcoord_sm.continuous continuous_const⟩
  let U₂ : TopologicalSpace.Opens (normalIioOpens 1) :=
    ⟨{t : normalIioOpens 1 | a < t.val.val 0},
     isOpen_lt continuous_const hcoord_sm.continuous⟩
  have hU₁_to_s₀_sm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun t : U₁ ↦ mkNormalIioR s₀ hs₀ (t.val.val.val 0) t.property) := fun t₀ ↦ by
    refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (U := normalIioOpens s₀) _ univ t₀).mp ?_
    exact (contMDiff_subtypeVal.comp contMDiff_subtypeVal t₀).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        apply Subtype.ext; ext i; fin_cases i
        exact normalRay_coe_apply_of_nonneg t.val.val.property)
  let toS₀ : C^∞⟮𝓡∂ 1, U₁; 𝓡∂ 1, normalIioOpens s₀⟯ :=
    ⟨fun t ↦ mkNormalIioR s₀ hs₀ (t.val.val.val 0) t.property, hU₁_to_s₀_sm⟩
  have hg₀_sm (p : P) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (g₀Raw p) := by
    intro t₀
    by_cases h : t₀.val.val 0 < s₀
    · have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : U₁ ↦
          smoothCutoff δ₁ a (t.val.val.val 0) * u' p (toS₀ t) +
            (1 - smoothCutoff δ₁ a (t.val.val.val 0))) := by
        have hcut : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : U₁ ↦ smoothCutoff δ₁ a (t.val.val.val 0)) :=
          (contDiff_smoothCutoff δ₁ a).contMDiff.comp (hcoord_sm.comp contMDiff_subtypeVal)
        exact (hcut.mul ((u' p).contMDiff.comp toS₀.contMDiff)).add (contMDiff_const.sub hcut)
      have hsub : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : U₁ ↦ g₀Raw p t.val) ⟨t₀, h⟩ :=
        (h1 ⟨t₀, h⟩).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          have htp : t.val.val.val 0 < s₀ := t.property
          simp only [g₀Raw, dite_eq_left htp]
          rfl)
      exact ((isLocalDiffeomorph_subtype_val (U := U₁) ⟨t₀, h⟩).contMDiffAt_comp_iff le_rfl).1 hsub
    · have ha_lt_t₀ : a < t₀.val.val 0 := lt_of_lt_of_le ha_lt (le_of_not_gt h)
      refine (contMDiff_const (c := (1 : ℝ)) t₀).congr_of_eventuallyEq ?_
      filter_upwards [U₂.isOpen.mem_nhds ha_lt_t₀] with t ht
      exact hg₀_eq_one p t ht.le
  let g₀ (p : P) : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯ := ⟨g₀Raw p, hg₀_sm p⟩
  have hg₀_cont : Continuous g₀ := by
    let cov : Bool → TopologicalSpace.Opens (normalIioOpens 1)
      | true => U₁
      | false => U₂
    refine continuous_manifoldWeakWhitney_of_forall_continuous_restrict cov (fun t ↦ ?_) fun b ↦ ?_
    · by_cases h : t.val.val 0 < s₀
      · exact ⟨true, h⟩
      · exact ⟨false, lt_of_lt_of_le ha_lt (le_of_not_gt h)⟩
    · cases b with
      | false =>
        have hconst : (fun p : P ↦ (g₀ p).restrict U₂) = fun _ ↦ ⟨fun _ ↦ 1, contMDiff_const⟩ := by
          funext p; apply ContMDiffMap.ext; intro t
          rw [ContMDiffMap.restrict_apply]
          exact hg₀_eq_one p t.val t.property.le
        rw [hconst]; exact continuous_const
      | true =>
        let χMap : C^∞⟮𝓡∂ 1, U₁; 𝓘(ℝ), ℝ⟯ :=
          ⟨fun t ↦ smoothCutoff δ₁ a (t.val.val.val 0),
           (contDiff_smoothCutoff δ₁ a).contMDiff.comp (hcoord_sm.comp contMDiff_subtypeVal)⟩
        have hu'_U₁ : Continuous (fun p : P ↦ (u' p).comp toS₀) :=
          ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
            (hu'.prodMk (continuous_const (y := toS₀)))
        have hpair : Continuous (fun p : P ↦ χMap.prodMkSpace ((u' p).comp toS₀)) :=
          (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 1) U₁).comp
            ((continuous_const (y := χMap)).prodMk hu'_U₁)
        refine ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn isOpen_univ
          (g := fun v : ℝ × ℝ ↦ v.1 * v.2 + (1 - v.1))
          ((contDiff_fst.mul contDiff_snd).add (contDiff_const.sub contDiff_fst)).contDiffOn
          hpair (fun _ _ ↦ mem_univ _) fun p t ↦ ?_
        rw [ContMDiffMap.restrict_apply]
        have htp : t.val.val.val 0 < s₀ := t.property
        change g₀Raw p t.val = _
        simp only [g₀Raw, dite_eq_left htp, ContMDiffMap.prodMkSpace_apply]
        rfl
  refine ⟨g₀, hg₀_cont, hg₀_eq_one, fun p t ht ↦ ?_, fun p t ↦ ?_⟩
  · change g₀Raw p t = _
    simp only [g₀Raw, dite_eq_left ht]
  · change 0 < g₀Raw p t
    by_cases hs : t.val.val 0 < s₀
    · simp only [g₀Raw, hs, ↓reduceDIte]
      have h1 := smoothCutoff_nonneg δ₁ a (t.val.val 0)
      have h2 := smoothCutoff_le_one δ₁ a (t.val.val 0)
      have h3 := hu'_pos p (mkNormalIioR s₀ hs₀ (t.val.val 0) hs)
      by_cases hχ : smoothCutoff δ₁ a (t.val.val 0) = 0
      · rw [hχ]; norm_num
      · have hχpos : 0 < smoothCutoff δ₁ a (t.val.val 0) := lt_of_le_of_ne h1 (Ne.symm hχ)
        nlinarith
    · simp only [g₀Raw, hs, ↓reduceDIte]; exact zero_lt_one

/-- Integral of `normBump (1 / 2) (7 / 8)` from `0` to any `s ≥ 7 / 8` equals `1`. -/
theorem integral_normBump_zero_to {s : ℝ} (hs : 7 / 8 ≤ s) :
    ∫ v in (0 : ℝ)..s, normBump (1 / 2) (7 / 8) (by norm_num) v = 1 := by
  let ρ : ℝ → ℝ := normBump (1 / 2) (7 / 8) (by norm_num)
  have hρc : Continuous ρ := (contDiff_normBump (by norm_num)).continuous
  have h1 : ∫ v in (0 : ℝ)..(1 / 2 : ℝ), ρ v = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun v hv ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num)] at hv
    exact normBump_eq_zero (by norm_num) (Or.inl hv.2)
  have h2 : ∫ v in (1 / 2 : ℝ)..(7 / 8 : ℝ), ρ v = 1 := integral_normBump (by norm_num)
  have h3 : ∫ v in (7 / 8 : ℝ)..s, ρ v = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun v hv ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hs] at hv
    exact normBump_eq_zero (by norm_num) (Or.inr hv.1)
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hρc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
    (hρc.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) (7 / 8))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hρc.intervalIntegrable (μ := MeasureTheory.volume) 0 (7 / 8))
    (hρc.intervalIntegrable (μ := MeasureTheory.volume) (7 / 8) s)
  linarith

/-- Integral offset `C p = ∫_0^a (g₀ p v - 1) dv` and its uniform bound `|C p| ≤ a * max 1 c₀⁻¹`. -/
theorem build_depthNorm_integral_offset {s₀ c₀ a δ₁ : ℝ} (hs₀ : 0 < s₀) (hs₀_half : s₀ ≤ 1 / 2)
    (_hc₀ : 0 < c₀) (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < a) (ha_lt : a < s₀)
    {P : Type*} [TopologicalSpace P]
    {u u' : P → C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯}
    (hu0 : ∀ p, u p (normalIioOpensZero hs₀) = 0)
    (hu_deriv : ∀ p (s : normalIioOpens s₀),
      HasDerivWithinAt (realOfNormalIio hs₀ (u p)) (u' p s) (Ico 0 s₀) (s.val.val 0))
    (hu'_pos : ∀ p (s : normalIioOpens s₀), 0 < u' p s)
    (hu_le : ∀ p (s : normalIioOpens s₀), u p s ≤ s.val.val 0 / c₀)
    {g₀ : P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯}
    (hg₀_cont : Continuous g₀)
    (hg₀_lt : ∀ p (t : normalIioOpens 1) (ht : t.val.val 0 < s₀),
      g₀ p t = smoothCutoff δ₁ a (t.val.val 0) *
        u' p (mkNormalIioR s₀ hs₀ (t.val.val 0) ht) +
        (1 - smoothCutoff δ₁ a (t.val.val 0))) :
    ∃ C : P → ℝ,
      Continuous C ∧
      (∀ p, C p = ∫ v in (0 : ℝ)..a, (realOfNormalIio one_pos (g₀ p) v - 1)) ∧
      (∀ p, |C p| ≤ a * max 1 c₀⁻¹) := by
  obtain ⟨G₀, hG₀_cont, hG₀_eq, _⟩ := continuous_integral_normalIio one_pos hg₀_cont
  have ha1 : a < 1 := by linarith
  let tA : normalIioOpens 1 := mkNormalIio a ha1
  let C (p : P) : ℝ := G₀ p tA - a
  have hC_cont : Continuous C :=
    ((ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (hG₀_cont.prodMap continuous_id)).comp
        (continuous_id.prodMk (continuous_const (y := tA)))).sub continuous_const
  have hC_eq (p : P) : C p = ∫ v in (0 : ℝ)..a, (realOfNormalIio one_pos (g₀ p) v - 1) := by
    have h1 : G₀ p tA = ∫ v in (0 : ℝ)..a, realOfNormalIio one_pos (g₀ p) v := by
      rw [hG₀_eq p tA, mkNormalIio_coord (by linarith) ha1]
    have hg₀_int : IntervalIntegrable (realOfNormalIio one_pos (g₀ p)) MeasureTheory.volume 0 a :=
      ((contDiffOn_realOfNormalIio one_pos (g₀ p)).continuousOn.mono
        fun v (hv : v ∈ Icc 0 a) ↦ ⟨hv.1, by linarith [hv.2]⟩).intervalIntegrable_of_Icc
        (by linarith)
    rw [intervalIntegral.integral_sub hg₀_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact congrArg (· - a) h1
  refine ⟨C, hC_cont, hC_eq, fun p ↦ ?_⟩
  have hg₀_cont_Icc : ContinuousOn (realOfNormalIio one_pos (g₀ p)) (Icc 0 a) :=
    (contDiffOn_realOfNormalIio one_pos (g₀ p)).continuousOn.mono
      fun v (hv : v ∈ Icc 0 a) ↦ ⟨hv.1, by linarith [hv.2]⟩
  have hg₀_int : IntervalIntegrable (realOfNormalIio one_pos (g₀ p)) MeasureTheory.volume 0 a :=
    hg₀_cont_Icc.intervalIntegrable_of_Icc (by linarith)
  have hu'_int : IntervalIntegrable (realOfNormalIio hs₀ (u' p)) MeasureTheory.volume 0 a :=
    ((contDiffOn_realOfNormalIio hs₀ (u' p)).continuousOn.mono
      fun v (hv : v ∈ Icc 0 a) ↦ ⟨hv.1, lt_of_le_of_lt hv.2 ha_lt⟩).intervalIntegrable_of_Icc
      (by linarith)
  have hlow : -a ≤ C p := by
    rw [hC_eq p]
    have hle : ∫ v in (0 : ℝ)..a, (-1 : ℝ) ≤
        ∫ v in (0 : ℝ)..a, (realOfNormalIio one_pos (g₀ p) v - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hg₀_int.sub intervalIntegrable_const) fun v hv ↦ ?_
      have hpos : 0 ≤ realOfNormalIio one_pos (g₀ p) v := by
        have hv1 : v < 1 := by linarith [hv.2]
        have hvs : v < s₀ := lt_of_le_of_lt hv.2 ha_lt
        simp only [realOfNormalIio, hv1, ↓reduceDIte]
        have hcoord : (mkNormalIioR 1 one_pos v hv1).val.val 0 = v :=
          mkNormalIioR_coord one_pos hv.1 hv1
        rw [hg₀_lt p (mkNormalIioR 1 one_pos v hv1) (by rw [hcoord]; exact hvs)]
        simp only [hcoord]
        have h1 := smoothCutoff_nonneg δ₁ a v
        have h2 := smoothCutoff_le_one δ₁ a v
        have h3 := (hu'_pos p (mkNormalIioR s₀ hs₀ v hvs)).le
        nlinarith
      linarith
    simpa [intervalIntegral.integral_const] using hle
  have hhigh : C p ≤ a / c₀ := by
    rw [hC_eq p]
    have hle1 : ∫ v in (0 : ℝ)..a, (realOfNormalIio one_pos (g₀ p) v - 1) ≤
        ∫ v in (0 : ℝ)..a, realOfNormalIio hs₀ (u' p) v := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hg₀_int.sub intervalIntegrable_const) hu'_int fun v hv ↦ ?_
      have hv1 : v < 1 := by linarith [hv.2]
      have hvs : v < s₀ := lt_of_le_of_lt hv.2 ha_lt
      simp only [realOfNormalIio, hv1, hvs, ↓reduceDIte]
      have hcoord : (mkNormalIioR 1 one_pos v hv1).val.val 0 = v :=
        mkNormalIioR_coord one_pos hv.1 hv1
      rw [hg₀_lt p (mkNormalIioR 1 one_pos v hv1) (by rw [hcoord]; exact hvs)]
      simp only [hcoord]
      have h1 := smoothCutoff_nonneg δ₁ a v
      have h2 := smoothCutoff_le_one δ₁ a v
      have h3 := (hu'_pos p (mkNormalIioR s₀ hs₀ v hvs)).le
      nlinarith
    have hftc : ∫ v in (0 : ℝ)..a, realOfNormalIio hs₀ (u' p) v =
        realOfNormalIio hs₀ (u p) a - realOfNormalIio hs₀ (u p) 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        ((contDiffOn_realOfNormalIio hs₀ (u p)).continuousOn.mono
          fun v (hv : v ∈ Icc 0 a) ↦ ⟨hv.1, lt_of_le_of_lt hv.2 ha_lt⟩)
        (fun v hv ↦ ?_) hu'_int
      have hvs : v < s₀ := lt_trans hv.2 ha_lt
      have hd := hu_deriv p (mkNormalIioR s₀ hs₀ v hvs)
      rw [mkNormalIioR_coord hs₀ hv.1.le hvs] at hd
      simpa only [realOfNormalIio, hvs, ↓reduceDIte] using
        hd.hasDerivAt (Ico_mem_nhds hv.1 hvs)
    have hu_at_0 : realOfNormalIio hs₀ (u p) 0 = 0 := by
      simp only [realOfNormalIio, hs₀, ↓reduceDIte]
      rw [show mkNormalIioR s₀ hs₀ 0 hs₀ = normalIioOpensZero hs₀ from
        mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])]
      exact hu0 p
    have hu_at_a : realOfNormalIio hs₀ (u p) a ≤ a / c₀ := by
      simp only [realOfNormalIio, ha_lt, ↓reduceDIte]
      have h := hu_le p (mkNormalIioR s₀ hs₀ a ha_lt)
      rwa [mkNormalIioR_coord hs₀ (by linarith) ha_lt] at h
    linarith
  rw [abs_le]
  have ha_pos : 0 < a := lt_trans hδ₁_pos hδ₁_lt
  refine ⟨?_, ?_⟩
  · have : a ≤ a * max 1 c₀⁻¹ := le_mul_of_one_le_right ha_pos.le (le_max_left _ _)
    linarith
  · have : a / c₀ ≤ a * max 1 c₀⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) ha_pos.le
    linarith

/-- Weak Whitney continuity of the affine derivative family
`(τ, p) ↦ (t ↦ 1 + τ * (g₀ p t - 1 - C p * ρ t))`. -/
theorem continuous_depthNorm_deriv {P : Type*} [TopologicalSpace P]
    {g₀ : P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯} (hg₀_cont : Continuous g₀)
    {C : P → ℝ} (hC_cont : Continuous C)
    (ρMap : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯)
    (g : I × P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯)
    (hg_eq : ∀ q t, g q t = 1 + (q.1 : ℝ) * (g₀ q.2 t - 1 - C q.2 * ρMap t)) :
    Continuous g := by
  have hτ : Continuous (fun q : I × P ↦
      constContMDiffMap (IM := 𝓡∂ 1) (X := normalIioOpens 1) (q.1 : ℝ)) :=
    continuous_constMap_manifoldWeakWhitney.comp (continuous_subtypeVal.comp continuous_fst)
  have hCm : Continuous (fun q : I × P ↦
      constContMDiffMap (IM := 𝓡∂ 1) (X := normalIioOpens 1) (C q.2)) :=
    continuous_constMap_manifoldWeakWhitney.comp (hC_cont.comp continuous_snd)
  have hg₀q : Continuous (fun q : I × P ↦ g₀ q.2) := hg₀_cont.comp continuous_snd
  have h12 : Continuous (fun q : I × P ↦
      (constContMDiffMap (IM := 𝓡∂ 1) (X := normalIioOpens 1) (q.1 : ℝ)).prodMkSpace (g₀ q.2)) :=
    (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 1) (normalIioOpens 1)).comp
      (hτ.prodMk hg₀q)
  have h34 : Continuous (fun q : I × P ↦
      (constContMDiffMap (IM := 𝓡∂ 1) (X := normalIioOpens 1) (C q.2)).prodMkSpace ρMap) :=
    (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 1) (normalIioOpens 1)).comp
      (hCm.prodMk (continuous_const (y := ρMap)))
  have h4 : Continuous (fun q : I × P ↦
      ((constContMDiffMap (IM := 𝓡∂ 1) (X := normalIioOpens 1) (q.1 : ℝ)).prodMkSpace
        (g₀ q.2)).prodMkSpace
      ((constContMDiffMap (IM := 𝓡∂ 1) (X := normalIioOpens 1) (C q.2)).prodMkSpace ρMap)) :=
    (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 1) (normalIioOpens 1)).comp
      (h12.prodMk h34)
  refine ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn isOpen_univ
    (g := fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 + v.1.1 * (v.1.2 - 1 - v.2.1 * v.2.2))
    (contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul
      (((contDiff_snd.comp contDiff_fst).sub contDiff_const).sub
        ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd))))).contDiffOn
    h4 (fun _ _ ↦ mem_univ _) fun q t ↦ by
      rw [hg_eq q t]
      simp only [ContMDiffMap.prodMkSpace_apply]; rfl

/-- Since `g₀ = 1` on `[a, 1)`, `∫_0^t (g₀ - 1)` equals `∫_0^a (g₀ - 1)` for `a ≤ t`. -/
theorem integral_g0_sub_one_eq_offset {a : ℝ} (ha0 : 0 ≤ a)
    {g₀ : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯}
    (hg₀_one : ∀ t : normalIioOpens 1, a ≤ t.val.val 0 → g₀ t = 1)
    {t : normalIioOpens 1} (ha_le : a ≤ t.val.val 0) :
    ∫ v in (0 : ℝ)..(t.val.val 0), (realOfNormalIio one_pos g₀ v - 1) =
      ∫ v in (0 : ℝ)..a, (realOfNormalIio one_pos g₀ v - 1) := by
  have ht1 : t.val.val 0 < 1 := mem_normalIioOpens.1 t.property
  have h1 : IntervalIntegrable (fun v ↦ realOfNormalIio one_pos g₀ v - 1)
      MeasureTheory.volume 0 a :=
    (((contDiffOn_realOfNormalIio one_pos g₀).continuousOn.mono
      fun v (hv : v ∈ Icc 0 a) ↦ ⟨hv.1, by linarith [hv.2]⟩).intervalIntegrable_of_Icc
        ha0).sub intervalIntegrable_const
  have h2 : IntervalIntegrable (fun v ↦ realOfNormalIio one_pos g₀ v - 1)
      MeasureTheory.volume a (t.val.val 0) :=
    (((contDiffOn_realOfNormalIio one_pos g₀).continuousOn.mono
      fun v (hv : v ∈ Icc a (t.val.val 0)) ↦ ⟨by linarith [hv.1],
        lt_of_le_of_lt hv.2 ht1⟩).intervalIntegrable_of_Icc ha_le).sub intervalIntegrable_const
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hzero : ∫ v in a..(t.val.val 0), (realOfNormalIio one_pos g₀ v - 1) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun v hv ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ha_le] at hv
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 ht1
    simp only [realOfNormalIio, hv1, ↓reduceDIte]
    have heq1 : g₀ (mkNormalIioR 1 one_pos v hv1) = 1 :=
      hg₀_one _ (by rw [mkNormalIioR_coord one_pos (by linarith [hv.1]) hv1]; exact hv.1)
    rw [heq1, sub_self]
  rw [hzero, add_zero]

/-- Pure 1D cutoff-and-integral construction turning a continuous family `u` on `normalIioOpens s₀`
(with `u 0 = 0`, `u' > 0`, `u s ≤ s / c₀`) into a continuous isotopy `ϕ` on `normalIioOpens 1`
supported in `[0, 7/8]` that equals `u` on `[0, δ₁]` at `τ = 1`, equals `id` at `τ = 0`, and stays
`id` whenever `u = id`. -/
theorem build_depthNorm_family {s₀ c₀ a δ₁ M : ℝ} (hs₀ : 0 < s₀) (hs₀_half : s₀ ≤ 1 / 2)
    (hc₀ : 0 < c₀) (_hM1 : 1 ≤ M) (hM : ∀ t : ℝ, normBump (1 / 2) (7 / 8) (by norm_num) t ≤ M)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < a) (ha_lt : a < s₀)
    (ha_small : a * max 1 c₀⁻¹ * M ≤ 1 / 2)
    {P : Type*} [TopologicalSpace P]
    {u u' : P → C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯}
    (hu' : Continuous u')
    (hu0 : ∀ p, u p (normalIioOpensZero hs₀) = 0)
    (hu_deriv : ∀ p (s : normalIioOpens s₀),
      HasDerivWithinAt (realOfNormalIio hs₀ (u p)) (u' p s) (Ico 0 s₀) (s.val.val 0))
    (hu'_pos : ∀ p (s : normalIioOpens s₀), 0 < u' p s)
    (hu_le : ∀ p (s : normalIioOpens s₀), u p s ≤ s.val.val 0 / c₀) :
    ∃ ϕ g : I × P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯,
      Continuous ϕ ∧
      (∀ q, ϕ q (normalIioOpensZero one_pos) = 0) ∧
      (∀ q (t : normalIioOpens 1),
        HasDerivWithinAt (realOfNormalIio one_pos (ϕ q)) (g q t) (Ico 0 1) (t.val.val 0)) ∧
      (∀ q (t : normalIioOpens 1), 0 < g q t) ∧
      (∀ q (t : normalIioOpens 1), 7 / 8 ≤ (t.val.val 0 : ℝ) → ϕ q t = t.val.val 0) ∧
      (∀ p (t : normalIioOpens 1) (ht : (t.val.val 0 : ℝ) ≤ δ₁),
        ϕ (1, p) t = u p (mkNormalIioR s₀ hs₀ (t.val.val 0) (by linarith))) ∧
      (∀ p (t : normalIioOpens 1), ϕ (0, p) t = t.val.val 0) ∧
      (∀ τ p, (∀ s : normalIioOpens s₀, u p s = s.val.val 0) →
        ∀ t : normalIioOpens 1, ϕ (τ, p) t = t.val.val 0) := by
  let ρ : ℝ → ℝ := normBump (1 / 2) (7 / 8) (by norm_num)
  have hcoord_sm : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : normalIioOpens 1 ↦ (t.val.val 0 : ℝ)) :=
    ((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
      (ModelWithCorners.contMDiff (𝓡∂ 1))).comp contMDiff_subtypeVal
  obtain ⟨g₀, hg₀_cont, hg₀_eq_one, hg₀_lt, hg₀_pos⟩ :=
    build_g0_cutoff_family hs₀ hs₀_half hδ₁_pos hδ₁_lt ha_lt hu' hu'_pos
  obtain ⟨C, hC_cont, hC_eq, hC_bound⟩ := build_depthNorm_integral_offset hs₀ hs₀_half hc₀
    hδ₁_pos hδ₁_lt ha_lt hu0 hu_deriv hu'_pos hu_le hg₀_cont hg₀_lt
  let ρMap : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun t ↦ ρ (t.val.val 0), (contDiff_normBump (by norm_num)).contMDiff.comp hcoord_sm⟩
  let g (q : I × P) : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun t ↦ 1 + (q.1 : ℝ) * (g₀ q.2 t - 1 - C q.2 * ρMap t),
     contMDiff_const.add (contMDiff_const.mul
       (((g₀ q.2).contMDiff.sub contMDiff_const).sub (contMDiff_const.mul ρMap.contMDiff)))⟩
  have hg_cont : Continuous g := continuous_depthNorm_deriv hg₀_cont hC_cont ρMap g fun _ _ ↦ rfl
  obtain ⟨ϕ, hϕ_cont, hϕ_eq, hϕ_deriv⟩ := continuous_integral_normalIio one_pos hg_cont
  refine ⟨ϕ, g, hϕ_cont, ?_, hϕ_deriv, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hϕ_eq q (normalIioOpensZero one_pos)]
    simp [coe_normalIioOpensZero]
  · rintro ⟨τ, p⟩ t
    change 0 < 1 + (τ : ℝ) * (g₀ p t - 1 - C p * ρ (t.val.val 0))
    by_cases ht : t.val.val 0 ≤ 1 / 2
    · have hρ0 : ρ (t.val.val 0) = 0 := normBump_eq_zero (by norm_num) (Or.inl ht)
      rw [hρ0, mul_zero, sub_zero]
      have hτ0 : 0 ≤ (τ : ℝ) := τ.property.1
      have hτ1 : (τ : ℝ) ≤ 1 := τ.property.2
      by_cases hτ : (τ : ℝ) = 0
      · rw [hτ]; norm_num
      · have hτpos : 0 < (τ : ℝ) := lt_of_le_of_ne hτ0 (Ne.symm hτ)
        have hprod : 0 < (τ : ℝ) * g₀ p t := mul_pos hτpos (hg₀_pos p t)
        linarith
    · have ha_le : a ≤ t.val.val 0 := by linarith
      rw [hg₀_eq_one p t ha_le, sub_self, zero_sub]
      have hρ_nn : 0 ≤ ρ (t.val.val 0) := normBump_nonneg (by norm_num) _
      have ha_pos : 0 < a := lt_trans hδ₁_pos hδ₁_lt
      have hprod : |C p * ρ (t.val.val 0)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hρ_nn]
        calc |C p| * ρ (t.val.val 0)
            ≤ (a * max 1 c₀⁻¹) * M := mul_le_mul (hC_bound p) (hM _) hρ_nn (by positivity)
          _ ≤ 1 / 2 := ha_small
      have hτ0 : 0 ≤ (τ : ℝ) := τ.property.1
      have hτ1 : (τ : ℝ) ≤ 1 := τ.property.2
      have h1 : -(1 / 2 : ℝ) ≤ C p * ρ (t.val.val 0) := (abs_le.1 hprod).1
      have h2 : C p * ρ (t.val.val 0) ≤ 1 / 2 := (abs_le.1 hprod).2
      nlinarith
  · rintro ⟨τ, p⟩ t ht7
    rw [hϕ_eq (τ, p) t]
    have ht1 : t.val.val 0 < 1 := mem_normalIioOpens.1 t.property
    have hg_eq_real : EqOn (realOfNormalIio one_pos (g (τ, p)))
        (fun v ↦ 1 + (τ : ℝ) * ((realOfNormalIio one_pos (g₀ p) v - 1) - C p * ρ v))
        (Icc 0 (t.val.val 0)) := by
      intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 ht1
      simp only [realOfNormalIio, hv1, ↓reduceDIte]
      change 1 + (τ : ℝ) * (g₀ p (mkNormalIioR 1 one_pos v hv1) - 1 -
        C p * ρ ((mkNormalIioR 1 one_pos v hv1).val.val 0)) = _
      rw [mkNormalIioR_coord one_pos hv.1 hv1]
    rw [intervalIntegral.integral_congr
      fun v hv ↦ hg_eq_real (by rwa [uIcc_of_le t.val.property] at hv)]
    have hg₀_int : IntervalIntegrable (realOfNormalIio one_pos (g₀ p))
        MeasureTheory.volume 0 (t.val.val 0) :=
      ((contDiffOn_realOfNormalIio one_pos (g₀ p)).continuousOn.mono
        fun v (hv : v ∈ Icc 0 (t.val.val 0)) ↦
          ⟨hv.1, lt_of_le_of_lt hv.2 ht1⟩).intervalIntegrable_of_Icc t.val.property
    have hρ_int : IntervalIntegrable ρ MeasureTheory.volume 0 (t.val.val 0) :=
      (contDiff_normBump (by norm_num)).continuous.intervalIntegrable 0 (t.val.val 0)
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (((hg₀_int.sub intervalIntegrable_const).sub (hρ_int.const_mul (C p))).const_mul (τ : ℝ)),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hg₀_int.sub intervalIntegrable_const) (hρ_int.const_mul (C p)),
      intervalIntegral.integral_const_mul]
    have hint1 : ∫ v in (0 : ℝ)..(t.val.val 0), (realOfNormalIio one_pos (g₀ p) v - 1) = C p :=
      (integral_g0_sub_one_eq_offset (by linarith) (hg₀_eq_one p) (by linarith)).trans
        (hC_eq p).symm
    rw [hint1, integral_normBump_zero_to ht7]; ring
  · intro p t ht
    rw [hϕ_eq (1, p) t]
    have ht1 : t.val.val 0 < 1 := mem_normalIioOpens.1 t.property
    have hts : t.val.val 0 < s₀ := by linarith
    have heq : EqOn (realOfNormalIio one_pos (g (1, p))) (realOfNormalIio hs₀ (u' p))
        (Icc 0 (t.val.val 0)) := by
      intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 ht1
      have hvs : v < s₀ := lt_of_le_of_lt hv.2 hts
      have hvδ : v ≤ δ₁ := le_trans hv.2 ht
      have hρ0 : ρ v = 0 := normBump_eq_zero (by norm_num) (Or.inl (by linarith))
      simp only [realOfNormalIio, hv1, hvs, ↓reduceDIte]
      change 1 + (1 : ℝ) * (g₀ p (mkNormalIioR 1 one_pos v hv1) - 1 -
        C p * ρ ((mkNormalIioR 1 one_pos v hv1).val.val 0)) = u' p (mkNormalIioR s₀ hs₀ v hvs)
      have hcoord : (mkNormalIioR 1 one_pos v hv1).val.val 0 = v :=
        mkNormalIioR_coord one_pos hv.1 hv1
      rw [hg₀_lt p (mkNormalIioR 1 one_pos v hv1) (by rw [hcoord]; exact hvs)]
      simp only [hcoord, hρ0, smoothCutoff_eq_one hδ₁_lt hvδ]
      ring
    rw [intervalIntegral.integral_congr fun v hv ↦ heq (by rwa [uIcc_of_le t.val.property] at hv)]
    have hftc : ∫ v in (0 : ℝ)..(t.val.val 0), realOfNormalIio hs₀ (u' p) v =
        realOfNormalIio hs₀ (u p) (t.val.val 0) - realOfNormalIio hs₀ (u p) 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.val.property
        ((contDiffOn_realOfNormalIio hs₀ (u p)).continuousOn.mono
          fun v (hv : v ∈ Icc 0 (t.val.val 0)) ↦ ⟨hv.1, lt_of_le_of_lt hv.2 hts⟩)
        (fun v hv ↦ ?_)
        (((contDiffOn_realOfNormalIio hs₀ (u' p)).continuousOn.mono
          fun v (hv : v ∈ Icc 0 (t.val.val 0)) ↦
            ⟨hv.1, lt_of_le_of_lt hv.2 hts⟩).intervalIntegrable_of_Icc t.val.property)
      have hvs : v < s₀ := lt_trans hv.2 hts
      have hd := hu_deriv p (mkNormalIioR s₀ hs₀ v hvs)
      rw [mkNormalIioR_coord hs₀ hv.1.le hvs] at hd
      simpa only [realOfNormalIio, hvs, ↓reduceDIte] using hd.hasDerivAt (Ico_mem_nhds hv.1 hvs)
    have hu_at_0 : realOfNormalIio hs₀ (u p) 0 = 0 := by
      simp only [realOfNormalIio, hs₀, ↓reduceDIte]
      rw [show mkNormalIioR s₀ hs₀ 0 hs₀ = normalIioOpensZero hs₀ from
        mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])]
      exact hu0 p
    rw [hftc, hu_at_0, sub_zero]
    simp only [realOfNormalIio, hts, ↓reduceDIte]
  · intro p t
    rw [hϕ_eq (0, p) t]
    have h1 : EqOn (realOfNormalIio one_pos (g (0, p))) (fun _ ↦ (1 : ℝ))
        (Icc 0 (t.val.val 0)) := by
      intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 (mem_normalIioOpens.1 t.property)
      simp only [realOfNormalIio, hv1, ↓reduceDIte]
      change 1 + (0 : ℝ) * _ = 1; ring
    rw [intervalIntegral.integral_congr fun v hv ↦ h1 (by rwa [uIcc_of_le t.val.property] at hv)]
    simp [intervalIntegral.integral_const]
  · intro τ p hid t
    have hu'_one (s : normalIioOpens s₀) : u' p s = 1 := by
      have hsI : s.val.val 0 ∈ Ico 0 s₀ := ⟨s.val.property, mem_normalIioOpens.1 s.property⟩
      have hd1 := hu_deriv p s
      have heq_id : EqOn (realOfNormalIio hs₀ (u p)) id (Ico 0 s₀) := by
        intro v hv
        simp only [realOfNormalIio, hv.2, ↓reduceDIte, hid, id_eq]
        exact mkNormalIioR_coord hs₀ hv.1 hv.2
      have hd2 : HasDerivWithinAt (realOfNormalIio hs₀ (u p)) 1 (Ico 0 s₀) (s.val.val 0) :=
        (hasDerivWithinAt_id (s.val.val 0) (Ico 0 s₀)).congr heq_id (heq_id hsI)
      have hu := uniqueDiffOn_Ico 0 s₀ _ hsI
      exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)
    have hg₀_one (t' : normalIioOpens 1) : g₀ p t' = 1 := by
      by_cases hs : t'.val.val 0 < s₀
      · rw [hg₀_lt p t' hs, hu'_one, mul_one]; ring
      · exact hg₀_eq_one p t' (by linarith)
    have hC0 : C p = 0 := by
      rw [hC_eq p]
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun v hv ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hv
      have hv1 : v < 1 := by linarith [hv.2]
      simp only [realOfNormalIio, hv1, ↓reduceDIte, hg₀_one, sub_self]
    rw [hϕ_eq (τ, p) t]
    have h1 : EqOn (realOfNormalIio one_pos (g (τ, p))) (fun _ ↦ (1 : ℝ))
        (Icc 0 (t.val.val 0)) := by
      intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 (mem_normalIioOpens.1 t.property)
      simp only [realOfNormalIio, hv1, ↓reduceDIte]
      change 1 + (τ : ℝ) * (g₀ p _ - 1 - C p * _) = 1
      rw [hg₀_one, hC0]; ring
    rw [intervalIntegral.integral_congr fun v hv ↦ h1 (by rwa [uIcc_of_le t.val.property] at hv)]
    simp [intervalIntegral.integral_const]

/-- **Step B1 (Depth normalization on `M`).** Any compact family `F : C(P, ref.FixedEnds)` can be
homotoped in `ref.FixedEnds` to a family whose `cw`-depth along `c(x, ·)` equals `t` on `[0, δ₁]`,
staying strictly stationary on every parameter `p` with `F p ∈ collarFixedSet ref c (1 / 2)`. -/
theorem stepB1_depthNormalization
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    (hcw : ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t))
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (F : C(P, ref.FixedEnds)) :
    ∃ (δ₁ : ℝ) (_ : 0 < δ₁) (_ : δ₁ ≤ 1 / 2) (H₁ : C(I × P, ref.FixedEnds)),
      (∀ p, H₁ (0, p) = F p) ∧
      (∀ p x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ δ₁ →
        ∃ hmem : (H₁ (1, p)).val.val (c (x, t)) ∈ cw.opensRange,
          (cw.diffeomorphOpensRange.symm ⟨(H₁ (1, p)).val.val (c (x, t)), hmem⟩).2.val.val 0 =
            t.val.val 0) ∧
      (∀ τ p, F p ∈ collarFixedSet ref c (1 / 2) → H₁ (τ, p) = F p) := by
  obtain ⟨t₁, c₀, ht₁, ht₁_half, hc₀, z, z', hz_cont, hz'_cont, hf_in, hz_eq, hz0, hz_deriv,
    hz'_ge, hz_id⟩ := exists_depth_tube_bounds ref c cw hcw F
  let s₀ : ℝ := min (t₁ / 2) (c₀ * t₁ / 2)
  have hs₀ : 0 < s₀ := lt_min (half_pos ht₁) (half_pos (mul_pos hc₀ ht₁))
  have hs₀_lt : s₀ < c₀ * t₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (mul_pos hc₀ ht₁))
  have hs₀_half : s₀ ≤ 1 / 2 := le_trans (min_le_left _ _) (by linarith)
  have hinv (x : ↥((𝓡∂ 1).boundary M)) := invNormalIio_continuous ht₁ hc₀ hs₀ hs₀_lt
    (hz_cont x) (hz'_cont x) (fun p ↦ hz0 p x) (fun p ↦ hz_deriv p x) (fun p ↦ hz'_ge p x)
  let u (x : ↥((𝓡∂ 1).boundary M)) : P → C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ :=
    Classical.choose (hinv x)
  have hu_cont (x) : Continuous (u x) := (Classical.choose_spec (hinv x)).1
  have hu_mem (x) (p) (s : normalIioOpens s₀) : 0 ≤ u x p s ∧ u x p s < t₁ :=
    (Classical.choose_spec (hinv x)).2.1 p s
  have hu_z (x) (p) (s : normalIioOpens s₀) (hlt : u x p s < t₁) :
      z x p (mkNormalIioR t₁ ht₁ (u x p s) hlt) = s.val.val 0 :=
    (Classical.choose_spec (hinv x)).2.2.1 p s hlt
  have hu_deriv_inv (x) (p) (s : normalIioOpens s₀) (hlt : u x p s < t₁) :=
    (Classical.choose_spec (hinv x)).2.2.2.1 p s hlt
  have hu_id (x) (p) := (Classical.choose_spec (hinv x)).2.2.2.2 p
  have hex_u' (x : ↥((𝓡∂ 1).boundary M)) (p : P) := exists_deriv_normalIio_infty hs₀ (u x p)
  let u' (x : ↥((𝓡∂ 1).boundary M)) (p : P) : C^∞⟮𝓡∂ 1, normalIioOpens s₀; 𝓘(ℝ), ℝ⟯ :=
    Classical.choose (hex_u' x p)
  have hu'_deriv (x) (p) (s : normalIioOpens s₀) :
      HasDerivWithinAt (realOfNormalIio hs₀ (u x p)) (u' x p s) (Ico 0 s₀) (s.val.val 0) :=
    Classical.choose_spec (hex_u' x p) s
  have hu'_cont (x) : Continuous (u' x) :=
    continuous_deriv_normalIio_infty hs₀ (hu_cont x) (hu'_deriv x)
  have hu'_pos (x) (p) (s : normalIioOpens s₀) : 0 < u' x p s := by
    have hd1 := hu'_deriv x p s
    have hd2 := hu_deriv_inv x p s (hu_mem x p s).2
    have hu := uniqueDiffOn_Ico 0 s₀ _ ⟨s.val.property, mem_normalIioOpens.1 s.property⟩
    rw [(hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)]
    exact inv_pos.2 (lt_of_lt_of_le hc₀ (hz'_ge p x _))
  have hu0 (x) (p) : u x p (normalIioOpensZero hs₀) = 0 := by
    have h1 := mvt_abs_of_deriv_ge_normalIio ht₁ (hz_deriv p x) (hz'_ge p x)
      ⟨(hu_mem x p (normalIioOpensZero hs₀)).1, (hu_mem x p (normalIioOpensZero hs₀)).2⟩
      ⟨le_rfl, ht₁⟩
    have hzu : realOfNormalIio ht₁ (z x p) (u x p (normalIioOpensZero hs₀)) = 0 := by
      simp only [realOfNormalIio, (hu_mem x p (normalIioOpensZero hs₀)).2, ↓reduceDIte]
      rw [hu_z x p _ (hu_mem x p _).2]; simp [coe_normalIioOpensZero]
    have hz_at_0 : realOfNormalIio ht₁ (z x p) 0 = 0 := by
      simp only [realOfNormalIio, ht₁, ↓reduceDIte]
      rw [show mkNormalIioR t₁ ht₁ 0 ht₁ = normalIioOpensZero ht₁ from
        mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])]
      exact hz0 p x
    rw [hzu, hz_at_0, sub_zero, sub_self, abs_zero] at h1
    have hle : |u x p (normalIioOpensZero hs₀)| ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 hc₀
    exact abs_nonpos_iff.1 hle
  have hu_le (x) (p) (s : normalIioOpens s₀) : u x p s ≤ s.val.val 0 / c₀ := by
    have h1 := mvt_abs_of_deriv_ge_normalIio ht₁ (hz_deriv p x) (hz'_ge p x)
      ⟨(hu_mem x p s).1, (hu_mem x p s).2⟩ ⟨le_rfl, ht₁⟩
    have hzu : realOfNormalIio ht₁ (z x p) (u x p s) = s.val.val 0 := by
      simp only [realOfNormalIio, (hu_mem x p s).2, ↓reduceDIte]; exact hu_z x p s (hu_mem x p s).2
    have hz_at_0 : realOfNormalIio ht₁ (z x p) 0 = 0 := by
      simp only [realOfNormalIio, ht₁, ↓reduceDIte]
      rw [show mkNormalIioR t₁ ht₁ 0 ht₁ = normalIioOpensZero ht₁ from
        mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])]
      exact hz0 p x
    rw [hzu, hz_at_0, sub_zero, sub_zero, abs_of_nonneg (hu_mem x p s).1,
      abs_of_nonneg s.val.property] at h1
    exact (le_div_iff₀' hc₀).2 h1
  obtain ⟨Mρ, hM1, hM⟩ := exists_normBump_bound
  let a : ℝ := min (s₀ / 2) (1 / (4 * max 1 c₀⁻¹ * Mρ))
  let δ₁ : ℝ := a / 2
  have ha_pos : 0 < a := lt_min (half_pos hs₀) (by positivity)
  have hδ₁_pos : 0 < δ₁ := half_pos ha_pos
  have hδ₁_lt : δ₁ < a := half_lt_self ha_pos
  have ha_lt : a < s₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₀)
  have ha_small : a * max 1 c₀⁻¹ * Mρ ≤ 1 / 2 := by
    have h1 : a ≤ 1 / (4 * max 1 c₀⁻¹ * Mρ) := min_le_right _ _
    have hden : 0 < max 1 c₀⁻¹ * Mρ := by positivity
    calc a * max 1 c₀⁻¹ * Mρ = a * (max 1 c₀⁻¹ * Mρ) := mul_assoc _ _ _
      _ ≤ (1 / (4 * max 1 c₀⁻¹ * Mρ)) * (max 1 c₀⁻¹ * Mρ) := mul_le_mul_of_nonneg_right h1 hden.le
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have hbuild (x : ↥((𝓡∂ 1).boundary M)) :=
    build_depthNorm_family hs₀ hs₀_half hc₀ hM1 hM hδ₁_pos hδ₁_lt ha_lt ha_small
      (hu'_cont x) (hu0 x) (hu'_deriv x) (hu'_pos x) (hu_le x)
  let ϕ (x : ↥((𝓡∂ 1).boundary M)) := Classical.choose (hbuild x)
  let g (x : ↥((𝓡∂ 1).boundary M)) := Classical.choose (Classical.choose_spec (hbuild x))
  have hϕ_spec (x) := Classical.choose_spec (Classical.choose_spec (hbuild x))
  obtain ⟨Φ, hΦ_cont, hΦ_collar, hΦ_bd, hΦ_id⟩ := liftCollarFamilyDiffeomorph c ϕ g
    (fun x ↦ (hϕ_spec x).1) (fun x ↦ (hϕ_spec x).2.1) (fun x ↦ (hϕ_spec x).2.2.1)
    (fun x ↦ (hϕ_spec x).2.2.2.1) (fun x ↦ (hϕ_spec x).2.2.2.2.1)
  let H₁Raw (q : I × P) : ref.FixedEnds :=
    conjugateFixedEnds ref (Φ q) (hΦ_bd q) (Diffeomorph.refl (𝓡∂ 3) N ∞) (fun _ ↦ rfl) (F q.2)
  have hH₁_cont : Continuous H₁Raw := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hFc : Continuous (fun q : I × P ↦ (F q.2).val.val) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp (F.continuous.comp continuous_snd))
    have hcomp := ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hFc.prodMk hΦ_cont)
    refine hcomp.congr fun q ↦ ContMDiffMap.ext fun y ↦ rfl
  refine ⟨δ₁, hδ₁_pos, by linarith, ⟨H₁Raw, hH₁_cont⟩, ?_, ?_, ?_⟩
  · intro p
    apply Subtype.ext; apply Subtype.ext; apply ContMDiffMap.ext; intro y
    change (F p).val.val (Φ (0, p) y) = (F p).val.val y
    rw [hΦ_id (0, p) (fun x t ↦ (hϕ_spec x).2.2.2.2.2.2.1 p t) y]
  · intro p x t ht
    obtain ⟨hlt, hΦt⟩ := hΦ_collar (1, p) x t
    have hϕ_u : ϕ x (1, p) t = u x p (mkNormalIioR s₀ hs₀ (t.val.val 0) (by linarith)) :=
      (hϕ_spec x).2.2.2.2.2.1 p t ht
    let s : normalIioOpens s₀ := mkNormalIioR s₀ hs₀ (t.val.val 0) (by linarith)
    let ut : normalIioOpens t₁ := mkNormalIioR t₁ ht₁ (u x p s) (hu_mem x p s).2
    have hmk_eq : mkNormalIio (ϕ x (1, p) t) hlt =
        mkNormalIio (ut.val.val 0) (lt_of_lt_of_le (mem_normalIioOpens.1 ut.property)
          (by linarith)) := by
      apply mkNormalIio_eq_of_coord
      rw [hϕ_u, mkNormalIio_coord ut.val.property,
        mkNormalIioR_coord ht₁ (hu_mem x p s).1 (hu_mem x p s).2]
    have hpt : (H₁Raw (1, p)).val.val (c (x, t)) =
        (F p).val.val (c (x, mkNormalIio (ut.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 ut.property) (by linarith)))) := by
      change (F p).val.val (Φ (1, p) (c (x, t))) = _
      rw [hΦt, hmk_eq]
    have hmem : (H₁Raw (1, p)).val.val (c (x, t)) ∈ cw.opensRange := hpt ▸ hf_in p x ut
    refine ⟨hmem, ?_⟩
    have hsub : (⟨(H₁Raw (1, p)).val.val (c (x, t)), hmem⟩ : cw.opensRange) =
        ⟨(F p).val.val (c (x, mkNormalIio (ut.val.val 0)
          (lt_of_lt_of_le (mem_normalIioOpens.1 ut.property) (by linarith)))), hf_in p x ut⟩ :=
      Subtype.ext hpt
    change (cw.diffeomorphOpensRange.symm ⟨(H₁Raw (1, p)).val.val (c (x, t)), hmem⟩).2.val.val 0 =
      t.val.val 0
    rw [hsub, ← hz_eq p x ut (hf_in p x ut), hu_z x p s (hu_mem x p s).2,
      mkNormalIioR_coord hs₀ t.val.property (by linarith)]
  · intro τ p hp
    apply Subtype.ext; apply Subtype.ext; apply ContMDiffMap.ext; intro y
    change (F p).val.val (Φ (τ, p) y) = (F p).val.val y
    have hΦeq : ∀ y, Φ (τ, p) y = y := hΦ_id (τ, p) fun x t ↦
      (hϕ_spec x).2.2.2.2.2.2.2 τ p (hu_id x p (hz_id p hp x)) t
    rw [hΦeq y]

end DepthNormalization

/-! ### Step B2: Compact-family horizontal graph straightening in `cw` and `∂N` charts -/

section HorizontalStraightening

/-- Open ball of radius `R` around `0` in `EuclideanSpace ℝ (Fin 2)` as an open submanifold. -/
def ballOpens2 (R : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩

theorem mem_ballOpens2_iff {R : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ ballOpens2 R ↔ ‖w‖ < R := by
  change w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ↔ ‖w‖ < R
  rw [Metric.mem_ball, dist_zero_right]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` written as a polynomial. -/
def normSq2 (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0) ^ 2 + (w 1) ^ 2

theorem normSq2_eq (w : EuclideanSpace ℝ (Fin 2)) : normSq2 w = ‖w‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq w
  simpa [normSq2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h.symm

theorem contDiff_normSq2 : ContDiff ℝ ∞ normSq2 := by
  unfold normSq2
  exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)

/-- Universal smooth family of compactly supported bump-translations `ψ v w = w - χ_R(w) • v`
on `EuclideanSpace ℝ (Fin 2)`, with a jointly smooth inverse family on `ballOpens2 r₀ × E₂`. -/
theorem exists_universalBumpTranslate {R : ℝ} (hR : 0 < R) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (_ : r₀ ≤ R / 4)
      (ψ : ballOpens2 r₀ → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)),
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) ↦
          ψ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) ↦
          (ψ q.1).symm q.2) ∧
      (∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), v.val = 0 → ψ v w = w) ∧
      (∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), 3 * R / 4 ≤ ‖w‖ → ψ v w = w) ∧
      (∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ < R → ‖ψ v w‖ < R) ∧
      (∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ < R → ‖(ψ v).symm w‖ < R) ∧
      (∀ (v : ballOpens2 r₀), ψ v v.val = 0) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have ha_lt_b : (R / 2) ^ 2 < (3 * R / 4) ^ 2 := by nlinarith
  let χ : E₂ → ℝ := fun w ↦ smoothCutoff ((R / 2) ^ 2) ((3 * R / 4) ^ 2) (normSq2 w)
  have hχ_sm : ContDiff ℝ ∞ χ := (contDiff_smoothCutoff _ _).comp contDiff_normSq2
  have hχ_one {w : E₂} (hw : ‖w‖ ≤ R / 2) : χ w = 1 :=
    smoothCutoff_eq_one ha_lt_b (by rw [normSq2_eq]; nlinarith [norm_nonneg w])
  have hχ_zero {w : E₂} (hw : 3 * R / 4 ≤ ‖w‖) : χ w = 0 :=
    smoothCutoff_eq_zero ha_lt_b (by rw [normSq2_eq]; nlinarith [norm_nonneg w])
  have hL_exists : ∃ L : ℝ, 1 ≤ L ∧ ∀ w : E₂, ‖fderiv ℝ χ w‖ ≤ L := by
    have hcont : Continuous (fderiv ℝ χ) := hχ_sm.continuous_fderiv (by simp)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E₂) (3 * R / 4)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max B 1, le_max_right B 1, fun w ↦ ?_⟩
    by_cases hw : ‖w‖ ≤ 3 * R / 4
    · have hmem : w ∈ Metric.closedBall (0 : E₂) (3 * R / 4) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact (hB w hmem).trans (le_max_left B 1)
    · have hopen : IsOpen {u : E₂ | 3 * R / 4 < ‖u‖} := isOpen_lt continuous_const continuous_norm
      have hev : χ =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        (hopen.mem_nhds (lt_of_not_ge hw)) fun u hu ↦ hχ_zero (le_of_lt hu)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_trans zero_le_one (le_max_right B 1)
  obtain ⟨L, hL1, hL⟩ := hL_exists
  let r₀ : ℝ := min (R / 4) (1 / (2 * L))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_R : r₀ ≤ R / 4 := min_le_left _ _
  have hr₀_L : r₀ ≤ 1 / (2 * L) := min_le_right _ _
  let ψRaw (v : ballOpens2 r₀) (w : E₂) : E₂ := w - χ w • v.val
  have hψRaw_sm : ContMDiff (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞
      (fun q : ballOpens2 r₀ × E₂ ↦ ψRaw q.1 q.2) :=
    contMDiff_snd.sub ((hχ_sm.contMDiff.comp contMDiff_snd).smul
      (contMDiff_subtypeVal.comp contMDiff_fst))
  have hdg_bound (v : ballOpens2 r₀) (w : E₂) :
      ‖fderiv ℝ (fun u : E₂ ↦ χ u • v.val) w‖ ≤ 1 / 2 := by
    have hfd : HasFDerivAt (fun u : E₂ ↦ χ u • v.val)
        ((fderiv ℝ χ w).smulRight v.val) w :=
      (hχ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.smul_const v.val
    rw [hfd.fderiv]
    have hv_norm : ‖v.val‖ < r₀ := by
      simpa [ballOpens2, Metric.mem_ball, dist_zero_right] using v.property
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    have h1 : |fderiv ℝ χ w u| ≤ L * ‖u‖ := by
      have := (fderiv ℝ χ w).le_opNorm u
      rw [Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hL w) (norm_nonneg u))
    have h2 : L * ‖v.val‖ ≤ 1 / 2 := by
      have : L * r₀ ≤ 1 / 2 := by
        calc L * r₀ ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hr₀_L (by linarith)
          _ = 1 / 2 := by field_simp
      nlinarith [norm_nonneg v.val]
    calc |fderiv ℝ χ w u| * ‖v.val‖
        ≤ (L * ‖u‖) * ‖v.val‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (L * ‖v.val‖) * ‖u‖ := by ring
      _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hg_lip (v : ballOpens2 r₀) (w₁ w₂ : E₂) :
      ‖χ w₁ • v.val - χ w₂ • v.val‖ ≤ (1 / 2) * ‖w₁ - w₂‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ ((hχ_sm.contDiffAt.differentiableAt (by simp)).smul_const v.val))
      (fun u _ ↦ hdg_bound v u) convex_univ (mem_univ w₂) (mem_univ w₁)
  have hψ_bij (v : ballOpens2 r₀) : Bijective (ψRaw v) := by
    refine ⟨fun w₁ w₂ heq ↦ ?_, fun y ↦ ?_⟩
    · have hsub : w₁ - w₂ = χ w₁ • v.val - χ w₂ • v.val := by
        have h0 : (w₁ - χ w₁ • v.val) - (w₂ - χ w₂ • v.val) = 0 := sub_eq_zero.2 heq
        abel_nf at h0 ⊢
        exact eq_of_sub_eq_zero
          (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h0)
      have hnorm : ‖w₁ - w₂‖ ≤ (1 / 2) * ‖w₁ - w₂‖ := hsub ▸ hg_lip v w₁ w₂
      have h0 : ‖w₁ - w₂‖ = 0 := by linarith [norm_nonneg (w₁ - w₂)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    · let K : NNReal := ⟨1 / 2, by norm_num⟩
      have hK : K < 1 := by change (1 / 2 : ℝ) < 1; norm_num
      have hcontr : ContractingWith K (fun w : E₂ ↦ y + χ w • v.val) := by
        refine ⟨hK, fun w₁ w₂ ↦ ?_⟩
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        have hsub : (y + χ w₁ • v.val) - (y + χ w₂ • v.val) = χ w₁ • v.val - χ w₂ • v.val := by abel
        rw [hsub, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (hg_lip v w₁ w₂)
      refine ⟨hcontr.fixedPoint (fun w : E₂ ↦ y + χ w • v.val), ?_⟩
      have hfp := hcontr.fixedPoint_isFixedPt
      change y + χ _ • v.val = _ at hfp
      dsimp only [ψRaw]
      exact sub_eq_of_eq_add hfp.symm
  have hψ_loc (v : ballOpens2 r₀) : IsLocalDiffeomorph 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) ∞ (ψRaw v) := by
    intro w
    have hsm : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) ∞ (ψRaw v) :=
      (contDiff_id.sub (hχ_sm.smul contDiff_const)).contMDiff
    have hfd_g : DifferentiableAt ℝ (fun u : E₂ ↦ χ u • v.val) w :=
      (hχ_sm.contDiffAt.differentiableAt (by simp)).smul_const v.val
    have hfd : HasFDerivAt (ψRaw v) (ContinuousLinearMap.id ℝ E₂ -
        fderiv ℝ (fun u : E₂ ↦ χ u • v.val) w) w :=
      (hasFDerivAt_id w).sub hfd_g.hasFDerivAt
    set A : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂ - fderiv ℝ (fun u : E₂ ↦ χ u • v.val) w
    have hA_inj : Injective A := by
      intro u₁ u₂ hu
      have h0 : A (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      have h1 : u₁ - u₂ = fderiv ℝ (fun u : E₂ ↦ χ u • v.val) w (u₁ - u₂) :=
        sub_eq_zero.1 h0
      have hnorm : ‖u₁ - u₂‖ ≤ (1 / 2) * ‖u₁ - u₂‖ := by
        calc ‖u₁ - u₂‖ = ‖fderiv ℝ (fun u : E₂ ↦ χ u • v.val) w (u₁ - u₂)‖ := congrArg norm h1
          _ ≤ ‖fderiv ℝ (fun u : E₂ ↦ χ u • v.val) w‖ * ‖u₁ - u₂‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right (hdg_bound v w) (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (u₁ - u₂)]))
    have hA_bij : Bijective A.toLinearMap :=
      ⟨hA_inj, LinearMap.injective_iff_surjective.1 hA_inj⟩
    let eA : E₂ ≃L[ℝ] E₂ :=
      (LinearEquiv.ofBijective A.toLinearMap hA_bij).toContinuousLinearEquiv
    have hmf : mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (ψRaw v) w = eA.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
    exact isLocalDiffeomorphAt_of_mfderiv_eq hsm.contMDiffOn isOpen_univ (mem_univ w)
      BoundarylessManifold.isInteriorPoint (by simp) hmf.symm
  let ψ (v : ballOpens2 r₀) : E₂ ≃ₘ^∞⟮𝓘(ℝ, E₂), 𝓘(ℝ, E₂)⟯ E₂ :=
    (hψ_loc v).diffeomorphOfBijective (hψ_bij v)
  have hψ_apply (v : ballOpens2 r₀) (w : E₂) : ψ v w = ψRaw v w :=
    congrFun ((hψ_loc v).coe_diffeomorphOfBijective (hψ_bij v)) w
  have hψ_sm : ContMDiff (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞
      (fun q : ballOpens2 r₀ × E₂ ↦ ψ q.1 q.2) :=
    hψRaw_sm.congr fun q ↦ hψ_apply q.1 q.2
  have hψ_symm_sm : ContMDiff (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞
      (fun q : ballOpens2 r₀ × E₂ ↦ (ψ q.1).symm q.2) :=
    Diffeomorph.contMDiff_symm_family hψ_sm (by simp)
  have hψ_zero (v : ballOpens2 r₀) (w : E₂) (hv : v.val = 0) : ψ v w = w := by
    rw [hψ_apply]; dsimp only [ψRaw]; rw [hv, smul_zero, sub_zero]
  have hψ_out (v : ballOpens2 r₀) (w : E₂) (hw : 3 * R / 4 ≤ ‖w‖) : ψ v w = w := by
    rw [hψ_apply]; dsimp only [ψRaw]; rw [hχ_zero hw, zero_smul, sub_zero]
  have hψ_ball (v : ballOpens2 r₀) (w : E₂) (hw : ‖w‖ < R) : ‖ψ v w‖ < R := by
    by_contra hge
    have hge' : 3 * R / 4 ≤ ‖ψ v w‖ := by linarith
    have heq : ψ v (ψ v w) = ψ v w := hψ_out v (ψ v w) hge'
    have hfix : ψ v w = w := (ψ v).injective heq
    rw [hfix] at hge
    exact hge hw
  have hψ_symm_ball (v : ballOpens2 r₀) (w : E₂) (hw : ‖w‖ < R) : ‖(ψ v).symm w‖ < R := by
    by_contra hge
    have hge' : 3 * R / 4 ≤ ‖(ψ v).symm w‖ := by linarith
    have heq : ψ v ((ψ v).symm w) = (ψ v).symm w := hψ_out v ((ψ v).symm w) hge'
    rw [(ψ v).apply_symm_apply] at heq
    rw [← heq] at hge
    exact hge hw
  refine ⟨r₀, hr₀, hr₀_R, ψ, hψ_sm, hψ_symm_sm, hψ_zero, hψ_out, hψ_ball, hψ_symm_ball, fun v ↦ ?_⟩
  have hv_norm : ‖v.val‖ ≤ R / 2 := by
    have : ‖v.val‖ < r₀ := mem_ballOpens2_iff.1 v.property
    linarith
  rw [hψ_apply]; dsimp only [ψRaw]; rw [hχ_one hv_norm, one_smul, sub_self]

/-- Pairwise disjoint smooth boundary coordinate charts centered at the endpoints `ref x` in `∂N`,
all mapping onto the same open ball `ballOpens2 R`. -/
theorem exists_disjoint_boundary_charts
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
    (ref : NeatCurve M N) :
    letI := isManifold_boundary (n := 2) (k := ∞) N
    ∃ (R : ℝ) (_ : 0 < R)
      (W : ↥((𝓡∂ 1).boundary M) → TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
      (φ : ∀ x, W x ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R),
      (∀ x, (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ : ↥((𝓡∂ 3).boundary N)) ∈ W x) ∧
      (∀ (x : ↥((𝓡∂ 1).boundary M))
        (hx : (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ : ↥((𝓡∂ 3).boundary N)) ∈ W x),
        (φ x ⟨⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, hx⟩).val = 0) ∧
      (∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (W x₁ : Set ↥((𝓡∂ 3).boundary N)) (W x₂ : Set _)) := by
  classical
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let _ : Finite ↥((𝓡∂ 1).boundary M) := (finite_boundary_one (M := M)).to_subtype
  let _ : Fintype ↥((𝓡∂ 1).boundary M) := Fintype.ofFinite _
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let yB (x : ↥((𝓡∂ 1).boundary M)) : ↥((𝓡∂ 3).boundary N) :=
    ⟨ref.val x, (ref.property.2.1 x).2 x.property⟩
  have hyB_inj : Injective yB := fun x₁ x₂ h ↦ Subtype.ext <|
    ref.property.1.isEmbedding.injective (congrArg Subtype.val h)
  -- Step 1: Pairwise disjoint open neighborhoods `U₀ x` of `yB x` in `∂N`.
  have hsep (x₁ x₂ : ↥((𝓡∂ 1).boundary M)) (hne : x₁ ≠ x₂) :
      ∃ U V : Set ↥((𝓡∂ 3).boundary N), IsOpen U ∧ IsOpen V ∧
        yB x₁ ∈ U ∧ yB x₂ ∈ V ∧ Disjoint U V :=
    t2_separation (fun h ↦ hne (hyB_inj h))
  let U₀ (x : ↥((𝓡∂ 1).boundary M)) : Set ↥((𝓡∂ 3).boundary N) :=
    (⋂ (x' : ↥((𝓡∂ 1).boundary M)) (h : x ≠ x'), Classical.choose (hsep x x' h)) ∩
    (⋂ (x' : ↥((𝓡∂ 1).boundary M)) (h : x' ≠ x),
      Classical.choose (Classical.choose_spec (hsep x' x h)))
  have hU₀_open (x) : IsOpen (U₀ x) := by
    refine IsOpen.inter (isOpen_iInter_of_finite fun x' ↦ isOpen_iInter_of_finite fun h ↦ ?_)
      (isOpen_iInter_of_finite fun x' ↦ isOpen_iInter_of_finite fun h ↦ ?_)
    · exact (Classical.choose_spec (Classical.choose_spec (hsep x x' h))).1
    · exact (Classical.choose_spec (Classical.choose_spec (hsep x' x h))).2.1
  have hU₀_mem (x) : yB x ∈ U₀ x := by
    refine ⟨mem_iInter₂.2 fun x' h ↦ ?_, mem_iInter₂.2 fun x' h ↦ ?_⟩
    · exact (Classical.choose_spec (Classical.choose_spec (hsep x x' h))).2.2.1
    · exact (Classical.choose_spec (Classical.choose_spec (hsep x' x h))).2.2.2.1
  have hU₀_disj {x₁ x₂} (hne : x₁ ≠ x₂) : Disjoint (U₀ x₁) (U₀ x₂) := by
    refine Disjoint.mono (inter_subset_left.trans (iInter₂_subset x₂ hne))
      (inter_subset_right.trans (iInter₂_subset x₁ hne)) ?_
    exact (Classical.choose_spec (Classical.choose_spec (hsep x₁ x₂ hne))).2.2.2.2
  -- Step 2: Uniform ball radius `R > 0` inside each chart image of `U₀ x`.
  let ch (x : ↥((𝓡∂ 1).boundary M)) := chartAt E₂ (yB x)
  have hex_r (x : ↥((𝓡∂ 1).boundary M)) : ∃ r > 0,
      Metric.ball (ch x (yB x)) r ⊆ (ch x).target ∩ (ch x).symm ⁻¹' U₀ x := by
    have hopen : IsOpen ((ch x).target ∩ (ch x).symm ⁻¹' U₀ x) :=
      (ch x).continuousOn_symm.isOpen_inter_preimage (ch x).open_target (hU₀_open x)
    have hmem : ch x (yB x) ∈ (ch x).target ∩ (ch x).symm ⁻¹' U₀ x :=
      ⟨(ch x).map_source (mem_chart_source _ _), by
        rw [mem_preimage, (ch x).left_inv (mem_chart_source _ _)]; exact hU₀_mem x⟩
    exact Metric.isOpen_iff.1 hopen _ hmem
  let r (x : ↥((𝓡∂ 1).boundary M)) : ℝ := Classical.choose (hex_r x)
  have hr_pos (x) : 0 < r x := (Classical.choose_spec (hex_r x)).1
  have hr_sub (x) : Metric.ball (ch x (yB x)) (r x) ⊆ (ch x).target ∩ (ch x).symm ⁻¹' U₀ x :=
    (Classical.choose_spec (hex_r x)).2
  let R : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.image r Finset.univ))
    (Finset.insert_nonempty _ _) id
  have hR : 0 < R := by
    rw [Finset.lt_inf'_iff]; intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact zero_lt_one
    · rcases Finset.mem_image.1 ha' with ⟨x, -, rfl⟩; exact hr_pos x
  have hR_le (x) : R ≤ r x :=
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hball_sub (x) : Metric.ball (ch x (yB x)) R ⊆ (ch x).target ∩ (ch x).symm ⁻¹' U₀ x :=
    (Metric.ball_subset_ball (hR_le x)).trans (hr_sub x)
  let W (x : ↥((𝓡∂ 1).boundary M)) : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N) :=
    ⟨(ch x).source ∩ ch x ⁻¹' Metric.ball (ch x (yB x)) R,
     (ch x).continuousOn.isOpen_inter_preimage (ch x).open_source Metric.isOpen_ball⟩
  have hW_sub (x) : (W x : Set ↥((𝓡∂ 3).boundary N)) ⊆ U₀ x := by
    intro y hy
    have hmem := (hball_sub x hy.2).2
    rw [mem_preimage, (ch x).left_inv hy.1] at hmem
    exact hmem
  have hto_mem (x) (w : W x) : ch x w.val - ch x (yB x) ∈ ballOpens2 R := by
    change ch x w.val - ch x (yB x) ∈ Metric.ball (0 : E₂) R
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact w.property.2
  have hinv_mem (x) (u : ballOpens2 R) : (ch x).symm (u.val + ch x (yB x)) ∈ W x := by
    have hub : u.val + ch x (yB x) ∈ Metric.ball (ch x (yB x)) R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      simpa [ballOpens2, Metric.mem_ball, dist_zero_right] using u.property
    have htgt : u.val + ch x (yB x) ∈ (ch x).target := (hball_sub x hub).1
    refine ⟨(ch x).map_target htgt, ?_⟩
    rw [mem_preimage, (ch x).right_inv htgt]
    exact hub
  let φ (x : ↥((𝓡∂ 1).boundary M)) : W x ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, E₂)⟯ ballOpens2 R := {
    toFun := fun w ↦ ⟨ch x w.val - ch x (yB x), hto_mem x w⟩
    invFun := fun u ↦ ⟨(ch x).symm (u.val + ch x (yB x)), hinv_mem x u⟩
    left_inv := fun w ↦ Subtype.ext (by
      dsimp only; rw [sub_add_cancel, (ch x).left_inv w.property.1])
    right_inv := fun u ↦ Subtype.ext (by
      have hub : u.val + ch x (yB x) ∈ Metric.ball (ch x (yB x)) R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact mem_ballOpens2_iff.1 u.property
      dsimp only
      rw [(ch x).right_inv (hball_sub x hub).1, add_sub_cancel_right])
    contMDiff_toFun := fun w ↦ by
      refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (U := ballOpens2 R) _ univ w).mp ?_
      have hch_sm : ContMDiffAt (𝓡 2) 𝓘(ℝ, E₂) ∞ (ch x) w.val :=
        (contMDiffOn_chart (x := yB x) w.val w.property.1).contMDiffAt
          ((ch x).open_source.mem_nhds w.property.1)
      exact (hch_sm.comp w (contMDiff_subtypeVal w)).sub contMDiffAt_const
    contMDiff_invFun := fun u ↦ by
      refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := W x) _ univ u).mp ?_
      have hub : u.val + ch x (yB x) ∈ Metric.ball (ch x (yB x)) R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact mem_ballOpens2_iff.1 u.property
      have hsymm_sm : ContMDiffAt 𝓘(ℝ, E₂) (𝓡 2) ∞ (ch x).symm (u.val + ch x (yB x)) :=
        (contMDiffOn_chart_symm (x := yB x) _ (hball_sub x hub).1).contMDiffAt
          ((ch x).open_target.mem_nhds (hball_sub x hub).1)
      have hadd : ContMDiffAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) ∞
          (fun a : ballOpens2 R ↦ a.val + ch x (yB x)) u :=
        (contMDiff_subtypeVal.add contMDiff_const) u
      change ContMDiffAt 𝓘(ℝ, E₂) (𝓡 2) ∞
        (fun a : ballOpens2 R ↦ (ch x).symm (a.val + ch x (yB x))) u
      exact hsymm_sm.comp u hadd }
  refine ⟨R, hR, W, φ, fun x ↦ ⟨mem_chart_source _ _, Metric.mem_ball_self hR⟩,
    fun x hx ↦ sub_self _, fun x₁ x₂ hne ↦ Disjoint.mono (hW_sub x₁) (hW_sub x₂) (hU₀_disj hne)⟩

/-- Open collar tube `cw(W × [0, 1))` over an open subset `W ⊆ ∂N`. -/
noncomputable def horizontalCollarTube
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (cw : SmoothCollar 2 ∞ N) (W : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N)) :
    TopologicalSpace.Opens N :=
  ⟨cw '' ((W : Set ↥((𝓡∂ 3).boundary N)) ×ˢ (univ : Set (normalIioOpens 1))), by
    let _ := isManifold_boundary (n := 2) (k := ∞) N
    have h1 : IsOpen (cw.diffeomorphOpensRange ''
        ((W : Set ↥((𝓡∂ 3).boundary N)) ×ˢ (univ : Set (normalIioOpens 1)))) :=
      cw.diffeomorphOpensRange.toHomeomorph.isOpenMap _ (W.isOpen.prod isOpen_univ)
    have h2 := cw.opensRange.isOpen.isOpenMap_subtypeVal _ h1
    have heq : Subtype.val '' (cw.diffeomorphOpensRange ''
        ((W : Set ↥((𝓡∂ 3).boundary N)) ×ˢ (univ : Set (normalIioOpens 1)))) =
        cw '' ((W : Set ↥((𝓡∂ 3).boundary N)) ×ˢ (univ : Set (normalIioOpens 1))) := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (cw.coe_diffeomorphOpensRange_apply p).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨cw.diffeomorphOpensRange p, ⟨p, hp, rfl⟩, cw.coe_diffeomorphOpensRange_apply p⟩
    exact heq ▸ h2⟩

/-- Compactness of the support tube `cw(φ⁻¹(closedBall 0 (3R/4)) × [0, δ])` inside `N`. -/
theorem isCompact_horizontalSupport
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (cw : SmoothCollar 2 ∞ N) {R δ : ℝ} (hR : 0 < R) (hδ_lt : δ < 1)
    (W : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
    (φ : letI := isManifold_boundary (n := 2) (k := ∞) N
      W ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R) :
    IsCompact (cw '' ((((Subtype.val : W → ↥((𝓡∂ 3).boundary N)) ∘ φ.symm) ''
      {u : ballOpens2 R | ‖u.val‖ ≤ 3 * R / 4}) ×ˢ
      {t : normalIioOpens 1 | t.val.val 0 ≤ δ})) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hK1 : IsCompact ({u : ballOpens2 R | ‖u.val‖ ≤ 3 * R / 4}) := by
    let ι : Metric.closedBall (0 : E₂) (3 * R / 4) → ballOpens2 R :=
      fun w ↦ ⟨w.val, by
        have hw : ‖w.val‖ ≤ 3 * R / 4 := mem_closedBall_zero_iff.1 w.property
        exact mem_ballOpens2_iff.2 (lt_of_le_of_lt hw (by linarith))⟩
    have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
    have heq : {u : ballOpens2 R | ‖u.val‖ ≤ 3 * R / 4} = range ι := by
      ext u; constructor
      · intro hu; exact ⟨⟨u.val, mem_closedBall_zero_iff.2 hu⟩, rfl⟩
      · rintro ⟨w, rfl⟩; exact mem_closedBall_zero_iff.1 w.property
    rw [heq]
    have : CompactSpace (Metric.closedBall (0 : E₂) (3 * R / 4)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : E₂) (3 * R / 4))
    exact isCompact_range hι
  have hK2 : IsCompact ({t : normalIioOpens 1 | t.val.val 0 ≤ δ}) := by
    let ι : Icc (0 : ℝ) δ → normalIioOpens 1 :=
      fun s ↦ mkNormalIio s.val (lt_of_le_of_lt s.property.2 hδ_lt)
    have hι : Continuous ι := (continuous_normalRay.comp continuous_subtypeVal).subtype_mk _
    have heq : {t : normalIioOpens 1 | t.val.val 0 ≤ δ} = range ι := by
      ext t; constructor
      · intro ht; exact ⟨⟨t.val.val 0, t.val.property, ht⟩, mkNormalIio_eq_of_coord rfl⟩
      · rintro ⟨s, rfl⟩
        change (mkNormalIio s.val _).val.val 0 ≤ δ
        rw [mkNormalIio_coord s.property.1]; exact s.property.2
    rw [heq]; exact isCompact_range hι
  have h1 := hK1.image (continuous_subtypeVal.comp φ.symm.contMDiff.continuous)
  exact (h1.prod hK2).image cw.contMDiff.continuous

/-- Smoothness of a map `F : N → N` on a single collar tube `V = horizontalCollarTube cw W` when
expressed via a jointly smooth fiberwise map `G : ballOpens2 r₀ × E₂ → E₂`. -/
theorem contMDiff_on_horizontalCollarTube
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (cw : SmoothCollar 2 ∞ N) {R r₀ : ℝ}
    (W : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
    (φ : letI := isManifold_boundary (n := 2) (k := ∞) N
      W ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R)
    (v : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯)
    (hv_mem : ∀ t : normalIioOpens 1, v t ∈ ballOpens2 r₀)
    (G : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hG_sm : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ G)
    (hG_mem : ∀ (a : ballOpens2 r₀) (u : ballOpens2 R), G (a, u.val) ∈ ballOpens2 R)
    (F : N → N)
    (hF_eq : ∀ (w : W) (t : normalIioOpens 1),
      F (cw (w.val, t)) = cw (((φ.symm ⟨G (⟨v t, hv_mem t⟩, (φ w).val), hG_mem _ _⟩)).val, t)) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (fun z : horizontalCollarTube cw W ↦ F z.val) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let V := horizontalCollarTube cw W
  have hV_in_O (z : V) : z.val ∈ cw.opensRange := by
    rcases z.property with ⟨p, -, h⟩; rw [← h]; exact cw.apply_mem_opensRange p
  have hV_p1 (z : V) : (cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩).1 ∈ W := by
    rcases z.property with ⟨p, hp, h⟩
    have hpeq : cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩ = p := by
      apply cw.diffeomorphOpensRange.injective
      change cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm _) = _
      rw [cw.diffeomorphOpensRange.apply_symm_apply]
      exact Subtype.ext (by
        change z.val = (cw.diffeomorphOpensRange p : N)
        rw [cw.coe_diffeomorphOpensRange_apply, h])
    exact hpeq ▸ hp.1
  have h1 : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (fun w : V ↦ (⟨w.val, hV_in_O w⟩ : cw.opensRange)) :=
    fun w ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := cw.opensRange) _ univ w).mp
      (contMDiff_subtypeVal w)
  let projW : C^∞⟮𝓡∂ 3, V; 𝓡 2, W⟯ :=
    ⟨fun z ↦ ⟨(cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩).1, hV_p1 z⟩, fun z ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := W) _ univ z).mp
        ((contMDiff_fst.comp (cw.diffeomorphOpensRange.symm.contMDiff.comp h1)) z)⟩
  let projT : C^∞⟮𝓡∂ 3, V; 𝓡∂ 1, normalIioOpens 1⟯ :=
    ⟨fun z ↦ (cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩).2,
     contMDiff_snd.comp (cw.diffeomorphOpensRange.symm.contMDiff.comp h1)⟩
  have hcw_proj (z : V) : cw ((projW z).val, projT z) = z.val := by
    change cw (cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩) = z.val
    calc cw (cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩)
        = (cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm ⟨z.val, hV_in_O z⟩) : N) :=
          (cw.coe_diffeomorphOpensRange_apply _).symm
      _ = z.val := congrArg Subtype.val (cw.diffeomorphOpensRange.apply_symm_apply _)
  have hv_sm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E₂) ∞
      (fun z : V ↦ (⟨v (projT z), hv_mem (projT z)⟩ : ballOpens2 r₀)) := fun z ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := ballOpens2 r₀) _ univ z).mp
      ((v.contMDiff.comp projT.contMDiff) z)
  have hφw_sm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E₂) ∞ (fun z : V ↦ (φ (projW z)).val) :=
    contMDiff_subtypeVal.comp (φ.contMDiff.comp projW.contMDiff)
  have hGz_sm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E₂) ∞
      (fun z : V ↦ (⟨G (⟨v (projT z), hv_mem (projT z)⟩, (φ (projW z)).val),
        hG_mem _ _⟩ : ballOpens2 R)) := fun z ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := ballOpens2 R) _ univ z).mp
      ((hG_sm.comp (hv_sm.prodMk hφw_sm)) z)
  have hback_sm : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ (fun z : V ↦
      (φ.symm ⟨G (⟨v (projT z), hv_mem (projT z)⟩, (φ (projW z)).val), hG_mem _ _⟩).val) :=
    contMDiff_subtypeVal.comp (φ.symm.contMDiff.comp hGz_sm)
  exact (cw.contMDiff.comp (hback_sm.prodMk projT.contMDiff)).congr fun z ↦ by
    rw [← hcw_proj z, hF_eq]; rfl

/-- Lift a single profile of horizontal translations supported in pairwise disjoint boundary chart
tubes `cw(W x × [0, δ])` to a global diffeomorphism of `N`. -/
theorem liftHorizontalSingleDiffeomorph
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
    (cw : SmoothCollar 2 ∞ N) {R r₀ δ : ℝ} (hR : 0 < R) (hδ_lt : δ < 1)
    (W : ↥((𝓡∂ 1).boundary M) → TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
    (φ : letI := isManifold_boundary (n := 2) (k := ∞) N
      ∀ x, W x ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R)
    (hW_disj : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (W x₁ : Set ↥((𝓡∂ 3).boundary N)) (W x₂ : Set _))
    (ψ : ballOpens2 r₀ → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ_sm : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) ↦ ψ q.1 q.2))
    (hψ_symm_sm : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) ↦ (ψ q.1).symm q.2))
    (hψ_zero : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), v.val = 0 → ψ v w = w)
    (hψ_out : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), 3 * R / 4 ≤ ‖w‖ → ψ v w = w)
    (hψ_ball : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ < R → ‖ψ v w‖ < R)
    (hψ_symm_ball : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)),
      ‖w‖ < R → ‖(ψ v).symm w‖ < R)
    (v : ↥((𝓡∂ 1).boundary M) → C^∞⟮𝓡∂ 1, normalIioOpens 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯)
    (hv_norm : ∀ x (t : normalIioOpens 1), ‖v x t‖ < r₀)
    (hv_supp : ∀ x (t : normalIioOpens 1), δ ≤ (t.val.val 0 : ℝ) → v x t = 0) :
    ∃ T : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N,
      (∀ x (w : W x) (t : normalIioOpens 1),
        T (cw (w.val, t)) = cw (((φ x).symm ⟨ψ ⟨v x t, mem_ballOpens2_iff.2 (hv_norm x t)⟩
          (φ x w).val,
          mem_ballOpens2_iff.2 (hψ_ball _ _ (mem_ballOpens2_iff.1 (φ x w).property))⟩).val, t)) ∧
      (∀ y : N, y ∉ ⋃ x, cw '' ((((Subtype.val : W x → ↥((𝓡∂ 3).boundary N)) ∘ (φ x).symm) ''
        {u : ballOpens2 R | ‖u.val‖ ≤ 3 * R / 4}) ×ˢ
        {t : normalIioOpens 1 | t.val.val 0 ≤ δ}) → T y = y) := by
  classical
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let _ : Finite ↥((𝓡∂ 1).boundary M) := (finite_boundary_one (M := M)).to_subtype
  let _ : Fintype ↥((𝓡∂ 1).boundary M) := Fintype.ofFinite _
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hv_mem (x) (t : normalIioOpens 1) : v x t ∈ ballOpens2 r₀ :=
    mem_ballOpens2_iff.2 (hv_norm x t)
  have hψ_mem (a : ballOpens2 r₀) (u : ballOpens2 R) : ψ a u.val ∈ ballOpens2 R :=
    mem_ballOpens2_iff.2 (hψ_ball a u.val (mem_ballOpens2_iff.1 u.property))
  have hψ_symm_mem (a : ballOpens2 r₀) (u : ballOpens2 R) : (ψ a).symm u.val ∈ ballOpens2 R :=
    mem_ballOpens2_iff.2 (hψ_symm_ball a u.val (mem_ballOpens2_iff.1 u.property))
  have hψ_symm_zero (a : ballOpens2 r₀) (w : E₂) (ha : a.val = 0) : (ψ a).symm w = w := by
    apply (ψ a).injective; change ψ a ((ψ a).symm w) = ψ a w
    rw [(ψ a).apply_symm_apply, hψ_zero a w ha]
  have hψ_symm_out (a : ballOpens2 r₀) (w : E₂) (hw : 3 * R / 4 ≤ ‖w‖) : (ψ a).symm w = w := by
    apply (ψ a).injective; change ψ a ((ψ a).symm w) = ψ a w
    rw [(ψ a).apply_symm_apply, hψ_out a w hw]
  let V (x : ↥((𝓡∂ 1).boundary M)) := horizontalCollarTube cw (W x)
  have hV_disj {x₁ x₂} (hne : x₁ ≠ x₂) : Disjoint (V x₁ : Set N) (V x₂ : Set N) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have hp : p₂ = p₁ := cw.injective heq
    rw [hp] at hp₂
    exact Set.disjoint_left.1 (hW_disj x₁ x₂ hne) hp₁.1 hp₂.1
  let K : Set N := ⋃ x, cw '' ((((Subtype.val : W x → ↥((𝓡∂ 3).boundary N)) ∘ (φ x).symm) ''
    {u : ballOpens2 R | ‖u.val‖ ≤ 3 * R / 4}) ×ˢ {t : normalIioOpens 1 | t.val.val 0 ≤ δ})
  have hKclosed : IsClosed K :=
    (isCompact_iUnion fun x ↦ isCompact_horizontalSupport cw hR hδ_lt (W x) (φ x)).isClosed
  let Uout : TopologicalSpace.Opens N := ⟨Kᶜ, hKclosed.isOpen_compl⟩
  let act (G : ballOpens2 r₀ × E₂ → E₂)
      (hG_mem : ∀ (a : ballOpens2 r₀) (u : ballOpens2 R), G (a, u.val) ∈ ballOpens2 R)
      (x : ↥((𝓡∂ 1).boundary M)) (w : W x) (t : normalIioOpens 1) : N :=
    cw (((φ x).symm ⟨G (⟨v x t, hv_mem x t⟩, (φ x w).val),
      hG_mem ⟨v x t, hv_mem x t⟩ (φ x w)⟩).val, t)
  let mkRaw (G : ballOpens2 r₀ × E₂ → E₂)
      (hG_mem : ∀ (a : ballOpens2 r₀) (u : ballOpens2 R), G (a, u.val) ∈ ballOpens2 R)
      (y : N) : N :=
    if h : ∃ x, y ∈ V x then
      let x := Classical.choose h
      have hyV : y ∈ V x := Classical.choose_spec h
      have hyO : y ∈ cw.opensRange := by
        rcases hyV with ⟨p, -, rfl⟩; exact cw.apply_mem_opensRange p
      let p := cw.diffeomorphOpensRange.symm ⟨y, hyO⟩
      have hpW : p.1 ∈ W x := by
        rcases hyV with ⟨p', hp', hp'_eq⟩
        have hpeq : p = p' := by
          apply cw.diffeomorphOpensRange.injective
          change cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm ⟨y, hyO⟩) = _
          rw [cw.diffeomorphOpensRange.apply_symm_apply]
          exact Subtype.ext (by
            change y = (cw.diffeomorphOpensRange p' : N)
            rw [cw.coe_diffeomorphOpensRange_apply, hp'_eq])
        exact hpeq ▸ hp'.1
      act G hG_mem x ⟨p.1, hpW⟩ p.2
    else y
  have hmk_V (G : ballOpens2 r₀ × E₂ → E₂)
      (hG_mem : ∀ (a : ballOpens2 r₀) (u : ballOpens2 R), G (a, u.val) ∈ ballOpens2 R)
      (x : ↥((𝓡∂ 1).boundary M)) (w : W x) (t : normalIioOpens 1) :
      mkRaw G hG_mem (cw (w.val, t)) = act G hG_mem x w t := by
    have hmem : cw (w.val, t) ∈ V x := ⟨(w.val, t), ⟨w.property, mem_univ _⟩, rfl⟩
    have hex : ∃ x', cw (w.val, t) ∈ V x' := ⟨x, hmem⟩
    have hO : cw (w.val, t) ∈ cw.opensRange := cw.apply_mem_opensRange (w.val, t)
    have hsymm : cw.diffeomorphOpensRange.symm ⟨cw (w.val, t), hO⟩ = (w.val, t) := by
      apply cw.diffeomorphOpensRange.injective
      change cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm _) = _
      rw [cw.diffeomorphOpensRange.apply_symm_apply]
      exact Subtype.ext (by
        change cw (w.val, t) = (cw.diffeomorphOpensRange (w.val, t) : N)
        rw [cw.coe_diffeomorphOpensRange_apply])
    have hx_eq : Classical.choose hex = x := by
      by_contra hne
      exact Set.disjoint_left.1 (hV_disj hne) (Classical.choose_spec hex) hmem
    have hact : ∀ (a : ↥((𝓡∂ 1).boundary M)) (ha : a = x)
        (haW : (cw.diffeomorphOpensRange.symm ⟨cw (w.val, t), hO⟩).1 ∈ W a),
        act G hG_mem a ⟨(cw.diffeomorphOpensRange.symm ⟨cw (w.val, t), hO⟩).1, haW⟩
          (cw.diffeomorphOpensRange.symm ⟨cw (w.val, t), hO⟩).2 = act G hG_mem x w t := by
      rintro _ rfl haW; simp only [hsymm]
    simp only [mkRaw, dite_eq_left hex]
    exact hact (Classical.choose hex) hx_eq _
  have hmk_out (G : ballOpens2 r₀ × E₂ → E₂)
      (hG_mem : ∀ (a : ballOpens2 r₀) (u : ballOpens2 R), G (a, u.val) ∈ ballOpens2 R)
      (hG_zero : ∀ (a : ballOpens2 r₀) (w : E₂), a.val = 0 → G (a, w) = w)
      (hG_out : ∀ (a : ballOpens2 r₀) (w : E₂), 3 * R / 4 ≤ ‖w‖ → G (a, w) = w)
      {y : N} (hy : y ∈ Uout) : mkRaw G hG_mem y = y := by
    by_cases hex : ∃ x, y ∈ V x
    · obtain ⟨x, ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩⟩ := hex
      rw [hmk_V G hG_mem x ⟨w, hw⟩ t]
      have hcases : 3 * R / 4 ≤ ‖(φ x ⟨w, hw⟩).val‖ ∨ δ ≤ t.val.val 0 := by
        by_contra h; push Not at h
        refine hy (mem_iUnion.2 ⟨x, ⟨(w, t), ⟨⟨φ x ⟨w, hw⟩, h.1.le, ?_⟩, h.2.le⟩, rfl⟩⟩)
        simp [(φ x).symm_apply_apply]
      dsimp only [act]
      have hfix : G (⟨v x t, hv_mem x t⟩, (φ x ⟨w, hw⟩).val) = (φ x ⟨w, hw⟩).val :=
        hcases.elim (hG_out _ _) fun ht ↦ hG_zero _ _ (hv_supp x t ht)
      have hsub : (⟨G (⟨v x t, hv_mem x t⟩, (φ x ⟨w, hw⟩).val), hG_mem _ _⟩ : ballOpens2 R) =
          φ x ⟨w, hw⟩ := Subtype.ext hfix
      rw [hsub, (φ x).symm_apply_apply]
    · simp only [mkRaw, dite_eq_right (fun h ↦ absurd h hex)]
  have hmk_sm (G : ballOpens2 r₀ × E₂ → E₂)
      (hG_sm : ContMDiff (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ G)
      (hG_mem : ∀ (a : ballOpens2 r₀) (u : ballOpens2 R), G (a, u.val) ∈ ballOpens2 R)
      (hG_zero : ∀ (a : ballOpens2 r₀) (w : E₂), a.val = 0 → G (a, w) = w)
      (hG_out : ∀ (a : ballOpens2 r₀) (w : E₂), 3 * R / 4 ≤ ‖w‖ → G (a, w) = w) :
      ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (mkRaw G hG_mem) := by
    intro y₀
    by_cases hex : ∃ x, y₀ ∈ V x
    · obtain ⟨x, hyV⟩ := hex
      have hsub := contMDiff_on_horizontalCollarTube cw (W x) (φ x) (v x) (hv_mem x)
        G hG_sm hG_mem (mkRaw G hG_mem) (fun w t ↦ hmk_V G hG_mem x w t)
      exact ((isLocalDiffeomorph_subtype_val (U := V x) ⟨y₀, hyV⟩).contMDiffAt_comp_iff le_rfl).1
        (hsub ⟨y₀, hyV⟩)
    · have hyU : y₀ ∈ Uout := by
        intro hmem; rcases mem_iUnion.1 hmem with ⟨x, ⟨p, ⟨⟨u, -, hu⟩, -⟩, rfl⟩⟩
        exact hex ⟨x, ⟨p, ⟨hu ▸ ((φ x).symm u).property, mem_univ _⟩, rfl⟩⟩
      exact (contMDiff_id y₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Uout.isOpen.mem_nhds hyU) fun y hy' ↦
          hmk_out G hG_mem hG_zero hG_out hy')
  let Gf : ballOpens2 r₀ × E₂ → E₂ := fun a ↦ ψ a.1 a.2
  let Gi : ballOpens2 r₀ × E₂ → E₂ := fun a ↦ (ψ a.1).symm a.2
  refine ⟨{
    toFun := mkRaw Gf hψ_mem
    invFun := mkRaw Gi hψ_symm_mem
    left_inv := fun y ↦ by
      by_cases hex : ∃ x, y ∈ V x
      · obtain ⟨x, ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩⟩ := hex
        rw [hmk_V Gf hψ_mem x ⟨w, hw⟩ t]
        let a : ballOpens2 r₀ := ⟨v x t, hv_mem x t⟩
        let u : ballOpens2 R := ⟨ψ a (φ x ⟨w, hw⟩).val, hψ_mem a (φ x ⟨w, hw⟩)⟩
        change mkRaw Gi hψ_symm_mem (cw (((φ x).symm u).val, t)) = cw (w, t)
        rw [hmk_V Gi hψ_symm_mem x ((φ x).symm u) t]
        change cw (((φ x).symm ⟨(ψ a).symm (φ x ((φ x).symm u)).val,
          hψ_symm_mem a (φ x ((φ x).symm u))⟩).val, t) = cw (w, t)
        have hsub : (⟨(ψ a).symm (φ x ((φ x).symm u)).val,
            hψ_symm_mem a (φ x ((φ x).symm u))⟩ : ballOpens2 R) = φ x ⟨w, hw⟩ :=
          Subtype.ext (by rw [(φ x).apply_symm_apply]; exact (ψ a).symm_apply_apply _)
        rw [hsub, (φ x).symm_apply_apply]
      · simp only [mkRaw, dite_eq_right (fun h ↦ absurd h hex)]
    right_inv := fun y ↦ by
      by_cases hex : ∃ x, y ∈ V x
      · obtain ⟨x, ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩⟩ := hex
        rw [hmk_V Gi hψ_symm_mem x ⟨w, hw⟩ t]
        let a : ballOpens2 r₀ := ⟨v x t, hv_mem x t⟩
        let u : ballOpens2 R := ⟨(ψ a).symm (φ x ⟨w, hw⟩).val, hψ_symm_mem a (φ x ⟨w, hw⟩)⟩
        change mkRaw Gf hψ_mem (cw (((φ x).symm u).val, t)) = cw (w, t)
        rw [hmk_V Gf hψ_mem x ((φ x).symm u) t]
        change cw (((φ x).symm ⟨ψ a (φ x ((φ x).symm u)).val,
          hψ_mem a (φ x ((φ x).symm u))⟩).val, t) = cw (w, t)
        have hsub : (⟨ψ a (φ x ((φ x).symm u)).val,
            hψ_mem a (φ x ((φ x).symm u))⟩ : ballOpens2 R) = φ x ⟨w, hw⟩ :=
          Subtype.ext (by rw [(φ x).apply_symm_apply]; exact (ψ a).apply_symm_apply _)
        rw [hsub, (φ x).symm_apply_apply]
      · simp only [mkRaw, dite_eq_right (fun h ↦ absurd h hex)]
    contMDiff_toFun := hmk_sm Gf hψ_sm hψ_mem hψ_zero hψ_out
    contMDiff_invFun := hmk_sm Gi hψ_symm_sm hψ_symm_mem hψ_symm_zero hψ_symm_out },
    fun x w t ↦ hmk_V Gf hψ_mem x w t, fun _ hy ↦ hmk_out Gf hψ_mem hψ_zero hψ_out hy⟩

/-- Lift a family of horizontal translations supported in pairwise disjoint boundary chart tubes
`cw(W x × [0, δ])` to a continuous family of global diffeomorphisms of `N` fixing `∂N`. -/
theorem liftHorizontalCollarDiffeomorph
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
    (cw : SmoothCollar 2 ∞ N) {R r₀ δ : ℝ} (hR : 0 < R) (_hr₀ : 0 < r₀)
    (_hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (W : ↥((𝓡∂ 1).boundary M) → TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
    (φ : letI := isManifold_boundary (n := 2) (k := ∞) N
      ∀ x, W x ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R)
    (hW_disj : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (W x₁ : Set ↥((𝓡∂ 3).boundary N)) (W x₂ : Set _))
    (ψ : ballOpens2 r₀ → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ_sm : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) ↦ ψ q.1 q.2))
    (hψ_symm_sm : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ballOpens2 r₀ × EuclideanSpace ℝ (Fin 2) ↦ (ψ q.1).symm q.2))
    (hψ_zero : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), v.val = 0 → ψ v w = w)
    (hψ_out : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), 3 * R / 4 ≤ ‖w‖ → ψ v w = w)
    (hψ_ball : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ < R → ‖ψ v w‖ < R)
    (hψ_symm_ball : ∀ (v : ballOpens2 r₀) (w : EuclideanSpace ℝ (Fin 2)),
      ‖w‖ < R → ‖(ψ v).symm w‖ < R)
    {Q : Type*} [TopologicalSpace Q]
    (v : ↥((𝓡∂ 1).boundary M) → Q → C^∞⟮𝓡∂ 1, normalIioOpens 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯)
    (hv_cont : ∀ x, Continuous (v x))
    (hv_norm : ∀ x q (t : normalIioOpens 1), ‖v x q t‖ < r₀)
    (hv_zero : ∀ x q, v x q (normalIioOpensZero one_pos) = 0)
    (hv_supp : ∀ x q (t : normalIioOpens 1), δ ≤ (t.val.val 0 : ℝ) → v x q t = 0) :
    ∃ T : Q → N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N,
      Continuous (fun q ↦ (T q).toContMDiffMap) ∧
      (∀ q x (w : W x) (t : normalIioOpens 1),
        T q (cw (w.val, t)) = cw (((φ x).symm ⟨ψ ⟨v x q t, mem_ballOpens2_iff.2 (hv_norm x q t)⟩
          (φ x w).val,
          mem_ballOpens2_iff.2 (hψ_ball _ _ (mem_ballOpens2_iff.1 (φ x w).property))⟩).val, t)) ∧
      (∀ q (y : ↥((𝓡∂ 3).boundary N)), T q y = y) ∧
      (∀ q, (∀ x (t : normalIioOpens 1), v x q t = 0) → ∀ y : N, T q y = y) := by
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let _ : Finite ↥((𝓡∂ 1).boundary M) := (finite_boundary_one (M := M)).to_subtype
  let _ : Fintype ↥((𝓡∂ 1).boundary M) := Fintype.ofFinite _
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hv_mem (x) (q : Q) (t : normalIioOpens 1) : v x q t ∈ ballOpens2 r₀ :=
    mem_ballOpens2_iff.2 (hv_norm x q t)
  have hψ_mem (a : ballOpens2 r₀) (u : ballOpens2 R) : ψ a u.val ∈ ballOpens2 R :=
    mem_ballOpens2_iff.2 (hψ_ball a u.val (mem_ballOpens2_iff.1 u.property))
  have hsingle (q : Q) := liftHorizontalSingleDiffeomorph cw hR hδ_lt W φ hW_disj ψ hψ_sm
    hψ_symm_sm hψ_zero hψ_out hψ_ball hψ_symm_ball (fun x ↦ v x q)
    (fun x ↦ hv_norm x q) (fun x ↦ hv_supp x q)
  let T (q : Q) : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N := Classical.choose (hsingle q)
  have hT_V (q : Q) (x : ↥((𝓡∂ 1).boundary M)) (w : W x) (t : normalIioOpens 1) :
      T q (cw (w.val, t)) = cw (((φ x).symm ⟨ψ ⟨v x q t, hv_mem x q t⟩ (φ x w).val,
        hψ_mem ⟨v x q t, hv_mem x q t⟩ (φ x w)⟩).val, t) :=
    (Classical.choose_spec (hsingle q)).1 x w t
  let V (x : ↥((𝓡∂ 1).boundary M)) := horizontalCollarTube cw (W x)
  let K : Set N := ⋃ x, cw '' ((((Subtype.val : W x → ↥((𝓡∂ 3).boundary N)) ∘ (φ x).symm) ''
    {u : ballOpens2 R | ‖u.val‖ ≤ 3 * R / 4}) ×ˢ {t : normalIioOpens 1 | t.val.val 0 ≤ δ})
  have hKclosed : IsClosed K :=
    (isCompact_iUnion fun x ↦ isCompact_horizontalSupport cw hR hδ_lt (W x) (φ x)).isClosed
  let Uout : TopologicalSpace.Opens N := ⟨Kᶜ, hKclosed.isOpen_compl⟩
  have hT_out (q : Q) {y : N} (hy : y ∈ Uout) : T q y = y :=
    (Classical.choose_spec (hsingle q)).2 y hy
  have hVx_in_O (x) (z : V x) : z.val ∈ cw.opensRange := by
    rcases z.property with ⟨p, -, h⟩; rw [← h]; exact cw.apply_mem_opensRange p
  have hVx_p1 (x) (z : V x) : (cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩).1 ∈ W x := by
    rcases z.property with ⟨p, hp, h⟩
    have hpeq : cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩ = p := by
      apply cw.diffeomorphOpensRange.injective
      change cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm _) = _
      rw [cw.diffeomorphOpensRange.apply_symm_apply]
      exact Subtype.ext (by
        change z.val = (cw.diffeomorphOpensRange p : N)
        rw [cw.coe_diffeomorphOpensRange_apply, h])
    exact hpeq ▸ hp.1
  let projW (x : ↥((𝓡∂ 1).boundary M)) : C^∞⟮𝓡∂ 3, V x; 𝓡 2, W x⟯ :=
    ⟨fun z ↦ ⟨(cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩).1, hVx_p1 x z⟩, fun z ↦ by
      refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := W x) _ univ z).mp ?_
      have h1 : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (fun w : V x ↦ (⟨w.val, hVx_in_O x w⟩ : cw.opensRange)) :=
        fun w ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := cw.opensRange) _ univ w).mp
          (contMDiff_subtypeVal w)
      exact (contMDiff_fst.comp (cw.diffeomorphOpensRange.symm.contMDiff.comp h1)) z⟩
  let projT (x : ↥((𝓡∂ 1).boundary M)) : C^∞⟮𝓡∂ 3, V x; 𝓡∂ 1, normalIioOpens 1⟯ :=
    ⟨fun z ↦ (cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩).2, fun z ↦ by
      have h1 : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (fun w : V x ↦ (⟨w.val, hVx_in_O x w⟩ : cw.opensRange)) :=
        fun w ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := cw.opensRange) _ univ w).mp
          (contMDiff_subtypeVal w)
      exact (contMDiff_snd.comp (cw.diffeomorphOpensRange.symm.contMDiff.comp h1)) z⟩
  have hcw_proj (x : ↥((𝓡∂ 1).boundary M)) (z : V x) : cw ((projW x z).val, projT x z) = z.val := by
    change cw (cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩) = z.val
    calc cw (cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩)
        = (cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm ⟨z.val, hVx_in_O x z⟩) : N) :=
          (cw.coe_diffeomorphOpensRange_apply _).symm
      _ = z.val := congrArg Subtype.val (cw.diffeomorphOpensRange.apply_symm_apply _)
  have hT_cont : Continuous (fun q : Q ↦ (T q).toContMDiffMap) := by
    let cov : Option ↥((𝓡∂ 1).boundary M) → TopologicalSpace.Opens N
      | none => Uout
      | some x => V x
    refine continuous_manifoldWeakWhitney_of_forall_continuous_restrict cov (fun y ↦ ?_) fun i ↦ ?_
    · by_cases hex : ∃ x, y ∈ V x
      · obtain ⟨x, hx⟩ := hex; exact ⟨some x, hx⟩
      · refine ⟨none, fun hmem ↦ ?_⟩
        rcases mem_iUnion.1 hmem with ⟨x, ⟨p, ⟨⟨u, -, hu⟩, -⟩, rfl⟩⟩
        exact hex ⟨x, ⟨p, ⟨hu ▸ ((φ x).symm u).property, mem_univ _⟩, rfl⟩⟩
    · cases i with
      | none =>
        have hconst : (fun q : Q ↦ ((T q).toContMDiffMap).restrict Uout) =
            fun _ ↦ ⟨Subtype.val, contMDiff_subtypeVal⟩ := by
          funext q; apply ContMDiffMap.ext; intro y
          rw [ContMDiffMap.restrict_apply]; exact hT_out q y.property
        rw [hconst]; exact continuous_const
      | some x =>
        have hv_Vx : Continuous (fun q : Q ↦ (v x q).comp (projT x)) :=
          ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
            ((hv_cont x).prodMk (continuous_const (y := projT x)))
        have hv_B0 : Continuous (fun q : Q ↦
            ((v x q).comp (projT x)).codRestrictOpens (ballOpens2 r₀)
              (fun z ↦ hv_mem x q (projT x z))) :=
          (ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney
            (𝓡∂ 3) (V x) (ballOpens2 r₀)).comp (hv_Vx.subtype_mk fun q z ↦ hv_mem x q (projT x z))
        let φW : C^∞⟮𝓡∂ 3, V x; 𝓘(ℝ, E₂), E₂⟯ :=
          ⟨fun z ↦ (φ x (projW x z)).val,
           contMDiff_subtypeVal.comp ((φ x).contMDiff.comp (projW x).contMDiff)⟩
        let ψMap : C^∞⟮𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂), ballOpens2 r₀ × E₂; 𝓘(ℝ, E₂), E₂⟯ :=
          ⟨fun a ↦ ψ a.1 a.2, hψ_sm⟩
        have hψ_Vx : Continuous (fun q : Q ↦
            ψMap.comp ((((v x q).comp (projT x)).codRestrictOpens (ballOpens2 r₀)
              (fun z ↦ hv_mem x q (projT x z))).prodMk φW)) :=
          (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney ψMap).comp
            (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
              (hv_B0.prodMk (continuous_const (y := φW))))
        have hψ_BR : Continuous (fun q : Q ↦
            (ψMap.comp ((((v x q).comp (projT x)).codRestrictOpens (ballOpens2 r₀)
              (fun z ↦ hv_mem x q (projT x z))).prodMk φW)).codRestrictOpens (ballOpens2 R)
              (fun z ↦ hψ_mem _ (φ x (projW x z)))) :=
          (ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney
            (𝓡∂ 3) (V x) (ballOpens2 R)).comp
              (hψ_Vx.subtype_mk fun q z ↦ hψ_mem _ (φ x (projW x z)))
        let φInv : C^∞⟮𝓘(ℝ, E₂), ballOpens2 R; 𝓡 2, ↥((𝓡∂ 3).boundary N)⟯ :=
          ⟨fun u ↦ ((φ x).symm u).val, contMDiff_subtypeVal.comp (φ x).symm.contMDiff⟩
        have hW_out : Continuous (fun q : Q ↦ φInv.comp _) :=
          (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney φInv).comp hψ_BR
        let cwMap : C^∞⟮(𝓡 2).prod (𝓡∂ 1), ↥((𝓡∂ 3).boundary N) × normalIioOpens 1; 𝓡∂ 3, N⟯ :=
          ⟨cw, cw.contMDiff⟩
        have hfinal := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney cwMap).comp
          (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
            (hW_out.prodMk (continuous_const (y := projT x))))
        refine hfinal.congr fun q ↦ ContMDiffMap.ext fun z ↦ ?_
        rw [ContMDiffMap.restrict_apply]
        simp only [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.prodMk_apply]
        have h1 : (((v x q).comp (projT x)).codRestrictOpens (ballOpens2 r₀)
            (fun w ↦ hv_mem x q (projT x w)) z) = ⟨v x q (projT x z), hv_mem x q (projT x z)⟩ :=
          Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _)
        have h2 : ((ψMap.comp ((((v x q).comp (projT x)).codRestrictOpens (ballOpens2 r₀)
            (fun w ↦ hv_mem x q (projT x w))).prodMk φW)).codRestrictOpens (ballOpens2 R)
            (fun w ↦ hψ_mem _ (φ x (projW x w))) z) =
            ⟨ψ ⟨v x q (projT x z), hv_mem x q (projT x z)⟩ (φ x (projW x z)).val,
             hψ_mem ⟨v x q (projT x z), hv_mem x q (projT x z)⟩ (φ x (projW x z))⟩ := by
          apply Subtype.ext
          refine (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _).trans ?_
          simp only [ContMDiffMap.comp_apply, ContMDiffMap.prodMk_apply, h1]; rfl
        change cw (((φ x).symm _).val, projT x z) = T q z.val
        rw [h2, ← hcw_proj x z, hT_V]
  have hnotV_out {y : N} (h : ¬ ∃ x, y ∈ V x) : y ∈ Uout := by
    intro hmem; rcases mem_iUnion.1 hmem with ⟨x, ⟨p, ⟨⟨u, -, hu⟩, -⟩, rfl⟩⟩
    exact h ⟨x, ⟨p, ⟨hu ▸ ((φ x).symm u).property, mem_univ _⟩, rfl⟩⟩
  refine ⟨T, hT_cont, fun q x w t ↦ hT_V q x w t, fun q y ↦ ?_, fun q hv0 y ↦ ?_⟩
  · have hy : cw (y, normalIioOpensZero one_pos) = y := cw.apply_zero y
    by_cases hex : ∃ x, (y : N) ∈ V x
    · obtain ⟨x, ⟨⟨w, t⟩, ⟨hw, -⟩, hct⟩⟩ := hex
      have hp := cw.injective (hct.trans hy.symm)
      have hw_eq : w = y := congrArg Prod.fst hp
      have hwy : y ∈ W x := hw_eq ▸ hw
      rw [← hy, hT_V q x ⟨y, hwy⟩ (normalIioOpensZero one_pos)]
      have hsub : (⟨ψ ⟨v x q (normalIioOpensZero one_pos), hv_mem x q _⟩ (φ x ⟨y, hwy⟩).val,
          hψ_mem _ _⟩ : ballOpens2 R) = φ x ⟨y, hwy⟩ :=
        Subtype.ext (hψ_zero _ _ (hv_zero x q))
      rw [hsub, (φ x).symm_apply_apply]
    · exact hT_out q (hnotV_out hex)
  · by_cases hex : ∃ x, y ∈ V x
    · obtain ⟨x, ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩⟩ := hex
      rw [hT_V q x ⟨w, hw⟩ t]
      have hsub : (⟨ψ ⟨v x q t, hv_mem x q t⟩ (φ x ⟨w, hw⟩).val, hψ_mem _ _⟩ : ballOpens2 R) =
          φ x ⟨w, hw⟩ := Subtype.ext (hψ_zero _ _ (hv0 x t))
      rw [hsub, (φ x).symm_apply_apply]
    · exact hT_out q (hnotV_out hex)

/-- Tube-lemma helper: a continuous compact family `w : P → C^∞⟮𝓡∂ 1, normalIioOpens δ₁; 𝓡 2, ∂N⟯`
sending `t = 0` to the chart center stays inside `W` with `‖φ (w p t)‖ < r₀` for small `t`. -/
theorem exists_horizontal_chart_width
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    {R r₀ δ₁ : ℝ} (hr₀ : 0 < r₀) (hδ₁_pos : 0 < δ₁)
    (W : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
    (φ : letI := isManifold_boundary (n := 2) (k := ∞) N
      W ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R)
    (y₀ : ↥((𝓡∂ 3).boundary N)) (hy₀ : y₀ ∈ W) (hφ_zero : (φ ⟨y₀, hy₀⟩).val = 0)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {w : letI := isManifold_boundary (n := 2) (k := ∞) N
      P → C^∞⟮𝓡∂ 1, normalIioOpens δ₁; 𝓡 2, ↥((𝓡∂ 3).boundary N)⟯}
    (hw_cont : letI := isManifold_boundary (n := 2) (k := ∞) N; Continuous w)
    (hw_zero : ∀ p, w p (normalIioOpensZero hδ₁_pos) = y₀) :
    ∃ r > 0, r ≤ δ₁ ∧ ∀ p (t : normalIioOpens δ₁), (t.val.val 0 : ℝ) < r →
      ∃ hw : w p t ∈ W, ‖(φ ⟨w p t, hw⟩).val‖ < r₀ := by
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let S : Set ↥((𝓡∂ 3).boundary N) :=
    (Subtype.val : W → ↥((𝓡∂ 3).boundary N)) '' (φ ⁻¹' {u : ballOpens2 R | ‖u.val‖ < r₀})
  have hS_open : IsOpen S :=
    W.isOpen.isOpenMap_subtypeVal _
      ((isOpen_lt (continuous_norm.comp continuous_subtypeVal) continuous_const).preimage
        φ.contMDiff.continuous)
  have hweval : Continuous (fun q : P × normalIioOpens δ₁ ↦ w q.1 q.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp (hw_cont.prodMap continuous_id)
  have hopen : IsOpen {q : P × normalIioOpens δ₁ | w q.1 q.2 ∈ S} := hS_open.preimage hweval
  have hsub : (univ : Set P) ×ˢ {normalIioOpensZero hδ₁_pos} ⊆
      {q : P × normalIioOpens δ₁ | w q.1 q.2 ∈ S} := by
    rintro ⟨p, t⟩ ⟨-, rfl⟩
    change w p (normalIioOpensZero hδ₁_pos) ∈ S
    rw [hw_zero p]
    refine ⟨⟨y₀, hy₀⟩, ?_, rfl⟩
    change ‖(φ ⟨y₀, hy₀⟩).val‖ < r₀
    rw [hφ_zero, norm_zero]; exact hr₀
  obtain ⟨U, V, _, hVopen, hUuniv, hV0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  have hVnhds : normalRay ⁻¹' (Subtype.val '' V) ∈ 𝓝 (0 : ℝ) := by
    have hV' : IsOpen (Subtype.val '' V : Set (EuclideanHalfSpace 1)) :=
      (normalIioOpens δ₁).isOpen.isOpenMap_subtypeVal _ hVopen
    refine (hV'.preimage continuous_normalRay).mem_nhds ⟨normalIioOpensZero hδ₁_pos, hV0 rfl, ?_⟩
    apply Subtype.ext; ext i; fin_cases i; simp [coe_normalIioOpensZero]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hVnhds
  refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, min_le_right _ _, fun p t ht ↦ ?_⟩
  have hball : t.val.val 0 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.val.property]
    exact lt_of_lt_of_le ht (min_le_left _ _)
  have htV : t ∈ V := by
    rcases hr_sub hball with ⟨u, huV, hu_eq⟩
    have hut : u = t := Subtype.ext (by
      rw [hu_eq]; apply Subtype.ext; ext i; fin_cases i
      exact normalRay_coe_apply_of_nonneg t.val.property)
    exact hut ▸ huV
  rcases hUV (a := (p, t)) ⟨hUuniv (mem_univ p), htV⟩ with ⟨b, hb_norm, hb_eq⟩
  refine ⟨hb_eq ▸ b.property, ?_⟩
  have hb_sub : (⟨w p t, hb_eq ▸ b.property⟩ : W) = b := Subtype.ext hb_eq.symm
  rw [hb_sub]; exact hb_norm

/-- Extract a uniform collar width `δ₂ ∈ (0, δ₁]` and continuous boundary-chart horizontal
coordinate maps `h x p : C^∞⟮𝓡∂ 1, normalIioOpens δ₂; 𝓘(ℝ, E₂), E₂⟯` with `‖h x p t‖ < r₀`
for a compact depth-normalized family `G : C(P, ref.FixedEnds)`. -/
theorem exists_horizontal_chart_family
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    (hcw : ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t))
    {R r₀ δ₁ : ℝ} (hr₀ : 0 < r₀) (hδ₁_pos : 0 < δ₁) (hδ₁_half : δ₁ ≤ 1 / 2)
    (W : ↥((𝓡∂ 1).boundary M) → TopologicalSpace.Opens ↥((𝓡∂ 3).boundary N))
    (φ : letI := isManifold_boundary (n := 2) (k := ∞) N
      ∀ x, W x ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ ballOpens2 R)
    (hW_mem : ∀ x : ↥((𝓡∂ 1).boundary M),
      (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ : ↥((𝓡∂ 3).boundary N)) ∈ W x)
    (hφ_zero : ∀ x (hx : (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ :
        ↥((𝓡∂ 3).boundary N)) ∈ W x), (φ x ⟨_, hx⟩).val = 0)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (G : C(P, ref.FixedEnds))
    (hG_depth : ∀ p x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ δ₁ →
      ∃ hmem : (G p).val.val (c (x, t)) ∈ cw.opensRange,
        (cw.diffeomorphOpensRange.symm ⟨(G p).val.val (c (x, t)), hmem⟩).2.val.val 0 =
          t.val.val 0) :
    ∃ (δ₂ : ℝ) (hδ₂_pos : 0 < δ₂) (_ : δ₂ ≤ δ₁)
      (h : ↥((𝓡∂ 1).boundary M) → P → C^∞⟮𝓡∂ 1, normalIioOpens δ₂;
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯),
      (∀ x, Continuous (h x)) ∧
      (∀ x p (t : normalIioOpens δ₂), ‖h x p t‖ < r₀) ∧
      (∀ x p, h x p (normalIioOpensZero hδ₂_pos) = 0) ∧
      (∀ p, G p ∈ collarFixedSet ref c (1 / 2) → ∀ x (t : normalIioOpens δ₂), h x p t = 0) ∧
      (∀ p x (t : normalIioOpens 1) (ht : t.val.val 0 < δ₂),
        ∃ w : W x, (G p).val.val (c (x, t)) = cw (w.val, t) ∧
          h x p (mkNormalIioR δ₂ hδ₂_pos (t.val.val 0) ht) = (φ x w).val) := by
  classical
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  let _ : Finite ↥((𝓡∂ 1).boundary M) := (finite_boundary_one (M := M)).to_subtype
  let _ : Fintype ↥((𝓡∂ 1).boundary M) := Fintype.ofFinite _
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hle_δ₁ : normalIioOpens δ₁ ≤ normalIioOpens 1 := fun u hu ↦
    mem_normalIioOpens.2 (lt_of_lt_of_le (mem_normalIioOpens.1 hu) (by linarith))
  let incl₁ : C^∞⟮𝓡∂ 1, normalIioOpens δ₁; 𝓡∂ 1, normalIioOpens 1⟯ :=
    ⟨TopologicalSpace.Opens.inclusion hle_δ₁, (isLocalDiffeomorph_inclusion hle_δ₁).contMDiff⟩
  let cx₁ (x : ↥((𝓡∂ 1).boundary M)) : C^∞⟮𝓡∂ 1, normalIioOpens δ₁; 𝓡∂ 1, M⟯ :=
    ⟨fun t ↦ c (x, incl₁ t), c.contMDiff.comp (contMDiff_const.prodMk incl₁.contMDiff)⟩
  have hG_in (p : P) (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens δ₁) :
      (G p).val.val (cx₁ x t) ∈ cw.opensRange :=
    (hG_depth p x (incl₁ t) (mem_normalIioOpens.1 t.property).le).1
  let horizCw : C^∞⟮𝓡∂ 3, cw.opensRange; 𝓡 2, ↥((𝓡∂ 3).boundary N)⟯ :=
    ⟨fun q ↦ (cw.diffeomorphOpensRange.symm q).1,
     contMDiff_fst.comp cw.diffeomorphOpensRange.symm.contMDiff⟩
  let wMap (x : ↥((𝓡∂ 1).boundary M)) (p : P) :
      C^∞⟮𝓡∂ 1, normalIioOpens δ₁; 𝓡 2, ↥((𝓡∂ 3).boundary N)⟯ :=
    horizCw.comp (((G p).val.val.comp (cx₁ x)).codRestrictOpens cw.opensRange (hG_in p x))
  have hwMap_cont (x : ↥((𝓡∂ 1).boundary M)) : Continuous (wMap x) := by
    have hcomp : Continuous (fun p : P ↦ (G p).val.val.comp (cx₁ x)) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((continuous_subtypeVal.comp (continuous_subtypeVal.comp G.continuous)).prodMk
          (continuous_const (y := cx₁ x)))
    exact (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
      (𝓡∂ 1) (normalIioOpens δ₁) cw.opensRange horizCw).comp
      (hcomp.subtype_mk fun p t ↦ hG_in p x t)
  have hwMap_zero (x : ↥((𝓡∂ 1).boundary M)) (p : P) :
      wMap x p (normalIioOpensZero hδ₁_pos) = ⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ := by
    have hpt : (G p).val.val (cx₁ x (normalIioOpensZero hδ₁_pos)) = ref.val x := by
      have h0 : incl₁ (normalIioOpensZero hδ₁_pos) = normalIioOpensZero one_pos :=
        Subtype.ext (by simp [incl₁, coe_normalIioOpensZero])
      change (G p).val.val (c (x, incl₁ (normalIioOpensZero hδ₁_pos))) = ref.val x
      rw [h0, c.apply_zero]; exact (G p).property x.property
    have hsub_pt : (((G p).val.val.comp (cx₁ x)).codRestrictOpens cw.opensRange (hG_in p x)
        (normalIioOpensZero hδ₁_pos)) =
        cw.diffeomorphOpensRange (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩,
          normalIioOpensZero one_pos) := Subtype.ext <|
      (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _).trans (by
        change (G p).val.val (cx₁ x (normalIioOpensZero hδ₁_pos)) =
          (cw.diffeomorphOpensRange _ : N)
        rw [hpt, cw.coe_diffeomorphOpensRange_apply, cw.apply_zero])
    change (cw.diffeomorphOpensRange.symm _).1 = _
    rw [hsub_pt, cw.diffeomorphOpensRange.symm_apply_apply]
  have hex_δ₂ (x : ↥((𝓡∂ 1).boundary M)) :=
    exists_horizontal_chart_width hr₀ hδ₁_pos (W x) (φ x)
      ⟨ref.val x, (ref.property.2.1 x).2 x.property⟩ (hW_mem x) (hφ_zero x (hW_mem x))
      (hwMap_cont x) (hwMap_zero x)
  let r₂ (x : ↥((𝓡∂ 1).boundary M)) : ℝ := Classical.choose (hex_δ₂ x)
  have hr₂_pos (x) : 0 < r₂ x := (Classical.choose_spec (hex_δ₂ x)).1
  have hr₂_spec (x) := (Classical.choose_spec (hex_δ₂ x)).2.2
  let δ₂ : ℝ := Finset.inf' (insert δ₁ (Finset.image r₂ Finset.univ))
    (Finset.insert_nonempty _ _) id
  have hδ₂_pos : 0 < δ₂ := by
    rw [Finset.lt_inf'_iff]; intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact hδ₁_pos
    · rcases Finset.mem_image.1 ha' with ⟨x, -, rfl⟩; exact hr₂_pos x
  have hδ₂_le : δ₂ ≤ δ₁ := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hle₂ : normalIioOpens δ₂ ≤ normalIioOpens δ₁ := fun u hu ↦
    mem_normalIioOpens.2 (lt_of_lt_of_le (mem_normalIioOpens.1 hu) hδ₂_le)
  let ι₂ : C^∞⟮𝓡∂ 1, normalIioOpens δ₂; 𝓡∂ 1, normalIioOpens δ₁⟯ :=
    ⟨TopologicalSpace.Opens.inclusion hle₂, (isLocalDiffeomorph_inclusion hle₂).contMDiff⟩
  have hδ₂_spec (x : ↥((𝓡∂ 1).boundary M)) (p : P) (t : normalIioOpens δ₂) :
      ∃ hw : wMap x p (ι₂ t) ∈ W x, ‖(φ x ⟨wMap x p (ι₂ t), hw⟩).val‖ < r₀ := by
    have hlt : (ι₂ t).val.val 0 < r₂ x := lt_of_lt_of_le (mem_normalIioOpens.1 t.property)
      (Finset.inf'_le id (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    exact hr₂_spec x p (ι₂ t) hlt
  let φVal (x : ↥((𝓡∂ 1).boundary M)) : C^∞⟮𝓡 2, W x; 𝓘(ℝ, E₂), E₂⟯ :=
    ⟨fun w ↦ (φ x w).val, contMDiff_subtypeVal.comp (φ x).contMDiff⟩
  let h (x : ↥((𝓡∂ 1).boundary M)) (p : P) : C^∞⟮𝓡∂ 1, normalIioOpens δ₂; 𝓘(ℝ, E₂), E₂⟯ :=
    (φVal x).comp (((wMap x p).comp ι₂).codRestrictOpens (W x) fun t ↦ (hδ₂_spec x p t).1)
  refine ⟨δ₂, hδ₂_pos, hδ₂_le, h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hcomp : Continuous (fun p : P ↦ (wMap x p).comp ι₂) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((hwMap_cont x).prodMk (continuous_const (y := ι₂)))
    exact (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
      (𝓡∂ 1) (normalIioOpens δ₂) (W x) (φVal x)).comp
      (hcomp.subtype_mk fun p t ↦ (hδ₂_spec x p t).1)
  · intro x p t
    have hsub : (((wMap x p).comp ι₂).codRestrictOpens (W x) (fun s ↦ (hδ₂_spec x p s).1) t) =
        ⟨wMap x p (ι₂ t), (hδ₂_spec x p t).1⟩ :=
      Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _)
    change ‖(φ x _).val‖ < r₀
    rw [hsub]; exact (hδ₂_spec x p t).2
  · intro x p
    have h0 : ι₂ (normalIioOpensZero hδ₂_pos) = normalIioOpensZero hδ₁_pos :=
      Subtype.ext (by simp [ι₂, coe_normalIioOpensZero])
    have hsub : (((wMap x p).comp ι₂).codRestrictOpens (W x) (fun s ↦ (hδ₂_spec x p s).1)
        (normalIioOpensZero hδ₂_pos)) =
        ⟨⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, hW_mem x⟩ := Subtype.ext <|
      (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _).trans (by
        change wMap x p (ι₂ (normalIioOpensZero hδ₂_pos)) = _
        rw [h0, hwMap_zero x p])
    change (φ x _).val = 0
    rw [hsub, hφ_zero x (hW_mem x)]
  · intro p hp x t
    have ht_half : (incl₁ (ι₂ t)).val.val 0 ≤ 1 / 2 :=
      (mem_normalIioOpens.1 t.property).le.trans (hδ₂_le.trans hδ₁_half)
    have hpt : (G p).val.val (cx₁ x (ι₂ t)) =
        cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, incl₁ (ι₂ t)) := by
      change (G p).val.val (c (x, incl₁ (ι₂ t))) = _
      rw [hp x (incl₁ (ι₂ t)) ht_half, hcw x (incl₁ (ι₂ t)) (by linarith)]
    have hsub_pt : (((G p).val.val.comp (cx₁ x)).codRestrictOpens cw.opensRange (hG_in p x)
        (ι₂ t)) = cw.diffeomorphOpensRange
          (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, incl₁ (ι₂ t)) := Subtype.ext <|
      (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _).trans (by
        change (G p).val.val (cx₁ x (ι₂ t)) = (cw.diffeomorphOpensRange _ : N)
        rw [hpt, cw.coe_diffeomorphOpensRange_apply])
    have hsub : (((wMap x p).comp ι₂).codRestrictOpens (W x) (fun s ↦ (hδ₂_spec x p s).1) t) =
        ⟨⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, hW_mem x⟩ := Subtype.ext <|
      (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _).trans (by
        change (cw.diffeomorphOpensRange.symm _).1 = _
        rw [hsub_pt, cw.diffeomorphOpensRange.symm_apply_apply])
    change (φ x _).val = 0
    rw [hsub, hφ_zero x (hW_mem x)]
  · intro p x t ht
    let t₂ : normalIioOpens δ₂ := mkNormalIioR δ₂ hδ₂_pos (t.val.val 0) ht
    have hincl_t₂ : incl₁ (ι₂ t₂) = t := by
      apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
      exact mkNormalIioR_coord hδ₂_pos t.val.property ht
    have hmem : (G p).val.val (c (x, t)) ∈ cw.opensRange := (hG_depth p x t (by linarith)).1
    have hdepth : (cw.diffeomorphOpensRange.symm ⟨(G p).val.val (c (x, t)), hmem⟩).2 = t := by
      apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
      exact (hG_depth p x t (by linarith)).2
    have hpt_eq : (⟨(G p).val.val (c (x, t)), hmem⟩ : cw.opensRange) =
        (((G p).val.val.comp (cx₁ x)).codRestrictOpens cw.opensRange (hG_in p x) (ι₂ t₂)) :=
      Subtype.ext ((ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _).trans (by
        change (G p).val.val (c (x, incl₁ (ι₂ t₂))) = (G p).val.val (c (x, t))
        rw [hincl_t₂])).symm
    have hw_eq : (cw.diffeomorphOpensRange.symm ⟨(G p).val.val (c (x, t)), hmem⟩).1 =
        wMap x p (ι₂ t₂) := by rw [hpt_eq]; rfl
    refine ⟨⟨wMap x p (ι₂ t₂), (hδ₂_spec x p t₂).1⟩, ?_, ?_⟩
    · have hpair : (wMap x p (ι₂ t₂), t) =
          cw.diffeomorphOpensRange.symm ⟨(G p).val.val (c (x, t)), hmem⟩ :=
        Prod.ext hw_eq.symm hdepth.symm
      rw [hpair]
      calc (G p).val.val (c (x, t))
          = (cw.diffeomorphOpensRange (cw.diffeomorphOpensRange.symm ⟨_, hmem⟩) : N) := by
            rw [cw.diffeomorphOpensRange.apply_symm_apply]
        _ = cw (cw.diffeomorphOpensRange.symm ⟨_, hmem⟩) :=
            cw.coe_diffeomorphOpensRange_apply _
    · have hsub : (((wMap x p).comp ι₂).codRestrictOpens (W x) (fun s ↦ (hδ₂_spec x p s).1) t₂) =
          ⟨wMap x p (ι₂ t₂), (hδ₂_spec x p t₂).1⟩ :=
        Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _)
      change (φ x _).val = _
      rw [hsub]

/-- Cut off a continuous family `h : P → C^∞⟮𝓡∂ 1, normalIioOpens δ₂; 𝓘(ℝ, E₂), E₂⟯` on
`[δ₂/4, δ₂/2]` and scale by `τ ∈ I`, producing a continuous family on `normalIioOpens 1`. -/
theorem build_horizontal_cutoff_family {δ₂ r₀ : ℝ} (hδ₂_pos : 0 < δ₂) (hr₀ : 0 < r₀)
    {P : Type*} [TopologicalSpace P]
    {h : P → C^∞⟮𝓡∂ 1, normalIioOpens δ₂;
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯}
    (hh_cont : Continuous h)
    (hh_norm : ∀ p (t : normalIioOpens δ₂), ‖h p t‖ < r₀)
    (hh_zero : ∀ p, h p (normalIioOpensZero hδ₂_pos) = 0) :
    ∃ v : I × P → C^∞⟮𝓡∂ 1, normalIioOpens 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯,
      Continuous v ∧
      (∀ q (t : normalIioOpens 1), ‖v q t‖ < r₀) ∧
      (∀ q, v q (normalIioOpensZero one_pos) = 0) ∧
      (∀ q (t : normalIioOpens 1), δ₂ / 2 ≤ (t.val.val 0 : ℝ) → v q t = 0) ∧
      (∀ p (t : normalIioOpens 1), v (0, p) t = 0) ∧
      (∀ p (t : normalIioOpens 1) (ht : (t.val.val 0 : ℝ) ≤ δ₂ / 4),
        v (1, p) t = h p (mkNormalIioR δ₂ hδ₂_pos (t.val.val 0) (by linarith))) ∧
      (∀ τ p, (∀ s : normalIioOpens δ₂, h p s = 0) →
        ∀ t : normalIioOpens 1, v (τ, p) t = 0) := by
  classical
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let δ : ℝ := δ₂ / 2
  have hδ_pos : 0 < δ := half_pos hδ₂_pos
  have hδ_lt_δ₂ : δ < δ₂ := half_lt_self hδ₂_pos
  have hδ_half_lt : δ / 2 < δ := half_lt_self hδ_pos
  have hcoord_sm : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : normalIioOpens 1 ↦ (t.val.val 0 : ℝ)) :=
    ((EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp
      (ModelWithCorners.contMDiff (𝓡∂ 1))).comp contMDiff_subtypeVal
  let U₁ : TopologicalSpace.Opens (normalIioOpens 1) :=
    ⟨{t : normalIioOpens 1 | t.val.val 0 < δ₂}, isOpen_lt hcoord_sm.continuous continuous_const⟩
  let U₂ : TopologicalSpace.Opens (normalIioOpens 1) :=
    ⟨{t : normalIioOpens 1 | δ < t.val.val 0}, isOpen_lt continuous_const hcoord_sm.continuous⟩
  let toδ₂ : C^∞⟮𝓡∂ 1, U₁; 𝓡∂ 1, normalIioOpens δ₂⟯ :=
    ⟨fun t ↦ mkNormalIioR δ₂ hδ₂_pos (t.val.val.val 0) t.property, fun t₀ ↦ by
      refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (U := normalIioOpens δ₂) _ univ t₀).mp ?_
      exact (contMDiff_subtypeVal.comp contMDiff_subtypeVal t₀).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by
          apply Subtype.ext; ext i; fin_cases i
          exact normalRay_coe_apply_of_nonneg t.val.val.property)⟩
  let vRaw (q : I × P) (t : normalIioOpens 1) : E₂ :=
    if ht : t.val.val 0 < δ₂ then
      ((q.1 : ℝ) * smoothCutoff (δ / 2) δ (t.val.val 0)) •
        h q.2 (mkNormalIioR δ₂ hδ₂_pos (t.val.val 0) ht)
    else 0
  have hvRaw_zero_of_ge (q : I × P) (t : normalIioOpens 1) (ht : δ ≤ t.val.val 0) :
      vRaw q t = 0 := by
    by_cases hlt : t.val.val 0 < δ₂
    · simp only [vRaw, dite_eq_left hlt, smoothCutoff_eq_zero hδ_half_lt ht, mul_zero, zero_smul]
    · simp only [vRaw, dite_eq_right (fun h ↦ absurd h hlt)]
  have hv_sm (q : I × P) : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E₂) ∞ (vRaw q) := by
    intro t₀
    by_cases ht : t₀.val.val 0 < δ₂
    · have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E₂) ∞ (fun t : U₁ ↦
          ((q.1 : ℝ) * smoothCutoff (δ / 2) δ (t.val.val.val 0)) • h q.2 (toδ₂ t)) :=
        (contMDiff_const.mul ((contDiff_smoothCutoff (δ / 2) δ).contMDiff.comp
          (hcoord_sm.comp contMDiff_subtypeVal))).smul ((h q.2).contMDiff.comp toδ₂.contMDiff)
      have hsub : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, E₂) ∞ (fun t : U₁ ↦ vRaw q t.val) ⟨t₀, ht⟩ :=
        (h1 ⟨t₀, ht⟩).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          have htp : t.val.val.val 0 < δ₂ := t.property
          simp only [vRaw, dite_eq_left htp]; rfl)
      exact ((isLocalDiffeomorph_subtype_val (U := U₁) ⟨t₀, ht⟩).contMDiffAt_comp_iff le_rfl).1 hsub
    · refine (contMDiff_const (c := (0 : E₂)) t₀).congr_of_eventuallyEq ?_
      filter_upwards [U₂.isOpen.mem_nhds (lt_of_lt_of_le hδ_lt_δ₂ (le_of_not_gt ht))] with t ht'
      exact hvRaw_zero_of_ge q t ht'.le
  let v (q : I × P) : C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ, E₂), E₂⟯ := ⟨vRaw q, hv_sm q⟩
  have hv_cont : Continuous v := by
    let cov : Bool → TopologicalSpace.Opens (normalIioOpens 1)
      | true => U₁
      | false => U₂
    refine continuous_manifoldWeakWhitney_of_forall_continuous_restrict cov (fun t ↦ ?_) fun b ↦ ?_
    · by_cases ht : t.val.val 0 < δ₂
      · exact ⟨true, ht⟩
      · exact ⟨false, lt_of_lt_of_le hδ_lt_δ₂ (le_of_not_gt ht)⟩
    · cases b with
      | false =>
        have hconst : (fun q : I × P ↦ (v q).restrict U₂) =
            fun _ ↦ ⟨fun _ ↦ (0 : E₂), contMDiff_const⟩ := by
          funext q; apply ContMDiffMap.ext; intro t
          rw [ContMDiffMap.restrict_apply]; exact hvRaw_zero_of_ge q t.val t.property.le
        rw [hconst]; exact continuous_const
      | true =>
        let χMap : C^∞⟮𝓡∂ 1, U₁; 𝓘(ℝ), ℝ⟯ :=
          ⟨fun t ↦ smoothCutoff (δ / 2) δ (t.val.val.val 0),
           (contDiff_smoothCutoff (δ / 2) δ).contMDiff.comp (hcoord_sm.comp contMDiff_subtypeVal)⟩
        have hτ : Continuous (fun q : I × P ↦
            constContMDiffMap (IM := 𝓡∂ 1) (X := U₁) (q.1 : ℝ)) :=
          continuous_constMap_manifoldWeakWhitney.comp (continuous_subtypeVal.comp continuous_fst)
        have hh_U₁ : Continuous (fun q : I × P ↦ (h q.2).comp toδ₂) :=
          ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
            ((hh_cont.comp continuous_snd).prodMk (continuous_const (y := toδ₂)))
        have h12 : Continuous (fun q : I × P ↦
            (constContMDiffMap (IM := 𝓡∂ 1) (X := U₁) (q.1 : ℝ)).prodMkSpace χMap) :=
          (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 1) U₁).comp
            (hτ.prodMk (continuous_const (y := χMap)))
        have h3 : Continuous (fun q : I × P ↦
            ((constContMDiffMap (IM := 𝓡∂ 1) (X := U₁) (q.1 : ℝ)).prodMkSpace χMap).prodMkSpace
              ((h q.2).comp toδ₂)) :=
          (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 1) U₁).comp
            (h12.prodMk hh_U₁)
        refine ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn isOpen_univ
          (g := fun a : (ℝ × ℝ) × E₂ ↦ (a.1.1 * a.1.2) • a.2)
          (((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).smul
            contDiff_snd).contDiffOn
          h3 (fun _ _ ↦ mem_univ _) fun q t ↦ by
            rw [ContMDiffMap.restrict_apply]
            have htp : t.val.val.val 0 < δ₂ := t.property
            change vRaw q t.val = _
            simp only [vRaw, dite_eq_left htp, ContMDiffMap.prodMkSpace_apply]; rfl
  refine ⟨v, hv_cont, ?_, ?_, hvRaw_zero_of_ge, ?_, ?_, ?_⟩
  · intro q t
    change ‖vRaw q t‖ < r₀
    by_cases ht : t.val.val 0 < δ₂
    · simp only [vRaw, dite_eq_left ht, norm_smul, Real.norm_eq_abs]
      have h1 : 0 ≤ (q.1 : ℝ) * smoothCutoff (δ / 2) δ (t.val.val 0) :=
        mul_nonneg q.1.property.1 (smoothCutoff_nonneg _ _ _)
      have h2 : (q.1 : ℝ) * smoothCutoff (δ / 2) δ (t.val.val 0) ≤ 1 := by
        calc (q.1 : ℝ) * smoothCutoff (δ / 2) δ (t.val.val 0)
            ≤ 1 * 1 := mul_le_mul q.1.property.2 (smoothCutoff_le_one _ _ _)
              (smoothCutoff_nonneg _ _ _) zero_le_one
          _ = 1 := one_mul 1
      rw [abs_of_nonneg h1]
      calc ((q.1 : ℝ) * smoothCutoff (δ / 2) δ (t.val.val 0)) * ‖h q.2 _‖
          ≤ 1 * ‖h q.2 _‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ‖h q.2 _‖ := one_mul _
        _ < r₀ := hh_norm q.2 _
    · simp only [vRaw, dite_eq_right (fun h ↦ absurd h ht), norm_zero]; exact hr₀
  · intro q
    change vRaw q (normalIioOpensZero one_pos) = 0
    have h0 : (normalIioOpensZero one_pos).val.val 0 < δ₂ := by
      simpa [coe_normalIioOpensZero] using hδ₂_pos
    simp only [vRaw, dite_eq_left h0]
    have hmk : mkNormalIioR δ₂ hδ₂_pos ((normalIioOpensZero one_pos).val.val 0) h0 =
        normalIioOpensZero hδ₂_pos :=
      mkNormalIioR_eq_of_coord (by simp [coe_normalIioOpensZero])
    rw [hmk, hh_zero q.2, smul_zero]
  · intro p t
    change vRaw (0, p) t = 0
    by_cases ht : t.val.val 0 < δ₂
    · simp [vRaw, dite_eq_left ht]
    · simp [vRaw, dite_eq_right (fun h ↦ absurd h ht)]
  · intro p t ht
    have ht_δ₂ : t.val.val 0 < δ₂ := by linarith
    have ht_half : t.val.val 0 ≤ δ / 2 := by change t.val.val 0 ≤ δ₂ / 2 / 2; linarith
    change vRaw (1, p) t = _
    simp only [vRaw, dite_eq_left ht_δ₂, smoothCutoff_eq_one hδ_half_lt ht_half]
    change ((1 : ℝ) * 1) • _ = _
    rw [one_mul, one_smul]
  · intro τ p h0 t
    change vRaw (τ, p) t = 0
    by_cases ht : t.val.val 0 < δ₂
    · simp [vRaw, dite_eq_left ht, h0]
    · simp [vRaw, dite_eq_right (fun h ↦ absurd h ht)]

/-- **Step B2 (Horizontal graph straightening).** Given a compact family `G : C(P, ref.FixedEnds)`
whose `cw`-depth along `c(x, ·)` already equals `t` on `[0, δ₁]`, there exist `δ ∈ (0, δ₁]` and a
homotopy `H₂ : C(I × P, ref.FixedEnds)` from `G` into `collarFixedSet ref c δ` that stays strictly
stationary on every parameter `p` with `G p ∈ collarFixedSet ref c (1 / 2)`. -/
theorem stepB2_horizontalStraightening
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    (hcw : ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t))
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_half : δ₁ ≤ 1 / 2)
    (G : C(P, ref.FixedEnds))
    (hG_depth : ∀ p x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ δ₁ →
      ∃ hmem : (G p).val.val (c (x, t)) ∈ cw.opensRange,
        (cw.diffeomorphOpensRange.symm ⟨(G p).val.val (c (x, t)), hmem⟩).2.val.val 0 =
          t.val.val 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1 / 2) (H₂ : C(I × P, ref.FixedEnds)),
      (∀ p, H₂ (0, p) = G p) ∧
      (∀ p, H₂ (1, p) ∈ collarFixedSet ref c δ) ∧
      (∀ τ p, G p ∈ collarFixedSet ref c (1 / 2) → H₂ (τ, p) = G p) := by
  let _ := isManifold_boundary (n := 0) (k := ∞) M
  let _ := isManifold_boundary (n := 2) (k := ∞) N
  obtain ⟨R, hR, W, φ, hW_mem, hφ_zero, hW_disj⟩ := exists_disjoint_boundary_charts ref
  obtain ⟨r₀, hr₀, _, ψ, hψ_sm, hψ_symm_sm, hψ_zero, hψ_out, hψ_ball, hψ_symm_ball, hψ_kill⟩ :=
    exists_universalBumpTranslate hR
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, h, hh_cont, hh_norm, hh_zero, hh_fixed, hh_spec⟩ :=
    exists_horizontal_chart_family ref c cw hcw hr₀ hδ₁_pos hδ₁_half W φ hW_mem hφ_zero G hG_depth
  have hv_all (x : ↥((𝓡∂ 1).boundary M)) :=
    build_horizontal_cutoff_family hδ₂_pos hr₀ (hh_cont x) (hh_norm x) (hh_zero x)
  let v (x : ↥((𝓡∂ 1).boundary M)) := Classical.choose (hv_all x)
  have hv_spec (x : ↥((𝓡∂ 1).boundary M)) := Classical.choose_spec (hv_all x)
  obtain ⟨T, hT_cont, hT_collar, hT_bd, hT_id⟩ := liftHorizontalCollarDiffeomorph cw hR hr₀
    (half_pos hδ₂_pos) (by linarith) W φ hW_disj ψ hψ_sm hψ_symm_sm hψ_zero hψ_out hψ_ball
    hψ_symm_ball v (fun x ↦ (hv_spec x).1) (fun x ↦ (hv_spec x).2.1)
    (fun x ↦ (hv_spec x).2.2.1) (fun x ↦ (hv_spec x).2.2.2.1)
  let H₂Raw (q : I × P) : ref.FixedEnds :=
    conjugateFixedEnds ref (Diffeomorph.refl (𝓡∂ 1) M ∞) (fun _ ↦ rfl) (T q) (hT_bd q) (G q.2)
  have hH₂_cont : Continuous H₂Raw := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hGc : Continuous (fun q : I × P ↦ (G q.2).val.val) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp (G.continuous.comp continuous_snd))
    exact (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hT_cont.prodMk hGc)).congr
      fun q ↦ ContMDiffMap.ext fun y ↦ rfl
  refine ⟨δ₂ / 4, by positivity, by linarith, ⟨H₂Raw, hH₂_cont⟩, ?_, ?_, ?_⟩
  · intro p
    apply Subtype.ext; apply Subtype.ext; apply ContMDiffMap.ext; intro y
    change T (0, p) ((G p).val.val y) = (G p).val.val y
    exact hT_id (0, p) (fun x t ↦ (hv_spec x).2.2.2.2.1 p t) _
  · intro p x t ht
    change T (1, p) ((G p).val.val (c (x, t))) = ref.val (c (x, t))
    have ht_δ₂ : t.val.val 0 < δ₂ := by linarith
    obtain ⟨w, hcw_G, hh_eq⟩ := hh_spec p x t ht_δ₂
    have hv_eq : v x (1, p) t = (φ x w).val :=
      ((hv_spec x).2.2.2.2.2.1 p t ht).trans hh_eq
    rw [hcw_G, hT_collar (1, p) x w t, hcw x t (by linarith)]
    refine congrArg (fun a ↦ cw (a, t)) ?_
    have hkill : ψ ⟨v x (1, p) t, mem_ballOpens2_iff.2 ((hv_spec x).2.1 (1, p) t)⟩ (φ x w).val =
        0 := by
      rw [← hv_eq]
      exact hψ_kill ⟨v x (1, p) t, mem_ballOpens2_iff.2 ((hv_spec x).2.1 (1, p) t)⟩
    have h0_eq : (⟨ψ ⟨v x (1, p) t, mem_ballOpens2_iff.2 ((hv_spec x).2.1 (1, p) t)⟩ (φ x w).val,
        mem_ballOpens2_iff.2 (hψ_ball _ _ (mem_ballOpens2_iff.1 (φ x w).property))⟩ :
        ballOpens2 R) = φ x ⟨⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, hW_mem x⟩ :=
      Subtype.ext (hkill.trans (hφ_zero x (hW_mem x)).symm)
    rw [h0_eq, (φ x).symm_apply_apply]
  · intro τ p hp
    apply Subtype.ext; apply Subtype.ext; apply ContMDiffMap.ext; intro y
    change T (τ, p) ((G p).val.val y) = (G p).val.val y
    exact hT_id (τ, p) (fun x t ↦ (hv_spec x).2.2.2.2.2.2 τ p (hh_fixed p hp x) t) _

end HorizontalStraightening

/-! ### Section 5: Assembly of the weak homotopy equivalence -/

section Assembly

/-- **Compact-family collar deformation.** Every continuous compact family `F : C(P, ref.FixedEnds)`
deforms into `collarFixedSet ref c δ` for some `0 < δ ≤ 1/2`, staying strictly stationary on every
parameter `p` that already lies in `collarFixedSet ref c (1 / 2)`. -/
theorem exists_compactFamily_collarDeformation
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (cw : SmoothCollar 2 ∞ N)
    (hcw : ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t))
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (F : C(P, ref.FixedEnds)) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1 / 2) (H : C(I × P, ref.FixedEnds)),
      (∀ p, H (0, p) = F p) ∧
      (∀ p, H (1, p) ∈ collarFixedSet ref c δ) ∧
      (∀ τ p, F p ∈ collarFixedSet ref c (1 / 2) → H (τ, p) = F p) := by
  classical
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, H₁, hH₁_0, hH₁_depth, hH₁_fix⟩ :=
    stepB1_depthNormalization ref c cw hcw F
  let G : C(P, ref.FixedEnds) :=
    ⟨fun p ↦ H₁ (1, p), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨δ, hδ_pos, hδ_half, H₂, hH₂_0, hH₂_1, hH₂_fix⟩ :=
    stepB2_horizontalStraightening ref c cw hcw hδ₁_pos hδ₁_half G hH₁_depth
  let HRaw (q : I × P) : ref.FixedEnds :=
    if h : (q.1 : ℝ) ≤ 1 / 2 then
      H₁ (⟨2 * (q.1 : ℝ), by constructor <;> linarith [q.1.property.1]⟩, q.2)
    else
      H₂ (⟨2 * (q.1 : ℝ) - 1, by constructor <;> linarith [q.1.property.2]⟩, q.2)
  have hH_cont : Continuous HRaw := by
    let A : Set (I × P) := {q | (q.1 : ℝ) ≤ 1 / 2}
    let B : Set (I × P) := {q | 1 / 2 ≤ (q.1 : ℝ)}
    have hA_closed : IsClosed A :=
      isClosed_le (continuous_subtypeVal.comp continuous_fst) continuous_const
    have hB_closed : IsClosed B :=
      isClosed_le continuous_const (continuous_subtypeVal.comp continuous_fst)
    have hAB : A ∪ B = univ := by
      ext q; simp only [mem_union, mem_univ, iff_true]; exact le_total (q.1 : ℝ) (1 / 2)
    have hcontA : ContinuousOn HRaw A := by
      let fA : A → ref.FixedEnds := fun q ↦
        H₁ (⟨2 * (q.val.1 : ℝ), by
          have hq : (q.val.1 : ℝ) ≤ 1 / 2 := q.property
          constructor <;> linarith [q.val.1.property.1]⟩, q.val.2)
      have hfA : Continuous fA :=
        H₁.continuous.comp (((continuous_const.mul
          (continuous_subtypeVal.comp
            (continuous_fst.comp continuous_subtypeVal))).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtypeVal))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hfA.congr fun q ↦ by
        have hq : (q.val.1 : ℝ) ≤ 1 / 2 := q.property
        change H₁ _ = HRaw q.val
        simp only [HRaw, dite_eq_left hq]
    have hcontB : ContinuousOn HRaw B := by
      let fB : B → ref.FixedEnds := fun q ↦
        H₂ (⟨2 * (q.val.1 : ℝ) - 1, by
          have hq : 1 / 2 ≤ (q.val.1 : ℝ) := q.property
          constructor <;> linarith [q.val.1.property.2]⟩, q.val.2)
      have hfB : Continuous fB :=
        H₂.continuous.comp ((((continuous_const.mul
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).sub
            continuous_const).subtype_mk _).prodMk (continuous_snd.comp continuous_subtypeVal))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hfB.congr fun q ↦ by
        have hq : 1 / 2 ≤ (q.val.1 : ℝ) := q.property
        change H₂ _ = HRaw q.val
        by_cases hle : (q.val.1 : ℝ) ≤ 1 / 2
        · have heq : (q.val.1 : ℝ) = 1 / 2 := le_antisymm hle hq
          simp only [HRaw, dite_eq_left hle]
          have h0 : (⟨2 * (q.val.1 : ℝ) - 1,
              by constructor <;> linarith [q.val.1.property.2]⟩ : I) = 0 :=
            Subtype.ext (by change 2 * _ - 1 = 0; linarith)
          have h1 : (⟨2 * (q.val.1 : ℝ),
              by constructor <;> linarith [q.val.1.property.1]⟩ : I) = 1 :=
            Subtype.ext (by change 2 * _ = 1; linarith)
          rw [h0, h1, hH₂_0]; rfl
        · simp only [HRaw, dite_eq_right (fun h ↦ absurd h hle)]
    rw [← continuousOn_univ, ← hAB]
    exact hcontA.union_of_isClosed hcontB hA_closed hB_closed
  refine ⟨δ, hδ_pos, hδ_half, ⟨HRaw, hH_cont⟩, ?_, ?_, ?_⟩
  · intro p
    change HRaw (0, p) = F p
    have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [HRaw, dite_eq_left h0]
    have heq : (⟨2 * ((0 : I) : ℝ), by norm_num⟩ : I) = 0 := Subtype.ext (by norm_num)
    rw [heq, hH₁_0]
  · intro p
    change HRaw (1, p) ∈ collarFixedSet ref c δ
    have h1 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [HRaw, dite_eq_right (fun h ↦ absurd h h1)]
    have heq : (⟨2 * ((1 : I) : ℝ) - 1, by norm_num⟩ : I) = 1 := Subtype.ext (by norm_num)
    rw [heq]; exact hH₂_1 p
  · intro τ p hp
    change HRaw (τ, p) = F p
    by_cases hle : (τ : ℝ) ≤ 1 / 2
    · simp only [HRaw, dite_eq_left hle]
      exact hH₁_fix _ p hp
    · simp only [HRaw, dite_eq_right (fun h ↦ absurd h hle)]
      have hGp : G p = F p := hH₁_fix 1 p hp
      rw [hH₂_fix _ p (hGp.symm ▸ hp), hGp]

/-- Fixing the closed inner half of a smooth collar of the endpoints of a compact neat curve
induces a weak homotopy equivalence on the space of neat curves with fixed endpoints. -/
theorem isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) :
    (ContinuousMap.subtypeVal (collarFixedSet ref c (1 / 2))).IsWeakHomotopyEquivalence := by
  obtain ⟨cw, hcw⟩ := exists_adaptedTargetCollar ref c
  let i : C(collarFixedSet ref c (1 / 2), ref.FixedEnds) :=
    ContinuousMap.subtypeVal (collarFixedSet ref c (1 / 2))
  refine ⟨fun f ↦ ?_, fun n f₀ ↦ ⟨fun α₀ α₁ hα ↦ ?_, fun α ↦ ?_⟩⟩
  · -- Surjectivity on path components (`exists_joined`).
    obtain ⟨δ, hδ_pos, hδ_half, H, hH0, hH1, _⟩ :=
      exists_compactFamily_collarDeformation ref c cw hcw (ContinuousMap.const Unit f)
    obtain ⟨e, he⟩ := homotopyEquiv_collarFixedSet ref c hδ_pos hδ_half
    let g : collarFixedSet ref c δ := ⟨H (1, ()), hH1 ()⟩
    obtain ⟨a, ha⟩ := e.isWeakHomotopyEquivalence.exists_joined g
    refine ⟨a, ?_⟩
    have hjoin1 : Joined (i a) (H (1, ())) := by
      have hm := ha.map (ContinuousMap.subtypeVal (collarFixedSet ref c δ)).continuous
      simpa [i, g, he a] using hm
    have hjoin2 : Joined f (H (1, ())) :=
      ⟨{ toFun := fun s ↦ H (s, ())
         continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
         source' := hH0 ()
         target' := rfl }⟩
    exact hjoin1.trans hjoin2.symm
  · -- Injectivity on `π_n(B_{1/2}, f₀)`.
    induction α₀ using Quotient.inductionOn with | h γ₀ => ?_
    induction α₁ using Quotient.inductionOn with | h γ₁ => ?_
    have hhom : GenLoop.Homotopic (GenLoop.map i rfl γ₀) (GenLoop.map i rfl γ₁) :=
      Quotient.exact hα
    obtain ⟨K⟩ := hhom
    obtain ⟨δ, hδ_pos, hδ_half, H, _, hH1, hHfix⟩ :=
      exists_compactFamily_collarDeformation ref c cw hcw K.toContinuousMap
    obtain ⟨e, he⟩ := homotopyEquiv_collarFixedSet ref c hδ_pos hδ_half
    let K₁ : C(I × I^(Fin n), collarFixedSet ref c δ) :=
      ⟨fun q ↦ ⟨H (1, q), hH1 q⟩,
       (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    have hhomδ : GenLoop.Homotopic (GenLoop.map e.toFun rfl γ₀) (GenLoop.map e.toFun rfl γ₁) := by
      refine GenLoop.homotopic_of_continuousMap K₁ (fun z ↦ Subtype.ext ?_) (fun z ↦ Subtype.ext ?_)
        (fun t z hz ↦ Subtype.ext ?_)
      · rw [GenLoop.map_apply]
        change H (1, (0, z)) = (e.toFun (γ₀ z)).val
        rw [he (γ₀ z)]
        have hK0 : K (0, z) = (γ₀ z).val := (K.map_zero_left z).trans (GenLoop.map_apply i rfl γ₀ z)
        exact (hHfix 1 (0, z) (by change K (0, z) ∈ _; rw [hK0]; exact (γ₀ z).property)).trans hK0
      · rw [GenLoop.map_apply]
        change H (1, (1, z)) = (e.toFun (γ₁ z)).val
        rw [he (γ₁ z)]
        have hK1 : K (1, z) = (γ₁ z).val := (K.map_one_left z).trans (GenLoop.map_apply i rfl γ₁ z)
        exact (hHfix 1 (1, z) (by change K (1, z) ∈ _; rw [hK1]; exact (γ₁ z).property)).trans hK1
      · change H (1, (t, z)) = (e.toFun f₀).val
        rw [he f₀]
        have hKb : K (t, z) = f₀.val :=
          (K.prop' t z hz).trans (GenLoop.boundary (GenLoop.map i rfl γ₀) z hz)
        exact (hHfix 1 (t, z) (by change K (t, z) ∈ _; rw [hKb]; exact f₀.property)).trans hKb
    have hmap_eq : HomotopyGroup.map e.toFun rfl ⟦γ₀⟧ = HomotopyGroup.map e.toFun rfl ⟦γ₁⟧ :=
      Quotient.sound hhomδ
    exact (e.isWeakHomotopyEquivalence.bijective n f₀).1 hmap_eq
  · -- Surjectivity on `π_n(B_{1/2}, f₀)`.
    induction α using Quotient.inductionOn with | h γ => ?_
    obtain ⟨δ, hδ_pos, hδ_half, H, hH0, hH1, hHfix⟩ :=
      exists_compactFamily_collarDeformation ref c cw hcw γ.val
    obtain ⟨e, he⟩ := homotopyEquiv_collarFixedSet ref c hδ_pos hδ_half
    let j : C(collarFixedSet ref c δ, ref.FixedEnds) :=
      ContinuousMap.subtypeVal (collarFixedSet ref c δ)
    let γ₁ : Ω^ (Fin n) (collarFixedSet ref c δ) (e.toFun f₀) :=
      ⟨⟨fun z ↦ ⟨H (1, z), hH1 z⟩,
        (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
       fun z hz ↦ Subtype.ext (by
         change H (1, z) = (e.toFun f₀).val
         rw [he f₀]
         have hγb : γ z = f₀.val := GenLoop.boundary γ z hz
         exact (hHfix 1 z (by change γ z ∈ _; rw [hγb]; exact f₀.property)).trans hγb)⟩
    obtain ⟨β, hβ⟩ := (e.isWeakHomotopyEquivalence.bijective n f₀).2 ⟦γ₁⟧
    refine ⟨β, ?_⟩
    have h1 : HomotopyGroup.map i rfl β =
        HomotopyGroup.map j (he f₀) (HomotopyGroup.map e.toFun rfl β) := by
      induction β using Quotient.inductionOn with | h p => ?_
      change ⟦GenLoop.map i rfl p⟧ = ⟦GenLoop.map j (he f₀) (GenLoop.map e.toFun rfl p)⟧
      congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro z
      change (GenLoop.map i rfl p) z = (GenLoop.map j (he f₀) (GenLoop.map e.toFun rfl p)) z
      exact (GenLoop.map_apply i rfl p z).trans
        ((he (p z)).symm.trans
          ((congrArg j (GenLoop.map_apply e.toFun rfl p z).symm).trans
            (GenLoop.map_apply j (he f₀) (GenLoop.map e.toFun rfl p) z).symm))
    rw [h1, hβ]
    change ⟦GenLoop.map j (he f₀) γ₁⟧ = ⟦γ⟧
    refine (Quotient.sound ?_).symm
    exact GenLoop.homotopic_of_continuousMap H hH0
      (fun z ↦ (GenLoop.map_apply j (he f₀) γ₁ z).symm)
      fun t z hz ↦ by
        have hγb : γ z = f₀.val := GenLoop.boundary γ z hz
        exact (hHfix t z (by change γ z ∈ _; rw [hγb]; exact f₀.property)).trans hγb

end Assembly

end ExoticS4.CurveCollar

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.InscribedPolygon
public import TauCeti.KnotTheory.SmoothLink.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Topology.Homotopy.Isotopy.StraightenGraph

/-!
# Inscribed-polygon isotopies supported near the original curve

We retain the support estimate in TauCeti's arc-straightening proof of tameness.
This permits simultaneous straightening of link components in disjoint prescribed
neighbourhoods (F l.582–586, 1189–1195). These are topological ambient isotopies;
transport of a smooth normal germ is a separate construction.

The local separation argument is adapted from
`TauCeti/Geometry/Polygon/Inscribed.lean`, with its MIT license retained above.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SupportedInscribed

open Filter Function Set Topology Polygon
open scoped ContDiff Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {T : ℝ}

private theorem notMem_straightenRegion {n j k : ℕ} (hj : j < n) (hk : k < n) (hjk : j ≠ k)
    (hT : 0 < T) (hper : Periodic γ T) {h δ η : ℝ} {K : NNReal} (hh : 0 < h) (hnh : n * h = T)
    (hhδ : h ≤ δ) (hKη : 8 * (K * h) ≤ η) (hK : LipschitzOnWith K γ (Icc 0 T))
    (hsep : ∀ a ∈ Icc 0 T, ∀ d ∈ Icc δ (T - δ), η ≤ dist (γ (a + d)) (γ a))
    {φ : StrongDual ℝ E}
    (hφ : StrictMonoOn (fun t ↦ φ (γ t)) (Icc (k * h - 2 * δ) (k * h + 2 * δ))) {x : E}
    (hx : x ∈ γ '' Icc (j * h) (j * h + h) ∪ segment ℝ (γ (j * h)) (γ (j * h + h))) :
    ¬ (φ (γ (k * h)) < φ x ∧ φ x < φ (γ (k * h + h)) ∧ ‖x - γ (k * h)‖ < 7 * (K * h)) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hK0 : 0 ≤ (K : ℝ) * h := mul_nonneg K.property hh.le
  have hjT : j * h + h ≤ T := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    nlinarith
  have hkT : k * h + h ≤ T := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    nlinarith
  -- Shift the parameters `[j h, j h + h]` of the piece by a period into
  -- `[k h - 2 δ, k h - 2 δ + T)`.
  set m : ℤ := -toIcoDiv hT (k * h - 2 * δ) (j * h) with hm
  set c := j * h + m * (n * h) with hc
  have hc_mem : c ∈ Ico (k * h - 2 * δ) (k * h - 2 * δ + T) := by
    have heq : toIcoMod hT (k * h - 2 * δ) (j * h) = c := by
      rw [toIcoMod, zsmul_eq_mul, hc, hnh, hm, Int.cast_neg]
      ring
    exact heq ▸ toIcoMod_mem_Ico hT (k * h - 2 * δ) (j * h)
  have hshift (s : ℝ) : γ (s + m * (n * h)) = γ s := by rw [hnh]; exact (hper.int_mul m) s
  have hx' : x ∈ γ '' Icc c (c + h) ∪ segment ℝ (γ c) (γ (c + h)) := by
    rcases hx with ⟨s, hs, rfl⟩ | hx
    · exact Or.inl ⟨s + m * (n * h), ⟨by linarith [hs.1], by linarith [hs.2]⟩, hshift s⟩
    · right
      rwa [hc, hshift, add_right_comm, hshift]
  rcases le_or_gt c (k * h + δ) with hnear | hfar
  · -- The piece lies in the window, entirely on one side of the arc being straightened.
    -- Distinct steps `j ≠ k < n` stay distinct modulo `n`, so the shifted parameter interval
    -- `[c, c + h]` and `[k h, k h + h]` overlap at most at an endpoint.
    exact hφ.monotoneOn.notMem_between_of_le_or_le ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith) (Icc_subset_Icc hc_mem.1 (by linarith))
      (TauCeti.add_mul_add_h_le_or_le_of_ne hj hk hjk hh m) hx' ⟨h₁, h₂⟩
  · -- The piece is far from the arc being straightened.
    have hfar' : ∀ s ∈ Icc c (c + h), η ≤ ‖γ s - γ (k * h)‖ := fun s hs ↦ by
      have := hsep (k * h) ⟨by positivity, by linarith⟩ (s - k * h)
        ⟨by linarith [hs.1], by linarith [hs.2, hc_mem.2]⟩
      rwa [add_sub_cancel, dist_eq_norm] at this
    rcases hx' with ⟨s, hs, rfl⟩ | hx'
    · linarith [hfar' s hs]
    · have hxc : ‖x - γ c‖ ≤ K * h := by
        have h1 := segment_subset_closedBall_left (γ c) (γ (c + h)) hx'
        rw [Metric.mem_closedBall, dist_eq_norm, dist_comm, dist_eq_norm, hc, hshift,
          add_right_comm, hshift] at h1
        have h2 := hK.dist_le_mul (j * h + h) ⟨by positivity, hjT⟩ (j * h)
          ⟨by positivity, by linarith⟩
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg hh.le] at h2
        rw [hc, hshift]
        linarith
      have := hfar' c (left_mem_Icc.2 (by linarith))
      have := norm_sub_le_norm_sub_add_norm_sub (γ c) x (γ (k * h))
      rw [norm_sub_rev (γ c) x] at this
      linarith


private theorem exists_ambientIsotopy_final_image_step {n k : ℕ} (hk : k < n) (hT : 0 < T)
    (hγ : Continuous γ) (hper : Periodic γ T) {h δ η : ℝ} {K : NNReal} (hh : 0 < h)
    (hnh : n * h = T) (hhδ : h ≤ δ) (hδT : 2 * δ ≤ T) (hKη : 8 * (K * h) ≤ η)
    (hmono : ∀ a ∈ Icc (-T) T, ∃ φ : StrongDual ℝ E,
      StrictMonoOn (fun t ↦ φ (γ t)) (Icc a (a + 4 * δ)))
    (hK : LipschitzOnWith K γ (Icc 0 T))
    (hsep : ∀ a ∈ Icc 0 T, ∀ d ∈ Icc δ (T - δ), η ≤ dist (γ (a + d)) (γ a))
    {U : Set E} (hU : ∀ a ∈ Icc 0 T, Metric.ball (γ a) (7 * (K * h)) ⊆ U) :
    ∃ Ψ : TauCeti.AmbientIsotopy E,
      Ψ.final '' {x | ∃ j < n, (j < k ∧ x ∈ segment ℝ (γ (j * h)) (γ (j * h + h))) ∨
        (k ≤ j ∧ x ∈ γ '' Icc (j * h) (j * h + h))} =
      {x | ∃ j < n, (j < k + 1 ∧ x ∈ segment ℝ (γ (j * h)) (γ (j * h + h))) ∨
        (k + 1 ≤ j ∧ x ∈ γ '' Icc (j * h) (j * h + h))} ∧
      ∀ t x, x ∉ U → Ψ.toContinuousMap (t, x) = x := by
  have hkT : k * h + h ≤ T := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    nlinarith
  have hk0 : 0 ≤ k * h := by positivity
  obtain ⟨φ, hφ⟩ := hmono (k * h - 2 * δ) ⟨by linarith, by linarith⟩
  have hφ' : StrictMonoOn (fun t ↦ φ (γ t)) (Icc (k * h - 2 * δ) (k * h + 2 * δ)) :=
    hφ.mono (Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨Ψ, himg, hsupp⟩ := TauCeti.AmbientIsotopy.exists_final_image_eq_segment
    (by linarith : k * h < k * h + h) hγ.continuousOn
    (hφ'.mono (Icc_subset_Icc (by linarith) (by linarith))) (D := K * h) fun s hs ↦ by
      have := hK.dist_le_mul s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (k * h) ⟨hk0, by linarith⟩
      rw [dist_eq_norm, dist_eq_norm, Real.norm_of_nonneg (by linarith [hs.1])] at this
      exact this.trans (by gcongr; linarith [hs.2])
  have hfix (j : ℕ) (hj : j < n) (hjk : j ≠ k) (x : E)
      (hx : x ∈ γ '' Icc (j * h) (j * h + h) ∪ segment ℝ (γ (j * h)) (γ (j * h + h))) :
      Ψ.final x = x := by
    by_contra hne
    exact notMem_straightenRegion hj hk hjk hT hper hh hnh hhδ hKη hK hsep hφ' hx
      (hsupp 1 x (by rwa [← TauCeti.AmbientIsotopy.final_apply]))
  have hfixU (t : unitInterval) (x : E) (hx : x ∉ U) :
      Ψ.toContinuousMap (t, x) = x := by
    exact Classical.byContradiction fun hne => hx (hU (k * h) ⟨hk0, by linarith⟩
      (by simpa only [Metric.mem_ball, dist_eq_norm] using (hsupp t x hne).2.2))
  refine ⟨Ψ, ?_, hfixU⟩
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨j, hj, hx⟩, rfl⟩
    rcases eq_or_ne j k with rfl | hjk
    · rcases hx with ⟨hjj, -⟩ | ⟨-, hx⟩
      · exact absurd hjj (lt_irrefl j)
      · exact ⟨j, hj, Or.inl ⟨j.lt_succ_self, himg ▸ mem_image_of_mem _ hx⟩⟩
    · rcases hx with ⟨hjk', hx⟩ | ⟨hjk', hx⟩
      · rw [hfix j hj hjk x (Or.inr hx)]
        exact ⟨j, hj, Or.inl ⟨by omega, hx⟩⟩
      · rw [hfix j hj hjk x (Or.inl hx)]
        exact ⟨j, hj, Or.inr ⟨by omega, hx⟩⟩
  · rintro ⟨j, hj, hy⟩
    rcases eq_or_ne j k with rfl | hjk
    · rcases hy with ⟨-, hy⟩ | ⟨hjj, -⟩
      · rw [← himg] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, ⟨j, hj, Or.inr ⟨le_rfl, hx⟩⟩, rfl⟩
      · omega
    · rcases hy with ⟨hjk', hy⟩ | ⟨hjk', hy⟩
      · exact ⟨y, ⟨j, hj, Or.inl ⟨by omega, hy⟩⟩, hfix j hj hjk y (Or.inr hy)⟩
      · exact ⟨y, ⟨j, hj, Or.inr ⟨by omega, hy⟩⟩, hfix j hj hjk y (Or.inl hy)⟩


private theorem exists_ambientIsotopy_image_inscribed_of_mesh {n : ℕ} (hn : 0 < n) (hT : 0 < T)
    (hγ : Continuous γ) (hper : Periodic γ T) {δ η : ℝ} {K : NNReal} (hhδ : T / n ≤ δ)
    (hδT : 2 * δ ≤ T) (hKη : 8 * (K * (T / n)) ≤ η)
    (hmono : ∀ a ∈ Icc (-T) T, ∃ φ : StrongDual ℝ E,
      StrictMonoOn (fun t ↦ φ (γ t)) (Icc a (a + 4 * δ)))
    (hK : LipschitzOnWith K γ (Icc 0 T))
    (hsep : ∀ a ∈ Icc 0 T, ∀ d ∈ Icc δ (T - δ), η ≤ dist (γ (a + d)) (γ a))
    {U : Set E} (hU : ∀ a ∈ Icc 0 T, Metric.ball (γ a) (7 * (K * (T / n))) ⊆ U) :
    ∃ Φ : TauCeti.AmbientIsotopy E, Φ.final '' range γ = (inscribed γ T n).boundary ℝ ∧
      ∀ t x, x ∉ U → Φ.toContinuousMap (t, x) = x := by
  set h := T / n with hh_def
  have hh : 0 < h := by positivity
  have hnh : n * h = T := by rw [hh_def]; field_simp
  -- After straightening the arcs over the first `k` steps, the curve consists of the chords over
  -- these steps and of the arcs over the remaining ones.
  let C (k : ℕ) : Set E := {x | ∃ j < n, (j < k ∧ x ∈ segment ℝ (γ (j * h)) (γ (j * h + h))) ∨
    (k ≤ j ∧ x ∈ γ '' Icc (j * h) (j * h + h))}
  have hC0 : range γ = C 0 := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      have hs := toIcoMod_mem_Ico hT 0 t
      rw [zero_add] at hs
      have hγs : γ (toIcoMod hT 0 t) = γ t := by
        rw [toIcoMod]; exact hper.sub_zsmul_eq _
      set s := toIcoMod hT 0 t
      have hs₀ : 0 ≤ s / h := div_nonneg hs.1 hh.le
      refine ⟨⌊s / h⌋₊, (Nat.floor_lt hs₀).2 ?_, Or.inr ⟨Nat.zero_le _, s, ⟨?_, ?_⟩, hγs⟩⟩
      · rw [div_lt_iff₀ hh, hnh]; exact hs.2
      · exact (le_div_iff₀ hh).1 (Nat.floor_le hs₀)
      · have := Nat.lt_floor_add_one (s / h)
        rw [div_lt_iff₀ hh] at this
        linarith
    · rintro ⟨j, -, ⟨hj, -⟩ | ⟨-, s, -, rfl⟩⟩
      · exact absurd hj (Nat.not_lt_zero j)
      · exact mem_range_self s
  have hCn : C n = (inscribed γ T n).boundary ℝ := by
    ext x
    simp only [C, boundary, mem_iUnion, edgeSet_inscribed hper, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, ⟨-, hx⟩ | ⟨hj', -⟩⟩
      · exact ⟨⟨j, hj⟩, by rwa [add_mul, one_mul]⟩
      · omega
    · rintro ⟨i, hx⟩
      exact ⟨i, i.isLt, Or.inl ⟨i.isLt, by rwa [add_mul, one_mul] at hx⟩⟩
  -- Straightening the arc over the step `k` carries `C k` onto `C (k + 1)`.
  have step (k : ℕ) (hk : k < n) : ∃ Ψ : TauCeti.AmbientIsotopy E, Ψ.final '' C k = C (k + 1) ∧
      ∀ t x, x ∉ U → Ψ.toContinuousMap (t, x) = x :=
    exists_ambientIsotopy_final_image_step hk hT hγ hper hh hnh hhδ hδT hKη hmono hK hsep hU
  -- Compose the straightenings of the arcs over all `n` steps.
  have hstage (k : ℕ) (hk : k ≤ n) : ∃ Φ : TauCeti.AmbientIsotopy E, Φ.final '' range γ = C k ∧
      ∀ t x, x ∉ U → Φ.toContinuousMap (t, x) = x := by
    induction k with
    | zero => exact ⟨TauCeti.AmbientIsotopy.refl E, by simpa using hC0,
        fun t x _ => TauCeti.AmbientIsotopy.refl_apply (t, x)⟩
    | succ k ih =>
      obtain ⟨Φ, hΦ, hΦfix⟩ := ih (by omega)
      obtain ⟨Ψ, hΨ, hΨfix⟩ := step k (by omega)
      refine ⟨Φ.trans Ψ, ?_, ?_⟩
      · rw [← hΨ, ← hΦ, image_image]
        simp
      · exact fun t x hx => (TauCeti.AmbientIsotopy.trans_apply Φ Ψ (t, x)).trans
          ((congrArg (fun y => Ψ.toContinuousMap (t, y)) (hΦfix t x hx)).trans
            (hΨfix t x hx))
  obtain ⟨Φ, hΦ, hΦfix⟩ := hstage n le_rfl
  exact ⟨Φ, hΦ.trans hCn, hΦfix⟩


/-- A fine inscribed polygon is ambient isotopic to the original curve by an
isotopy fixing the complement of any prescribed open neighbourhood at every time.
F l.582–586, 1189–1195. This is the relative topological tameness assertion,
without a smooth normal-framing assertion. -/
theorem eventually_exists_in_open (hT : 0 < T) (hγ : ContDiff ℝ 1 γ)
    (hper : Periodic γ T) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s = t + k * T)
    (hderiv : ∀ t, deriv γ t ≠ 0)
    {U : Set E} (hU : IsOpen U) (hsub : range γ ⊆ U) :
    ∀ᶠ n in atTop, ∃ Φ : TauCeti.AmbientIsotopy E,
      Φ.final '' range γ = (inscribed γ T n).boundary ℝ ∧
      ∀ t x, x ∉ U → Φ.toContinuousMap (t, x) = x := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.image hγ.continuous).exists_thickening_subset_open
    hU ((image_subset_range γ (Icc 0 T)).trans hsub)
  obtain ⟨δ₀, hδ₀, hmono⟩ := hγ.exists_strictMonoOn_dual_comp hderiv (-T) T
  set δ := min (δ₀ / 4) (T / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨K, hK⟩ := (hγ.contDiffOn (s := Icc 0 T)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 T) isCompact_Icc
  obtain ⟨η, hη, hsep⟩ := TauCeti.exists_pos_le_dist_apply_add hγ.continuous hinj
    (isCompact_Icc (a := 0) (b := T)) hδ
  have hc : 0 < min (min δ (η / (8 * K + 1))) (ε / (7 * K + 1)) :=
    lt_min (lt_min hδ (by positivity)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hc)] with n hn hTn
  have h₁ : T / n < η / (8 * K + 1) := (hTn.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h₁
  have h₂ : 0 ≤ T / n := by positivity
  refine exists_ambientIsotopy_image_inscribed_of_mesh hn hT hγ.continuous hper
    ((hTn.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).le
    (by linarith [min_le_right (δ₀ / 4) (T / 2)])
    (by nlinarith) (fun a ha ↦ (hmono a ha).imp fun φ hφ ↦ hφ.mono
      (Icc_subset_Icc le_rfl (by linarith [min_le_left (δ₀ / 4) (T / 2)]))) hK hsep ?_
  intro a ha
  exact (Metric.ball_subset_ball (show 7 * (K * (T / n)) ≤ ε from by
    nlinarith [(lt_div_iff₀ (show 0 < 7 * (K : ℝ) + 1 by positivity)).mp
      (hTn.trans_le (min_le_right _ _))])).trans
    ((Metric.ball_subset_thickening (mem_image_of_mem γ ha) ε).trans hεU)

/-- The supported tameness theorem for a smooth embedded circle, with the
original circle's image as source. F l.582–586, 1189–1195. -/
theorem eventually_exists_circle_in_open
    (K : TauCeti.SmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ Circle E)
    {U : Set E} (hU : IsOpen U) (hsub : range K ⊆ U) :
    ∀ᶠ n in atTop, ∃ Φ : TauCeti.AmbientIsotopy E,
      Φ.final '' range K = (inscribed (K ∘ Circle.exp) (2 * Real.pi) n).boundary ℝ ∧
      ∀ t x, x ∉ U → Φ.toContinuousMap (t, x) = x := by
  have hloop : ContDiff ℝ 1 (K ∘ Circle.exp) :=
    (contMDiff_iff_contDiff.mp (K.contMDiff.comp contMDiff_circleExp)).of_le (by simp)
  have hper : Periodic (K ∘ Circle.exp) (2 * Real.pi) :=
    fun t => congrArg K (Circle.periodic_exp t)
  have hinj : ∀ s t, (K ∘ Circle.exp) s = (K ∘ Circle.exp) t →
      ∃ k : ℤ, s = t + k * (2 * Real.pi) :=
    fun s t h => Circle.exp_eq_exp.mp (K.isEmbedding.injective h)
  have hderiv : ∀ t, deriv (K ∘ Circle.exp) t ≠ 0 := fun _ =>
    (TauCeti.deriv_comp_circleExp_ne_zero_and_range_mfderiv
      (K.isImmersion.mfderiv_injective (by simp) _)).1
  simpa only [Circle.exp_surjective.range_comp] using
    eventually_exists_in_open Real.two_pi_pos hloop hper hinj hderiv hU
      ((range_comp_subset_range Circle.exp K).trans hsub)

end ExoticS4.Movie.SupportedInscribed

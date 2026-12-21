/- Reidemeister II and III incidences with the stationary exterior (MWW (3.1)). -/
module

public import ExoticS4.Lib.Movie.SphericalMeridianExteriorCrossings
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.Morse.LocalNormalForm
import TauCeti.Analysis.Calculus.Morse.OneDimensional

/-!
# Local incidences with the stationary exterior

In coordinates given by the inverse of the central strand's projection,
the moving arc is a line at constant time. A quadratic critical time on
one exterior arc gives the Reidemeister II incidence equation. A transverse exterior crossing
gives the Reidemeister III exchange of the two moving-strand crossings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalMeridianChart.MeridianSweep

open Filter Function Set TauCeti PolePlacement
open scoped ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {L : FramedLink} {p : LinkPole L} {x : p.support}
  {C : SphericalMeridianChart p x} (A : C.MeridianSweep)
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- At a nondegenerate critical point of the crossing time along a
stationary exterior arc, the intersection with the moving arc has
quadratic time in the localized Morse coordinate. The positive
coefficient gives creation and the negative coefficient cancellation.
The same equation applies to the reversed back transfer
(MWW (3.1), l.433–437). -/
theorem exterior_reidemeisterTwo_incidence
    (he : ∀ q ∈ e.source, e q = A.shearedProjection q.1 q.2)
    {γ : ℝ → ℝ × ℝ} {v₀ : ℝ} (hγ : ContDiffAt ℝ ∞ γ v₀)
    (hmem : γ v₀ ∈ e.target) (hs : ContDiffAt ℝ ∞ e.symm (γ v₀))
    (hcrit : deriv (fun v => (e.symm (γ v)).1) v₀ = 0)
    (hfold : iteratedDeriv 2 (fun v => (e.symm (γ v)).1) v₀ ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph ℝ ℝ, v₀ ∈ ψ.source ∧ ψ v₀ = 0 ∧
      ContDiffOn ℝ 1 ψ ψ.source ∧ ContDiffOn ℝ 1 ψ.symm ψ.target ∧
      ∃ a : ℝ, a = (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun v => (e.symm (γ v)).1) v₀ ∧
        ∀ v ∈ ψ.source, ∀ q ∈ e.source,
          (A.shearedProjection q.1 q.2 = γ v ↔
            q = ((e.symm (γ v₀)).1 + a * (ψ v) ^ 2, (e.symm (γ v)).2)) ∧
          (A.shearedProjection (1 - q.1) q.2 = γ v ↔
            q = ((e.symm (γ v₀)).1 + a * (ψ v) ^ 2, (e.symm (γ v)).2)) := by
  let τ := fun v => (e.symm (γ v)).1
  have hτ : ContDiffAt ℝ ∞ τ v₀ := (hs.comp v₀ hγ).fst
  have hnondeg : IsNondegenerateCriticalPoint τ v₀ :=
    (isNondegenerateCriticalPoint_real_iff (hτ.of_le (by simp))).mpr ⟨hcrit, hfold⟩
  have h₃ : (3 : ℕ∞ω) ≤ ∞ := by norm_num
  obtain ⟨U, hU, hUdiff⟩ := hτ.contDiffOn h₃ (by norm_num)
  let V := U ∩ γ ⁻¹' e.target
  have hV : V ∈ 𝓝 v₀ :=
    inter_mem hU (hγ.continuousAt (e.open_target.mem_nhds hmem))
  have hVdiff : ContDiffOn ℝ ((1 : ℕ∞) + 2 : ℕ∞) τ V := hUdiff.mono inter_subset_left
  obtain ⟨ψ, hψV, hψ, hψ0, hψsmooth, hψinv, hψeq⟩ :=
    hnondeg.exists_morse_chart_of_contDiffOn hV hVdiff (by norm_num)
  refine ⟨ψ, hψ, hψ0, hψsmooth, hψinv, _, rfl, ?_⟩
  intro v hv q hq
  have hVv := hψV hv
  have htgt : γ v ∈ e.target := hVv.2
  have hquad := hψeq v hv
  rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hquad
  have heq : (e.symm (γ v)).1 = (e.symm (γ v₀)).1 +
      (2 : ℝ)⁻¹ * iteratedDeriv 2 τ v₀ * (ψ v) ^ 2 := by
    dsimp only [τ] at *
    linear_combination hquad
  have hfront : A.shearedProjection q.1 q.2 = γ v ↔
      q = ((e.symm (γ v₀)).1 + (2 : ℝ)⁻¹ * iteratedDeriv 2 τ v₀ * (ψ v) ^ 2,
        (e.symm (γ v)).2) := by
    rw [← he q hq, ← heq, Prod.eta]
    exact ⟨fun h => (e.left_inv hq).symm.trans (congrArg e.symm h),
      fun h => (congrArg e h).trans (e.right_inv htgt)⟩
  refine ⟨hfront, ?_⟩
  rw [A.shearedProjection_reflect]
  exact hfront

private theorem exterior_arc_as_graph {t u v : ℝ} {γ : ℝ → ℝ × ℝ} {a : ℝ × ℝ}
    (hmem : (t, u) ∈ e.source) (hγ₀ : γ v = e (t, u))
    (hγ : ContinuousAt γ v) (hc : ContDiffAt ℝ ∞ (e.symm ∘ γ) v)
    (hA : HasDerivAt (e.symm ∘ γ) a v) (ha : a.1 ≠ 0) :
    ∃ m η : ℝ → ℝ, m t = u ∧ η t = v ∧ ContinuousAt η t ∧ HasDerivAt m (a.2 / a.1) t ∧
      ∀ᶠ s in 𝓝 t, (s, m s) ∈ e.source ∧ e (s, m s) = γ (η s) := by
  let τ := Prod.fst ∘ e.symm ∘ γ
  let j := Prod.snd ∘ e.symm ∘ γ
  have hcenter : e.symm (γ v) = (t, u) := hγ₀ ▸ e.left_inv hmem
  have hτ₀ : τ v = t := congrArg Prod.fst hcenter
  have hj₀ : j v = u := congrArg Prod.snd hcenter
  have hτd : HasDerivAt τ a.1 v :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v hA
  have hjd : HasDerivAt j a.2 v :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v hA
  have hτ : HasStrictDerivAt τ a.1 v :=
    hc.fst.hasStrictDerivAt_deriv (by simp) |>.congr_deriv hτd.deriv
  let η := hτ.localInverse τ a.1 v ha
  have hηt : η t = v := by simpa only [← hτ₀] using (hτ.eventually_left_inverse ha).self_of_nhds
  have hηd : HasDerivAt η a.1⁻¹ t := hτ₀ ▸ (hτ.to_localInverse ha).hasDerivAt
  let m := j ∘ η
  have hm : HasDerivAt m (a.2 / a.1) t :=
    by simpa only [m, div_eq_mul_inv] using
      (hηt.symm ▸ hjd : HasDerivAt j a.2 (η t)).comp t hηd
  have hr : ∀ᶠ s in 𝓝 t, τ (η s) = s := hτ₀ ▸ hτ.eventually_right_inverse ha
  have htgt : ∀ᶠ s in 𝓝 t, γ (η s) ∈ e.target :=
    (hγ.comp_of_eq hηd.continuousAt hηt).eventually
      (e.open_target.mem_nhds (by
        change γ (η t) ∈ e.target
        rw [hηt, hγ₀]
        exact e.map_source hmem))
  refine ⟨m, η, (congrArg j hηt).trans hj₀, hηt, hηd.continuousAt, hm, ?_⟩
  filter_upwards [hr, htgt] with s hs htarget
  have hs' : e.symm (γ (η s)) = (s, m s) := Prod.ext hs rfl
  exact ⟨hs' ▸ e.map_target htarget, hs' ▸ e.right_inv htarget⟩

/-- A pair of exterior branches at a transverse crossing, both transverse
to the moving strand, gives two intersections that exchange order as
the moving strand passes the exterior crossing. The tangent test uses
the slopes in the time and material coordinates. The two intersections
are the same in the front and reversed back projections
(MWW (3.1), l.433–437). -/
theorem exterior_reidemeisterThree_exchange
    (he : ∀ q ∈ e.source, e q = A.shearedProjection q.1 q.2)
    {t u v w : ℝ} {γ δ : ℝ → ℝ × ℝ} {a b : ℝ × ℝ}
    (hmem : (t, u) ∈ e.source) (hγ₀ : γ v = e (t, u)) (hδ₀ : δ w = e (t, u))
    (hγ : ContDiffAt ℝ ∞ γ v) (hδ : ContDiffAt ℝ ∞ δ w)
    (hc : ContDiffAt ℝ ∞ e.symm (e (t, u)))
    (hA : HasDerivAt (e.symm ∘ γ) a v) (hB : HasDerivAt (e.symm ∘ δ) b w)
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hab : a.2 / a.1 < b.2 / b.1) :
    ∃ f g η ξ : ℝ → ℝ, f t = u ∧ g t = u ∧ η t = v ∧ ξ t = w ∧
      ContinuousAt η t ∧ ContinuousAt ξ t ∧
      (∀ᶠ s in 𝓝 t,
        A.shearedProjection s (f s) = γ (η s) ∧ A.shearedProjection s (g s) = δ (ξ s) ∧
        A.shearedProjection (1 - s) (f s) = γ (η s) ∧
        A.shearedProjection (1 - s) (g s) = δ (ξ s)) ∧
      (∀ᶠ s in 𝓝[≠] t, (f s < g s ↔ t < s) ∧ (g s < f s ↔ s < t) ∧
        A.shearedProjection s (f s) ≠ A.shearedProjection s (g s) ∧
        A.shearedProjection s (f s) ≠ e (t, u) ∧
        A.shearedProjection s (g s) ≠ e (t, u)) := by
  obtain ⟨f, η, hf₀, hη, hηCont, hf, hfg⟩ := exterior_arc_as_graph hmem hγ₀ hγ.continuousAt
    ((hγ₀.symm ▸ hc : ContDiffAt ℝ ∞ e.symm (γ v)).comp v hγ) hA ha
  obtain ⟨g, ξ, hg₀, hξ, hξCont, hg, hgg⟩ := exterior_arc_as_graph hmem hδ₀ hδ.continuousAt
    ((hδ₀.symm ▸ hc : ContDiffAt ℝ ∞ e.symm (δ w)).comp w hδ) hB hb
  refine ⟨f, g, η, ξ, hf₀, hg₀, hη, hξ, hηCont, hξCont, ?_, ?_⟩
  · filter_upwards [hfg, hgg] with s ⟨hfs, hv'⟩ ⟨hgs, hw'⟩
    rw [he _ hfs] at hv'
    rw [he _ hgs] at hw'
    exact ⟨hv', hw', (A.shearedProjection_reflect s (f s)).trans hv',
      (A.shearedProjection_reflect s (g s)).trans hw'⟩
  · have hpos := (hg.sub hf).tendsto_slope.eventually (lt_mem_nhds (sub_pos.mpr hab))
    filter_upwards [hpos, self_mem_nhdsWithin, hfg.filter_mono nhdsWithin_le_nhds,
      hgg.filter_mono nhdsWithin_le_nhds] with s hs hne hfS hgS
    have hfs := hfS.1
    have hgs := hgS.1
    have hf_ne : A.shearedProjection s (f s) ≠ e (t, u) := by
      rw [← he _ hfs]
      exact fun h => hne (congrArg Prod.fst (e.injOn hfs hmem h))
    have hg_ne : A.shearedProjection s (g s) ≠ e (t, u) := by
      rw [← he _ hgs]
      exact fun h => hne (congrArg Prod.fst (e.injOn hgs hmem h))
    have hfg_ne (h : f s ≠ g s) : A.shearedProjection s (f s) ≠
        A.shearedProjection s (g s) := by
      rw [← he _ hfs, ← he _ hgs]
      exact fun heq => h (congrArg Prod.snd (e.injOn hfs hgs heq))
    change 0 < slope (fun r => g r - f r) t s at hs
    rw [slope_def_field, show g t - f t = 0 by rw [hg₀, hf₀, sub_self], sub_zero] at hs
    rcases lt_or_gt_of_ne (show s ≠ t from hne) with hlt | hgt
    · have hd := ((div_pos_iff.mp hs).resolve_left
        (fun hd => (sub_neg.mpr hlt).not_gt hd.2)).1
      have hl := sub_neg.mp hd
      exact ⟨by simp [hlt.not_gt, hl.not_gt], by simp [hl, hlt],
        hfg_ne hl.ne', hf_ne, hg_ne⟩
    · have hd := ((div_pos_iff.mp hs).resolve_right
        (fun hd => (not_lt_of_ge (sub_nonneg.mpr hgt.le)) hd.2)).1
      have hl := sub_pos.mp hd
      exact ⟨by simp [hl, hgt], by simp [hl.not_gt, hgt.not_gt],
        hfg_ne hl.ne, hf_ne, hg_ne⟩

/-- An exterior double point is a triple point in the actual framed
cylinder at the corresponding time in both transfers. The two
stationary branches keep their depth order, while the moving strand
passes over both in front and under both in back
(MWW (3.1), l.433–437 and l.1089–1095). -/
theorem stationary_double_point_triple {z w : E3}
    (hz : z ∈ C.sourceData.carrier) (hw : w ∈ C.sourceData.carrier)
    (hzNorm : A.outer ≤ ‖z‖) (hwNorm : A.outer ≤ ‖w‖) (hne : z ≠ w)
    (he : let q := meridianRead 0 0 z; let q' := meridianRead 0 0 w
      (q 0, q 1) = (q' 0, q' 1)) :
    ∃ t ∈ Ioo (3 / 16 : ℝ) (5 / 16), ∃ u : ℝ, |u| < A.radius ∧
      let q := meridianRead 0 0 z
      let q' := meridianRead 0 0 w
      let axis : E3 := WithLp.toLp 2 ![u, 0, 0]
      (∀ s ∈ ({t, 1 - t} : Set ℝ),
        (s, q) ∈ A.shearedTrace.carrier ∧ (s, q') ∈ A.shearedTrace.carrier ∧
        (s, A.shearedRead s axis) ∈ A.shearedTrace.carrier ∧
        A.shearedProjection s u = (q 0, q 1)) ∧
      q 2 ≠ q' 2 ∧
      max (q 2) (q' 2) < A.shearedRead t axis 2 ∧
      A.shearedRead (1 - t) axis 2 < min (q 2) (q' 2) := by
  obtain ⟨t, ht, u, hu, hContact⟩ := A.stationary_exterior_crossing hzNorm
  let axis : E3 := WithLp.toLp 2 ![u, 0, 0]
  have hu' : |u| < A.outer := by linarith [A.radius_le, A.outer_pos]
  have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hfront, hback⟩ := hContact t ⟨ht'.1.le, ht'.2.le⟩ u hu'
  have hF := hfront.mpr ⟨rfl, rfl⟩
  have hB := hback.mpr ⟨rfl, rfl⟩
  have haxisNorm : ‖axis‖ < A.outer := (norm_axis_eq_abs u).trans_lt hu'
  have haxis : axis ∈ C.sourceData.carrier := by
    refine (C.lift_mem_link_iff (mem_ball_zero_iff.mpr
      (haxisNorm.trans A.outer_lt))).mpr ?_
    ext j
    fin_cases j <;> rfl
  have hzDepth := A.sheared_front_back_crossing ht' haxis haxisNorm hzNorm hF.symm
  have hwDepth := A.sheared_front_back_crossing ht' haxis haxisNorm hwNorm (hF.trans he).symm
  refine ⟨t, ht, u, hu, ?_, ?_, max_lt hzDepth.1 hwDepth.1, lt_min hzDepth.2 hwDepth.2⟩
  · intro s hs
    refine ⟨(A.sheared_stationary_exterior s hzNorm).2.1.mpr hz,
      (A.sheared_stationary_exterior s hwNorm).2.1.mpr hw,
      (A.shearedTrace_joining_point hu'.le s).1, ?_⟩
    rcases Set.mem_insert_iff.mp hs with rfl | h
    · exact hF
    · rw [Set.mem_singleton_iff.mp h]
      exact hB
  · intro hd
    apply hne
    have hq : meridianRead 0 0 z = meridianRead 0 0 w := by
      ext j
      fin_cases j
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
      · exact hd
    simpa only [meridianUnread_read] using congrArg (meridianUnread 0 0) hq

end ExoticS4.Movie.SphericalMeridianChart.MeridianSweep

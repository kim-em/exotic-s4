module

public import ExoticS4.Lib.Analysis.AnnularBoundaryWinding
public import ExoticS4.Lib.Analysis.AnnularCriticalPointCount
public import ExoticS4.Lib.Analysis.HarmonicSeparatorCriticalPoints
public import ExoticS4.Lib.Analysis.JordanAnnulusLevels
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous

/-!
# Comparison of the complex partial on interior contours of an annulus

A continuous annular parametrization that agrees with smooth collars near the boundary
allows the same short chord to be used in comparing the winding of the complex partial on
the nearby interior contours. The collars run into the annulus at both ends, with the
annular coordinate directed from the zero boundary to the one boundary. The intended
application is to the side annuli in the formalization of Paper X, §2.2, lines 652–656, and §2.4,
lines 864–883.
-/

public section

noncomputable section

open Complex InnerProductSpace Metric Set TauCeti TauCeti.Contour
open scoped ComplexConjugate InnerProductSpace unitInterval

namespace ExoticS4

private theorem exists_ball_forall_pos {X : Type*} [MetricSpace X] {g : X × I → ℝ}
    (hg : Continuous g) {x : X} (hpos : ∀ t, 0 < g (x, t)) :
    ∃ ε > 0, ∀ y ∈ ball x ε, ∀ t, 0 < g (y, t) := by
  have hopen : IsOpen (g ⁻¹' Ioi 0) := isOpen_Ioi.preimage hg
  obtain ⟨A, B, hA, _, hxA, hB, hAB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) (isCompact_univ (X := I)) hopen
    (by
      rintro ⟨y, t⟩ ⟨hy, _⟩
      obtain rfl := mem_singleton_iff.mp hy
      exact hpos t)
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.mp hA x (hxA (mem_singleton x))
  exact ⟨ε, hε, fun y hy t => hAB ⟨hεA hy, hB (mem_univ t)⟩⟩

/-- If a continuous family of real linear functionals is positive on the transverse collar
velocities at the boundary, it is positive on the corresponding short collar chords, with a
common positive bound on chord length in the collar parameter. -/
private theorem exists_pos_of_collar_chord {B D : ℝ × I → ℂ} {L : I → ℂ →L[ℝ] ℝ}
    (hB : Continuous B) (hD : Continuous D) (hL : Continuous L) {r : ℝ} (hr : 0 < r)
    (hderiv : ∀ t s, s ∈ Ioo 0 r → HasDerivAt (fun x => B (x, t)) (D (s, t)) s)
    (hpos : ∀ t, 0 < L t (D (0, t))) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ s ∈ Ioc 0 ρ, ∀ t, 0 < L t (B (s, t) - B (0, t)) := by
  have hg : Continuous (fun p : ℝ × I => L p.2 (D p)) := (hL.comp continuous_snd).clm_apply hD
  obtain ⟨ε, hε, hposε⟩ := exists_ball_forall_pos hg hpos
  let ρ := min r (ε / 2)
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hρr : ρ ≤ r := min_le_left _ _
  refine ⟨ρ, hρ, hρr, fun s hs t => ?_⟩
  have hmono : StrictMonoOn (fun x => L t (B (x, t))) (Icc 0 ρ) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => L t (D (x, t))) (convex_Icc 0 ρ)
    · exact ((L t).continuous.comp (hB.comp (continuous_id.prodMk continuous_const))).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact ((L t).hasFDerivAt.comp_hasDerivAt x
        (hderiv t x ⟨hx.1, hx.2.trans_le hρr⟩)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      apply hposε x _ t
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_right _ _) |>.trans (by linarith)
  simpa only [map_sub, sub_pos] using
    (show L t (B (0, t)) < L t (B (s, t)) from
      hmono (left_mem_Icc.mpr hρ.le) ⟨hs.1.le, hs.2⟩ hs.1)

/-- The loop obtained by restricting the parametrization to one annular level. -/
private def annularLoop (F : C(I × I, ℂ)) (hF : ∀ s, F (s, 0) = F (s, 1)) (s : I) :
    Path (F (s, 0)) (F (s, 0)) where
  toFun t := F (s, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := (hF s).symm

/-- If the derivative of a planar harmonic function is positive in the direction of the annular
coordinate at both boundaries, then its complex partial has equal winding on sufficiently close
interior levels parametrized in the same angular direction. The boundary function itself need
only have a continuous derivative on the closed annulus. -/
theorem harmonicComplexPartial_winding_eq_of_boundary_collars {U : Set ℂ} {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn (fderiv ℝ u) (closure U))
    (F : C(I × I, ℂ)) (hF : ∀ s, F (s, 0) = F (s, 1))
    (hinj : ∀ t, Function.Injective fun s : I => F (s, t))
    (hFcl : ∀ p, F p ∈ closure U)
    {B₀ B₁ D₀ D₁ : ℝ × I → ℂ} (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hD₀ : Continuous D₀) (hD₁ : Continuous D₁) {r : ℝ} (hr : 0 < r)
    (hderiv₀ : ∀ t s, s ∈ Ioo 0 r → HasDerivAt (fun x => B₀ (x, t)) (D₀ (s, t)) s)
    (hderiv₁ : ∀ t s, s ∈ Ioo 0 r → HasDerivAt (fun x => B₁ (x, t)) (D₁ (s, t)) s)
    (hF₀ : ∀ (s t : I), (s : ℝ) ≤ r → F (s, t) = B₀ ((s : ℝ), t))
    (hF₁ : ∀ (s t : I), (s : ℝ) ≤ r → F (unitInterval.symm s, t) = B₁ ((s : ℝ), t))
    (hpos₀ : ∀ t, 0 < fderiv ℝ u (F (0, t)) (D₀ (0, t)))
    (hneg₁ : ∀ t, fderiv ℝ u (F (1, t)) (D₁ (0, t)) < 0) :
    ∃ ε > 0, ∀ (s₀ s₁ : I), (s₀ : ℝ) < ε → (s₁ : ℝ) < ε →
      ∀ {γ₀ γ₁ : ℝ → ℂ}, (∀ t : I, γ₀ t = F (s₀, t)) →
        (∀ t : I, γ₁ t = F (unitInterval.symm s₁, t)) →
        (∀ t : I, γ₀ t ∈ U) → (∀ t : I, γ₁ t ∈ U) →
        IsPiecewiseC1On γ₀ 0 1 → IsPiecewiseC1On γ₁ 0 1 →
        windingNumber (harmonicComplexPartial u ∘ γ₀) 0 1 0 =
          windingNumber (harmonicComplexPartial u ∘ γ₁) 0 1 0 := by
  let L₀ := fun t : I => fderiv ℝ u (F (0, t))
  let L₁ := fun t : I => -fderiv ℝ u (F (1, t))
  have hL₀ : Continuous L₀ := hc.comp_continuous (by fun_prop) (fun t => hFcl (0, t))
  have hL₁ : Continuous L₁ :=
    (hc.comp_continuous (by fun_prop : Continuous (fun t : I => F (1, t)))
      (fun t => hFcl (1, t))).neg
  obtain ⟨ρ₀, hρ₀, hρ₀r, hchord₀⟩ := exists_pos_of_collar_chord hB₀ hD₀ hL₀ hr hderiv₀ hpos₀
  obtain ⟨ρ₁, hρ₁, hρ₁r, hchord₁⟩ := exists_pos_of_collar_chord hB₁ hD₁ hL₁ hr hderiv₁
    (fun t => by simpa only [L₁, neg_apply, neg_pos] using hneg₁ t)
  let d := min 1 (min ρ₀ ρ₁)
  have hdpos : 0 < d := lt_min zero_lt_one (lt_min hρ₀ hρ₁)
  let δ : I := ⟨d, hdpos.le, min_le_left _ _⟩
  have hd₀ : d ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : d ≤ ρ₁ := (min_le_right _ _).trans (min_le_right _ _)
  let G : C(I × I, ℂ) := ⟨fun p => conj (F p), continuous_conj.comp F.continuous⟩
  have hG : ∀ s, G (s, 0) = G (s, 1) := fun s => congrArg conj (hF s)
  have hGinj : ∀ t, Function.Injective fun s : I => G (s, t) :=
    fun t a b hab => hinj t (Complex.conjCLE.injective hab)
  let f := harmonicComplexPartial u
  have hfcont : Continuous fun p : I × I => f (F p) :=
    (continuousOn_harmonicComplexPartial hc).comp_continuous F.continuous hFcl
  let g₀ := fun p : I × I => ⟪f (F p), G (δ, p.2) - G (0, p.2)⟫_ℝ
  let g₁ := fun p : I × I =>
    ⟪f (F (unitInterval.symm p.1, p.2)), G (1, p.2) - G (unitInterval.symm δ, p.2)⟫_ℝ
  have hg₀ : Continuous g₀ := Continuous.inner hfcont (by fun_prop)
  have hg₁ : Continuous g₁ := Continuous.inner (hfcont.comp (by fun_prop)) (by fun_prop)
  have hg₀pos (t : I) : 0 < g₀ (0, t) := by
    change 0 < ⟪harmonicComplexPartial u (F (0, t)), conj (F (δ, t)) - conj (F (0, t))⟫_ℝ
    rw [← map_sub, real_inner_harmonicComplexPartial_conj,
      hF₀ δ t (hd₀.trans hρ₀r), hF₀ 0 t hr.le]
    have h := hchord₀ d ⟨hdpos, hd₀⟩ t
    simpa only [L₀, δ, (show ((0 : I) : ℝ) = 0 from rfl), hF₀ 0 t hr.le] using h
  have hg₁pos (t : I) : 0 < g₁ (0, t) := by
    change 0 < ⟪harmonicComplexPartial u (F (unitInterval.symm 0, t)),
      conj (F (1, t)) - conj (F (unitInterval.symm δ, t))⟫_ℝ
    rw [← map_sub, real_inner_harmonicComplexPartial_conj, hF₁ δ t (hd₁.trans hρ₁r), hF₁ 0 t hr.le]
    have hb : B₁ (0, t) = F (1, t) := by simpa using (hF₁ 0 t hr.le).symm
    rw [(show ((0 : I) : ℝ) = 0 from rfl), hb]
    have h := hchord₁ d ⟨hdpos, hd₁⟩ t
    dsimp only [L₁] at h
    rw [neg_apply, ← map_neg, neg_sub, hb] at h
    exact h
  obtain ⟨ε₀, hε₀, hg₀ε⟩ := exists_ball_forall_pos hg₀ hg₀pos
  obtain ⟨ε₁, hε₁, hg₁ε⟩ := exists_ball_forall_pos hg₁ hg₁pos
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun s₀ s₁ hs₀ hs₁ γ₀ γ₁ heq₀ heq₁ hU₀ hU₁ hγ₀ hγ₁ => ?_⟩
  let H : C(I × I, ℂ) := ⟨fun p => f (F p), hfcont⟩
  have hH (s : I) : H (s, 0) = H (s, 1) := congrArg f (hF s)
  have hfDiff : ContDiffOn ℝ 1 f U := fun z hz =>
    (((analyticOnNhd_harmonicComplexPartial hu) z hz).contDiffAt.restrict_scalars
      ℝ).contDiffWithinAt
  have hpw (γ : ℝ → ℂ) (hγ : IsPiecewiseC1On γ 0 1) (hUγ : ∀ t : I, γ t ∈ U) :
      IsPiecewiseC1On (f ∘ γ) 0 1 :=
    hfDiff.comp_isPiecewiseC1On hγ (by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact hUγ ⟨t, ht⟩)
  have hext (s : I) (γ : ℝ → ℂ) (hγ : ∀ t : I, γ t = F (s, t)) :
      EqOn (annularLoop H hH s).extend (f ∘ γ) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change (annularLoop H hH s).extend (⟨t, ht⟩ : I) = f (γ (⟨t, ht⟩ : I))
    rw [Path.extend_extends', hγ]
    rfl
  have hpC := (hpw γ₀ hγ₀ hU₀).congr (hext s₀ γ₀ heq₀)
  have hqC := (hpw γ₁ hγ₁ hU₁).congr (hext (unitInterval.symm s₁) γ₁ heq₁)
  have hmem {s : I} {ε : ℝ} (hs : (s : ℝ) < ε) : s ∈ ball 0 ε := by
    simpa only [mem_ball, Subtype.dist_eq, (show ((0 : I) : ℝ) = 0 from rfl), Real.dist_eq,
      sub_zero, abs_of_nonneg s.property.1] using hs
  have hw := windingNumber_eq_of_annular_chords G hG hGinj (δ := δ) hdpos hpC hqC
    (fun t => hg₀ε s₀ (hmem (hs₀.trans_le (min_le_left _ _))) t)
    (fun t => hg₁ε s₁ (hmem (hs₁.trans_le (min_le_right _ _))) t)
  rw [← windingNumber_congr_curve ((hext s₀ γ₀ heq₀).mono uIoo_subset_uIcc_self),
    ← windingNumber_congr_curve ((hext (unitInterval.symm s₁) γ₁ heq₁).mono uIoo_subset_uIcc_self)]
  exact hw

/-- A harmonic separator has no critical points in a planar Jordan annulus if its real derivative
is continuous on the closed annulus and has the strict inward signs at the two boundaries. The
product parametrization agrees near its boundaries with collars, and the level contours in the
collars are piecewise `C¹` and positively oriented. The signs in this statement are the conclusions
of Hopf's lemma for the zero and unit boundaries, respectively. -/
theorem harmonicSeparator_fderiv_ne_zero_of_boundary_collars {U : Set ℂ} {u : ℂ → ℝ}
    (F : (Circle × I) ≃ₜ closure U)
    (hU : U = (filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
      filledHull (planarAnnulusLevel F 1))
    (hsub : filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0)
    (hUc : IsPreconnected U) (α : C(I, Circle)) (hα : α 0 = α 1) (hαsurj : Function.Surjective α)
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn (fderiv ℝ u) (closure U))
    {B₀ B₁ D₀ D₁ : ℝ × I → ℂ} (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hD₀ : Continuous D₀) (hD₁ : Continuous D₁) {r : ℝ} (hr : 0 < r)
    (hderiv₀ : ∀ t s, s ∈ Ioo 0 r → HasDerivAt (fun x => B₀ (x, t)) (D₀ (s, t)) s)
    (hderiv₁ : ∀ t s, s ∈ Ioo 0 r → HasDerivAt (fun x => B₁ (x, t)) (D₁ (s, t)) s)
    (hF₀ : ∀ (s t : I), (s : ℝ) ≤ r → (F (α t, s)).val = B₀ ((s : ℝ), t))
    (hF₁ : ∀ (s t : I), (s : ℝ) ≤ r → (F (α t, unitInterval.symm s)).val = B₁ ((s : ℝ), t))
    (hpos₀ : ∀ t, 0 < fderiv ℝ u (F (α t, 0)).val (D₀ (0, t)))
    (hneg₁ : ∀ t, fderiv ℝ u (F (α t, 1)).val (D₁ (0, t)) < 0)
    (hcontours : ∀ s : I, 0 < (s : ℝ) → (s : ℝ) ≤ r →
      ∃ γ₀ γ₁ : ℝ → ℂ,
        (∀ t : I, γ₀ t = (F (α t, s)).val) ∧ (∀ t : I, γ₁ t = (F (α t, unitInterval.symm s)).val) ∧
        IsPiecewiseC1On γ₀ 0 1 ∧ IsPiecewiseC1On γ₁ 0 1 ∧
        InjOn γ₀ (Ico 0 1) ∧ InjOn γ₁ (Ico 0 1) ∧
        jordanSign γ₀ 0 1 = 1 ∧ jordanSign γ₁ 0 1 = 1) :
    ∀ z ∈ U, fderiv ℝ u z ≠ 0 := by
  let C := planarAnnulusLevel F
  have hC₀ : IsCompact (C 0) := isCompact_range
    (continuous_subtypeVal.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
  have hC₁ : IsCompact (C 1) := isCompact_range
    (continuous_subtypeVal.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
  have hOpen : IsOpen U :=
    hU ▸ hC₀.isClosed.isOpen_filledHull_sdiff.sdiff hC₁.isClosed.isClosed_filledHull
  let H : C(I × I, ℂ) := ⟨fun p => (F (α p.2, p.1)).val, by fun_prop⟩
  have hH (s : I) : H (s, 0) = H (s, 1) := congrArg (fun w => (F (w, s)).val) hα
  have hHinj (t : I) : Function.Injective fun s : I => H (s, t) := fun s r h =>
    congrArg Prod.snd (F.injective (Subtype.ext h))
  have hHcl (p : I × I) : H p ∈ closure U := (F (α p.2, p.1)).property
  obtain ⟨ε, hε, hw⟩ := harmonicComplexPartial_winding_eq_of_boundary_collars hu hc H hH hHinj hHcl
    hB₀ hB₁ hD₀ hD₁ hr hderiv₀ hderiv₁ hF₀ hF₁ hpos₀ hneg₁
  have hcompact : IsCompact (closure U) := by
    rw [← Subtype.range_coe (s := closure U), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  have hneFrontier (z : ℂ) (hz : z ∈ frontier U) : fderiv ℝ u z ≠ 0 := by
    obtain ⟨⟨w, s⟩, hs⟩ := F.surjective ⟨z, frontier_subset_closure hz⟩
    have he : (F (w, s)).val = z := congrArg Subtype.val hs
    obtain ⟨t, rfl⟩ := hαsurj w
    have hends : s = 0 ∨ s = 1 := by
      by_contra hn
      push Not at hn
      have hi := (planarAnnulusLevel_mem_iff F hU hsub (α t) s).mpr
        ⟨lt_of_le_of_ne s.property.1 hn.1.symm, lt_of_le_of_ne s.property.2 hn.2⟩
      exact hz.2 (hOpen.interior_eq.symm ▸ (he ▸ hi))
    rcases hends with rfl | rfl
    · intro h
      have hp := hpos₀ t
      rw [he, h, zero_apply] at hp
      exact (lt_irrefl 0) hp
    · intro h
      have hn := hneg₁ t
      rw [he, h, zero_apply] at hn
      exact (lt_irrefl 0) hn
  let K := {z ∈ U | fderiv ℝ u z = 0}
  have hK : IsCompact K :=
    isCompact_criticalSet_of_fderiv_ne_zero_on_frontier hOpen hcompact hc hneFrontier
  obtain ⟨η, hη, hstrip⟩ :=
    exists_planarAnnulusLevel_strip_of_isCompact F hU hsub hK (fun _ hz => hz.1)
  let d := min (1 / 4) (min r (min (ε / 2) (η / 2)))
  have hd : 0 < d := lt_min (by norm_num) (lt_min hr (lt_min (by positivity) (by positivity)))
  have hdq : d ≤ 1 / 4 := min_le_left _ _
  have hdr : d ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d < ε := calc
    d ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    _ < ε := by linarith
  have hda : d < η := calc
    d ≤ η / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    _ < η := by linarith
  let s : I := ⟨d, hd.le, hdq.trans (by norm_num)⟩
  let t := unitInterval.symm s
  have ht : (t : ℝ) = 1 - d := rfl
  have hs₀ : 0 < s := hd
  have hst : s < t := by change d < (t : ℝ); rw [ht]; linarith
  have ht₁ : t < 1 := by change (t : ℝ) < 1; rw [ht]; linarith
  obtain ⟨hnest, hclosure, hregion⟩ := planarAnnulusLevel_truncation F hU hsub hs₀ hst ht₁
  have hKbetween : K ⊆ (filledHull (C s) \ C s) \ filledHull (C t) := by
    rw [hregion]
    exact hstrip hda (by rw [ht]; linarith)
  obtain ⟨γ₀, γ₁, heq₀, heq₁, hγ₀, hγ₁, hi₀, hi₁, hsign₀, hsign₁⟩ := hcontours s hd hdr
  have hγU (a : I) (ha : a ∈ Ioo (0 : I) 1) {γ : ℝ → ℂ}
      (heq : ∀ v : I, γ v = (F (α v, a)).val) (v : I) : γ v ∈ U := by
    rw [heq]
    exact (planarAnnulusLevel_mem_iff F hU hsub (α v) a).mpr ha
  have hwγ := hw s s hde hde heq₀ heq₁
    (hγU s ⟨hs₀, hst.trans ht₁⟩ heq₀) (hγU t ⟨hs₀.trans hst, ht₁⟩ heq₁) hγ₀ hγ₁
  have hclose (a : I) {γ : ℝ → ℂ} (heq : ∀ v : I, γ v = (F (α v, a)).val) : γ 0 = γ 1 :=
    ((heq 0).trans (congrArg (fun w => (F (w, a)).val) hα)).trans (heq 1).symm
  let outer :=
    AbsolutelyContinuousClosedCurve.of γ₀ hγ₀.absolutelyContinuousOnInterval (hclose s heq₀)
  let inner :=
    AbsolutelyContinuousClosedCurve.of γ₁ hγ₁.absolutelyContinuousOnInterval (hclose t heq₁)
  have himage (a : I) {γ : ℝ → ℂ} (heq : ∀ v : I, γ v = (F (α v, a)).val) :
      γ '' uIcc 0 1 = C a := by
    rw [uIcc_of_le zero_le_one]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨α ⟨v, hv⟩, (heq ⟨v, hv⟩).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := hαsurj w
      exact ⟨v, v.property, heq v⟩
  have hoa : outer.a = 0 := AbsolutelyContinuousClosedCurve.of_a ..
  have hob : outer.b = 1 := AbsolutelyContinuousClosedCurve.of_b ..
  have hia : inner.a = 0 := AbsolutelyContinuousClosedCurve.of_a ..
  have hib : inner.b = 1 := AbsolutelyContinuousClosedCurve.of_b ..
  have hof : EqOn outer γ₀ (uIcc 0 1) := AbsolutelyContinuousClosedCurve.eqOn_of ..
  have hif : EqOn inner γ₁ (uIcc 0 1) := AbsolutelyContinuousClosedCurve.eqOn_of ..
  have ho : outer '' uIcc outer.a outer.b = C s :=
    (congrArg (fun S : Set ℝ => outer '' S) (congrArg₂ uIcc hoa hob)).trans
      (hof.image_eq.trans (himage s heq₀))
  have hi : inner '' uIcc inner.a inner.b = C t :=
    (congrArg (fun S : Set ℝ => inner '' S) (congrArg₂ uIcc hia hib)).trans
      (hif.image_eq.trans (himage t heq₁))
  have hico : Ico (0 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ico_subset_Icc_self
  have hoi : InjOn outer (Ico (min outer.a outer.b) (max outer.a outer.b)) := by
    simpa [outer] using (hi₀.congr (hof.mono hico).symm)
  have hii : InjOn inner (Ico (min inner.a inner.b) (max inner.a inner.b)) := by
    simpa [inner] using (hi₁.congr (hif.mono hico).symm)
  have how : jordanSign outer outer.a outer.b = 1 :=
    (congrArg₂ (jordanSign outer) hoa hob).trans ((jordanSign_congr hof).trans hsign₀)
  have hiw : jordanSign inner inner.a inner.b = 1 :=
    (congrArg₂ (jordanSign inner) hia hib).trans ((jordanSign_congr hif).trans hsign₁)
  have hnest' : filledHull (inner '' uIcc inner.a inner.b) ⊆
      filledHull (outer '' uIcc outer.a outer.b) \ (outer '' uIcc outer.a outer.b) := by
    rwa [ho, hi]
  have hclosure' : closure ((filledHull (outer '' uIcc outer.a outer.b) \
      (outer '' uIcc outer.a outer.b)) \ filledHull (inner '' uIcc inner.a inner.b)) ⊆ U := by
    rwa [ho, hi]
  have hKbetween' : K ⊆ (filledHull (outer '' uIcc outer.a outer.b) \
      (outer '' uIcc outer.a outer.b)) \ filledHull (inner '' uIcc inner.a inner.b) := by
    rwa [ho, hi]
  let f := harmonicComplexPartial u
  have hw' : windingNumber (f ∘ outer) outer.a outer.b 0 =
      windingNumber (f ∘ inner) inner.a inner.b 0 := by
    have heo : windingNumber (f ∘ outer) 0 1 0 = windingNumber (f ∘ γ₀) 0 1 0 :=
      windingNumber_congr_curve (fun _ hx => congrArg f (hof (uIoo_subset_uIcc_self hx)))
    have hei : windingNumber (f ∘ inner) 0 1 0 = windingNumber (f ∘ γ₁) 0 1 0 :=
      windingNumber_congr_curve (fun _ hx => congrArg f (hif (uIoo_subset_uIcc_self hx)))
    exact (congrArg₂ (fun a b => windingNumber (f ∘ outer) a b 0) hoa hob).trans
      (heo.trans (hwγ.trans (hei.symm.trans
        (congrArg₂ (fun a b => windingNumber (f ∘ inner) a b 0) hia hib).symm)))
  have hn := analytic_ne_zero_of_jordan_annulus_image_winding_eq hOpen hUc
    (analyticOnNhd_harmonicComplexPartial hu) hK
    (show outer.a ≠ outer.b by rw [hoa, hob]; exact zero_ne_one)
    (show inner.a ≠ inner.b by rw [hia, hib]; exact zero_ne_one)
    hoi hii how hiw hnest' hclosure' hKbetween'
    (fun z hz h => ⟨hz, harmonicComplexPartial_eq_zero_iff.mp h⟩) hw'
  exact fun z hz h => hn z hz (harmonicComplexPartial_eq_zero_iff.mpr h)

end ExoticS4

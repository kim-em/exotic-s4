import ExoticS4.Paper.Manifold.SeamThreeClosed
import ExoticS4.Paper.Manifold.SeamZeroClosed
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Separating seam zero from the inward end of seam three

In a slit block the seam-zero native fiber approaches an exchanged puncture
at a rate bounded by the inverse base modulus. The inverse framed changes of
coordinates preserve this bound uniformly in the angle. Thus the tapered
seam-three collar can meet seam zero only at bounded base modulus
(X l.496–504, 610–623).
-/

noncomputable section

open Set Topology
open scoped ContDiff Manifold NNReal

namespace ExoticS4.KnotBar

open BarPantsCollar

private def invariant (q : ℂ × ℂ) : ℂ := q.1 ^ 2 * q.2

private abbrev clockInterval := Icc (-(1 / 2) : ℝ) (3 / 2)

private theorem clock_mem (w : ℂ) : aEndClock w ∈ clockInterval := by
  have h₁ := (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi (-w))
  have h₂ : -(1 : ℝ) < Complex.arg (-w) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr
    (by simpa using Complex.neg_pi_lt_arg (-w))
  exact ⟨by unfold aEndClock; linarith, by unfold aEndClock; linarith⟩

private def motions (K : AEndFramedIsotopy) : Fin 3 → AEndPlaneMotion ℝ :=
  ![aEndLowerMotion K, aEndLeftMotion K, aEndRightTwist]

private theorem inverse_mark (K : AEndFramedIsotopy) (i : Fin 3) (t : ℝ) {e : ℂ}
    (he : e = 1 ∨ e = -1) : (((motions K i).atTime t).symm e - 1) ^ 2 = 4 := by
  obtain ⟨hrn, _, hrp⟩ := rightHalfTwist_punctures
  obtain ⟨hfn, hfp, _⟩ := fullTwist_punctures (s := -1) (.inr rfl)
  obtain ⟨hhn, hhp, _⟩ := halfTwist_punctures (s := -1) (.inr rfl)
  have hK₁ := K.fixed t (-1) (by simp [punctures])
  have hK₃ := K.fixed t 3 (by simp [punctures])
  have aux {F : ℂ ≃ₘ[ℝ] ℂ} {g y : ℂ} (h : F g = y) (hg : (g - 1) ^ 2 = 4) :
      (F.symm y - 1) ^ 2 = 4 := by rw [← h, Diffeomorph.symm_apply_apply, hg]
  fin_cases i
  · change (((aEndLowerMotion K).atTime t).symm e - 1) ^ 2 = 4
    rcases he with rfl | rfl
    · apply aux (g := 3) _ (by norm_num)
      rw [aEndLowerMotion_apply, hK₃, hrp, hfp]
    · apply aux (g := -1) _ (by norm_num)
      rw [aEndLowerMotion_apply, hK₁, hrn, hfn]
  · change (((aEndLeftMotion K).atTime t).symm e - 1) ^ 2 = 4
    rcases he with rfl | rfl
    · apply aux (g := -1) _ (by norm_num)
      rw [aEndLeftMotion_apply, hK₁, hrn, aEndReturn, hfn, hhn]
    · apply aux (g := 3) _ (by norm_num)
      rw [aEndLeftMotion_apply, hK₃, hrp, aEndReturn, hfp, hhp]
  · change ((aEndRightTwist.atTime t).symm e - 1) ^ 2 = 4
    rcases he with rfl | rfl
    · exact aux hrp (by norm_num)
    · exact aux hrn (by norm_num)

private theorem inverse_lipschitz (F : AEndPlaneMotion ℝ) :
    ∃ L : ℝ≥0, ∀ t ∈ clockInterval, ∀ f e : ℂ, ‖f‖ ≤ 2 → ‖e‖ ≤ 2 →
      ‖((F.atTime t).symm f - 1) ^ 2 - ((F.atTime t).symm e - 1) ^ 2‖ ≤ L * ‖f - e‖ := by
  let S := clockInterval ×ˢ Metric.closedBall (0 : ℂ) 2
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ ((F.atTime q.1).symm q.2 - 1) ^ 2) :=
    (F.smooth_symm.sub contDiff_const).pow 2
  obtain ⟨L, hL⟩ := hs.contDiffOn.exists_lipschitzOnWith (s := S) (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨L, fun t ht f e hf he ↦ ?_⟩
  have h := hL.dist_le_mul (x := (t, f)) (y := (t, e))
    ⟨ht, by simpa [Metric.mem_closedBall] using hf⟩ ⟨ht, by simpa [Metric.mem_closedBall] using he⟩
  have hd : dist (t, f) (t, e) = dist f e := by rw [Prod.dist_eq]; simp
  rw [hd] at h
  simpa only [dist_eq_norm] using h

private theorem sector_bound (K : AEndFramedIsotopy) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Fin 3) (t : ℝ), t ∈ clockInterval → ∀ g e : ℂ,
      e = 1 ∨ e = -1 → ‖(motions K i).atTime t g - e‖ ≤ 1 →
      ‖(g - 1) ^ 2 - 4‖ ≤ L * ‖(motions K i).atTime t g - e‖ := by
  choose L hL using fun i : Fin 3 ↦ inverse_lipschitz (motions K i)
  let C := (Finset.univ.sup L : ℝ≥0)
  refine ⟨C, C.coe_nonneg, fun i t ht g e he hnear ↦ ?_⟩
  let f := (motions K i).atTime t g
  have he₁ : ‖e‖ = 1 := he.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hf : ‖f‖ ≤ 2 := by
    calc
      ‖f‖ = ‖f - e + e‖ := by rw [sub_add_cancel]
      _ ≤ ‖f - e‖ + ‖e‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [show ‖f - e‖ ≤ 1 from hnear]
  have h := hL i t ht f e hf (by linarith)
  rw [inverse_mark K i t he] at h
  change ‖(((motions K i).atTime t).symm ((motions K i).atTime t g) - 1) ^ 2 - 4‖ ≤ _ at h
  rw [Diffeomorph.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (show (L i : ℝ) ≤ C by exact_mod_cast Finset.le_sup (f := L) (Finset.mem_univ i)) (norm_nonneg _))

private abbrev K := aEndFramedIsotopy

private def reads (f : ℂ) (q : ℂ × ℂ) : Prop :=
  ∃ (i : Fin 3) (t : ℝ) (g : ℂ), t ∈ clockInterval ∧
    (motions K i).atTime t g = f ∧ (g - 1) ^ 2 = invariant q

private theorem reads_first {f w : ℂ} (hf : f ∉ punctures) (hb : w ∈ baseA) (hw : 1 < ‖w‖) :
    reads f (aEndChart (bundleInclusion (ptA (f, w)))) := by
  let x : blockA := ⟨(f,w),hf,hb⟩
  let e := aEndFirstCoordinates K
  let q := e x.val
  have hx := (aEndBlockAChart_source K x).mpr hw
  have h : x.val ∈ e.source := by
    simpa only [aEndBlockAChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have hchart : aEndChart (bundleInclusion (ptA (f,w))) = q := by
    rw [ptA_of_mem ⟨hf,hb⟩]
    change aEndBundleChart (bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inl bundleGlue x))) = q
    refine (congrArg aEndBundleChart (bundleOpenInclusion.left_inv (x := (OpenGlue.inl bundleGlue x : BundleSpace))
      (bundleInclusion_source ▸ mem_univ _))).trans ?_
    exact OpenGlue.partialHomeomorph_inl _ _ (aEndBlock_agree K) (aEndBlock_inj K) hx
  rw [hchart]
  let g := 1 + q.1 * aEndLeftRoot q.2
  have he := (aEndFirstCoordinates_symm K (e.map_source h)).symm.trans (e.left_inv h)
  have he₁ : aEndFirstSector K q.2 g = f := congrArg Prod.fst he
  have hI : (g - 1) ^ 2 = invariant q := by
    rw [show g - 1 = q.1 * aEndLeftRoot q.2 by dsimp [g]; ring, mul_pow, aEndLeftRoot_sq]
    rfl
  by_cases hi : q.2.im < 0
  · exact ⟨0, aEndClock q.2, g, clock_mem _, by
      change (aEndLowerMotion K).atTime _ _ = _
      simpa only [aEndLowerMotion_apply, aEndFirstSector, hi, ite_true] using he₁, hI⟩
  · exact ⟨1, aEndClock q.2, g, clock_mem _, by
      change (aEndLeftMotion K).atTime _ _ = _
      simpa only [aEndLeftMotion_apply, aEndFirstSector, hi, ite_false] using he₁, hI⟩

private theorem reads_second {f w : ℂ} (hf : f ∉ punctures) (hb : w ∈ baseB) (hw : 1 < ‖w‖) :
    reads f (aEndChart (bundleInclusion (ptB (f, w)))) := by
  let x : blockB := ⟨(f,w),hf,hb⟩
  let e := aEndSecondCoordinates K
  let q := e x.val
  have hx := (aEndBlockBChart_source K x).mpr hw
  have h : x.val ∈ e.source := by
    simpa only [aEndBlockBChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have hchart : aEndChart (bundleInclusion (ptB (f,w))) = q := by
    rw [ptB_of_mem ⟨hf,hb⟩]
    change aEndBundleChart (bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inr bundleGlue x))) = q
    refine (congrArg aEndBundleChart (bundleOpenInclusion.left_inv (x := (OpenGlue.inr bundleGlue x : BundleSpace))
      (bundleInclusion_source ▸ mem_univ _))).trans ?_
    exact OpenGlue.partialHomeomorph_inr _ _ (aEndBlock_agree K) (aEndBlock_inj K) hx
  rw [hchart]
  let g := 1 + q.1 * aEndSecondRoot q.2
  have he := (aEndSecondCoordinates_symm K (e.map_source h)).symm.trans (e.left_inv h)
  have he₁ : aEndSecondSector K q.2 g = f := congrArg Prod.fst he
  have hI : (g - 1) ^ 2 = invariant q := by
    rw [show g - 1 = q.1 * aEndSecondRoot q.2 by dsimp [g]; ring, mul_pow, aEndSecondRoot_sq]
    rfl
  by_cases hi : q.2.re < 1 / 2
  · exact ⟨1, aEndClock q.2, g, clock_mem _, by
      change (aEndLeftMotion K).atTime _ _ = _
      simpa only [aEndLeftMotion_apply, aEndSecondSector, hi, ite_true] using he₁, hI⟩
  · exact ⟨2, 0, g, by constructor <;> norm_num, by
      change rightHalfTwist g = _
      simpa only [aEndSecondSector, hi, ite_false] using he₁, hI⟩

/-- On seam zero the A-end invariant approaches the exchanged puncture at least
as fast as the inverse modulus of the original bundle base (X l.496–519). -/
theorem seamZeroBarCollar_invariant_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Domain, let x := seamZeroBarCollar p
      256 < ‖filledBase x‖ →
      ‖filledBase x‖ * ‖(aEndChart x).1 ^ 2 * (aEndChart x).2 - 4‖ ≤ C := by
  obtain ⟨C, hC, hL⟩ := sector_bound K
  refine ⟨C,hC,fun p hr ↦ ?_⟩
  let x := seamZeroBarCollar p
  let w := filledBase x
  have hw : 1 < ‖w‖ := by linarith
  obtain ⟨f,e,he,hf,hsmall,hp⟩ := seamZeroBarCollar_outer_sheet p hr
  have ha : reads f (aEndChart x) := by
    rcases hp with ⟨hb,hx⟩ | ⟨hb,hx⟩
    · exact (congrArg (fun z ↦ reads f (aEndChart z)) hx).mpr (reads_first hf hb hw)
    · exact (congrArg (fun z ↦ reads f (aEndChart z)) hx).mpr (reads_second hf hb hw)
  obtain ⟨i,t,g,ht,hg,hI⟩ := ha
  have hn : ‖f - e‖ ≤ 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) hw.le).trans hsmall
  have h := hL i t ht g e he (hg.symm ▸ hn)
  rw [hg, hI] at h
  change ‖w‖ * ‖invariant (aEndChart x) - 4‖ ≤ C
  calc
    _ ≤ ‖w‖ * (C * ‖f - e‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = C * (‖f - e‖ * ‖w‖) := by ring
    _ ≤ C := mul_le_of_le_one_right hC hsmall

/-- A sufficiently low normal-height subcollar of seam three is disjoint from
the entire seam-zero collar in the filled core (X l.610–623). -/
theorem exists_disjoint_seamZero_seamThree_subcollar :
    ∃ R : ℝ, Disjoint (range seamZeroBarCollar)
      (seamThreeBarCollar '' {p : Domain | p.2.2 < R}) := by
  obtain ⟨C, hC, hbound⟩ := seamZeroBarCollar_invariant_bound
  let δ := 1 / (C + 2) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg C])
  refine ⟨unitLogit δ, Set.disjoint_left.mpr ?_⟩
  rintro x ⟨p,rfl⟩ ⟨v,hv,heq⟩
  let x := seamThreeBarCollar v
  let r := ‖filledBase x‖
  let z : ℂ := v.2.1
  let σ := unitSigmoid v.2.2
  have hr : 256 < r := seamThreeBarCollar_base_bound v
  have hr₁ : 1 < r := by linarith
  have hσ : σ ≤ δ := by
    have hh := unitSigmoid_strictMono (show v.2.2 < unitLogit δ from hv)
    rw [unitSigmoid_unitLogit hδ hδ₁] at hh
    exact hh.le
  have hx : x ∈ aEndChart.source := ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ v))).1
  have hrad : (Real.sqrt r)⁻¹ = (1 / 16 : ℝ) * σ * pantsTaper z := by
    change (Real.sqrt ‖filledBase x‖)⁻¹ = fiberSeamRadius _ _
    rw [← aEndChart_snd_eq_filledBase hx]
    exact seamThreeBarCollar_radius v
  have heI : (aEndChart x).1 ^ 2 * (aEndChart x).2 = 4 * z :=
    congrArg Prod.snd (seamThreeBarCollar_coordinates v)
  have h := hbound p (heq ▸ hr)
  change ‖filledBase (seamZeroBarCollar p)‖ * ‖(aEndChart (seamZeroBarCollar p)).1 ^ 2 *
    (aEndChart (seamZeroBarCollar p)).2 - 4‖ ≤ C at h
  rw [← heq] at h
  change r * ‖(aEndChart x).1 ^ 2 * (aEndChart x).2 - 4‖ ≤ C at h
  rw [heI, show 4 * z - 4 = 4 * (z - 1) by ring, norm_mul] at h
  norm_num at h
  have hz : r * ‖z - 1‖ ≤ C := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) (norm_nonneg (z - 1))]
  have hτ : (Real.sqrt r)⁻¹ ≤ σ * ‖z - 1‖ ^ 2 := by
    rw [hrad]
    have hσ₀ : 0 ≤ σ := (unitSigmoid_pos _).le
    calc
      _ ≤ σ * pantsTaper z := by nlinarith [mul_nonneg hσ₀ (pantsTaper_nonneg z)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pantsTaper_le_sub_one_sq z) hσ₀
  have hr₀ : 0 < r := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hr₀.le (norm_nonneg (z-1))) hz 2
  have hhi : (Real.sqrt r)⁻¹ * r ^ 2 ≤ 1 := calc
    _ ≤ (σ * ‖z - 1‖ ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg _)
    _ = σ * (r * ‖z - 1‖) ^ 2 := by ring
    _ ≤ σ * C ^ 2 := mul_le_mul_of_nonneg_left hsq (unitSigmoid_pos _).le
    _ ≤ δ * C ^ 2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
    _ ≤ 1 := by dsimp [δ]; rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]; nlinarith
  rw [inv_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hr₀)] at hhi
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hr₁.le)
  nlinarith [sq_nonneg (r - 1)]

end ExoticS4.KnotBar

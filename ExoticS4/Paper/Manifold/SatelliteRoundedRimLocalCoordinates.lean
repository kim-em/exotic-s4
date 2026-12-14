import ExoticS4.Paper.Manifold.SatelliteOuterSeamEndSide
import ExoticS4.Paper.Manifold.SatelliteOuterSeamWallBranch

/-!
# Common local coordinates for the rounded outer rim continuations

For the cuff attachments and the pair-of-pants product of Paper X, §2.2, lines 652–656, and
§2.4, lines 864–883, the end and wall continuations agree with the seam replacement at
nonpositive and nonnegative signed depths, respectively. The wall continuation gives common
local coordinates in the normalized pair of pants.
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli StandardMarking BarAtlas

private abbrev CylModel := (𝓡 1).prod 𝓘(ℝ, ℝ)
private abbrev Flat := 𝓘(ℝ, ℝ × ℝ)
private abbrev Diff := ℂ ≃ₘ[ℝ] ℂ

open private inverseRimAngle_facing from ExoticS4.Paper.Manifold.SatelliteOuterSeamWallBranch

/-- Given an odd satellite parameter, an endpoint, a chosen half of the pair of pants,
a winding number, a rounding parameter, a planar diffeomorphism fixing `0` and `1`,
and a lifted native angle strictly on the chosen side of the separating chord,
there are smooth local diffeomorphisms into the normalized pair of pants that agree
with the seam replacement on the nonpositive and nonnegative signed depth sides, respectively
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_roundedRim_pants_continuations (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : Diff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ)
    (hw : if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ L W : ℝ × ℝ → planarPants,
      IsLocalDiffeomorphAt Flat 𝓘(ℝ, ℂ) ∞ L (θ, 0) ∧
      IsLocalDiffeomorphAt Flat 𝓘(ℝ, ℂ) ∞ W (θ, 0) ∧
      ∀ᶠ v in 𝓝 (θ, (0 : ℝ)), ∃ q : fullOuterSeamDomain,
        q.val = (Circle.exp v.1, v.2) ∧ q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
        (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = L v) ∧
        (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = W v) := by
  let w := Circle.exp θ
  let d₀ : lowerEndAngularDepth := ⟨0, by constructor <;> norm_num⟩
  let J := isLocalDiffeomorph_subtype_val (n := ∞) («I» := 𝓘(ℝ, ℝ)) d₀
  let X (v : ℝ × ℝ) := (Circle.exp v.1, J.localInverse v.2)
  have hX : IsLocalDiffeomorphAt Flat CylModel ∞ X (θ, 0) := by
    change IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) _ _ _ _
    rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_circleExp θ).prodMap J.localInverse_isLocalDiffeomorphAt
  have hX₀ : X (θ, 0) = (w, d₀) := Prod.ext rfl (J.localInverse_left_inv J.localInverse_mem_target)
  let a := (rimAngleDiffeomorph b).symm w
  have ha := inverseRimAngle_facing b w hw
  obtain ⟨L, hL, hLe⟩ := exists_outerEndRim_replacement_germ p hp e b n s E h₀ h₁ a ha
  have ha₀ : rimAngleDiffeomorph b a = w := (rimAngleDiffeomorph b).apply_symm_apply w
  rw [ha₀] at hL hLe
  let P (v : Circle × lowerEndAngularDepth) : fullOuterSeamDomain := ⟨(v.1, v.2.val), by
    constructor <;> linarith [v.2.property.1, v.2.property.2]⟩
  have hP : IsLocalDiffeomorphAt CylModel CylModel ∞ P (w, d₀) := by
    refine IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) ?_
      (isLocalDiffeomorph_subtype_val («I» := CylModel) _) ?_
    · exact ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph w).prodMap
        (isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ)) d₀)
    · exact ((continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).continuousAt
  let q₀ : outerSeamWallBranchDomain e b n s :=
    ⟨P (w, d₀), outerSeamWallBranchDomain_mem_zero e b n s _ rfl hw⟩
  let B := isLocalDiffeomorph_subtype_val (n := ∞) («I» := CylModel) q₀
  let Y := P ∘ X
  have hY := hX.comp (hg := hX₀.symm ▸ hP)
  have hY₀ : Y (θ, 0) = q₀.val := congrArg P hX₀
  have hB := hY.comp (hg := hY₀.symm ▸ B.localInverse_isLocalDiffeomorphAt)
  have hB₀ : B.localInverse (Y (θ, 0)) = q₀ :=
    hY₀.symm ▸ B.localInverse_left_inv B.localInverse_mem_target
  let W := outerSeamWallBranch e b n s E h₀ h₁
  have hWloc := outerSeamWallBranch_local e b n s E h₀ h₁ q₀
  rw [← hB₀] at hWloc
  refine ⟨L ∘ X, W ∘ B.localInverse ∘ Y, hX.comp (hg := hX₀.symm ▸ hL),
    hB.comp (hg := hWloc), ?_⟩
  have hlow := hX.contMDiffAt.continuousAt.eventually (hX₀.symm ▸ hLe)
  have hwb := hY.contMDiffAt.continuousAt.preimage_mem_nhds (hY₀.symm ▸
    B.localInverse.open_source.mem_nhds B.localInverse_mem_source)
  have hj := (continuous_snd.continuousAt (x := (θ, (0 : ℝ)))).preimage_mem_nhds
    (J.localInverse.open_source.mem_nhds J.localInverse_mem_source)
  filter_upwards [hlow, hwb, hj] with v hl hb hjv
  let q := Y v
  have hv : (X v).2.val = v.2 := J.localInverse_right_inv hjv
  have hq : q.val = (Circle.exp v.1, v.2) := Prod.ext rfl hv
  have hh : (B.localInverse q).val = q := B.localInverse_right_inv hb
  have hl' (hd : v.2 ≤ 0) := hl q rfl (hv.symm ▸ hd)
  have hw' (hd : 0 ≤ v.2) := outerSeamWallBranch_eq_replacement p hp e b n s E h₀ h₁
    (B.localInverse q) (by rw [hh, hq]; exact hd)
  refine ⟨q, hq, ?_, fun hd ↦ (hl' hd).2, ?_⟩
  · rcases le_total v.2 0 with hd | hd
    · exact (hl' hd).1
    · simpa only [hh] using (hw' hd).1
  · intro hd
    exact hh ▸ (hw' hd).2

/-- Given a smooth local plane diffeomorphism fixing the nearby zero-depth line and sending
nearby negative depths on the vertical line through the base point to negative depths,
the derivative of its second coordinate in the signed depth direction is positive.
This applies to the rounded seam of Paper X, §2.2, lines 652–656, and §2.4, lines 864–883. -/
theorem signedNormalDeriv_pos {K : ℝ × ℝ → ℝ × ℝ} {θ : ℝ}
    (hK : IsLocalDiffeomorphAt Flat Flat ∞ K (θ, 0))
    (hzero : ∀ᶠ t : ℝ in 𝓝 θ, K (t, 0) = (t, 0))
    (hneg : ∀ᶠ t : ℝ in 𝓝 0, t < 0 → (K (θ, t)).2 < 0) :
    0 < deriv (fun t ↦ (K (θ, t)).2) 0 := by
  let A := fderiv ℝ K (θ, 0)
  have hA : HasFDerivAt K A (θ, 0) :=
    (hK.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have ht := hA.comp_hasDerivAt θ (show HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) θ from
    (hasDerivAt_id θ).prodMk (hasDerivAt_const _ _))
  have hs : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const _ _)
  have haxis : A (1, 0) = (1, 0) :=
    (ht.congr_of_eventuallyEq (hzero.mono fun t ht ↦ ht.symm)).unique hs
  have hd := hA.comp_hasDerivAt 0 (show HasDerivAt (fun t : ℝ ↦ (θ, t)) (0, 1) 0 from
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hg : HasDerivAt (fun t ↦ (K (θ, t)).2) (A (0, 1)).2 0 := hd.snd
  have hi := (hK.isInvertible_mfderiv (by simp)).injective
  rw [mfderiv_eq_fderiv] at hi
  change Function.Injective A at hi
  have hne : (A (0, 1)).2 ≠ 0 := by
    intro hz
    have he : A (0, 1) = A ((A (0, 1)).1 • (1, 0)) := by
      rw [map_smul, haxis]; exact Prod.ext (by simp) (by simpa using hz)
    have h := congrArg Prod.snd (hi he)
    simp at h
  have hbase := hzero.self_of_nhds
  have hlim := hg.tendsto_slope.mono_left (nhdsWithin_mono 0 (show Iio (0 : ℝ) ⊆ {0}ᶜ from
    fun t ht ↦ ne_of_lt ht))
  have hge : 0 ≤ (A (0, 1)).2 := by
    apply ge_of_tendsto hlim
    filter_upwards [hneg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field, hbase]
    simp only [sub_zero]
    exact (div_pos_of_neg_of_neg (ht ht') ht').le
  exact hg.deriv.symm ▸ lt_of_le_of_ne hge hne.symm

/-- Given an odd satellite parameter, an endpoint, a chosen half of the pair of pants,
a winding number, a rounding parameter, a planar diffeomorphism fixing `0` and `1`,
and a lifted native angle strictly on the chosen side of the separating chord,
the wall continuation `W` gives coordinates in which the end continuation is `W ∘ K`.
The local diffeomorphism `K` fixes the nearby zero-depth line and has positive signed
normal derivative at the base point. The continuations agree with the seam replacement
on their respective sides (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_roundedRim_common_coordinates (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : Diff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ)
    (hw : if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ (W : ℝ × ℝ → planarPants) (K : ℝ × ℝ → ℝ × ℝ),
      IsLocalDiffeomorphAt Flat 𝓘(ℝ, ℂ) ∞ W (θ, 0) ∧ IsLocalDiffeomorphAt Flat Flat ∞ K (θ, 0) ∧
      (∀ᶠ t : ℝ in 𝓝 θ, K (t, 0) = (t, 0)) ∧ 0 < deriv (fun d ↦ (K (θ, d)).2) 0 ∧
      (∀ᶠ v in 𝓝 (θ, (0 : ℝ)), ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
        q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
        (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = W (K v)) ∧
        (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = W v)) := by
  obtain ⟨L, W, hL, hW, hr⟩ := exists_roundedRim_pants_continuations p hp e b n s E h₀ h₁ θ hw
  let c := (θ, (0 : ℝ))
  have hz : L c = W c := by
    obtain ⟨_, _, _, hl, hw'⟩ := hr.self_of_nhds
    exact (hl le_rfl).symm.trans (hw' le_rfl)
  let K := hW.localInverse ∘ L
  have hK : IsLocalDiffeomorphAt Flat Flat ∞ K c :=
    hL.comp (hg := hz.symm ▸ hW.localInverse_isLocalDiffeomorphAt)
  have hKc : K c = c := by
    change hW.localInverse (L c) = c
    rw [hz]; exact hW.localInverse_left_inv hW.localInverse_mem_target
  have he : ∀ᶠ v in 𝓝 c, W (K v) = L v := by
    filter_upwards [hL.contMDiffAt.continuousAt.preimage_mem_nhds
      (hz.symm ▸ hW.localInverse.open_source.mem_nhds hW.localInverse_mem_source)] with v hv
    exact hW.localInverse_right_inv hv
  have hline : ContinuousAt (fun t : ℝ ↦ (t, (0 : ℝ))) θ :=
    continuousAt_id.prodMk continuousAt_const
  have ht : ∀ᶠ t : ℝ in 𝓝 θ, K (t, 0) = (t, 0) := by
    filter_upwards [hline.eventually hr, hline.eventually hW.localInverse_eventuallyEq_left]
      with t hr' hi
    obtain ⟨_, _, _, hl, hw'⟩ := hr'
    change hW.localInverse (L (t, 0)) = _
    rw [← hl le_rfl, hw' le_rfl]
    exact hi
  let P := fullOuterSeamPantsReplacement p hp e b n s E
  change ∀ᶠ v in 𝓝 c, _ at hr
  have hn : ∀ᶠ v in 𝓝 c, v.2 < 0 → (K v).2 < 0 := by
    filter_upwards [hr, hK.contMDiffAt.continuousAt.eventually (hKc.symm ▸ hr), he]
      with v hv hkv hcomp
    intro hd
    by_contra! hbad
    obtain ⟨q, hq, hm, hl, _⟩ := hv
    obtain ⟨q', hq', hm', _, hw'⟩ := hkv
    have hqq : q = q' := P.injOn hm hm' ((hl hd.le).trans (hcomp.symm.trans (hw' hbad).symm))
    have hdepth := congrArg Prod.snd ((hq.symm.trans (congrArg Subtype.val hqq)).trans hq')
    exact hd.not_ge (hdepth.symm ▸ hbad)
  have hver : ContinuousAt (fun d : ℝ ↦ (θ, d)) 0 := continuousAt_const.prodMk continuousAt_id
  refine ⟨W, K, hW, hK, ht, signedNormalDeriv_pos hK ht (hver.eventually hn), ?_⟩
  filter_upwards [hr, he] with v hv heq
  obtain ⟨q, hq, hm, hl, hw'⟩ := hv
  exact ⟨q, hq, hm, fun h ↦ (hl h).trans heq.symm, hw'⟩

/-- Given an odd satellite parameter, an endpoint, a chosen half of the pair of pants,
a winding number, a rounding parameter, a planar diffeomorphism fixing `0` and `1`,
and a lifted native angle strictly on the chosen side of the separating chord,
the two continuations agree with the seam replacement on their respective sides.
In the wall coordinates, the derivative of the end continuation's second coordinate
in the signed depth direction is positive throughout a neighborhood of the base point.
The wall continuation in those coordinates is the identity with signed normal derivative `1`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_roundedRim_signed_normal_derivatives (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : Diff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (θ : ℝ)
    (hw : if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4) :
    ∃ (W : ℝ × ℝ → planarPants) (K : ℝ × ℝ → ℝ × ℝ),
      IsLocalDiffeomorphAt Flat 𝓘(ℝ, ℂ) ∞ W (θ, 0) ∧ IsLocalDiffeomorphAt Flat Flat ∞ K (θ, 0) ∧
      (∀ᶠ t : ℝ in 𝓝 θ, K (t, 0) = (t, 0)) ∧
      ∀ᶠ v in 𝓝 (θ, (0 : ℝ)), 0 < deriv (fun d ↦ (K (v.1, d)).2) v.2 ∧
        deriv (fun d ↦ (id (v.1, d)).2) v.2 = 1 ∧
        ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = W (K v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = W v) := by
  obtain ⟨W, K, hW, hK, hz, hpos, hr⟩ :=
    exists_roundedRim_common_coordinates p hp e b n s E h₀ h₁ θ hw
  let f (v : ℝ × ℝ) := (K v).2
  have hf : ContDiffAt ℝ ∞ f (θ, 0) := contDiffAt_snd.comp _ hK.contMDiffAt.contDiffAt
  have hline {v : ℝ × ℝ} (hd : DifferentiableAt ℝ f v) :
      deriv (fun t ↦ f (v.1, t)) v.2 = (fderiv ℝ f v) (0, 1) := by
    obtain ⟨x, t⟩ := v
    exact (hd.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun r : ℝ ↦ (x, r)) (0, 1) t from
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  have hc := (hf.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0, 1) : ℝ × ℝ)))
  have hp₀ : 0 < (fderiv ℝ f (θ, 0)) (0, 1) := (hline (hf.differentiableAt (by simp))) ▸ hpos
  refine ⟨W, K, hW, hK, hz, ?_⟩
  filter_upwards [hr, hf.eventually_differentiableAt (by simp),
    hc.preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hp₀)] with v h hd hpv
  exact ⟨(hline hd).symm ▸ hpv, (hasDerivAt_id v.2).deriv, h⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

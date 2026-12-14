import ExoticS4.Paper.Manifold.SatelliteRoundedRimLocalCoordinates
import ExoticS4.Paper.Manifold.SatelliteOuterSeamEndSide
import ExoticS4.Paper.Manifold.SatelliteOuterSeamWallBranch

/-!
# Compatible outer rim coordinates on compact regular sets

The outer profile is injective on the zero-depth rim. Compactness gives a single
inverse near a compact set of regular phases and a uniform depth interval for the
common coordinates of the end and wall continuations. The cuff marking and pair-of-pants
product are those of Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli StandardMarking BarAtlas

private abbrev Model := (𝓡 1).prod 𝓘(ℝ,ℝ)

open private inverseRimAngle_facing from ExoticS4.Paper.Manifold.SatelliteOuterSeamWallBranch
open private facing_cont from ExoticS4.Paper.Manifold.SatelliteOuterSeamEndSide

/-- Given a compact set of strand phases satisfying `facing b w < 1 / 4`, a single
inverse of the native cylinder profile agrees with the smooth local inverse near
each phase at parameter one. At nearby nonpositive depths its radial parameter
is at most one (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_compact_outerProfile_inverse (b : Bool) (C : Set Circle) (hc : IsCompact C)
    (hreg : ∀ w ∈ C, facing b w < 1 / 4) :
    ∃ invProfile : Circle × ℝ → Circle × ℝ, ∀ w ∈ C,
      let q := (rimAngleDiffeomorph b w,(0:ℝ))
      invProfile q = (w,1) ∧ IsLocalDiffeomorphAt Model Model ∞ invProfile q ∧
      (∀ᶠ y in 𝓝 q, RadialAngle.outerProfileNativeCylinder b (invProfile y) = y ∧
        facing b (invProfile y).1 < 1 / 4 ∧ 1 / 6 < (invProfile y).2 ∧
        (y.2 ≤ 0 → (invProfile y).2 ≤ 1)) := by
  let R := RadialAngle.outerProfileNativeCylinder b
  let A := C ×ˢ ({1} : Set ℝ)
  have hA : IsCompact A := hc.prod isCompact_singleton
  have hinj : InjOn R A := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩ ⟨w',t'⟩ ⟨hw',ht'⟩ he
    obtain rfl : t = 1 := ht
    obtain rfl : t' = 1 := ht'
    change RadialAngle.outerProfileNativeCylinder b (w,1) =
      RadialAngle.outerProfileNativeCylinder b (w',1) at he
    rw [RadialAngle.outerProfileNativeCylinder_at_one b w (hreg _ hw),
      RadialAngle.outerProfileNativeCylinder_at_one b w' (hreg _ hw')] at he
    exact Prod.ext ((rimAngleDiffeomorph b).injective (congrArg Prod.fst he)) rfl
  have hloc : ∀ v ∈ A, IsLocalDiffeomorphAt Model Model ∞ R v := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    obtain rfl : t = 1 := ht
    exact RadialAngle.outerProfileNativeCylinder_local_at_one b w (hreg _ hw)
  obtain ⟨U, hU, hAU, hIU⟩ := hinj.exists_isOpen_superset hA
    (fun v hv ↦ (hloc v hv).contMDiffAt.continuousAt)
    (fun v hv ↦ by
      let L := hloc v hv
      refine ⟨L.localInverse.target,
        L.localInverse.open_target.mem_nhds L.localInverse_mem_target, ?_⟩
      intro x hx y hy he
      exact (L.localInverse_left_inv hx).symm.trans
        ((congrArg L.localInverse he).trans (L.localInverse_left_inv hy)))
  let invProfile := Function.invFunOn R U
  refine ⟨invProfile,?_⟩
  intro w hw q
  let L := RadialAngle.outerProfileNativeCylinder_local_at_one b w (hreg w hw)
  have he : R (w,1) = q := RadialAngle.outerProfileNativeCylinder_at_one b w (hreg w hw)
  have hm : (w,(1:ℝ)) ∈ U := hAU ⟨hw,rfl⟩
  have hL : L.localInverse q = (w,1) := he ▸ L.localInverse_left_inv L.localInverse_mem_target
  have hi : invProfile q = (w,1) := he ▸ hIU.leftInvOn_invFunOn hm
  have hD : IsLocalDiffeomorphAt Model Model ∞ L.localInverse q :=
    he ▸ L.localInverse_isLocalDiffeomorphAt
  have hn := hD.contMDiffAt.continuousAt.preimage_mem_nhds (hL.symm ▸ hU.mem_nhds hm)
  have hsq : q ∈ L.localInverse.source := by rw [← he]; exact L.localInverse_mem_source
  have hs := L.localInverse.open_source.mem_nhds hsq
  have hRightInverse : ∀ᶠ y in 𝓝 q, R (L.localInverse y) = y := by
    filter_upwards [hs] with y hy; exact L.localInverse_right_inv hy
  have hag : invProfile =ᶠ[𝓝 q] L.localInverse := by
    filter_upwards [hn,hRightInverse] with y hy hr
    exact (congrArg invProfile hr.symm).trans (hIU.leftInvOn_invFunOn hy)
  have hf : Continuous (fun v : Circle × ℝ ↦ facing b v.1) :=
    (facing_cont b).comp continuous_fst
  have hside := (hf.continuousAt (x := (w,(1:ℝ)))).preimage_mem_nhds
    ((isOpen_Iio (a := (1/4:ℝ))).mem_nhds (hreg w hw))
  have hfar := (continuous_snd.continuousAt (x := (w,(1:ℝ)))).preimage_mem_nhds
    ((isOpen_Ioi (a := (1/6:ℝ))).mem_nhds (by norm_num : (1/6:ℝ)<1))
  have hDi := hD.congr_of_eventuallyEq hag
  refine ⟨hi,hDi,?_⟩
  have hIc := hDi.contMDiffAt.continuousAt
  filter_upwards [hag,hRightInverse,hIc.preimage_mem_nhds (hi.symm ▸ hside),
    hIc.preimage_mem_nhds (hi.symm ▸ hfar),
    hIc.eventually (hi.symm ▸ outerProfileNativeCylinder_end_side b w (hreg w hw))]
    with y hy hr hb hf hneg
  have he' : R (invProfile y) = y := hy.symm ▸ hr
  exact ⟨he',hb,hf,fun hd ↦ hneg (by change (R (invProfile y)).2 ≤ 0; rw [he']; exact hd)⟩

open private endLevelDiff endLevel endStripAt from
  ExoticS4.Paper.Manifold.SatelliteOuterSeamEndSide
open private angular angular_one length length_pos from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open AnnulusEndpoint
open Classical in
private def totalStrip (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (b : Bool)
    (v : Circle × ℝ) : planarPants :=
  if h : v ∈ openStripParameters b then normalizedStripPoint E h₀ h₁ b ⟨v,h⟩
  else ⟨2,by constructor <;> norm_num⟩

private theorem totalStrip_local (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (b : Bool) (x : openStripParameters b) :
    IsLocalDiffeomorphAt Model 𝓘(ℝ,ℂ) ∞ (totalStrip E h₀ h₁ b) x.val := by
  apply IsLocalDiffeomorphAt.of_comp_right (e := Subtype.val) _
    (isLocalDiffeomorph_subtype_val («I» := Model) x)
  have he : totalStrip E h₀ h₁ b ∘ Subtype.val = normalizedStripPoint E h₀ h₁ b :=
    funext fun y ↦ dite_eq_left y.property
  rw [he]; exact normalizedStripPoint_local E h₀ h₁ b x

/-- Given a supplied planar diffeomorphism `E` fixing `0` and `1` and a compact set of native
phases strictly on the chosen side of the separating chord, the end and wall continuations in
cylinder coordinates are `W ∘ K` and `W`. They agree with the seam replacement at nearby
nonpositive and nonnegative depths, respectively (Paper X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
theorem exists_compact_outerRim_cylinder_branches (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (C : Set Circle) (hc : IsCompact C)
    (hreg : ∀ w ∈ C, if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4) :
    ∃ (W : Circle × ℝ → planarPants) (K : Circle × ℝ → Circle × ℝ),
      ∀ w ∈ C, let c := (w,(0:ℝ))
      IsLocalDiffeomorphAt Model 𝓘(ℝ,ℂ) ∞ W c ∧ IsLocalDiffeomorphAt Model Model ∞ K c ∧
      K c = c ∧ ∀ᶠ v in 𝓝 c, ∃ q : fullOuterSeamDomain, q.val = v ∧
        q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
        (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = W (K v)) ∧
        (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = W v) := by
  classical
  let D := fullOuterWallStripDiffeomorph e b n s
  let S := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (endLevelDiff e)
  let A := (rimAngleDiffeomorph b).symm
  obtain ⟨J,hJ⟩ := exists_compact_outerProfile_inverse b (A '' C) (hc.image A.continuous)
    (by rintro _ ⟨w,hw,rfl⟩; exact inverseRimAngle_facing b w (hreg _ hw))
  let d₀ : lowerEndAngularDepth := ⟨0,by constructor <;> norm_num⟩
  let B := isLocalDiffeomorph_subtype_val (n := ∞) («I» := 𝓘(ℝ,ℝ)) d₀
  let X (v : Circle × ℝ) := (v.1,B.localInverse v.2)
  let V (v : Circle × lowerEndAngularDepth) := (v.1,v.2.val)
  let U := lowerEndUnroundDiffeomorph s
  let T := V ∘ U ∘ X
  let K := D.symm ∘ S ∘ J ∘ T
  let N := totalStrip E h₀ h₁ b
  let W := N ∘ D
  refine ⟨W,K,?_⟩
  intro w hw c
  have ha := inverseRimAngle_facing b w (hreg _ hw)
  have hA := hJ (A w) ⟨w,hw,rfl⟩
  dsimp only at hA
  rw [show rimAngleDiffeomorph b (A w) = w from
    (rimAngleDiffeomorph b).apply_symm_apply w] at hA
  obtain ⟨hj,hjD,hJInverse⟩ := hA
  have hxD : IsLocalDiffeomorphAt Model Model ∞ X c :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph w).prodMap
      B.localInverse_isLocalDiffeomorphAt
  have hx : X c = (w,d₀) := Prod.ext rfl (B.localInverse_left_inv B.localInverse_mem_target)
  have hu : U (w,d₀) = (w,d₀) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change angular (length ((1-s.val)*0)/length 0) _ = _
    rw [mul_zero,div_self (length_pos (by norm_num)).ne',angular_one]
  have hvD : IsLocalDiffeomorphAt Model Model ∞ V (w,d₀) :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph w).prodMap
      (isLocalDiffeomorph_subtype_val d₀)
  have hT : T c = c := by change V (U (X c)) = _; rw [hx,hu]
  have hTD : IsLocalDiffeomorphAt Model Model ∞ T c :=
    hxD.comp (hg := hx.symm ▸ ((U.isLocalDiffeomorph (w,d₀)).comp (hg := hu.symm ▸ hvD)))
  let q₀ : fullOuterSeamDomain := ⟨c,by constructor <;> norm_num [c]⟩
  have hD₀ : D c = S (A w,1) := by
    have hh := fullOuterWallStripDiffeomorph_apply_zero e b n s q₀ rfl
    refine hh.trans (Prod.ext rfl ?_)
    change (endpointHeight e:ℝ)-1/2 = endLevel e 1
    cases e <;> norm_num [endpointHeight,endLevel]
  let z := endStripAt e b (A w) ha 1
  have hmD : D c = z.val := hD₀
  have hWD : IsLocalDiffeomorphAt Model 𝓘(ℝ,ℂ) ∞ W c :=
    (D.isLocalDiffeomorph c).comp (hg := hmD.symm ▸ totalStrip_local E h₀ h₁ b z)
  have hKD : IsLocalDiffeomorphAt Model Model ∞ K c :=
    ((hTD.comp (hg := hT.symm ▸ hjD)).comp (hg := S.isLocalDiffeomorph _)).comp
      (hg := D.symm.isLocalDiffeomorph _)
  have hK : K c = c := by
    change D.symm (S (J (T c))) = c
    rw [hT,hj,← hD₀,D.symm_apply_apply]
  refine ⟨hWD,hKD,hK,?_⟩
  have hwb := D.continuous.continuousAt.preimage_mem_nhds ((openStripParameters b).isOpen.mem_nhds
    (show D c ∈ openStripParameters b from hmD.symm ▸ z.property))
  have hdB := (continuous_snd.continuousAt (x := c)).preimage_mem_nhds
    (B.localInverse.open_source.mem_nhds B.localInverse_mem_source)
  change ∀ᶠ v in 𝓝 c, _ at hJInverse
  filter_upwards [hTD.contMDiffAt.continuousAt.eventually (hT.symm ▸ hJInverse),hwb,hdB]
    with v he hwall hdv
  have hxv : (X v).2.val = v.2 := B.localInverse_right_inv hdv
  let q : fullOuterSeamDomain := ⟨v,by
    have hh := (X v).2.property
    change -(1/32:ℝ) < (X v).2.val ∧ (X v).2.val < 1/32 at hh
    rw [hxv] at hh
    constructor <;> linarith [hh.1,hh.2]⟩
  let P := fullOuterSeamPantsReplacement p hp e b n s E
  have hWallAgreement (hd : 0 ≤ v.2) : q ∈ P.source ∧ P q = W v := by
    let x : outerSeamWallBranchDomain e b n s := ⟨q,hwall⟩
    obtain ⟨hm,heq⟩ := outerSeamWallBranch_eq_replacement p hp e b n s E h₀ h₁ x hd
    refine ⟨hm,heq.trans ?_⟩
    change _ = (if h : D v ∈ openStripParameters b
      then normalizedStripPoint E h₀ h₁ b ⟨D v, h⟩ else _)
    split_ifs with h
    · rfl
    · exact (h hwall).elim
  have hEndAgreement (hd : v.2 ≤ 0) : q ∈ P.source ∧ P q = W (K v) := by
    have hq := lowerEndUnroundDiffeomorph_eq s (X v) q (Prod.ext rfl hxv.symm) (hxv.symm ▸ hd)
    have htn : (T v).2 ≤ 0 := by change (X v).2.val ≤ 0; rw [hxv]; exact hd
    let u : I := ⟨(J (T v)).2,by constructor <;> first | exact he.2.2.2 htn | linarith [he.2.2.1]⟩
    let y := endStripAt e b (J (T v)).1 he.2.1 u
    have hphys := fullOuterSeamSourcePoint_end_profile p hp e b n s E h₀ h₁ _
      he.2.1 u he.2.2.1.le q hd (hq.symm.trans he.1.symm)
    have hW : W (K v) = normalizedStripPoint E h₀ h₁ b y := by
      change N (D (D.symm (S (J (T v))))) = _
      rw [D.apply_symm_apply]
      change totalStrip E h₀ h₁ b y.val = _
      exact dite_eq_left y.property
    let H := normalizedChart p hp n s b E
    let Z := normalizedStripPoint E h₀ h₁ b y
    have hz : Z.val ∈ H.target := by
      rw [normalizedChart_target p hp n s b E h₀ h₁]; exact Z.property
    change H.symm Z.val = _ at hphys
    have hm := H.map_target hz
    rw [hphys] at hm
    have hmem : q ∈ P.source := by
      rw [fullOuterSeamPantsReplacement_source p hp e b n s E h₀ h₁]; exact hm
    refine ⟨hmem,hW.symm ▸ Subtype.ext ?_⟩
    exact (fullOuterSeamPantsReplacement_val p hp e b n s E hmem).trans
      ((congrArg H hphys.symm).trans (H.right_inv hz))
  exact ⟨q,rfl,(le_total v.2 0).elim (fun h ↦ (hEndAgreement h).1) (fun h ↦ (hWallAgreement h).1),
    fun h ↦ (hEndAgreement h).2,fun h ↦ (hWallAgreement h).2⟩

private abbrev FlatModel := 𝓘(ℝ,ℝ × ℝ)
private def cover (v : ℝ × ℝ) : Circle × ℝ := (Circle.exp v.1,v.2)

private theorem cover_local (v : ℝ × ℝ) : IsLocalDiffeomorphAt FlatModel Model ∞ cover v := by
  change IsLocalDiffeomorphAt 𝓘(ℝ,ℝ × ℝ) _ _ _ _
  rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact (isLocalDiffeomorphAt_circleExp v.1).prodMap
    ((Diffeomorph.refl _ ℝ ∞).isLocalDiffeomorph v.2)

private def phaseRatio (K : Circle × ℝ → Circle × ℝ) (v : ℝ × ℝ) :=
  (K (cover v)).1 / (cover v).1

private def rimLift (K : Circle × ℝ → Circle × ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1+((phaseRatio K v : Circle) : ℂ).arg,(K (cover v)).2)

private theorem cover_rimLift (K : Circle × ℝ → Circle × ℝ) : cover ∘ rimLift K = K ∘ cover := by
  funext v
  refine Prod.ext ?_ rfl
  change Circle.exp (v.1+_) = _
  rw [Circle.exp_add,Circle.exp_arg]
  change (cover v).1 * ((K (cover v)).1 / (cover v).1) = _
  simp

private theorem rimLift_fixed {K : Circle × ℝ → Circle × ℝ} {v : ℝ × ℝ}
    (h : K (cover v) = cover v) :
    rimLift K v = v := by
  simp only [rimLift,phaseRatio,h,div_self',Circle.coe_one,Complex.arg_one,add_zero]
  rfl

private theorem rimLift_local {K : Circle × ℝ → Circle × ℝ} {v : ℝ × ℝ} (hf : K (cover v) = cover v)
    (hK : IsLocalDiffeomorphAt Model Model ∞ K (cover v)) :
    IsLocalDiffeomorphAt FlatModel FlatModel ∞ (rimLift K) v := by
  have hc := (cover_local v).contMDiffAt.continuousAt
  have hphase : ContinuousAt (phaseRatio K) v :=
    (continuousAt_fst.comp (hK.contMDiffAt.continuousAt.comp hc)).div' (continuousAt_fst.comp hc)
  have he : phaseRatio K v = 1 := by simp [phaseRatio,hf]
  have harg := Complex.continuousAt_arg (x := ((phaseRatio K v : Circle) : ℂ))
    (by rw [he]; exact Complex.one_mem_slitPlane)
  apply IsLocalDiffeomorphAt.of_comp_left (f := cover) _ (cover_local _) _
  · rw [cover_rimLift]; exact (cover_local v).comp (hg := hK)
  · exact (continuousAt_fst.add (harg.comp (x := v)
      (f := fun z ↦ ((phaseRatio K z : Circle) : ℂ))
      ((continuous_subtypeVal (p := fun z : ℂ ↦ z ∈ Metric.sphere 0 1)).continuousAt.comp
        (x := v) (f := phaseRatio K) hphase))).prodMk
      (continuousAt_snd.comp (hK.contMDiffAt.continuousAt.comp hc))

private def normalRow (F : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) := (fderiv ℝ (fun x ↦ (F x).2) v) (0,1)

private theorem normalRow_eq {F : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (h : IsLocalDiffeomorphAt FlatModel FlatModel ∞ F v) :
    normalRow F v = deriv (fun d ↦ (F (v.1,d)).2) v.2 := by
  rcases v with ⟨x,t⟩
  have hd := (contDiffAt_snd.comp _ h.contMDiffAt.contDiffAt).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun r : ℝ ↦ (x,r)) (0,1) t from
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv.symm

private theorem normalRow_continuousAt {F : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (h : IsLocalDiffeomorphAt FlatModel FlatModel ∞ F v) : ContinuousAt (normalRow F) v :=
  ((contDiffAt_snd.comp _ h.contMDiffAt.contDiffAt).continuousAt_fderiv (by simp)).clm_apply
    continuousAt_const

private theorem rimLift_uniform_data {W : Circle × ℝ → planarPants} {K : Circle × ℝ → Circle × ℝ}
    {P : OpenPartialHomeomorph fullOuterSeamDomain planarPants} {θ : ℝ}
    (hW : IsLocalDiffeomorphAt Model 𝓘(ℝ, ℂ) ∞ W (cover (θ, 0)))
    (hK : IsLocalDiffeomorphAt Model Model ∞ K (cover (θ, 0)))
    (hf : K (cover (θ, 0)) = cover (θ, 0))
    (hr : ∀ᶠ v in 𝓝 (cover (θ, 0)), ∃ q : fullOuterSeamDomain, q.val = v ∧ q ∈ P.source ∧
      (v.2 ≤ 0 → P q = W (K v)) ∧ (0 ≤ v.2 → P q = W v)) :
    let F := rimLift K
    let B := W ∘ cover
    IsLocalDiffeomorphAt FlatModel 𝓘(ℝ, ℂ) ∞ B (θ, 0) ∧
    IsLocalDiffeomorphAt FlatModel FlatModel ∞ F (θ, 0) ∧
    0 < normalRow F (θ,0) ∧
    ∀ᶠ v in 𝓝 (θ,(0:ℝ)), (v.2 = 0 → F v = v) ∧ ∃ q : fullOuterSeamDomain,
      q.val = cover v ∧ q ∈ P.source ∧ (v.2 ≤ 0 → P q = B (F v)) ∧ (0 ≤ v.2 → P q = B v) := by
  intro F B
  have hB := (cover_local (θ,0)).comp (hg := hW)
  have hF := rimLift_local hf hK
  have hF₀ := rimLift_fixed hf
  change F (θ,0) = (θ,0) at hF₀
  have hAgreement := (cover_local (θ,0)).contMDiffAt.continuousAt.eventually hr
  have hargs : ∀ᶠ v in 𝓝 (θ,(0:ℝ)), ∃ q : fullOuterSeamDomain,
      q.val = cover v ∧ q ∈ P.source ∧ (v.2 ≤ 0 → P q = B (F v)) ∧ (0 ≤ v.2 → P q = B v) := by
    filter_upwards [hAgreement] with v hv
    obtain ⟨q,hq,hm,hl,hw⟩ := hv
    exact ⟨q,hq,hm,fun h ↦ (hl h).trans (congrArg W (congrFun (cover_rimLift K) v).symm),hw⟩
  have hinj : hB.localInverse.target ∈ 𝓝 (θ, (0 : ℝ)) :=
    hB.localInverse.open_target.mem_nhds hB.localInverse_mem_target
  have hnear := hF.contMDiffAt.continuousAt
  have hinj' : hB.localInverse.target ∈ 𝓝 (F (θ,0)) := by rw [hF₀]; exact hinj
  have hzero : ∀ᶠ v in 𝓝 (θ,(0:ℝ)), v.2 = 0 → F v = v := by
    filter_upwards [hargs,hinj,hnear.preimage_mem_nhds hinj'] with v hv h₁ h₂
    intro hz
    obtain ⟨_,_,_,hl,hw'⟩ := hv
    have hh := (hl hz.le).symm.trans (hw' hz.ge)
    exact (hB.localInverse_left_inv h₂).symm.trans
      ((congrArg hB.localInverse hh).trans (hB.localInverse_left_inv h₁))
  have hneg : ∀ᶠ v in 𝓝 (θ,(0:ℝ)), v.2 < 0 → (F v).2 < 0 := by
    filter_upwards [hargs,hnear.eventually (hF₀.symm ▸ hargs)] with v hv hfv
    intro hd
    by_contra! hbad
    obtain ⟨q,hq,hm,hl,_⟩ := hv
    obtain ⟨q',hq',hm',_,hw'⟩ := hfv
    have hh := P.injOn hm hm' ((hl hd.le).trans (hw' hbad).symm)
    have hdepth := congrArg Prod.snd ((hq.symm.trans (congrArg Subtype.val hh)).trans hq')
    exact hd.not_ge (hdepth.symm ▸ hbad)
  have ht : ContinuousAt (fun t : ℝ ↦ (t,(0:ℝ))) θ := continuousAt_id.prodMk continuousAt_const
  have hd : ContinuousAt (fun d : ℝ ↦ (θ,d)) 0 := continuousAt_const.prodMk continuousAt_id
  refine ⟨hB,hF,?_,hzero.and hargs⟩
  rw [normalRow_eq hF]
  exact signedNormalDeriv_pos hF ((ht.eventually hzero).mono fun _ h ↦ h rfl) (hd.eventually hneg)

private theorem cover_shift (x t : ℝ) : cover (x+2*Real.pi,t) = cover (x,t) := by
  refine Prod.ext ?_ rfl
  change Circle.exp (x+2*Real.pi) = _
  rw [Circle.exp_add,Circle.exp_two_pi,mul_one]; rfl

/-- Given a supplied planar diffeomorphism `E` fixing `0` and `1`, a compact set of regular lifted
angles, and a positive bound `R`, the end and wall continuations agree with the seam replacement on
their respective sides in one open product neighborhood with depth interval `(-r, r)` and
`0 < r < R`. The transition lift fixes the zero-depth line there, commutes with translation by
`2 * Real.pi`, and has a uniform positive lower bound for its signed normal derivative on the
product neighborhood (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_uniform_roundedRim_coordinates (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (C : Set ℝ) (hc : IsCompact C)
    (hreg : ∀ θ ∈ C, if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (F : ℝ × ℝ → ℝ × ℝ) (A : Set ℝ) (r m : ℝ),
      IsOpen A ∧ C ⊆ A ∧ 0 < r ∧ r < R ∧ 0 < m ∧
      (∀ θ d, B (θ+2*Real.pi,d) = B (θ,d) ∧ F (θ+2*Real.pi,d) = F (θ,d)+(2*Real.pi,0)) ∧
      ∀ v ∈ A ×ˢ Ioo (-r) r,
        IsLocalDiffeomorphAt FlatModel 𝓘(ℝ, ℂ) ∞ B v ∧
        IsLocalDiffeomorphAt FlatModel FlatModel ∞ F v ∧
        m < deriv (fun d ↦ (F (v.1,d)).2) v.2 ∧ (v.2 = 0 → F v = v) ∧
        ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1,v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v) := by
  let P := fullOuterSeamPantsReplacement p hp e b n s E
  obtain ⟨W,K,hK⟩ := exists_compact_outerRim_cylinder_branches p hp e b n s E h₀ h₁
    (Circle.exp '' C) (hc.image Circle.exp.continuous)
    (by rintro _ ⟨θ,hθ,rfl⟩; exact hreg _ hθ)
  let B := W ∘ cover
  let F := rimLift K
  let agrees (v : ℝ × ℝ) := (v.2 = 0 → F v = v) ∧ ∃ q : fullOuterSeamDomain,
    q.val = cover v ∧ q ∈ P.source ∧ (v.2 ≤ 0 → P q = B (F v)) ∧ (0 ≤ v.2 → P q = B v)
  have hbase (θ : ℝ) (hθ : θ ∈ C) :
      IsLocalDiffeomorphAt FlatModel 𝓘(ℝ, ℂ) ∞ B (θ, 0) ∧
      IsLocalDiffeomorphAt FlatModel FlatModel ∞ F (θ, 0) ∧
      0 < normalRow F (θ,0) ∧ ∀ᶠ v in 𝓝 (θ,(0:ℝ)), agrees v := by
    obtain ⟨hW,hK',hf,hr⟩ := hK (Circle.exp θ) ⟨θ,hθ,rfl⟩
    exact rimLift_uniform_data (P := P) hW hK' hf hr
  have hcN : ContinuousOn (fun θ ↦ normalRow F (θ,0)) C := by
    intro θ hθ
    exact ((normalRow_continuousAt (hbase θ hθ).2.1).comp (x := θ) (f := fun t : ℝ ↦ (t,(0:ℝ)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ θ ∈ C, m < normalRow F (θ,0) := by
    rcases C.eq_empty_or_nonempty with h|h
    · exact ⟨1,zero_lt_one,by simp [h]⟩
    obtain ⟨θ,hθ,hmin⟩ := hc.exists_isMinOn h hcN
    exact ⟨normalRow F (θ,0)/2,half_pos (hbase θ hθ).2.2.1,fun t ht ↦
      (half_lt_self (hbase θ hθ).2.2.1).trans_le (hmin ht)⟩
  obtain ⟨m,hm,hlower⟩ := hm
  let good := {v : ℝ × ℝ | IsLocalDiffeomorphAt FlatModel 𝓘(ℝ,ℂ) ∞ B v ∧
    IsLocalDiffeomorphAt FlatModel FlatModel ∞ F v ∧ m < normalRow F v ∧ agrees v}
  have hline : C ×ˢ ({0} : Set ℝ) ⊆ interior good := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    obtain rfl : t = 0 := ht
    obtain ⟨hb,hf,_,hr⟩ := hbase θ hθ
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hb.eventually,hf.eventually,(normalRow_continuousAt hf).preimage_mem_nhds
      ((isOpen_Ioi (a := m)).mem_nhds (hlower θ hθ)),hr] with v h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨A, T, hA, hT, hCA, h₀T, hAT⟩ :=
    generalized_tube_lemma hc isCompact_singleton isOpen_interior hline
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hT 0 (h₀T rfl)
  let r := min (δ/2) (R/2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hR)
  refine ⟨B,F,A,r,m,hA,hCA,hr,(min_le_right ..).trans_lt (half_lt_self hR),hm,?_,?_⟩
  · intro θ d
    constructor
    · exact congrArg W (cover_shift θ d)
    · change (θ+2*Real.pi+_,(K (cover (θ+2*Real.pi,d))).2) = (_,_) + (2*Real.pi,0)
      simp only [phaseRatio,cover_shift,Prod.mk_add_mk,add_zero]
      congr 1; ring
  · rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    have hrδ : r < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
    have htT : t ∈ T := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨(neg_lt_neg hrδ).trans ht.1,ht.2.trans hrδ⟩)
    obtain ⟨hb,hf,hm',hz,hAgreement⟩ := interior_subset (hAT ⟨hθ,htT⟩)
    exact ⟨hb,hf,(normalRow_eq hf) ▸ hm',hz,hAgreement⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

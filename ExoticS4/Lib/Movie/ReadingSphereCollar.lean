/-
The first geometric cut of an enlarged reading ball (F l.587–601, 692–713).
-/
module

public import ExoticS4.Lib.Movie.ActualCutBands
public import ExoticS4.Lib.Movie.FramedCutCollar
import ExoticS4.Lib.Lasagna.Ball
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.RegularValue.NormSq

/-!
# Framed outer cuts in a reading chart

Choose a concentric outer sphere transverse to the actual continued sheet.
A global smooth defining function for the sphere lets the framed cut collar
use the original normal equation at the entire cut.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter Metric TauCeti
open scoped ContDiff Manifold Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- A smooth radius function near the controlled closed ball. Its values
strictly between zero and the squared outer radius cut out the original
concentric spheres, with no additional components outside the chart
(F l.589–598, 692–713). -/
private theorem exists_readingRadius {β : E4 → X} {U : Set E4} {b : ℝ}
    (hb : 0 < b) (hU : IsOpen U) (hball : closedBall (0 : E4) b ⊆ U)
    (hinj : InjOn β U) (hlocal : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ β U) :
    ∃ q : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ q ∧
      ∀ r : ℝ, 0 < r → r < b →
        q ⁻¹' {r ^ 2} = β '' sphere 0 r ∧ IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) q (r ^ 2) := by
  let Φ := hlocal.partialDiffeomorphOfInjOn hU hinj
  have hsource : Φ.source = U := hlocal.partialDiffeomorphOfInjOn_source hU hinj
  have hΦ : (Φ : E4 → X) = β := hlocal.coe_partialDiffeomorphOfInjOn hU hinj
  let K := Φ '' closedBall (0 : E4) b
  have hK : IsClosed K := ((isCompact_closedBall (0 : E4) b).image_of_continuousOn
    (Φ.contMDiffOn_toFun.continuousOn.mono (hsource.symm ▸ hball))).isClosed
  have hKTarget : K ⊆ Φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact Φ.map_source (hsource.symm ▸ hball hz)
  obtain ⟨χ, hχ, h01, hsupport, hone⟩ :=
    hK.exists_contMDiff_tsupport_subset_eq_one_iff (I := 𝓡 4) Φ.open_target hKTarget
  let q := fun x => χ x * ‖Φ.symm x‖ ^ 2 + (1 - χ x) * b ^ 2
  have hq : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ q := by
    intro x
    by_cases hx : x ∈ Φ.target
    · exact ((hχ x).mul ((contDiff_norm_sq ℝ).contDiffAt.comp_contMDiffAt
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hx)))).add
        ((contMDiffAt_const.sub (hχ x)).mul contMDiffAt_const)
    · refine (contMDiffAt_const (c := b ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [(show IsClosed (tsupport χ) from isClosed_closure).isOpen_compl.mem_nhds
        (show x ∉ tsupport χ from fun h => hx (hsupport h))]
        with y hy
      simp [q, image_eq_zero_of_notMem_tsupport hy]
  have hOn {x : X} (hx : x ∈ K) : q x = ‖Φ.symm x‖ ^ 2 := by
    simp [q, (hone x).mp hx]
  have hLower {x : X} (hx : x ∉ K) : b ^ 2 ≤ q x := by
    by_cases hxt : x ∈ Φ.target
    · have hn : b < ‖Φ.symm x‖ := by
        by_contra! he
        exact hx ⟨Φ.symm x, mem_closedBall_zero_iff.mpr he, Φ.right_inv hxt⟩
      have hsq : b ^ 2 ≤ ‖Φ.symm x‖ ^ 2 := by nlinarith
      have hmul := mul_nonneg (h01 x).1 (sub_nonneg.mpr hsq)
      dsimp [q]
      nlinarith
    · have hχ0 := image_eq_zero_of_notMem_tsupport (fun h => hxt (hsupport h))
      simp [q, hχ0]
  refine ⟨q, hq, fun r hr hrb => ?_⟩
  have fiber : q ⁻¹' {r ^ 2} = Φ '' sphere 0 r := by
    ext x
    constructor
    · intro hx
      have hxq : q x = r ^ 2 := hx
      have hxK : x ∈ K := by
        by_contra h
        exact (not_le_of_gt (by nlinarith : r ^ 2 < b ^ 2)) (hxq ▸ hLower h)
      have hn : ‖Φ.symm x‖ = r := by
        have := (hOn hxK).symm.trans hxq
        nlinarith [norm_nonneg (Φ.symm x)]
      exact ⟨Φ.symm x, mem_sphere_zero_iff_norm.mpr hn, Φ.right_inv (hKTarget hxK)⟩
    · rintro ⟨z, hz, rfl⟩
      have hzBall := (sphere_subset_closedBall hz : z ∈ closedBall (0 : E4) r)
      have hzK := closedBall_subset_closedBall hrb.le hzBall
      have hzU := hsource.symm ▸ hball hzK
      change q (Φ z) = r ^ 2
      exact (hOn ⟨z, hzK, rfl⟩).trans ((congrArg (fun w : E4 => ‖w‖ ^ 2) (Φ.left_inv hzU)).trans
        (congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp hz)))
  refine ⟨hΦ ▸ fiber, isRegularValue_iff.mpr (fun x hx => ?_)⟩
  obtain ⟨z, hz, rfl⟩ := fiber ▸ (show x ∈ q ⁻¹' {r ^ 2} from hx)
  have hzB : z ∈ ball (0 : E4) b := mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrb)
  have hzU : z ∈ Φ.source := hsource.symm ▸ hball (ball_subset_closedBall hzB)
  have hzTarget := Φ.map_source hzU
  have hInv : ContinuousAt (fun y => Φ.symm y) (Φ z) :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hzTarget)).continuousAt
  have hzPre : Φ.symm (Φ z) ∈ ball (0 : E4) b := (Φ.left_inv hzU).symm ▸ hzB
  have hnear : ∀ᶠ y in 𝓝 (Φ z), Φ.symm y ∈ ball (0 : E4) b ∧ y ∈ Φ.target :=
    (hInv.eventually (isOpen_ball.mem_nhds hzPre)).and (Φ.open_target.mem_nhds hzTarget)
  have hqNear : q =ᶠ[𝓝 (Φ z)] (fun y : E4 => ‖y‖ ^ 2) ∘ Φ.symm :=
    hnear.mono fun y hy => hOn ⟨Φ.symm y, ball_subset_closedBall hy.1, Φ.right_inv hy.2⟩
  have hreg : IsRegularPoint (𝓡 4) 𝓘(ℝ, ℝ) (fun y : E4 => ‖y‖ ^ 2) (Φ.symm (Φ z)) :=
    (isRegularValue_norm_sq (pow_ne_zero 2 hr.ne')).isRegularPoint
      (congrArg (· ^ 2) ((congrArg norm (Φ.left_inv hzU)).trans
        (mem_sphere_zero_iff_norm.mp hz)))
  have hLocal := Φ.symm.isLocalDiffeomorphAt _ _ _ hzTarget
  exact ((hLocal.isRegularPoint_comp_iff (by simp)).mpr hreg).congr_of_eventuallyEq hqNear

/-- Select a transverse concentric sphere strictly outside the original unit
ball and strictly inside the available shell. This cut is regular in the
ambient manifold and on the actual framed filling, and misses the closed
labelled input balls (F l.587–598, 692–713). -/
theorem exists_transverse_readingSphere (F : Filling H X o c) {β : E4 → X}
    {U : Set E4} {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hU : IsOpen U)
    (hball : closedBall (0 : E4) b ⊆ U) (hinj : InjOn β U)
    (hloc : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z)
    (hclear : Disjoint (β '' {z | a < ‖z‖ ∧ ‖z‖ < b}) (closedInputRegion F)) :
    ∃ r ∈ Ioo a b, ∃ height : X → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height ∧
      height ⁻¹' {0} = β '' sphere 0 r ∧ Disjoint (height ⁻¹' {0}) (closedInputRegion F) ∧
      IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0 ∧
      ∀ x ∈ F.surface.carrier, height x = 0 →
        Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)) := by
  have hapos : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨q, hq, hfiber⟩ :=
    exists_readingRadius (hapos.trans hab) hU hball hinj (fun z => hloc z z.property)
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  let := C.chartedSpace
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  obtain ⟨t, htreg, ht⟩ := (C.dense_regularValues_normal q hq).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hsq)
  let r := Real.sqrt t
  have htpos : 0 < t := (sq_nonneg a).trans_lt ht.1
  have hrt : r ^ 2 = t := Real.sq_sqrt htpos.le
  have hrpos : 0 < r := Real.sqrt_pos_of_pos htpos
  have hr : r ∈ Ioo a b := by
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  let height := fun x => q x - t
  have hheight : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height := hq.sub contMDiff_const
  have hLevel : height ⁻¹' {0} = q ⁻¹' {t} := Set.ext fun x => sub_eq_zero
  have hsphere : height ⁻¹' {0} = β '' sphere 0 r :=
    hLevel.trans (hrt ▸ (hfiber r hrpos hr.2).1)
  have hdisj : Disjoint (height ⁻¹' {0}) (closedInputRegion F) := hsphere.symm ▸
    hclear.mono_left (image_mono fun z hz =>
      show ‖z‖ ∈ Ioo a b from (mem_sphere_zero_iff_norm.mp hz).symm ▸ hr)
  have hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0 := isRegularValue_iff.mpr (fun x hx =>
    isRegularPoint_iff_surjective_mvfderiv.mpr (by
      change Function.Surjective (mvfderiv (𝓡 4) (fun y => q y - t) x)
      rw [mvfderiv_sub_const]
      have hqt : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) q t := hrt ▸ (hfiber r hrpos hr.2).2
      exact isRegularPoint_iff_surjective_mvfderiv.mp
        (hqt.isRegularPoint (sub_eq_zero.mp hx))))
  refine ⟨r, hr, height, hheight, hsphere, hdisj, hreg, fun x hx hzero => ?_⟩
  let y : C.sheet.carrier := ⟨x, C.cover hx, F.isFramedSurface.f_eq_zero x hx⟩
  apply (C.isRegularPoint_normal_iff height hheight y).mp
  rw [isRegularPoint_iff_surjective_mvfderiv, show (fun z : C.sheet.carrier => height z) =
    (fun z : C.sheet.carrier => q z - t) from rfl, mvfderiv_sub_const]
  exact isRegularPoint_iff_surjective_mvfderiv.mp
    (htreg.isRegularPoint (x := y) (sub_eq_zero.mp hzero))

/-- A reading sphere disjoint from the closed input balls has an entire
outer annulus disjoint from them in the same oriented chart. The original
ball interior may contain inputs (F l.587–598, 698–701). -/
theorem exists_ballFree_readingShell (F : Filling H X o c) {β : E4 → X}
    (hβ : IsBallChart o β)
    (clear : Disjoint (β '' sphere (0 : E4) 1) (closedInputRegion F)) :
    ∃ (b : ℝ) (U : Set E4), 1 < b ∧ IsOpen U ∧ closedBall (0 : E4) b ⊆ U ∧
      InjOn β U ∧
      (∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z ∧
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o β z) ∧
      Disjoint (β '' {z | 1 < ‖z‖ ∧ ‖z‖ < b}) (closedInputRegion F) := by
  obtain ⟨U, hU, hunit, hinj, hloc⟩ := hβ
  have hcont : ContinuousOn β U := fun z hz => (hloc z hz).1.contMDiffAt.continuousAt.continuousWithinAt
  let V := U ∩ β ⁻¹' (closedInputRegion F)ᶜ
  have hV : IsOpen V := hcont.isOpen_inter_preimage hU
    (isCompact_closedInputRegion F).isClosed.isOpen_compl
  have hcover : closedBall (0 : E4) 1 ⊆ ball 0 1 ∪ V := fun z hz =>
    (lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz)).elim
      (fun h => .inl (mem_ball_zero_iff.mpr h))
      (fun h => .inr ⟨hunit hz,
        Set.disjoint_left.mp clear ⟨z, mem_sphere_zero_iff_norm.mpr h, rfl⟩⟩)
  obtain ⟨b, hb, hball⟩ := exists_larger_ball ((isOpen_ball.union hV).inter hU)
    (fun z hz => ⟨hcover hz, hunit hz⟩)
  let r := (1 + b) / 2
  have hr : 1 < r := by linarith [show r = (1 + b) / 2 from rfl]
  have hrb : r < b := by linarith [show r = (1 + b) / 2 from rfl]
  refine ⟨r, U, hr, hU, fun z hz => (hball (closedBall_subset_ball hrb hz)).2,
    hinj, hloc, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases (hball (mem_ball_zero_iff.mpr (hz.2.trans hrb))).1 with h | h
  · exact ((mem_ball_zero_iff.mp h).not_gt hz.1).elim
  · exact h.2

/-- In a ball-free shell of an oriented reading chart, the new round cut
has a stationary open collar disjoint even in closure from the original
support ball and all closed input balls. Its actual framed retraction
preserves both the carrier and the ordered equation on a neighbourhood of
the entire cut link (F l.589–598, 692–713). -/
theorem exists_framed_outerReadingCollar (F : Filling H X o c) {β : E4 → X}
    {U : Set E4} {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hU : IsOpen U)
    (hball : closedBall (0 : E4) b ⊆ U) (hinj : InjOn β U)
    (hloc : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o β z)
    (hclear : Disjoint (β '' {z | a < ‖z‖ ∧ ‖z‖ < b}) (closedInputRegion F)) :
    ∃ (γ : E4 → X) (E : TopologicalSpace.Opens X), IsBallChart o γ ∧
      β '' closedBall (0 : E4) 1 ⊆ γ '' ball 0 1 ∧ γ '' sphere 0 1 ⊆ E ∧
      Disjoint (closure (E : Set X)) (β '' closedBall (0 : E4) 1 ∪ closedInputRegion F) ∧
      ∃ (ρ : X → X) (W : Set X), ContMDiff (𝓡 4) (𝓡 4) ∞ ρ ∧ IsOpen W ∧
        (∀ x ∈ γ '' sphere 0 1, ρ x = x) ∧
        (∀ x ∈ E, ρ x ∈ γ '' sphere 0 1) ∧
        F.surface.carrier ∩ γ '' sphere 0 1 ⊆ W ∧ W ⊆ E ∧
        (∀ x ∈ W, (x ∈ F.surface.carrier ↔ ρ x ∈ F.surface.carrier) ∧
          F.surface.f (ρ x) = F.surface.f x) := by
  obtain ⟨r, hr, height, hsmooth, hsphere, hdisj, hreg, hjoint⟩ :=
    exists_transverse_readingSphere F ha hab hU hball hinj (fun z hz => (hloc z hz).1) hclear
  have hr₁ : 1 < r := ha.trans_lt hr.1
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  let scale := scaleDiffeo r hr₀
  let γ := β ∘ scale
  have scaleNorm (z : E4) : ‖scale z‖ = r * ‖z‖ := by
    simp [scale, norm_smul, abs_of_pos hr₀]
  have scale_mem (z : E4) (hz : z ∈ closedBall 0 1) : scale z ∈ U :=
    hball (mem_closedBall_zero_iff.mpr (by
      rw [scaleNorm]
      exact (mul_le_of_le_one_right hr₀.le (mem_closedBall_zero_iff.mp hz)).trans hr.2.le))
  have hγ : IsBallChart o γ :=
    ⟨scale ⁻¹' U, hU.preimage scale.toHomeomorph.continuous, scale_mem,
      hinj.comp scale.injective.injOn (fun _ hz => hz), fun z hz =>
        ⟨(scale.isLocalDiffeomorph z).comp (hg := (hloc (scale z) hz).1),
          (hloc (scale z) hz).2.comp (isOrientationPreservingAt_scaleDiffeo r hr₀ z)⟩⟩
  have hin {z : E4} (hz : z ∈ closedBall 0 1) : scale.symm z ∈ ball 0 1 := by
    apply mem_ball_zero_iff.mpr
    have h := scaleNorm (scale.symm z)
    rw [scale.apply_symm_apply] at h
    nlinarith [mem_closedBall_zero_iff.mp hz]
  have hs {z : E4} : z ∈ sphere 0 1 ↔ scale z ∈ sphere 0 r := by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, scaleNorm]
    exact ⟨fun h => (congrArg (r * ·) h).trans (mul_one r),
      fun h => mul_left_cancel₀ hr₀.ne' (h.trans (mul_one r).symm)⟩
  have hcut : height ⁻¹' {0} = γ '' sphere 0 1 := by
    rw [hsphere, image_comp]
    congr 1
    exact Set.ext fun z => ⟨fun hz => ⟨scale.symm z,
      hs.mpr ((scale.apply_symm_apply z).symm ▸ hz), scale.apply_symm_apply z⟩,
      fun ⟨w, hw, he⟩ => he ▸ hs.mp hw⟩
  obtain ⟨ρ, hρ, hρfix, V, hV, hCV, hρzero, W, hW, hCW, hWV, hframe⟩ :=
    exists_framedCutRetraction F.surface F.isFramedSurface height hsmooth hreg hjoint
  let K := β '' closedBall (0 : E4) 1 ∪ closedInputRegion F
  have hβc : ContinuousOn β (closedBall (0 : E4) 1) := fun z hz =>
    let hd := (hloc z (hball (closedBall_subset_closedBall (hr₁.trans hr.2).le hz))).1
    hd.contMDiffAt.continuousAt.continuousWithinAt
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn hβc).isClosed.union
      (isCompact_closedInputRegion F).isClosed
  have hsupp : Disjoint (height ⁻¹' {0}) (β '' closedBall (0 : E4) 1) := by
    rw [hsphere, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hzU := hball (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hz))
    have hwU := hball (closedBall_subset_closedBall (hr₁.trans hr.2).le hw)
    exact (not_le_of_gt hr₁) ((mem_sphere_zero_iff_norm.mp hz) ▸
      (mem_closedBall_zero_iff.mp (hinj hwU hzU he ▸ hw) : ‖z‖ ≤ 1))
  have hCK : height ⁻¹' {0} ⊆ V ∩ Kᶜ := fun x hx =>
    ⟨hCV hx, (Set.disjoint_left.mp (disjoint_union_right.mpr ⟨hsupp, hdisj⟩) hx ·)⟩
  obtain ⟨E, hE, hCE, hEV⟩ := normal_exists_closure_subset
    (isClosed_singleton.preimage hsmooth.continuous) (hV.inter hK.isOpen_compl) hCK
  obtain ⟨Z, hZ, hFZ, hgerm⟩ := F.isFramedSurface.exists_open_germ
  let W' := W ∩ (Z ∩ ρ ⁻¹' Z) ∩ (E ∩ ρ ⁻¹' E)
  have hEW : E ⊆ Kᶜ := fun x hx => (hEV (subset_closure hx)).2
  have noHole {x : X} (hx : x ∈ E) : x ∉ ⋃ i, F.chart i '' ball (0 : E4) 1 :=
    fun h => hEW hx (.inr (mem_iUnion.mpr (let ⟨i, hi⟩ := mem_iUnion.mp h
      ⟨i, image_mono ball_subset_closedBall hi⟩)))
  have zero_iff {x : X} (hx : x ∈ Z) (hxe : x ∈ E) :
      x ∈ F.surface.carrier ↔ F.surface.f x = 0 :=
    ⟨F.isFramedSurface.f_eq_zero x, fun h => ((hgerm x hx).2 h).resolve_right (noHole hxe)⟩
  refine ⟨γ, ⟨E, hE⟩, hγ, ?_, hcut ▸ hCE,
    Set.disjoint_left.mpr (fun _ hx => (hEV hx).2), ρ, W', hρ,
    (hW.inter (hZ.inter (hZ.preimage hρ.continuous))).inter
      (hE.inter (hE.preimage hρ.continuous)),
    fun x hx => hρfix x (show x ∈ height ⁻¹' {0} from hcut.symm ▸ hx),
    fun x hx => hcut ▸ (hρzero x (hEV (subset_closure hx)).1 : ρ x ∈ height ⁻¹' {0}),
    ?_, fun _ hx => hx.2.1, fun x hx => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨scale.symm z, hin hz, congrArg β (scale.apply_symm_apply z)⟩
  · intro x hx
    have hxc : x ∈ height ⁻¹' {0} := hcut.symm ▸ hx.2
    have he : ρ x = x := hρfix x hxc
    exact ⟨⟨hCW ⟨hx.1, hxc⟩, hFZ hx.1,
      show ρ x ∈ Z from by simpa only [he] using hFZ hx.1⟩,
      hCE hxc, show ρ x ∈ E from by simpa only [he] using hCE hxc⟩
  · have he := hframe hx.1.1
    exact ⟨(zero_iff hx.1.2.1 hx.2.1).trans
      ((congrArg (· = 0) he.symm).to_iff.trans (zero_iff hx.1.2.2 hx.2.2).symm), he⟩

end ExoticS4.Movie

module

public import ExoticS4.Lib.Movie.RelativeProjectionBranches
public import ExoticS4.Lib.Movie.WhitneyCubicHeight
import ExoticS4.Lib.Movie.DistinctHeightRealization
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-! # Relative realization of the Reidemeister I height condition -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Filter Set TauCeti ContinuousLinearMap ProjectionDividedDifference
open scoped ContDiff Manifold Topology NNReal

local notation "E" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "W" => FlagProjectionSpace
local notation "I" => 𝓘(ℝ, FlagSourcePlane)
local notation "J" => 𝓘(ℝ, FlagAmbientSpace)
local notation "Q" => 𝓘(ℝ, FlagProjectionSpace)

private abbrev heightDepth (w : V) : E := (w.1.2.2, w.2)
private abbrev planar (w : V) : E := (w.1.1, w.1.2.1)

private def planarLift : E →L[ℝ] V :=
  ((fst ℝ ℝ ℝ).prod ((snd ℝ ℝ ℝ).prod 0)).prod 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The local pair of sheets at a Reidemeister I event is parametrized by
squared half-separation in depth, with nonzero derivative of the actual
movie height at the branch (F l.587–605). -/
def HasReidemeisterOneHeight (e : M → V) (x : M) : Prop :=
  ∃ (C : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x) (m : ℝ → E),
    m 0 = ((e x).1.2.2, (e x).2) ∧ ContDiffAt ℝ ∞ m 0 ∧
    deriv (fun ξ => (m ξ).1) 0 ≠ 0 ∧
    ∀ᶠ z : E × ℝ in 𝓝 (((e x).1.2.2, (e x).2), 0), z.2 ≠ 0 →
      let yPlus := C.localInverse (z.1.1, z.1.2 + z.2)
      let yMinus := C.localInverse (z.1.1, z.1.2 - z.2)
      yPlus ≠ yMinus ∧ ((e yPlus).1 = (e yMinus).1 ↔ m (z.2 ^ 2) = z.1)


/-- At a branch satisfying the Reidemeister I height condition, the actual
movie height determines the midpoint depth and the squared half-separation
of the local pair. A negative value of that squared-separation function
excludes a double point at the corresponding nearby height (F l.587–605). -/
theorem HasReidemeisterOneHeight.exists_height_parameters {e : M → V} {x : M}
    (h : HasReidemeisterOneHeight e x) :
    ∃ (C : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x)
      (separationSq midpointDepth : ℝ → ℝ),
      separationSq (e x).1.2.2 = 0 ∧ midpointDepth (e x).1.2.2 = (e x).2 ∧
      ContDiffAt ℝ ∞ separationSq (e x).1.2.2 ∧
      ContDiffAt ℝ ∞ midpointDepth (e x).1.2.2 ∧
      deriv separationSq (e x).1.2.2 ≠ 0 ∧
      ∀ᶠ z : E × ℝ in 𝓝 (((e x).1.2.2, (e x).2), 0), z.2 ≠ 0 →
        let yPlus := C.localInverse (z.1.1, z.1.2 + z.2)
        let yMinus := C.localInverse (z.1.1, z.1.2 - z.2)
        yPlus ≠ yMinus ∧ ((e yPlus).1 = (e yMinus).1 ↔
          separationSq z.1.1 = z.2 ^ 2 ∧ midpointDepth z.1.1 = z.1.2) := by
  obtain ⟨C, m, hm, hs, hd, hPair⟩ := h
  let φ (t : ℝ) := (m t).1
  let L := (LinearEquiv.smulOfNeZero ℝ ℝ (deriv φ 0) hd).toContinuousLinearEquiv
  have hφ : ContDiffAt ℝ ∞ φ 0 := hs.fst
  have hD : HasFDerivAt φ (L : ℝ →L[ℝ] ℝ) 0 := by
    convert ((hφ.differentiableAt (by simp)).hasDerivAt.hasFDerivAt) using 1
    ext
    exact mul_comm _ _
  let σ := hφ.localInverse hD (by simp)
  have hσ : ContDiffAt ℝ ∞ σ (φ 0) := hφ.to_localInverse hD (by simp)
  have hσ₀ : σ (φ 0) = 0 := hφ.localInverse_apply_image hD (by simp)
  have hσD : HasDerivAt σ (L.symm 1) (φ 0) :=
    ((hφ.hasStrictFDerivAt hD (by simp)).to_localInverse.hasFDerivAt).hasDerivAt
  have hφ₀ : φ 0 = (e x).1.2.2 := congrArg Prod.fst hm
  have hσEq : ∀ᶠ w in 𝓝 (φ 0), φ (σ w) = w :=
    (hφ.hasStrictFDerivAt hD (by simp)).eventually_right_inverse
  have hleft : ∀ᶠ w in 𝓝 (0 : ℝ), σ (φ w) = w :=
    (hφ.hasStrictFDerivAt hD (by simp)).eventually_left_inverse
  refine ⟨C, σ, (fun t => (m (σ t)).2), hφ₀ ▸ hσ₀, ?_, hφ₀ ▸ hσ, ?_, ?_, ?_⟩
  · rw [← hφ₀]
    change (m (σ (φ 0))).2 = (e x).2
    rw [hσ₀, hm]
  · rw [← hφ₀]
    have hmSmooth : ContDiffAt ℝ ∞ (fun t => (m t).2) (σ (φ 0)) := hσ₀.symm ▸ hs.snd
    exact hmSmooth.comp (φ 0) hσ
  · rw [← hφ₀, hσD.deriv]
    exact fun hn => one_ne_zero (L.symm.injective (hn.trans (map_zero _).symm))
  · have hH : Tendsto (fun z : E × ℝ => z.1.1) (𝓝 (((e x).1.2.2, (e x).2), 0))
          (𝓝 (φ 0)) :=
        continuous_fst.fst.tendsto' _ _ hφ₀.symm
    have hSq : Tendsto (fun z : E × ℝ => z.2 ^ 2) (𝓝 (((e x).1.2.2, (e x).2), 0)) (𝓝 0) :=
      (continuous_snd.pow 2).tendsto' _ _ (by simp)
    filter_upwards [hPair, hH.eventually hσEq, hSq.eventually hleft] with z hz hright hleft hu
    refine ⟨(hz hu).1, (hz hu).2.trans ?_⟩
    constructor
    · intro h
      have hHeight : φ (z.2 ^ 2) = z.1.1 := congrArg Prod.fst h
      have hSqEq := (congrArg σ hHeight).symm.trans hleft
      exact ⟨hSqEq, by rw [hSqEq, h]⟩
    · rintro ⟨hSqEq, hDepthEq⟩
      exact Prod.ext (by change φ (z.2 ^ 2) = z.1.1; rwa [← hSqEq])
        (by rwa [hSqEq] at hDepthEq)


private theorem hasReidemeisterOneHeight_of_planarGraph {e : M → V} {x : M}
    (C : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x)
    {f : E → E} (hf : f =ᶠ[𝓝 (heightDepth (e x))] planar ∘ e ∘ C.localInverse)
    {m : ℝ → E} (hm : m 0 = heightDepth (e x)) (hs : ContDiffAt ℝ ∞ m 0)
    (hd : deriv (fun ξ => (m ξ).1) 0 ≠ 0)
    (hPair : ∀ᶠ z : E × ℝ in 𝓝 (heightDepth (e x), 0), z.2 ≠ 0 →
      (f (z.1.1, z.1.2 + z.2) = f (z.1.1, z.1.2 - z.2) ↔ m (z.2 ^ 2) = z.1)) :
    HasReidemeisterOneHeight e x := by
  let q := heightDepth (e x)
  let k := C.localInverse
  refine ⟨C, m, hm, hs, hd, ?_⟩
  have hPlus : Tendsto (fun z : E × ℝ => (z.1.1, z.1.2 + z.2)) (𝓝 (q, 0)) (𝓝 q) :=
    (show Continuous (fun z : E × ℝ => (z.1.1, z.1.2 + z.2)) by fun_prop).tendsto' _ _ (by simp)
  have hMinus : Tendsto (fun z : E × ℝ => (z.1.1, z.1.2 - z.2)) (𝓝 (q, 0)) (𝓝 q) :=
    (show Continuous (fun z : E × ℝ => (z.1.1, z.1.2 - z.2)) by fun_prop).tendsto' _ _ (by simp)
  have hSource := k.open_source.mem_nhds C.localInverse_mem_source
  filter_upwards [hPlus.eventually (hf.and hSource), hMinus.eventually (hf.and hSource), hPair]
    with z hplus hminus hPair hu
  let yPlus := k (z.1.1, z.1.2 + z.2)
  let yMinus := k (z.1.1, z.1.2 - z.2)
  have hcoord₁ : heightDepth (e yPlus) = (z.1.1, z.1.2 + z.2) :=
    C.localInverse_right_inv hplus.2
  have hcoord₂ : heightDepth (e yMinus) = (z.1.1, z.1.2 - z.2) :=
    C.localInverse_right_inv hminus.2
  have hne : yPlus ≠ yMinus := by
    intro h
    have hcoord := hcoord₁.symm.trans ((congrArg (heightDepth ∘ e) h).trans hcoord₂)
    have hdepth := congrArg Prod.snd hcoord
    exact hu (by change z.1.2 + z.2 = z.1.2 - z.2 at hdepth; linarith)
  refine ⟨hne, ?_⟩
  have hh := (congrArg Prod.fst hcoord₁).trans (congrArg Prod.fst hcoord₂).symm
  have hProj : (e yPlus).1 = (e yMinus).1 ↔ planar (e yPlus) = planar (e yMinus) :=
    ⟨congrArg (fun w : W => (w.1, w.2.1)), fun h =>
      Prod.ext (congrArg (fun p : E => p.1) h) (Prod.ext (congrArg (fun p : E => p.2) h) hh)⟩
  change (e yPlus).1 = (e yMinus).1 ↔ _
  have hEq : f (z.1.1, z.1.2 + z.2) = f (z.1.1, z.1.2 - z.2) ↔
      planar (e yPlus) = planar (e yMinus) := by
    rw [hplus.1, hminus.1]
    rfl
  exact hProj.trans (hEq.symm.trans (hPair hu))

private theorem cubicLateral_depthDerivative {f : E → E} (hf : ContDiff ℝ ∞ f)
    (a z : E) :
    fderiv ℝ (cubicLateral f a) z (0, 1) = fderiv ℝ f z (0, 1) + (3 * z.2 ^ 2) • a := by
  have h := ((snd ℝ ℝ ℝ).hasFDerivAt (x := z).pow 3).smul_const a
  have hd := ((hf.differentiable (by simp) z).hasFDerivAt.add h).fderiv
  rw [show fderiv ℝ (cubicLateral f a) z = _ from hd]
  simp

private theorem fderiv_translate (f : E → E) (hf : ContDiff ℝ ∞ f) (v z : E) :
    fderiv ℝ (fun w => f (w + v)) z = fderiv ℝ f (z + v) := by
  have h := ((hf.differentiable (by simp) (z + v)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const v)).fderiv
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using h

private theorem cubicLateral_transverse (f : E → E) (hf : ContDiff ℝ ∞ f)
    (a : E) :
    fderiv ℝ (fun z => fderiv ℝ (cubicLateral f a) z (0, 1)) 0 =
      fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0 := by
  have h : HasFDerivAt (𝕜 := ℝ) (fun z : E => (3 * z.2 ^ 2) • a) 0 0 := by
    simpa using ((((snd ℝ ℝ ℝ).hasFDerivAt (x := (0 : E))).pow 2).const_smul
      (3 : ℝ)).smul_const a
  simp_rw [cubicLateral_depthDerivative hf]
  have hs := (hf.contDiff_fderiv_apply (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).comp
    (contDiff_id.prodMk (contDiff_const (c := ((0, 1) : E))))
  exact ((hs.differentiable (by simp) 0).hasFDerivAt.add h).fderiv.trans (add_zero _)

private theorem eventually_cubicLateral_unique_branch {f : E → E} (hf : ContDiff ℝ ∞ f)
    (h0 : fderiv ℝ f 0 (0, 1) = 0)
    (hInv : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0).IsInvertible) :
    ∃ N : Set E, IsOpen N ∧ 0 ∈ N ∧
      ∀ᶠ a : E in 𝓝 0, ∀ z ∈ N, fderiv ℝ (cubicLateral f a) z (0, 1) = 0 ↔ z = 0 := by
  let S (z : E) := fderiv ℝ f z (0, 1)
  let F (p : E × E) := (p.1, S p.2 + (3 * p.2.2 ^ 2) • p.1)
  have hS : ContDiff ℝ ∞ S := (hf.contDiff_fderiv_apply
    (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk
    ((hS.comp contDiff_snd).add (show ContDiff ℝ ∞
      (fun p : E × E => (3 * p.2.2 ^ 2) • p.1) by fun_prop))
  have hpert : HasFDerivAt (𝕜 := ℝ) (fun p : E × E => (3 * p.2.2 ^ 2) • p.1) 0 0 := by
    have h := (((snd ℝ ℝ ℝ).hasFDerivAt (x := ((0 : E × E).2))).comp
      (0 : E × E) ((snd ℝ E E).hasFDerivAt (x := (0 : E × E))))
    have hd : HasFDerivAt (𝕜 := ℝ) (fun p : E × E => 3 * p.2.2 ^ 2) 0 0 := by
      simpa using (h.pow 2).const_mul (3 : ℝ)
    change HasFDerivAt (𝕜 := ℝ)
      ((fun p : E × E => (3 : ℝ) * p.2.2 ^ 2) • (Prod.fst : E × E → E)) 0 0
    simpa using hd.smul ((fst ℝ E E).hasFDerivAt (x := (0 : E × E)))
  have hDS := (hS.differentiable (by simp) 0).hasFDerivAt.comp
    (0 : E × E) (snd ℝ E E).hasFDerivAt
  have hFD := (fst ℝ E E).hasFDerivAt.prodMk (hDS.add hpert)
  have hinj : Injective (fderiv ℝ F 0) := by
    rw [(show HasFDerivAt F _ 0 from hFD).fderiv]
    intro u v h
    change (u.1, fderiv ℝ S 0 u.2 + 0) = (v.1, fderiv ℝ S 0 v.2 + 0) at h
    have h₁ := congrArg (fun p : E × E => p.1) h
    have h₂ := congrArg (fun p : E × E => p.2) h
    exact Prod.ext h₁ (hInv.injective (by simpa [S] using h₂))
  let K := 𝓘(ℝ, E × E)
  have hlocal : IsLocalDiffeomorphAt K K ∞ F 0 :=
    isLocalDiffeomorphAt_of_injective_mfderiv hF.contMDiff.contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp)
      (by rw [mfderiv_eq_fderiv]; exact hinj) rfl
  obtain ⟨O, hO, hOinj⟩ := hlocal.exists_mem_nhds_injOn
  obtain ⟨U, N, hU, hU₀, hN, hN₀, hSub⟩ := mem_nhds_prod_iff'.mp
    (show O ∈ 𝓝 ((0 : E), (0 : E)) from hO)
  refine ⟨N, hN, hN₀, Filter.Eventually.mono (p := fun a => a ∈ U)
    (hU.mem_nhds hU₀) fun a ha z hz => ?_⟩
  rw [cubicLateral_depthDerivative hf]
  constructor
  · intro hz₀
    have h := hOinj (hSub (mk_mem_prod ha hz)) (hSub (mk_mem_prod ha hN₀))
      (Prod.ext rfl (by simpa [F, S, h0] using hz₀))
    exact congrArg Prod.snd h
  · rintro rfl
    simp [h0]

private theorem transverse_cubicLateral_in_coordinates {g : M → V} (hg : ContMDiff I J ∞ g)
    {x : M} (C : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) x)
    {f : E → E} (hf : ContDiff ℝ ∞ f)
    (hInv : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0).IsInvertible) (a : E)
    (hGraph : (fun z => cubicLateral f a (z - heightDepth (g x))) =ᶠ[𝓝 (heightDepth (g x))]
      planar ∘ g ∘ C.localInverse) :
    IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
  let q := heightDepth (g x)
  let fA (z : E) := cubicLateral f a (z - q)
  have hCubic : ContDiff ℝ ∞ (cubicLateral f a) := by unfold cubicLateral; fun_prop
  have hfA : ContDiff ℝ ∞ fA := by unfold fA; fun_prop
  let D (z : E) := fderiv ℝ fA z (0, 1)
  have hsD : ContDiff ℝ ∞ D := (hfA.contDiff_fderiv_apply
    (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hsC : ContDiff ℝ ∞ (fun z => fderiv ℝ (cubicLateral f a) z (0, 1)) :=
    (hCubic.contDiff_fderiv_apply (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hD (z : E) : D z = fderiv ℝ (cubicLateral f a) (z - q) (0, 1) := by
    change fderiv ℝ fA z (0, 1) = _
    simp only [fA, sub_eq_add_neg]
    rw [fderiv_translate _ hCubic]
  have hInvD : (fderiv ℝ D q).IsInvertible := by
    have hEq : D = fun z => fderiv ℝ (cubicLateral f a) (z + -q) (0, 1) :=
      funext fun z => by simpa only [sub_eq_add_neg] using hD z
    rw [hEq, fderiv_translate _ hsC, add_neg_cancel, cubicLateral_transverse f hf]
    exact hInv
  have hLoc : IsLocalDiffeomorphAt I I ∞ D q :=
    isLocalDiffeomorphAt_of_injective_mfderiv hsD.contMDiff.contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp)
      (by rw [mfderiv_eq_fderiv]; exact hInvD.injective) rfl
  apply (IsLocalDiffeomorphAt.comp (hf := C) (hg := hLoc)).congr_of_eventuallyEq
  have hEq : ∀ᶠ z in 𝓝 q, D z = projectionDepthDerivative g (C.localInverse z) := by
    filter_upwards [hGraph.eventuallyEq_nhds, C.localInverse.open_source.mem_nhds
      C.localInverse_mem_source] with z hz hs
    exact projectionDepthDerivative_in_planarGraph hg C hs hz
  have hc := (hg.continuous.fst.snd.snd.prodMk hg.continuous.snd).continuousAt (x := x)
  filter_upwards [hc.tendsto.eventually hEq, C.localInverse.open_target.mem_nhds
    C.localInverse_mem_target] with y hy hky
  change projectionDepthDerivative g y = D ((heightDepth ∘ g) y)
  change D ((heightDepth ∘ g) y) = projectionDepthDerivative g (C.localInverse
    ((heightDepth ∘ g) y)) at hy
  rw [C.localInverse_left_inv hky] at hy
  exact hy.symm

private theorem exists_supported_planarDisplacement {b : V → ℝ} (hb : ContDiff ℝ ∞ b)
    {L : ℝ≥0} (hL : LipschitzWith L b) {a : E} (ha : ‖planarLift a‖₊ * L < 1) :
    ∃ Φ : Diffeotopy J ∞ V,
      (∀ t w, Φ (t, w) = w + Real.smoothTransition (t : ℝ) • (b w • planarLift a)) ∧
      (∀ t w, heightDepth (Φ (t, w)) = heightDepth w) := by
  let u (w : V) := b w • planarLift a
  have hLip : LipschitzWith (‖planarLift a‖₊ * L) u := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, show u y - u z = (b y - b z) • planarLift a from
      (sub_smul (b y) (b z) (planarLift a)).symm, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    simpa only [NNReal.coe_mul, coe_nnNorm, mul_comm ‖planarLift a‖, mul_assoc] using
      mul_le_mul_of_nonneg_right (hL.dist_le_mul y z) (norm_nonneg (planarLift a))
  obtain ⟨Φ, hΦ⟩ := exists_displacementDiffeotopy (u := u)
    (hb.smul contDiff_const) hLip ha
  refine ⟨Φ, hΦ, fun t w => ?_⟩
  rw [hΦ]
  change (_ + Real.smoothTransition (t : ℝ) * (b w * 0),
    _ + Real.smoothTransition (t : ℝ) * (b w * 0)) = _
  simp

private theorem exists_smooth_planarGraph {e : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (C : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x)
    (hZero : projectionDepthDerivative e x = 0)
    (hTrans : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) x) :
    let q := heightDepth (e x)
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 q] planar ∘ e ∘ C.localInverse ∧
      fderiv ℝ f q (0, 1) = 0 ∧ (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) q).IsInvertible := by
  let c := heightDepth ∘ e
  let q := c x
  let k := C.localInverse
  let p := planar ∘ e ∘ k
  have hq : q ∈ k.source := C.localInverse_mem_source
  have hkq : k q = x := C.localInverse_left_inv C.localInverse_mem_target
  have hp : ContDiffOn ℝ ∞ p k.source :=
    ((show ContDiff ℝ ∞ planar by unfold planar; fun_prop).contMDiff.comp
      he |>.comp_contMDiffOn k.contMDiffOn).contDiffOn
  obtain ⟨f, hf, -, hfEq⟩ := exists_contDiff_extension_near_compact hp k.open_source
    (isCompact_singleton (x := q)) (singleton_subset_iff.mpr hq)
  have hfNear : f =ᶠ[𝓝 q] p := hfEq q (mem_singleton q)
  have hs : (fun z => fderiv ℝ f z (0, 1)) =ᶠ[𝓝 q] projectionDepthDerivative e ∘ k := by
    filter_upwards [hfNear.eventuallyEq_nhds, k.open_source.mem_nhds hq] with z hz hsrc
    exact projectionDepthDerivative_in_planarGraph he C hsrc hz
  have hz : fderiv ℝ f q (0, 1) = 0 :=
    hs.eq_of_nhds.trans ((congrArg (projectionDepthDerivative e) hkq).trans hZero)
  have hInv : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) q).IsInvertible := by
    have hK : IsLocalDiffeomorphAt I I ∞ k q :=
      isLocalDiffeomorphAt_of_eqOn hq (fun _ _ => rfl)
    have ht : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) (k q) := hkq.symm ▸ hTrans
    have hLoc := (IsLocalDiffeomorphAt.comp (hf := hK) (hg := ht)).congr_of_eventuallyEq hs
    have h := hLoc.isInvertible_mfderiv (by simp)
    rw [mfderiv_eq_fderiv] at h
    exact h
  exact ⟨f, hf, hfNear, hz, hInv⟩

variable [IsManifold I ∞ M]

/-- A compactly supported shear at a selected transverse branch realizes the
Reidemeister I height condition without changing the branch set on the
compact band. Height and depth are fixed throughout the diffeotopy, and the
motion fixes the selected branch itself (F l.587–605). -/
theorem exists_relativeReidemeisterOneHeight {e : M → V}
    (he : Manifold.IsSmoothEmbedding I J ∞ e) {A : Set M} (hA : IsCompact A)
    {U : Set V} (hU : IsOpen U) {x : M} (hxU : e x ∈ U)
    (hOther : ∀ y ∈ A, e y ∈ U → y ≠ x → Injective (mfderiv I Q (fun z => (e z).1) y))
    (C : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x)
    (hZero : projectionDepthDerivative e x = 0)
    (hTrans : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) x) :
    ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧ K ⊆ U ∧
      (∀ t w, w ∉ K → Φ (t, w) = w) ∧ (∀ t w, ((Φ (t, w)).1.2.2, (Φ (t, w)).2) = (w.1.2.2, w.2)) ∧
      Φ.final (e x) = e x ∧
      let g := Φ.final ∘ e
      (∀ y ∈ A, Injective (mfderiv I Q (fun z => (g z).1) y) ↔
        Injective (mfderiv I Q (fun z => (e z).1) y)) ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x ∧
      HasReidemeisterOneHeight g x := by
  change IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x at C
  let := he.isEmbedding.secondCountableTopology
  let c := heightDepth ∘ e
  let q := c x
  let k := C.localInverse
  let p := planar ∘ e ∘ k
  have hq : q ∈ k.source := C.localInverse_mem_source
  have hkq : k q = x := C.localInverse_left_inv C.localInverse_mem_target
  obtain ⟨f, hf, hfNear, hz, hInv⟩ := exists_smooth_planarGraph he.contMDiff C hZero hTrans
  change f =ᶠ[𝓝 q] p at hfNear
  change fderiv ℝ f q (0, 1) = 0 at hz
  let f₀ (z : E) := f (z + q)
  have hf₀ : ContDiff ℝ ∞ f₀ := hf.comp (contDiff_id.add contDiff_const)
  have hSlope (z : E) : fderiv ℝ f₀ z (0, 1) = fderiv ℝ f (z + q) (0, 1) :=
    congrArg (fun L : E →L[ℝ] E => L (0, 1)) (fderiv_translate f hf q z)
  have hz₀ : fderiv ℝ f₀ 0 (0, 1) = 0 := by simpa only [hSlope, zero_add] using hz
  have hsmooth : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (0, 1)) :=
    (hf.contDiff_fderiv_apply (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hInv₀ : (fderiv ℝ (fun z => fderiv ℝ f₀ z (0, 1)) 0).IsInvertible := by
    simp_rw [hSlope, fderiv_translate _ hsmooth, zero_add]
    exact hInv
  obtain ⟨N, hN, hN₀, hUnique⟩ := eventually_cubicLateral_unique_branch hf₀ hz₀ hInv₀
  obtain ⟨β, hβ, hβOne, hβc, hβU, _⟩ :=
    (isCompact_singleton (x := e x)).exists_contMDiff_one_nhds_tsupport_subset J hU
      (singleton_subset_iff.mpr hxU)
  obtain ⟨O, hO, hOx, hβO⟩ := mem_nhdsSet_iff_exists.mp hβOne
  let b (w : V) := β w * (w.2 - q.2) ^ 3
  have hb : ContDiff ℝ ∞ b := hβ.contDiff.mul (by fun_prop)
  have hbc : HasCompactSupport b := hβc.mul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hbc hb (by simp)
  let F (a : E) (y : M) := e y + b (e y) • planarLift a
  have hF : ContMDiff ((I).prod I) J ∞ (uncurry F) :=
    (he.contMDiff.comp contMDiff_snd).add
      ((hb.contMDiff.comp (he.contMDiff.comp contMDiff_snd)).smul
        (planarLift.contDiff.contMDiff.comp contMDiff_fst))
  have hFa (a : E) : ContMDiff I J ∞ (F a) := hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hF₀ : F 0 = e := by
    funext y
    simp [F]
  have hHD (a : E) : heightDepth ∘ F a = c := by
    funext y
    change (_ + b (e y) * 0, _ + b (e y) * 0) = _
    simp [c]
  let CA (a : E) : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ F a) x := (hHD a).symm ▸ C
  have hCA (a : E) : (CA a).localInverse = k := by
    have h {d : M → E} (hd : d = c) :
        (show IsLocalDiffeomorphAt I I ∞ d x from hd.symm ▸ C).localInverse = k := by
      subst d
      rfl
    exact h (hHD a)
  let fA (a : E) (z : E) := cubicLateral f₀ a (z - q)
  have hfA (a : E) : ContDiff ℝ ∞ (fA a) := by dsimp [fA, cubicLateral]; fun_prop
  have hfAD (a z : E) :
      fderiv ℝ (fA a) z = fderiv ℝ (cubicLateral f₀ a) (z - q) := by
    simpa only [fA, sub_eq_add_neg] using
      fderiv_translate (cubicLateral f₀ a) (by unfold cubicLateral; fun_prop) (-q) z
  have hk : Tendsto k (𝓝 q) (𝓝 x) := by
    rw [← hkq]
    exact C.contMDiffAt_localInverse.continuousAt
  have hGerm : ∀ᶠ z in 𝓝 q, ∀ a, fA a z = planar (F a (k z)) := by
    have hW : ∀ᶠ z in 𝓝 q, e (k z) ∈ O :=
      (he.contMDiff.continuous.continuousAt.tendsto.comp hk).eventually
        (hO.mem_nhds (hOx (mem_singleton _)))
    filter_upwards [hfNear, hW, k.open_source.mem_nhds hq] with z hz hn hsrc a
    have hdepth := congrArg Prod.snd (C.localInverse_right_inv hsrc)
    change (e (k z)).2 = z.2 at hdepth
    have hplane : planar (F a (k z)) = p z + b (e (k z)) • a := by
      ext <;> rfl
    rw [hplane, ← hz]
    have hOne : β (e (k z)) = 1 := hβO hn
    simp [fA, f₀, cubicLateral, b, hOne, hdepth]
  have hDeriv : ∀ᶠ z in 𝓝 q, ∀ a,
      fderiv ℝ (cubicLateral f₀ a) (z - q) (0, 1) =
        projectionDepthDerivative (F a) (k z) := by
    have hGN := hGerm.eventually_nhds
    filter_upwards [hGN, k.open_source.mem_nhds hq] with z hz hsrc a
    have hfG : fA a =ᶠ[𝓝 z] fun y => planar (F a (k y)) := hz.mono fun y hy => hy a
    rw [← hfAD]
    have hzA : z ∈ (CA a).localInverse.source := by rw [hCA]; exact hsrc
    have hfGA : fA a =ᶠ[𝓝 z] fun y => planar (F a ((CA a).localInverse y)) := by
      rw [hCA]
      exact hfG
    simpa only [hCA] using projectionDepthDerivative_in_planarGraph (hFa a) (CA a) hzA hfGA
  have hNq : ∀ᶠ z in 𝓝 q, z - q ∈ N :=
    ((continuous_id.sub continuous_const).tendsto' q 0 (sub_self q)).eventually (hN.mem_nhds hN₀)
  have hc : Continuous c :=
    he.contMDiff.continuous.fst.snd.snd.prodMk he.contMDiff.continuous.snd
  have hyNear : ∀ᶠ y in 𝓝 x, (∀ a, fderiv ℝ (cubicLateral f₀ a) (c y - q) (0, 1) =
      projectionDepthDerivative (F a) (k (c y))) ∧ c y - q ∈ N ∧ y ∈ k.target := by
    exact (hc.continuousAt.tendsto.eventually (hDeriv.and hNq)).and
      (C.localInverse.open_target.mem_nhds C.localInverse_mem_target) |>.mono
        fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨N', hN'Sub, hN', hxN'⟩ := mem_nhds_iff.mp hyNear
  have hNear : ∀ᶠ a : E in 𝓝 0, ∀ y ∈ N',
      ¬ Injective (mfderiv I Q (fun z => (F a z).1) y) ↔ y = x := by
    filter_upwards [hUnique] with a ha y hy
    obtain ⟨hD, hn, hkY⟩ := hN'Sub hy
    have hloc : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ F a) y := by
      rw [hHD]
      exact isLocalDiffeomorphAt_of_eqOn hkY C.eqOn_localInverse_symm
    rw [branch_iff_depthDerivative_zero (hFa a) hloc,
      ← C.localInverse_left_inv hkY, ← hD a, ha _ hn, sub_eq_zero]
    constructor
    · intro h
      exact (congrArg (fun z => k z) h).trans hkq
    · intro h
      rw [C.localInverse_left_inv hkY] at h
      rw [h]
  let P := fst ℝ W ℝ
  have hReg : ∀ᶠ a : E in 𝓝 0, ∀ y ∈ (A ∩ e ⁻¹' tsupport β) \ N',
      Injective (mfderiv I Q (fun z => (F a z).1) y) :=
    eventually_forall_injective_mfderiv_of_isCompact
      (fun _ _ => (P.contDiff.contMDiff.comp hF).contMDiffAt) (by simp : 1 ≤ (∞ : ℕ∞ω))
      ((hA.inter_right (hβc.isCompact.isClosed.preimage he.contMDiff.continuous)).diff hN')
      (fun y hy => by
        rw [hF₀]
        exact hOther y hy.1.1 (hβU hy.1.2) (fun h => hy.2 (h.symm ▸ hxN')))
  have hSmall : ∀ᶠ a : E in 𝓝 0, ‖planarLift a‖₊ * L < 1 :=
    ((continuous_nnNorm.comp planarLift.continuous).mul_const L).continuousAt.eventually
      (gt_mem_nhds (by simp))
  have hGood := hSmall.and (hNear.and hReg)
  obtain ⟨ε, hε, hεSub⟩ := Metric.mem_nhds_iff.mp hGood
  obtain ⟨a, m, ha, hm, hms, hmd, hCross⟩ :=
    exists_small_cubicLateral_regular_height f₀ hf₀ hz₀ hInv₀ hε
  obtain ⟨haSmall, haNear, haReg⟩ := hεSub (show a ∈ Metric.ball 0 ε by simpa using ha)
  obtain ⟨Φ, hΦ, hAxes⟩ := exists_supported_planarDisplacement hb hL haSmall
  have hFinal : Φ.final ∘ e = F a := by
    funext y
    rw [Function.comp_apply, Diffeotopy.final_apply, hΦ, Set.Icc.coe_one,
      Real.smoothTransition.one, one_smul]
  refine ⟨Φ, tsupport β, hβc.isCompact, hβU, ?_, hAxes, ?_, ?_⟩
  · intro t w hw
    simp only [hΦ, b, image_eq_zero_of_notMem_tsupport hw, zero_mul, zero_smul,
      smul_zero, add_zero]
  · change (Φ.final ∘ e) x = e x
    rw [hFinal]
    simp [F, b, q, c]
  · rw [hFinal]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      by_cases hyK : e y ∈ tsupport β
      · by_cases hyx : y = x
        · subst y
          rw [← not_iff_not]
          exact iff_of_true ((haNear _ hxN').mpr rfl)
            ((branch_iff_depthDerivative_zero he.contMDiff C).mpr hZero)
        · have heReg := hOther _ hy (hβU hyK) hyx
          exact iff_of_true (by
            by_cases hyN : y ∈ N'
            · exact not_not.mp fun hn => hyx ((haNear y hyN).mp hn)
            · exact haReg y ⟨⟨hy, hyK⟩, hyN⟩) heReg
      · have hFix : F a =ᶠ[𝓝 y] e := by
          filter_upwards [((hβc.isCompact.isClosed.isOpen_compl).preimage
            he.contMDiff.continuous).mem_nhds hyK] with z hz
          simp [F, b, image_eq_zero_of_notMem_tsupport hz]
        have hpFix : (fun z => (F a z).1) =ᶠ[𝓝 y] fun z => (e z).1 :=
          hFix.mono fun _ h => congrArg Prod.fst h
        rw [hpFix.mfderiv_eq, coe_comp]
        exact ⟨Injective.of_comp, fun h => (tangentSpaceCast Q _ _).injective.comp h⟩
    · apply transverse_cubicLateral_in_coordinates (hFa a) (CA a) hf₀ hInv₀ a
      rw [hCA, show heightDepth (F a x) = q from congrFun (hHD a) x]
      exact hGerm.mono (fun _ h => h a)
    · have hqA : heightDepth (F a x) = q := congrFun (hHD a) x
      apply hasReidemeisterOneHeight_of_planarGraph (CA a) (f := fA a) (m := fun ξ => m ξ + q)
      · rw [hCA, hqA]
        exact hGerm.mono (fun _ h => h a)
      · change m 0 + q = _
        rw [hm, zero_add, hqA]
      · exact hms.add contDiffAt_const
      · change deriv (fun ξ => (m ξ).1 + q.1) 0 ≠ 0
        rwa [deriv_add_const]
      · rw [hqA]
        have hShift : Tendsto (fun z : E × ℝ => (z.1 - q, z.2)) (𝓝 (q, 0)) (𝓝 0) :=
          (show Continuous (fun z : E × ℝ => (z.1 - q, z.2)) by fun_prop).tendsto'
            _ _ (by simp [Prod.mk_zero_zero])
        filter_upwards [hShift.eventually hCross] with z hEq hu
        have hpE : ((z.1.1, z.1.2 + z.2) : E) - q =
            ((z.1 - q).1, (z.1 - q).2 + z.2) := Prod.ext rfl (by simp; ring)
        have hmE : ((z.1.1, z.1.2 - z.2) : E) - q =
            ((z.1 - q).1, (z.1 - q).2 - z.2) := Prod.ext rfl (by simp; ring)
        simpa only [fA, hpE, hmE, eq_sub_iff_add_eq] using hEq hu

omit [IsManifold I ∞ M] in
private theorem HasReidemeisterOneHeight.congr {e g : M → V} {x : M}
    (h : HasReidemeisterOneHeight e x) (hHD : heightDepth ∘ g = heightDepth ∘ e)
    (hGerm : g =ᶠ[𝓝 x] e) : HasReidemeisterOneHeight g x := by
  obtain ⟨C, m, hm, hs, hd, hPair⟩ := h
  change IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x at C
  let C' : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) x := hHD.symm ▸ C
  have hC' : C'.localInverse = C.localInverse := by
    have h {d : M → E} (hd : d = heightDepth ∘ e) :
        (show IsLocalDiffeomorphAt I I ∞ d x from hd.symm ▸ C).localInverse = C.localInverse := by
      subst d
      rfl
    exact h hHD
  let q := heightDepth (e x)
  refine ⟨C', m, hm.trans (congrFun hHD x).symm, hs, hd, ?_⟩
  change ∀ᶠ z : E × ℝ in 𝓝 ((heightDepth ∘ g) x, 0), _
  rw [hHD, hC']
  have hk : Tendsto C.localInverse (𝓝 q) (𝓝 x) := by
    have hq : C.localInverse q = x := C.localInverse_left_inv C.localInverse_mem_target
    exact (congrArg nhds hq) ▸ C.contMDiffAt_localInverse.continuousAt.tendsto
  have hPlus : Tendsto (fun z : E × ℝ => (z.1.1, z.1.2 + z.2)) (𝓝 (q, 0)) (𝓝 q) :=
    (show Continuous (fun z : E × ℝ => (z.1.1, z.1.2 + z.2)) by fun_prop).tendsto' _ _ (by simp)
  have hMinus : Tendsto (fun z : E × ℝ => (z.1.1, z.1.2 - z.2)) (𝓝 (q, 0)) (𝓝 q) :=
    (show Continuous (fun z : E × ℝ => (z.1.1, z.1.2 - z.2)) by fun_prop).tendsto' _ _ (by simp)
  filter_upwards [hPair, hPlus.eventually (hk.eventually hGerm),
    hMinus.eventually (hk.eventually hGerm)] with z hz hgPlus hgMinus hu
  simpa only [hgPlus, hgMinus] using hz hu

/-- Realize the Reidemeister I height condition simultaneously at the finite
transverse branches on a compact band. Each local shear fixes the other
branches and their germs, and the composition preserves the branch set and
all branch images (F l.587–605). -/
theorem exists_relativeReidemeisterOneHeights {e : M → V}
    (he : Manifold.IsSmoothEmbedding I J ∞ e) {A : Set M} (hA : IsCompact A)
    {U : Set V} (hU : IsOpen U) {B : Set M} (hFin : B.Finite)
    (hB : B = {x ∈ A | ¬ Injective (mfderiv I Q (fun y => (e y).1) x)})
    (hBU : ∀ x ∈ B, e x ∈ U)
    (hBranch : ∀ x ∈ B, IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x ∧
      projectionDepthDerivative e x = 0 ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) x) :
    ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧ K ⊆ U ∧
      (∀ t w, w ∉ K → Φ (t, w) = w) ∧
      (∀ t w, ((Φ (t, w)).1.2.2, (Φ (t, w)).2) = (w.1.2.2, w.2)) ∧
      let g := Φ.final ∘ e
      EqOn g e B ∧
      (∀ y ∈ A, Injective (mfderiv I Q (fun z => (g z).1) y) ↔
        Injective (mfderiv I Q (fun z => (e z).1) y)) ∧
      (∀ y ∈ B, IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) y) ∧
      ∀ y ∈ B, HasReidemeisterOneHeight g y := by
  let := he.isEmbedding.t2Space
  refine hFin.induction_on_subset B (motive := fun S _ =>
    ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧ K ⊆ U ∧
      (∀ t w, w ∉ K → Φ (t, w) = w) ∧
      (∀ t w, heightDepth (Φ (t, w)) = heightDepth w) ∧
      let g := Φ.final ∘ e
      EqOn g e B ∧
      (∀ y ∈ A, Injective (mfderiv I Q (fun z => (g z).1) y) ↔
        Injective (mfderiv I Q (fun z => (e z).1) y)) ∧
      (∀ y ∈ B, IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) y) ∧
      ∀ y ∈ S, HasReidemeisterOneHeight g y) ?_ ?_
  · refine ⟨Diffeotopy.refl J ∞ V, ∅, isCompact_empty, empty_subset _, ?_, ?_, ?_⟩
    · simp
    · simp
    · have hId : (Diffeotopy.refl J ∞ V).final ∘ e = e := by
        funext x
        simp
      rw [hId]
      exact ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, fun x hx => (hBranch x hx).2.2,
        fun _ h => (notMem_empty _ h).elim⟩
  · intro x S hx hSB hxS
    rintro ⟨Ψ, K, hK, hKU, hFix, hHD, heq, hReg, hTrans, hR1⟩
    let g := Ψ.final ∘ e
    have hg : Manifold.IsSmoothEmbedding I J ∞ g := Ψ.final.isSmoothEmbedding_comp (by simp) he
    have hgHD : heightDepth ∘ g = heightDepth ∘ e := funext fun y =>
      (congrArg heightDepth (Diffeotopy.final_apply Ψ (e y))).trans (hHD 1 (e y))
    let O := U \ g '' (B \ {x})
    have hO : IsOpen O := hU.sdiff ((hFin.subset sdiff_subset).image g).isClosed
    have hxO : g x ∈ O := by
      refine ⟨?_, ?_⟩
      · change (Ψ.final ∘ e) x ∈ U
        rw [heq hx]
        exact hBU x hx
      · rintro ⟨y, hy, hyx⟩
        exact hy.2 (hg.isEmbedding.injective hyx)
    have hOldB (y : M) (hy : y ∈ B) :
        y ∈ A ∧ ¬ Injective (mfderiv I Q (fun z => (e z).1) y) := by
      rw [hB] at hy
      exact hy
    have hOther (y : M) (hy : y ∈ A) (hyO : g y ∈ O) (hyx : y ≠ x) :
        Injective (mfderiv I Q (fun z => (g z).1) y) := by
      refine (hReg y hy).mpr (not_not.mp fun hn => hyO.2 ?_)
      refine ⟨y, ⟨?_, hyx⟩, rfl⟩
      rw [hB]
      exact ⟨hy, hn⟩
    have hC : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) x := hgHD.symm ▸ (hBranch x hx).1
    have hZero := (branch_iff_depthDerivative_zero hg.contMDiff hC).mp
      (fun hn => (hOldB x hx).2 ((hReg x (hOldB x hx).1).mp hn))
    obtain ⟨Φ, K', hK', hK'O, hFix', hHD', hCenter, hRanks, hTrans', hR1'⟩ :=
      exists_relativeReidemeisterOneHeight hg hA hO hxO hOther hC hZero (hTrans x hx)
    have hFinal : (Ψ.trans Φ).final ∘ e = Φ.final ∘ g := by
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans]
      rfl
    have hGerm (y : M) (hy : y ∈ B) (hyx : y ≠ x) : Φ.final ∘ g =ᶠ[𝓝 y] g := by
      have hout : g y ∉ K' := fun h => (hK'O h).2 ⟨y, ⟨hy, hyx⟩, rfl⟩
      filter_upwards [(hK'.isClosed.isOpen_compl.preimage hg.contMDiff.continuous).mem_nhds hout]
        with z hz
      exact (Diffeotopy.final_apply Φ (g z)).trans (hFix' 1 _ hz)
    have hNewHD : heightDepth ∘ (Φ.final ∘ g) = heightDepth ∘ g := funext fun y =>
      (congrArg heightDepth (Diffeotopy.final_apply Φ (g y))).trans (hHD' 1 (g y))
    refine ⟨Ψ.trans Φ, K ∪ K', hK.union hK', union_subset hKU (hK'O.trans sdiff_subset),
      ?_, ?_, ?_⟩
    · intro t w hw
      rw [Diffeotopy.trans_apply, hFix t w (fun h => hw (Or.inl h))]
      exact hFix' t w (fun h => hw (Or.inr h))
    · intro t w
      rw [Diffeotopy.trans_apply]
      exact (hHD' t (Ψ (t, w))).trans (hHD t w)
    · rw [hFinal]
      refine ⟨?_, fun y hy => (hRanks y hy).trans (hReg y hy), ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · subst y
          exact hCenter.trans (heq hx)
        · exact (hGerm y hy hyx).eq_of_nhds.trans (heq hy)
      · intro y hy
        by_cases hyx : y = x
        · subst y
          exact hTrans'
        · have hC' : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) y :=
            hgHD.symm ▸ (hBranch y hy).1
          have hZ := (branch_iff_depthDerivative_zero hg.contMDiff hC').mp
            (fun hn => (hOldB y hy).2 ((hReg y (hOldB y hy).1).mp hn))
          have hz : (((0, (0, (0 : ℝ))), 0) : V) = 0 := rfl
          exact (projectionBranch_translateHeight (v := 0)
            (by simpa only [hz, add_zero] using hGerm y hy hyx) hC' hZ (hTrans y hy)).2.2
      · intro y hy
        rcases mem_insert_iff.mp hy with rfl | hy
        · exact hR1'
        · exact (hR1 y hy).congr hNewHD (hGerm y (hSB hy) (fun hyx => hxS (hyx ▸ hy)))

end ExoticS4.Movie

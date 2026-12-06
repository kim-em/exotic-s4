module

public import ExoticS4.Lib.Movie.FramedBranchModels
public import ExoticS4.Lib.Movie.ProjectionMM7Normalization
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# Framed ambient lift of MM7's reduced coordinates

F l.596–601 and Bar-Natan Figure 12, l.1298–1319. The starting sheet is in
the adapted `HeightGraph` chart, with a smooth height in the squared depth.
The positive factor in an inward reduced coordinate has a signed square-root
lift. The normal-coordinate calculation uses the full defining map.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionBranch.MM7

open Set Filter Function Metric TauCeti
open scoped ContDiff Manifold NNReal Topology

open HeightGraph (Ambient)

/-- Extend the signed-depth change on an adapted sheet to its entire tube.
The planar corrections are the differences of the two graph sections at
the old and new base points. -/
def framedChart (q : ℝ × ℝ → ℝ) (scale : ℝ × ℝ → ℝ) (shift : ℝ → ℝ)
    (s : ℝ) (z : Ambient) : Ambient :=
  let w := z.2
  let c := scale (s, w ^ 2)
  ((z.1.1 + (z.1.2.2 - q (s, w)) * w * (c - 1),
    z.1.2.1 + w ^ 2 * (c ^ 2 - 1), z.1.2.2 - shift s), w * c)

/-- The full normal map is preserved whenever the new graph has the recentered
height at the new signed depth. This holds throughout the tube over that base. -/
theorem normal_framedChart (q target scale : ℝ × ℝ → ℝ) (shift : ℝ → ℝ)
    (s : ℝ) (z : Ambient)
    (h : target (s, z.2 * scale (s, z.2 ^ 2)) = q (s, z.2) - shift s) :
    HeightGraph.normal target s (framedChart q scale shift s z) =
      HeightGraph.normal q s z := by
  simp only [HeightGraph.normal, framedChart, h, Prod.mk.injEq]
  constructor <;> ring

/-- On the sheet the projected map is independent of the choice of signed
sheet over a projected point, and the height only changes by a time-dependent
translation. -/
theorem projection_framedChart (q scale : ℝ × ℝ → ℝ) (shift : ℝ → ℝ)
    (s : ℝ) (p : ℝ × ℝ) :
    (framedChart q scale shift s (HeightGraph.lift q s p)).1 =
      let z := HeightGraph.projection q s p
      let c := scale (s, z.2.1)
      (z.1 * c, z.2.1 * c ^ 2, z.2.2 - shift s) := by
  simp only [framedChart, HeightGraph.lift, HeightGraph.projection, Prod.mk.injEq]
  constructor
  · ring
  · exact ⟨by ring, trivial⟩

private abbrev Track := ℝ × Ambient

/-- Cut off the displacement in ambient coordinates while leaving the outer
parameter exactly fixed. Tangency to the identity permits arbitrarily small
support. -/
private theorem exists_supported_chart {v : Track → Ambient}
    (hv : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ v x) (hv0 : v 0 = 0) (hDv : fderiv ℝ v 0 = 0)
    {U : Set Track} (hU : U ∈ 𝓝 0) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, Track) ∞ Track) (K : Set Track), IsCompact K ∧ K ⊆ U ∧
      (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧ (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z in 𝓝 0, Φ.final z = z + (0, v z) := by
  obtain ⟨C, hC, hcut⟩ := exists_cutoff_fderiv_bound (E := Track)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let R := r / 4
  have hR : 0 < R := by positivity
  let K := closedBall (0 : Track) (2 * R)
  obtain ⟨ρ, ρ', hρ, hρ01, hρone, hρzero, hρd, hρb, -, -⟩ := hcut 0 R hR
  let δ : ℝ := (2 * (1 + 2 * C))⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.mem_nhds_iff.mp hv
  have hvW : ContDiffOn ℝ ∞ v W := fun x hx => (hW hx).contDiffWithinAt
  obtain ⟨g, hg, hgv, hbound⟩ := hvW.exists_contDiff_eventuallyEq_norm_fderiv_sub_le
    hWo (by simp) h0W hδ
  have hbound' (x : Track) : ‖fderiv ℝ g x‖ ≤ δ := by simpa [hDv] using hbound x
  have hg0 : g 0 = 0 := hgv.eq_of_nhds.trans hv0
  have hgs (x : Track) : ‖g x‖ ≤ δ * ‖x‖ := by
    simpa [hg0] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hg.differentiable (by simp) y) (fun y _ => hbound' y)
      (mem_univ (0 : Track)) (mem_univ x)
  let u (x : Track) : Track := (0, ρ x • g x)
  have hu : ContDiff ℝ ∞ u := contDiff_const.prodMk ((hρ ⊤).smul hg)
  have hsupp : tsupport ρ ⊆ K :=
    closure_minimal (fun x hx => not_not.mp (fun hn => hx (hρzero x (not_le.mp hn))))
      isClosed_closedBall
  have huNorm (x : Track) : ‖fderiv ℝ u x‖ ≤ (1 / 2 : ℝ) := by
    by_cases hx : x ∈ K
    · have hmul := (hρd x).smul (hg.differentiable (by simp) x).hasFDerivAt
      have hd := (hasFDerivAt_const (0 : ℝ) x).prodMk hmul
      change ‖fderiv ℝ (fun y : Track => ((0 : ℝ), (ρ • g) y)) x‖ ≤ 1 / 2
      rw [hd.fderiv]
      let L := ρ x • fderiv ℝ g x + (ρ' x).smulRight (g x)
      have hL : ‖L‖ ≤ 1 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply,
          Real.norm_of_nonneg (hρ01 x).1]
        have hxR : ‖x‖ ≤ 2 * R := by simpa [K] using hx
        have h1 := mul_le_mul (hρ01 x).2 (hbound' x) (norm_nonneg _) zero_le_one
        have h2 := mul_le_mul (hρb x) ((hgs x).trans
          (mul_le_mul_of_nonneg_left hxR hδ.le)) (norm_nonneg _) (by positivity)
        calc
          ρ x * ‖fderiv ℝ g x‖ + ‖ρ' x‖ * ‖g x‖ ≤ 1 * δ + C * R⁻¹ * (δ * (2 * R)) :=
            add_le_add h1 h2
          _ = 1 / 2 := by dsimp [δ]; field_simp
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro y
      change ‖((0 : ℝ), L y)‖ ≤ (1 / 2) * ‖y‖
      simpa only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] using
        L.le_of_opNorm_le hL y
    · have hev : u =ᶠ[𝓝 x] (0 : Track → Track) :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupp h))).mono
          fun z hz => by simp [u, hz]
      simp [hev.fderiv_eq]
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) u := lipschitzWith_of_nnNorm_fderiv_le
    (hu.differentiable (by simp)) fun x => by exact_mod_cast huNorm x
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKu : K ⊆ ball 0 r := closedBall_subset_ball (by dsimp [R]; linarith)
  have huK : tsupport u ⊆ K := closure_minimal (fun z hz => by
    by_contra h
    exact hz (by simp [u, image_eq_zero_of_notMem_tsupport (fun hρz => h (hsupp hρz))]))
    isClosed_closedBall
  have huC : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) huK
  have hsmall : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨Φ, _, _, -, hΦ, hfix⟩ := exists_relativeDisplacement hu hlip hsmall huC
    Metric.isOpen_ball (huK.trans hKu) (isCompact_closedBall (0 : Track) r)
  have hformula (t : unitInterval) (z : Track) :
      Φ (t, z) = z + (unitInterval.smoothTransition t : ℝ) • u z := by
    by_cases hz : z ∈ closedBall 0 r
    · exact hΦ t z hz
    · have hz' : z ∉ ball 0 r := fun h => hz (ball_subset_closedBall h)
      rw [hfix t z hz', image_eq_zero_of_notMem_tsupport
        (fun h => hz' ((huK.trans hKu) h)), smul_zero, add_zero]
  refine ⟨Φ, K, hK, hKu.trans hrU, ?_, ?_, ?_⟩
  · intro t z hz
    rw [hformula, image_eq_zero_of_notMem_tsupport (fun h => hz (huK h)), smul_zero, add_zero]
    rfl
  · intro t z
    simp [hformula, u]
  · filter_upwards [hgv, closedBall_mem_nhds 0 hR] with z hgz hz
    simp only [Diffeotopy.final_apply, hformula, unitInterval.smoothTransition_one,
      Set.Icc.coe_one, one_smul, u, hρone z hz, hgz]

/-- The framed chart extends to an ambient diffeotopy supported in any
prescribed neighborhood, at fixed outer parameter. The harmless constant depth
scale and first-order height translation are retained in the target branch
height so that the coordinate change is tangent to the identity. -/
theorem exists_supported_framedChart {q scale : ℝ × ℝ → ℝ} {shift : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ scale x) (hc0 : scale 0 = 1)
    (hb : ContDiff ℝ ∞ shift) (hb0 : shift 0 = 0) (hbD : HasDerivAt shift 0 0)
    {U : Set (ℝ × Ambient)} (hU : U ∈ 𝓝 0) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, ℝ × Ambient) ∞ (ℝ × Ambient)) (K : Set (ℝ × Ambient)),
      IsCompact K ∧ K ⊆ U ∧ (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧
      (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z : ℝ × Ambient in 𝓝 0, Φ.final z = (z.1, framedChart q scale shift z.1 z.2) := by
  let coords (z : Track) : ℝ × ℝ := (z.1, z.2.2 ^ 2)
  let c (z : Track) : ℝ := scale (coords z)
  let w (z : Track) : ℝ := z.2.2
  let t (z : Track) : ℝ := z.2.1.2.2
  let q' (z : Track) : ℝ := q (z.1, w z)
  let v (z : Track) : Ambient :=
    (((t z - q' z) * w z * (c z - 1), w z ^ 2 * (c z ^ 2 - 1), -shift z.1),
      w z * (c z - 1))
  have hcoords : ContDiff ℝ ∞ coords := contDiff_fst.prodMk (contDiff_snd.snd.pow 2)
  have hw : ContDiff ℝ ∞ w := contDiff_snd.snd
  have ht : ContDiff ℝ ∞ t := contDiff_snd.fst.snd.snd
  have hq' : ContDiff ℝ ∞ q' := hq.comp (contDiff_fst.prodMk hw)
  have hcoords0 : coords 0 = 0 := by simp [coords, ← Prod.zero_eq_mk]
  have hc' : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ c z := by
    filter_upwards [hcoords.continuous.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (coords 0), ContDiffAt ℝ ∞ scale x from hcoords0.symm ▸ hc)]
      with z hz
    exact hz.comp z hcoords.contDiffAt
  have hc'0 : c 0 = 1 := by simpa [c, coords, ← Prod.zero_eq_mk] using hc0
  have hv : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ v z := by
    filter_upwards [hc'] with z hz
    dsimp only [v]
    fun_prop
  have hv0 : v 0 = 0 := by simp [v, w, hb0]
  have hD (f g : Track → ℝ) (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
      (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
      HasFDerivAt (fun x => f x * g x) (0 : Track →L[ℝ] ℝ) 0 := by
    simpa [Pi.mul_def, hf0, hg0] using hf.hasFDerivAt.mul hg.hasFDerivAt
  have hw0 : w 0 = 0 := rfl
  have hca : DifferentiableAt ℝ c 0 := hc'.self_of_nhds.differentiableAt (by simp)
  have hwa := hw.differentiable (by simp) 0
  have hta := ht.differentiable (by simp) 0
  have hqa := hq'.differentiable (by simp) 0
  have hd₁ := hD (fun x => (t x - q' x) * w x) (fun x => c x - 1)
    ((hta.sub hqa).mul hwa) (hca.sub_const 1) (by simp [hw0]) (by simp [hc'0])
  have hd₂ := hD (fun x => w x ^ 2) (fun x => c x ^ 2 - 1)
    (hwa.pow 2) ((hca.pow 2).sub_const 1) (by simp [hw0]) (by simp [hc'0])
  have hd₃ : HasFDerivAt (fun x : Track => -shift x.1) (0 : Track →L[ℝ] ℝ) 0 := by
    simpa [Function.comp_def, Pi.neg_apply] using hbD.neg.hasFDerivAt.comp (0 : Track)
      (ContinuousLinearMap.fst ℝ ℝ Ambient).hasFDerivAt
  have hd₄ := hD w (fun x => c x - 1)
    hwa (hca.sub_const 1) hw0 (by simp [hc'0])
  have hvD : HasFDerivAt v (0 : Track →L[ℝ] Ambient) 0 := by
    convert (hd₁.prodMk (hd₂.prodMk hd₃)).prodMk hd₄ using 1
    ext <;> simp
  obtain ⟨Φ, K, hK, hKU, hfix, htime, hΦ⟩ :=
    exists_supported_chart hv hv0 hvD.fderiv hU
  refine ⟨Φ, K, hK, hKU, hfix, htime, hΦ.mono fun z hz => hz.trans ?_⟩
  ext <;> simp [v, w, t, q', c, coords, framedChart] <;> ring

private theorem exists_signed_scale {u : ℝ × ℝ → ℝ}
    (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z) (hb : ∀ s, u (s, 0) = 0)
    (hpos : 0 < deriv (fun y => u (0, y)) 0) :
    ∃ (κ : ℝ) (scale : ℝ × ℝ → ℝ), 0 < κ ∧ scale 0 = 1 ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ scale z) ∧
      (∀ᶠ z in 𝓝 0, 0 < scale z) ∧
      ∀ᶠ z in 𝓝 0, u z = z.2 * (κ * scale z) ^ 2 := by
  let base (z : ℝ × ℝ) : ℝ × ℝ := (z.1, 0)
  have hbase : ContDiff ℝ ∞ base := contDiff_fst.prodMk contDiff_const
  obtain ⟨v, hv, -, hvu⟩ := (show ContDiffOn ℝ ∞ u {z | ContDiffAt ℝ ∞ u z} from
    fun _ hz => hz.contDiffWithinAt).exists_contDiff_eventuallyEq_of_finiteDimensional hu
  let a (z : ℝ × ℝ) := hadamardFactor v (base z) z (0, 1)
  have ha : ContDiff ℝ ∞ a :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
      ((ContDiff.contDiff_hadamardFactor_uncurry v hv).comp (hbase.prodMk contDiff_id))
  have hav : ∀ᶠ z in 𝓝 0, u z = z.2 * a z := by
    filter_upwards [hvu, hbase.continuous.continuousAt.eventually
      (show v =ᶠ[𝓝 (base 0)] u from hvu)] with z hz hz'
    have hd : z - base z = z.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [base]
    have h := ContDiff.sub_eq_hadamardFactor_apply v (hv.of_le (by simp)) (base z) z
    rw [hd, map_smul] at h
    simpa [hz, hz', base, hb, a] using h
  have ha0 : 0 < a 0 := by
    have hx : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) (0, 1) 0 :=
      (hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)
    have hd := ((hv.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt 0 hx)
    have he : (fun y => v (0, y)) =ᶠ[𝓝 0] (fun y => u (0, y)) :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : ℝ))).eventually hvu
    have hd' : deriv (fun y => v (0, y)) 0 = _ := hd.deriv
    rw [← he.deriv_eq, hd'] at hpos
    change 0 < hadamardFactor v (0 : ℝ × ℝ) 0 (0, 1)
    simpa using hpos
  let κ := Real.sqrt (a 0)
  have hk : 0 < κ := Real.sqrt_pos.2 ha0
  let scale (z : ℝ × ℝ) := Real.sqrt (a z) / κ
  have hnear := ha.continuous.continuousAt.eventually (lt_mem_nhds ha0)
  refine ⟨κ, scale, hk, ?_, ?_, ?_, ?_⟩
  · simp [scale, κ, ne_of_gt hk]
  · filter_upwards [hnear] with z hz
    exact (((Real.contDiffAt_sqrt (ne_of_gt hz)).comp z ha.contDiffAt).div_const κ)
  · exact hnear.mono fun _ hz => div_pos (Real.sqrt_pos.2 hz) hk
  · filter_upwards [hav, hnear] with z hz hp
    simpa [scale, mul_div_cancel₀, ne_of_gt hk, Real.sq_sqrt hp.le] using hz

/-- The standard MM7 height in the original time and a rescaled depth. The
linear function of time retains the boundary-height slope in centered coordinates. -/
def framedModelHeight (σ : ℝ → ℝ) (ε κ d : ℝ) (z : ℝ × ℝ) : ℝ :=
  d * z.1 + ε * height (σ z.1, κ * z.2)

/-- F l.596–601. Starting with a smooth adapted branch graph with squared
depth, with the exceptional point at height zero, realize the reduced MM7
coordinates by a compactly supported ambient diffeotopy fixing the outer parameter. The full framed defining map of
the rescaled signed model pulls back to the original map near the origin. -/
theorem exists_supported_framed_normalization {h : ℝ × ℝ → ℝ}
    (hsmooth : ContDiff ℝ ∞ h) (hcenter : h 0 = 0)
    (hcrit : fderiv ℝ (fun v => h (0, v)) 0 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible)
    (hmix : deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    ∃ (σ shift : ℝ → ℝ) (ε κ : ℝ) (scale : ℝ × ℝ → ℝ),
      σ 0 = 0 ∧ (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ σ s) ∧ deriv σ 0 ≠ 0 ∧
      (ε = 1 ∨ ε = -1) ∧ 0 < κ ∧ ContDiff ℝ ∞ shift ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ scale z ∧ 0 < scale z) ∧
      ∀ U ∈ 𝓝 (0 : ℝ × Ambient),
        ∃ (Φ : Diffeotopy 𝓘(ℝ, ℝ × Ambient) ∞ (ℝ × Ambient)) (K : Set (ℝ × Ambient)),
          IsCompact K ∧ K ⊆ U ∧ (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧
          (∀ t z, (Φ (t, z)).1 = z.1) ∧
          ∀ᶠ z : ℝ × Ambient in 𝓝 0,
            let q := fun p : ℝ × ℝ => h (p.1, p.2 ^ 2)
            let target := framedModelHeight σ ε κ (deriv (fun s => h (s, 0)) 0)
            Φ.final z = (z.1, framedChart q scale shift z.1 z.2) ∧
              HeightGraph.normal target z.1 (Φ.final z).2 = HeightGraph.normal q z.1 z.2 := by
  obtain ⟨σ, u, ε, hσ0, hub, hε, hσ, hu, hσD, hupos, hnorm⟩ :=
    exists_reduced_height_normalization (W := univ) (by simp) hsmooth.contDiffOn hcrit hH hmix
  obtain ⟨κ, scale, hκ, hc0, hc, hcpos, heq⟩ := exists_signed_scale hu hub hupos
  let b (s : ℝ) := h (s, 0)
  have hb : ContDiff ℝ ∞ b := hsmooth.comp (contDiff_id.prodMk contDiff_const)
  let d := deriv b 0
  let shift (s : ℝ) := b s - d * s
  have hshift : ContDiff ℝ ∞ shift := hb.sub (contDiff_const.mul contDiff_id)
  have hb0 : b 0 = 0 := hcenter
  have hshift0 : shift 0 = 0 := by simp [shift, hb0]
  have hshiftD : HasDerivAt shift 0 0 := by
    have hd := ((hb.differentiable (by simp) 0).hasDerivAt.sub ((hasDerivAt_id 0).const_mul d))
    simpa only [Pi.sub_def, id_eq, mul_one, d, sub_self] using hd
  let q (p : ℝ × ℝ) := h (p.1, p.2 ^ 2)
  have hq : ContDiff ℝ ∞ q := hsmooth.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  refine ⟨σ, shift, ε, κ, scale, hσ0, hσ, hσD, hε, hκ, hshift, hc.and hcpos, fun U hU => ?_⟩
  obtain ⟨Φ, K, hK, hKU, hfix, hs, hΦ⟩ :=
    exists_supported_framedChart hq hc hc0 hshift hshift0 hshiftD hU
  let c (z : Track) : ℝ × ℝ := (z.1, z.2.2 ^ 2)
  have hcp : ContinuousAt c 0 := (continuous_fst.prodMk (continuous_snd.snd.pow 2)).continuousAt
  have hcz : c 0 = 0 := by simp [c, ← Prod.zero_eq_mk]
  have hnorm' := hcp.eventually (show ∀ᶠ z in 𝓝 (c 0),
      h z - h (z.1, 0) = ε * reducedHeight (σ z.1, u z) from hcz.symm ▸ hnorm)
  have heq' := hcp.eventually (show ∀ᶠ z in 𝓝 (c 0),
      u z = z.2 * (κ * scale z) ^ 2 from hcz.symm ▸ heq)
  refine ⟨Φ, K, hK, hKU, hfix, hs, ?_⟩
  filter_upwards [hΦ, hnorm', heq'] with z hz hn he
  refine ⟨hz, ?_⟩
  rw [hz]
  apply normal_framedChart
  simp only [framedModelHeight, shift, q, b, d]
  change deriv b 0 * z.1 + ε * height (σ z.1, κ * (z.2.2 * scale (c z))) =
      h (c z) - (b z.1 - deriv b 0 * z.1)
  have hh : height (σ z.1, κ * (z.2.2 * scale (c z))) =
      reducedHeight (σ z.1, u (c z)) := by
    rw [he]
    simp [height, reducedHeight, c]
    ring
  rw [hh]
  change h (c z) - b z.1 = ε * reducedHeight (σ z.1, u (c z)) at hn
  rw [← hn]
  ring

end ExoticS4.Movie.ProjectionBranch.MM7

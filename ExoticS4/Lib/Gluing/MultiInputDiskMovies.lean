/-
Multi-input disk movies: self-presentation, equatorial permutation symmetry, nested grafting,
and lasagna-algebra evaluation laws for `ClosedDiskMovies.splitInputs` and `splitInner`
(MWW l.1045–1095; F l.203–210, 1294–1302).
-/
module

public import ExoticS4.Lib.Gluing.MultiInputSplitBall
public import ExoticS4.Lib.Gluing.OneInputDiskMovies
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.DiscConfiguration
public import TauCeti.Geometry.Manifold.Instances.Cylinder
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension

/-!
# Multi-input disk movies: symmetry, grafting, and evaluation

Building on `ClosedDiskMovies.splitInputs` and `ClosedDiskMovies.splitInner`, this module proves:

1. **Self-presentation and ambient-diffeomorphism presentations**: for every `n : ℕ` and
   `links : Fin n → FramedLink`, substituting `splitInner links` into the radial collar
   `Movie.SphericalCobordism.radial (splitInputs links)` recovers `splitInner links` (and its
   reindexed version via `splitOrder`) up to compactly supported radial ambient isotopy.
   Transport along ambient diffeomorphisms and filling isotopies yields general exterior
   presentations and exact evaluation formulas for any `LasagnaAlgebra k` (MWW l.1045–1076;
   F l.1294–1302).
2. **Equatorial permutation symmetry**: for every `e : Equiv.Perm (Fin n)`, an explicit smooth
   diffeotopy `splitPermSphereDiffeotopy` of `S³` carries `splitInputs links` to
   `splitInputs (links ∘ e)`. Its radial lift `splitPermCobordism` presents the reindexed split
   ball up to compactly supported isotopy, yielding the exact Koszul reindexing law on any
   `LasagnaAlgebra k` (MWW l.1070–1095; F l.203–210, 1294–1302).
3. **Nested grafting and operadic associativity**: substituting `splitInner inner` into slot `i`
   of `splitInner (Function.update outer i (splitInputs inner))` produces an explicit unit-ball
   filling `splitGraftFilling` in graft order, an explicit spherical cobordism
   `splitGraftCobordism` to `splitInputs (graftLinks outer i inner)`, and the exact operadic
   associativity law on any `LasagnaAlgebra k` (MWW l.1070–1095; F l.207–210, 1294–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.ClosedDiskMovies

open Set Metric Filter Function Topology TauCeti Movie
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion NNReal

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1

local instance : PreconnectedSpace Sphere :=
  Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (0 : E4) 1)

/-! ### Section 1: Compactly supported radial flow and self-presentation -/

section RadialFlow

/-- Smooth radial cutoff equal to `1` on `(-∞, a₁²]` and `0` on `[b², ∞)`. -/
def radialFlowCutoff (a₁ b s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2))

theorem contDiff_radialFlowCutoff (a₁ b : ℝ) :
    ContDiff ℝ ∞ (radialFlowCutoff a₁ b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem radialFlowCutoff_nonneg (a₁ b s : ℝ) : 0 ≤ radialFlowCutoff a₁ b s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem radialFlowCutoff_eq_one_of_le {a₁ b s : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hs : s ≤ a₁ ^ 2) : radialFlowCutoff a₁ b s = 1 := by
  have hden : 0 < b ^ 2 - a₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
  have hle : (s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hden.le
  simp [radialFlowCutoff, Real.smoothTransition.zero_of_nonpos hle]

theorem radialFlowCutoff_eq_zero_of_ge {a₁ b s : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hs : b ^ 2 ≤ s) : radialFlowCutoff a₁ b s = 0 := by
  have hden : 0 < b ^ 2 - a₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
  have hge : 1 ≤ (s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2) := (one_le_div hden).mpr (by linarith)
  simp [radialFlowCutoff, Real.smoothTransition.one_of_one_le hge]

/-- Compactly supported radial contraction vector field on `E4`. -/
private def radialFlowField (a₁ b c : ℝ) (y : E4) : E4 :=
  -(c * radialFlowCutoff a₁ b (‖y‖ ^ 2)) • y

/-- One-dimensional radial speed field governing norms along `radialFlowField`. -/
private def radialFlowScalarField (a₁ b c : ℝ) (s : ℝ) : ℝ :=
  -(c * radialFlowCutoff a₁ b (s ^ 2)) * s

private theorem contDiff_radialFlowField (a₁ b c : ℝ) :
    ContDiff ℝ ∞ (radialFlowField a₁ b c) :=
  ((contDiff_const.mul ((contDiff_radialFlowCutoff a₁ b).comp
    (contDiff_norm_sq ℝ))).neg).smul contDiff_id

private theorem contDiff_radialFlowScalarField (a₁ b c : ℝ) :
    ContDiff ℝ ∞ (radialFlowScalarField a₁ b c) :=
  ((contDiff_const.mul ((contDiff_radialFlowCutoff a₁ b).comp
    (contDiff_id.pow 2))).neg).mul contDiff_id

private theorem contMDiff_radialFlowField (a₁ b c : ℝ) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y : E4 => (⟨y, radialFlowField a₁ b c y⟩ : TangentBundle (𝓡 4) E4)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := radialFlowField a₁ b c)).mpr
    (contDiff_radialFlowField a₁ b c)

private theorem contMDiff_radialFlowScalarField (a₁ b c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ => (⟨s, radialFlowScalarField a₁ b c s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := radialFlowScalarField a₁ b c)).mpr
    (contDiff_radialFlowScalarField a₁ b c)

private theorem radialFlowField_eq_zero_of_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {y : E4} (hy : b ≤ ‖y‖) : radialFlowField a₁ b c y = 0 := by
  have hsq : b ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
  simp [radialFlowField, radialFlowCutoff_eq_zero_of_ge ha₁ hb hsq]

private theorem radialFlowScalarField_eq_zero_of_abs_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {s : ℝ} (hs : b ≤ |s|) : radialFlowScalarField a₁ b c s = 0 := by
  have hsq : b ^ 2 ≤ s ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg s]) hs
  simp [radialFlowScalarField, radialFlowCutoff_eq_zero_of_ge ha₁ hb hsq]

private theorem isComplete_radialFlowField {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓡 4) (radialFlowField a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_radialFlowField a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : E4) b) fun _ hy =>
      radialFlowField_eq_zero_of_ge ha₁ hb
        (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))

private theorem isComplete_radialFlowScalarField {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ)) (radialFlowScalarField a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_radialFlowScalarField a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : ℝ) b) fun _ hs =>
      radialFlowScalarField_eq_zero_of_abs_ge ha₁ hb
        (le_of_not_ge fun h => hs (by simpa [mem_closedBall, Real.dist_eq] using h))

/-- Compactly supported radial contraction diffeotopy of `E4` supported inside `closedBall 0 b`,
acting by linear contraction `y ↦ exp (-c) • y` inside `closedBall 0 a` for `0 < a < a₁ < b`. -/
private def radialScaleFlow {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    Diffeotopy (𝓡 4) ∞ E4 :=
  globalFlowDiffeotopy le_top (contMDiff_radialFlowField a₁ b c)
    (isComplete_radialFlowField ha₁ hb) 1

private theorem radialScaleFlow_eq_self {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (t : unitInterval) {y : E4} (hy : b ≤ ‖y‖) :
    radialScaleFlow (c := c) ha₁ hb (t, y) = y :=
  globalFlowDiffeotopy_apply_of_eq_zero le_top (contMDiff_radialFlowField a₁ b c)
    (isComplete_radialFlowField ha₁ hb) 1 (radialFlowField_eq_zero_of_ge ha₁ hb hy) t

private theorem radialScaleFlow_final_radial {a₁ b c : ℝ}
    (ha₁ : 0 < a₁) (hb : a₁ < b) (hc : 0 < c) {y : E4} (hy : y ≠ 0) :
    ∃ r : ℝ, 1 ≤ r ∧ (radialScaleFlow (c := c) ha₁ hb).final.symm y = r • y := by
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun z : E4 => (⟨z, radialFlowField a₁ b c z⟩ : TangentBundle (𝓡 4) E4)) :=
    (contMDiff_radialFlowField a₁ b c).of_le (by simp)
  have hw : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun s : ℝ => (⟨s, radialFlowScalarField a₁ b c s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_radialFlowScalarField a₁ b c).of_le (by simp)
  have hcv := isComplete_radialFlowField (c := c) ha₁ hb
  have hcw := isComplete_radialFlowScalarField (c := c) ha₁ hb
  let ψ := globalFlow (radialFlowScalarField a₁ b c) hw hcw
  have hψ0 (t : ℝ) : ψ t 0 = 0 :=
    globalFlow_eq_of_isMIntegralCurve hw hcw
      (isMIntegralCurve_const (by simp [radialFlowScalarField] :
        radialFlowScalarField a₁ b c 0 = 0)) t
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let α : ℝ → ℝ := fun t => ψ t ‖y‖
  have hα_cont : Continuous α := ψ.continuous continuous_id continuous_const
  have hα_ne_zero (t : ℝ) : α t ≠ 0 := by
    intro h0
    have hback := congrArg (ψ (-t)) (h0.trans (hψ0 t).symm)
    simp only [α, ← ψ.map_add, neg_add_cancel, ψ.map_zero] at hback
    exact hynorm.ne' hback
  have hα_pos (t : ℝ) : 0 < α t := by
    by_contra hle
    push Not at hle
    have hlt : α t < 0 := lt_of_le_of_ne hle (hα_ne_zero t)
    rcases le_total t 0 with ht | ht
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc ht hα_cont.continuousOn
        ⟨hlt.le, (by simp [α] : (0 : ℝ) ≤ α 0)⟩
      exact hα_ne_zero u hu
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' ht hα_cont.continuousOn
        ⟨hlt.le, (by simp [α] : (0 : ℝ) ≤ α 0)⟩
      exact hα_ne_zero u hu
  have hα_deriv (t : ℝ) : HasDerivAt α (radialFlowScalarField a₁ b c (α t)) t := by
    have hm := isMIntegralCurve_globalFlow hw hcw ‖y‖ t
    exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp hm)
  have hα_anti : Antitone α := by
    refine antitone_of_deriv_nonpos (fun t => (hα_deriv t).differentiableAt) fun t => ?_
    rw [(hα_deriv t).deriv]
    have hnonneg : 0 ≤ c * radialFlowCutoff a₁ b (α t ^ 2) * α t :=
      mul_nonneg (mul_nonneg hc.le (radialFlowCutoff_nonneg a₁ b _)) (hα_pos t).le
    simpa [radialFlowScalarField, neg_mul] using neg_nonpos.mpr hnonneg
  let u : E4 := ‖y‖⁻¹ • y
  have hunorm : ‖u‖ = 1 := norm_smul_inv_norm hy
  let γ : ℝ → E4 := fun t => α t • u
  have hγ0 : γ 0 = y := by
    simp [γ, α, u, smul_smul, mul_inv_cancel₀ hynorm.ne']
  have hγ_curve : IsMIntegralCurve (I := 𝓡 4) γ (radialFlowField a₁ b c) := by
    intro t
    have hd : HasDerivAt γ (radialFlowScalarField a₁ b c (α t) • u) t := (hα_deriv t).smul_const u
    have heq : radialFlowScalarField a₁ b c (α t) • u = radialFlowField a₁ b c (γ t) := by
      have hgn : ‖γ t‖ = α t := by
        rw [norm_smul, Real.norm_of_nonneg (hα_pos t).le, hunorm, mul_one]
      simp only [radialFlowScalarField, radialFlowField, γ, hgn, smul_smul]
    exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt
  have hflow : globalFlow (radialFlowField a₁ b c) hv hcv (-1) y = γ (-1) := by
    have h := globalFlow_eq_of_isMIntegralCurve hv hcv hγ_curve (-1)
    simpa only [hγ0] using h
  have hsymm : (radialScaleFlow (c := c) ha₁ hb).final.symm y =
      maximalIntegralCurve (I := 𝓡 4) (radialFlowField a₁ b c) y (-1) := by
    let Φ := radialScaleFlow (c := c) ha₁ hb
    have h1 := globalFlowDiffeotopy_toDiffeomorph_symm_apply (I := 𝓡 4) le_top
      (contMDiff_radialFlowField a₁ b c) (isComplete_radialFlowField ha₁ hb) 1 (1, y)
    rw [← Φ.final_symm, Φ.symm.final_apply, Φ.symm_apply]
    simpa [Φ, radialScaleFlow] using congrArg Prod.snd h1
  refine ⟨α (-1) / ‖y‖,
    (one_le_div hynorm).mpr (by simpa [α] using hα_anti (by norm_num : (-1 : ℝ) ≤ 0)), ?_⟩
  rw [hsymm, ← globalFlow_apply hv hcv, hflow]
  simp [γ, u, div_eq_mul_inv, smul_smul]

private theorem radialScaleFlow_final_of_le {a a₁ b c : ℝ} (ha : 0 < a) (ha₁ : a < a₁)
    (hb : a₁ < b) (hc : 0 < c) {y : E4} (hy : ‖y‖ ≤ a) :
    (radialScaleFlow (c := c) (ha.trans ha₁) hb).final y = Real.exp (-c) • y := by
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun z : E4 => (⟨z, radialFlowField a₁ b c z⟩ : TangentBundle (𝓡 4) E4)) :=
    (contMDiff_radialFlowField a₁ b c).of_le (by simp)
  let ε : ℝ := Real.log (a₁ / a) / (2 * c)
  have hε : 0 < ε := div_pos (Real.log_pos ((one_lt_div ha).mpr ha₁)) (by positivity)
  let γ : ℝ → E4 := fun t => Real.exp (-c * t) • y
  have hγ_curve : IsMIntegralCurveOn (I := 𝓡 4) γ (radialFlowField a₁ b c) (Ioo (-ε) 2) := by
    intro t ht
    have hnorm : ‖γ t‖ ≤ a₁ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hct : -c * t ≤ Real.log (a₁ / a) / 2 := by
        have ht1 : -ε < t := ht.1
        have : -c * t < c * ε := by nlinarith
        have hce : c * ε = Real.log (a₁ / a) / 2 := by
          dsimp [ε]
          field_simp [hc.ne']
        linarith
      have hexp : Real.exp (-c * t) ≤ a₁ / a := by
        calc Real.exp (-c * t) ≤ Real.exp (Real.log (a₁ / a)) :=
              Real.exp_le_exp.mpr (by linarith [Real.log_pos ((one_lt_div ha).mpr ha₁)])
          _ = a₁ / a := Real.exp_log (div_pos (ha.trans ha₁) ha)
      calc Real.exp (-c * t) * ‖y‖ ≤ (a₁ / a) * a :=
            mul_le_mul hexp hy (norm_nonneg y) (div_pos (ha.trans ha₁) ha).le
        _ = a₁ := div_mul_cancel₀ a₁ ha.ne'
    have hcut : radialFlowCutoff a₁ b (‖γ t‖ ^ 2) = 1 :=
      radialFlowCutoff_eq_one_of_le (ha.trans ha₁) hb
        (sq_le_sq' (by linarith [norm_nonneg (γ t), ha.trans ha₁]) hnorm)
    have hd : HasDerivAt γ ((-c * Real.exp (-c * t)) • y) t := by
      have h1 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      exact (h1.smul_const y).congr_deriv (by ring_nf)
    have heq : (-c * Real.exp (-c * t)) • y = radialFlowField a₁ b c (γ t) := by
      rw [radialFlowField, hcut]
      simp [γ, smul_smul]
    exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have heq := hγ_curve.eqOn_maximalIntegralCurve hv ⟨neg_lt_zero.mpr hε, by norm_num⟩
    (x := y) (by simp [γ]) ⟨(neg_lt_zero.mpr hε).trans zero_lt_one, by norm_num⟩
  have happly := globalFlowDiffeotopy_apply (I := 𝓡 4) le_top (contMDiff_radialFlowField a₁ b c)
    (isComplete_radialFlowField (ha₁ := ha.trans ha₁) hb) 1 (1, y)
  rw [Diffeotopy.final_apply]
  exact happly.trans (by simpa [γ] using heq)

private theorem radialScaleFlow_final_symm_norm_gt {a a₁ b c r : ℝ} (ha : 0 < a)
    (ha₁ : a < a₁) (hb : a₁ < b) (hc : 0 < c) (hr : r ≤ a) {y : E4}
    (hy : Real.exp (-c) * r < ‖y‖) :
    r < ‖(radialScaleFlow (c := c) (ha.trans ha₁) hb).final.symm y‖ := by
  let Φ := radialScaleFlow (c := c) (ha.trans ha₁) hb
  by_contra hle
  push Not at hle
  have hscale : Φ.final (Φ.final.symm y) = Real.exp (-c) • Φ.final.symm y :=
    radialScaleFlow_final_of_le ha ha₁ hb hc (hle.trans hr)
  rw [Diffeomorph.apply_symm_apply] at hscale
  have hny : ‖y‖ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
    calc ‖y‖ = ‖Real.exp (-c) • Φ.final.symm y‖ := congrArg norm hscale
      _ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : Real.exp (-c) * ‖Φ.final.symm y‖ ≤ Real.exp (-c) * r :=
    mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  linarith

end RadialFlow

/-! ### Self-presentation via the radial collar and general exterior presentations -/

/-- Substituting any unit-ball filling `G` into the radial collar `SphericalCobordism.radial ℓ`
yields the rescaled filling `G.scale (1 / 2)` in graft order
(MWW l.1045–1076; F l.1294–1302). -/
theorem radial_isOrderedSubst_scaleHalf {H : FramedLink → Type} {ℓ : FramedLink}
    (G : BallFilling H ℓ) (hG : G.IsInUnitBall) (v : H ℓ) :
    ((SphericalCobordism.radial ℓ).labelled v).IsOrderedSubst
      (SphericalCobordism.radial ℓ).inputIndex G (G.scale (1 / 2) (by norm_num)) := by
  obtain ⟨_, r, hr, hcone⟩ := hG
  have hE : IsEmpty {j : Fin ((SphericalCobordism.radial ℓ).labelled v).n //
      j ≠ (SphericalCobordism.radial ℓ).inputIndex} :=
    ⟨fun j => j.property (Subsingleton.elim (α := Fin 1) j.val _)⟩
  have hinv : ∀ z : E4, (scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm z = (2 : ℝ) • z := by
    intro z
    change (1 / 2 : ℝ)⁻¹ • z = (2 : ℝ) • z
    norm_num
  refine ⟨(@Equiv.emptySum _ (Fin G.n) hE).symm, ?_, fun j => hE.elim j,
    fun j => ⟨rfl, Eventually.of_forall fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro a b hab
    change 0 * (G.n + 1) + a.val < 0 * (G.n + 1) + b.val
    simpa using hab
  · ext x
    simp only [Filling.scale, Filling.map_surface, SurfaceData.mem_map_carrier, hinv,
      SphericalCobordism.labelled_radial, Filling.radial, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_image, mem_closedBall_zero_iff]
    constructor
    · intro hx
      rcases le_or_gt (1 / 2 : ℝ) ‖x‖ with h | h
      · have h2x : r ≤ ‖(2 : ℝ) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          linarith
        exact .inl ⟨(ℓ.smul_mem_cone 2 two_pos x).mp ((hcone _ h2x).2.mp hx), h⟩
      · refine .inr ⟨(2 : ℝ) • x, ⟨hx, ?_⟩, by rw [smul_smul]; norm_num⟩
        rw [norm_smul, Real.norm_of_nonneg two_pos.le]
        linarith
    · rintro (⟨hxc, hhalf⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · have h2x : r ≤ ‖(2 : ℝ) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          linarith
        exact (hcone _ h2x).2.mpr ((ℓ.smul_mem_cone 2 two_pos x).mpr hxc)
      · rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  · have hopen : IsOpen {x : E4 | r / 2 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr ?_) fun x hx => ?_
    · intro x hx
      change r / 2 < ‖x‖
      have hx' : (1 / 2 : ℝ) ≤ ‖x‖ := hx.2
      linarith
    · change G.surface.f ((scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm x) = ℓ.f x
      rw [hinv]
      have h2x : r ≤ ‖(2 : ℝ) • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg two_pos.le]
        linarith [show r / 2 < ‖x‖ from hx]
      exact (hcone _ h2x).1.trans (ℓ.f_smul 2 two_pos x)
  · refine Eventually.of_forall fun y => ?_
    change G.surface.f ((scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm ((1 / 2 : ℝ) • y)) =
      G.surface.f y
    rw [hinv, smul_smul]
    norm_num

/-- Every unit-ball filling `G` is ambiently isotopic to its half-scale copy `G.scale (1 / 2)`
via a compactly supported radial contraction diffeotopy, preserving the input enumeration
(MWW l.1045–1076; F l.1294–1302). -/
theorem isotopicAlong_scaleHalf_of_isInUnitBall {H : FramedLink → Type} {ℓ : FramedLink}
    (G : BallFilling H ℓ) (hG : G.IsInUnitBall) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      G.IsotopicAlong (G.scale (1 / 2) (by norm_num)) Φ (Equiv.refl _) := by
  obtain ⟨hballs, r, hr, hcone⟩ := hG
  let Φ := radialScaleFlow (a₁ := 3 / 2) (b := 2) (c := Real.log 2) (by norm_num) (by norm_num)
  have hc : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hinv : ∀ z : E4, (scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm z = (2 : ℝ) • z := by
    intro z
    change (1 / 2 : ℝ)⁻¹ • z = (2 : ℝ) • z
    norm_num
  have hscale_ball : ∀ {y : E4}, ‖y‖ ≤ 1 → Φ.final y = (1 / 2 : ℝ) • y := fun hy => by
    rw [radialScaleFlow_final_of_le (a := 1) (by norm_num) (by norm_num) (by norm_num) hc hy, hexp]
  refine ⟨Φ, ⟨closedBall (0 : E4) 2, isCompact_closedBall 0 2, fun t x hx =>
    radialScaleFlow_eq_self (by norm_num) (by norm_num) t
      (le_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h))⟩,
    fun _ => rfl, fun i => ?_, ?_, ?_⟩
  · obtain ⟨U, hUo, hBU, -, hloc⟩ := G.isBallChart i
    have hcont : ContinuousOn (G.chart i) U := fun y hy =>
      (hloc y hy).1.contMDiffAt.continuousAt.continuousWithinAt
    have hopen : IsOpen (U ∩ G.chart i ⁻¹' ball (0 : E4) 1) :=
      hcont.isOpen_inter_preimage hUo isOpen_ball
    have hsub : closedBall (0 : E4) 1 ⊆ U ∩ G.chart i ⁻¹' ball (0 : E4) 1 := fun y hy =>
      ⟨hBU hy, hballs i ⟨y, hy, rfl⟩⟩
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => ?_
    change (1 / 2 : ℝ) • G.chart i y = Φ.final (G.chart i y)
    exact (hscale_ball (mem_ball_zero_iff.mp hy.2).le).symm
  · ext x
    simp only [Filling.scale, Filling.map_surface, SurfaceData.mem_map_carrier, hinv, mem_image]
    constructor
    · intro hx
      refine ⟨Φ.final.symm x, ?_, Φ.final.apply_symm_apply x⟩
      by_cases hlt : ‖x‖ < 1 / 2
      · have h2x : ‖(2 : ℝ) • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          linarith
        have hfeq : Φ.final ((2 : ℝ) • x) = x := by
          rw [hscale_ball h2x, smul_smul]
          norm_num
        have hsymm : Φ.final.symm x = (2 : ℝ) • x :=
          (congrArg Φ.final.symm hfeq).symm.trans (Φ.final.symm_apply_apply _)
        rwa [hsymm]
      · push Not at hlt
        have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
        obtain ⟨μ, hμ1, hμeq⟩ :=
          radialScaleFlow_final_radial (a₁ := 3 / 2) (b := 2) (c := Real.log 2)
            (by norm_num) (by norm_num) hc hx0
        have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
        have hsymm_gt : r < ‖Φ.final.symm x‖ := by
          refine radialScaleFlow_final_symm_norm_gt (a := 1) (by norm_num) (by norm_num)
            (by norm_num) hc hr.le ?_
          rw [hexp]
          linarith
        have h2x_ge : r ≤ ‖(2 : ℝ) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          linarith
        have hxc : x ∈ ℓ.cone := (ℓ.smul_mem_cone 2 two_pos x).mp ((hcone _ h2x_ge).2.mp hx)
        exact (hcone _ hsymm_gt.le).2.mpr (hμeq ▸ (ℓ.smul_mem_cone μ hμpos x).mpr hxc)
    · rintro ⟨y, hy, rfl⟩
      by_cases hlt : ‖y‖ ≤ 1
      · rw [hscale_ball hlt, smul_smul]
        simpa using hy
      · push Not at hlt
        have hgt : r ≤ ‖y‖ := hr.le.trans hlt.le
        have hyl : y ∈ ℓ.cone := (hcone y hgt).2.mp hy
        have hΦ0 : Φ.final y ≠ 0 := by
          intro h0
          have hy0 : y = 0 := Φ.final.injective (h0.trans (by
            have := hscale_ball (y := (0 : E4)) (by simp)
            simpa using this.symm))
          rw [hy0, norm_zero] at hlt
          linarith
        obtain ⟨μ, hμ1, hμeq⟩ :=
          radialScaleFlow_final_radial (a₁ := 3 / 2) (b := 2) (c := Real.log 2)
            (by norm_num) (by norm_num) hc hΦ0
        have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
        rw [Diffeomorph.symm_apply_apply] at hμeq
        have hΦl : Φ.final y ∈ ℓ.cone := by
          have : μ • Φ.final y ∈ ℓ.cone := hμeq ▸ hyl
          exact (ℓ.smul_mem_cone μ hμpos _).mp this
        have hΦ_ge : 1 / 2 ≤ ‖Φ.final y‖ := by
          by_contra hlt2
          push Not at hlt2
          have h2le : ‖(2 : ℝ) • Φ.final y‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg two_pos.le]
            linarith
          have hfeq : Φ.final ((2 : ℝ) • Φ.final y) = Φ.final y := by
            rw [hscale_ball h2le, smul_smul]
            norm_num
          have hyeq : y = (2 : ℝ) • Φ.final y := (Φ.final.injective hfeq).symm
          rw [hyeq] at hlt
          linarith
        have h2Φ : r ≤ ‖(2 : ℝ) • Φ.final y‖ := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          linarith
        exact (hcone _ h2Φ).2.mpr ((ℓ.smul_mem_cone 2 two_pos _).mpr hΦl)
  · refine Eventually.of_forall fun y => ?_
    change G.surface.f ((scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm (Φ.final y)) =
      G.surface.f y
    rw [hinv]
    by_cases hlt : ‖y‖ ≤ 1
    · rw [hscale_ball hlt, smul_smul]
      norm_num
    · push Not at hlt
      have hgt : r ≤ ‖y‖ := hr.le.trans hlt.le
      have hΦ0 : Φ.final y ≠ 0 := by
        intro h0
        have hy0 : y = 0 := Φ.final.injective (h0.trans (by
          have := hscale_ball (y := (0 : E4)) (by simp)
          simpa using this.symm))
        rw [hy0, norm_zero] at hlt
        linarith
      obtain ⟨μ, hμ1, hμeq⟩ :=
        radialScaleFlow_final_radial (a₁ := 3 / 2) (b := 2) (c := Real.log 2)
          (by norm_num) (by norm_num) hc hΦ0
      have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
      rw [Diffeomorph.symm_apply_apply] at hμeq
      have hΦ_ge : 1 / 2 ≤ ‖Φ.final y‖ := by
        by_contra hlt2
        push Not at hlt2
        have h2le : ‖(2 : ℝ) • Φ.final y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          linarith
        have hfeq : Φ.final ((2 : ℝ) • Φ.final y) = Φ.final y := by
          rw [hscale_ball h2le, smul_smul]
          norm_num
        have hyeq : y = (2 : ℝ) • Φ.final y := (Φ.final.injective hfeq).symm
        rw [hyeq] at hlt
        linarith
      have h2Φ : r ≤ ‖(2 : ℝ) • Φ.final y‖ := by
        rw [norm_smul, Real.norm_of_nonneg two_pos.le]
        linarith
      rw [(hcone _ h2Φ).1, (hcone y hgt).1, ℓ.f_smul 2 two_pos _]
      conv_rhs => rw [hμeq]
      exact (ℓ.f_smul μ hμpos _).symm

/-- The radial collar `SphericalCobordism.radial ℓ` presents every unit-ball filling of `ℓ`
(MWW l.1045–1076; F l.1294–1302). -/
theorem radial_presentsBall_of_isInUnitBall {n : ℕ} {ℓ : FramedLink}
    (G : BallFilling (fun _ => Option (Fin n)) ℓ) (hG : G.IsInUnitBall) :
    (SphericalCobordism.radial ℓ).presentsBall G G := by
  obtain ⟨Φ, hiso⟩ := isotopicAlong_scaleHalf_of_isInUnitBall G hG
  exact SphericalCobordism.presentsBall_of_labelledSubst (SphericalCobordism.radial ℓ) G G
    (G.scale (1 / 2) (by norm_num))
    ((radial_isOrderedSubst_scaleHalf G hG none).imp fun _ h => h.2)
    ⟨Φ.symm, Equiv.refl _, hiso.symm⟩

/-- **Self-presentation of `splitInner`**: for every `n : ℕ` and `links : Fin n → FramedLink`,
the radial collar of `splitInputs links` presents `splitInner links`
(MWW l.1045–1076; F l.1294–1302). -/
theorem splitInner_presents_self {n : ℕ} (links : Fin n → FramedLink) :
    (SphericalCobordism.radial (splitInputs links)).presentsBall
      (splitInner links) (splitInner links) :=
  radial_presentsBall_of_isInUnitBall (splitInner links) (splitInner_unitBall links)

/-- Self-presentation of `splitInner links` after reindexing by `(splitOrder links).symm` so that
every input ball `i : Fin n` carries the literal tag `some i`
(MWW l.1045–1076; F l.1294–1302). -/
theorem splitInner_presents_reindexed {n : ℕ} (links : Fin n → FramedLink) :
    (SphericalCobordism.radial (splitInputs links)).presentsBall (splitInner links)
      { (splitInner links).reindex (splitOrder links).symm with label := fun i => some i } := by
  have hre : { (splitInner links).reindex (splitOrder links).symm with
      label := fun i => some i } = (splitInner links).reindex (splitOrder links).symm := by
    have hlab : (fun i : Fin n => (some i : Option (Fin n))) =
        ((splitInner links).reindex (splitOrder links).symm).label := by
      funext i
      change some i = (splitInner links).label ((splitOrder links).symm i)
      rw [splitInner_label, Equiv.apply_symm_apply]
    simp only [hlab]
  rw [hre]
  obtain ⟨G, hsubst, hiso⟩ := splitInner_presents_self links
  exact ⟨G, hsubst, hiso.trans ((splitInner links).reindex_isotopic (splitOrder links).symm).symm⟩

/-- `presentsBall` is invariant under ambient isotopy of the target filling
(MWW l.1045–1076; F l.1294–1302). -/
theorem presentsBall_of_isotopic {n : ℕ} {src dst : FramedLink}
    (S : SphericalCobordism src dst)
    {inner : BallFilling (fun _ => Option (Fin n)) src}
    {target₁ target₂ : BallFilling (fun _ => Option (Fin n)) dst}
    (hS : S.presentsBall inner target₁) (hiso : target₁.Isotopic target₂) :
    S.presentsBall inner target₂ := by
  obtain ⟨G, hs, hi⟩ := hS
  exact ⟨G, hs, hi.trans hiso⟩

/-- A spherical cobordism pushed forward by an orientation-preserving diffeomorphism of `E4`
that fixes a neighborhood of `closedBall 0 (1 / 2)` and carries `src` to `dst` outside a ball
of radius `< 1` (MWW l.1045–1076; F l.1294–1302). -/
def cobordismOfAmbientDiffeo {src dst : FramedLink}
    (Φ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4)
    (hΦ_op : ∀ x, Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation Φ x)
    (hΦ_in : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) (1 / 2)), Φ y = y)
    {r : ℝ} (hr : r < 1)
    (hΦ_out : ∀ y : E4, r ≤ ‖y‖ →
      dst.f y = src.f (Φ.symm y) ∧ (y ∈ dst.cone ↔ Φ.symm y ∈ src.cone))
    (hΦ_norm : ∀ y : E4, r ≤ ‖y‖ → 1 / 2 ≤ ‖Φ.symm y‖) :
    SphericalCobordism src dst :=
  have hmap : dst.toSurfaceData.IsMapOf Φ.toEquiv src.toSurfaceData := by
    filter_upwards [(isCompact_closedBall (0 : E4) r).compl_mem_cocompact] with y hy
    have hge : r ≤ ‖y‖ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      exact hy.le
    exact hΦ_out y hge
  { filling := (SphericalCobordism.radial src).filling.map Φ hΦ_op hmap
    one := rfl
    input := rfl
    input_chart := by
      have hcont : Continuous (fun y : E4 => (1 / 2 : ℝ) • y) := continuous_const_smul _
      have hsub : (fun y : E4 => (1 / 2 : ℝ) • y) '' closedBall (0 : E4) 1 ⊆
          closedBall (0 : E4) (1 / 2) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hy' := mem_closedBall_zero_iff.mp hy
        linarith
      obtain ⟨U, hUo, hUc, hUeq⟩ := eventually_nhdsSet_iff_exists.mp hΦ_in
      have hopen : IsOpen ((fun y : E4 => (1 / 2 : ℝ) • y) ⁻¹' U) := hUo.preimage hcont
      refine eventually_of_mem (hopen.mem_nhdsSet.mpr fun y hy =>
        hUc (hsub ⟨y, hy, rfl⟩)) fun y hy => ?_
      exact hUeq _ hy
    inUnitBall := by
      refine ⟨fun _ => ?_, max r (1 / 2), max_lt hr (by norm_num), fun y hy => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        have hyh : (1 / 2 : ℝ) • y ∈ closedBall (0 : E4) (1 / 2) := by
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
        change Φ ((1 / 2 : ℝ) • y) ∈ ball (0 : E4) 1
        rw [hΦ_in.self_of_nhdsSet _ hyh, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      · have hge : r ≤ ‖y‖ := (le_max_left _ _).trans hy
        have hho := hΦ_out y hge
        have hhn := hΦ_norm y hge
        refine ⟨hho.1.symm, ?_⟩
        simp only [Filling.map_surface, SurfaceData.mem_map_carrier, SphericalCobordism.radial,
          Filling.radial, mem_inter_iff, mem_ofPred_eq]
        exact (and_iff_left hhn).trans hho.2.symm }

/-- Pushforward presentation along an ambient diffeomorphism fixing a neighborhood of
`closedBall 0 (1 / 2)`: if a ball filling `B` is ambiently isotopic to the image of
`(splitInner B.link).scale (1 / 2)` under `Φ`, then `cobordismOfAmbientDiffeo Φ` presents `B`
(MWW l.1045–1076; F l.1294–1302). -/
theorem presentsBall_of_ambientDiffeo {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ)
    (Φ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4)
    (hΦ_op : ∀ x, Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation Φ x)
    (hΦ_in : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) (1 / 2)), Φ y = y)
    {r : ℝ} (hr : r < 1)
    (hΦ_out : ∀ y : E4, r ≤ ‖y‖ →
      ℓ.f y = (splitInputs B.link).f (Φ.symm y) ∧
        (y ∈ ℓ.cone ↔ Φ.symm y ∈ (splitInputs B.link).cone))
    (hΦ_norm : ∀ y : E4, r ≤ ‖y‖ → 1 / 2 ≤ ‖Φ.symm y‖)
    (hmap : ℓ.toSurfaceData.IsMapOf Φ.toEquiv (splitInputs B.link).toSurfaceData)
    (hiso : (((splitInner B.link).scale (1 / 2) (by norm_num)).map Φ hΦ_op hmap).Isotopic
      { B with label := fun i => some i }) :
    (cobordismOfAmbientDiffeo Φ hΦ_op hΦ_in hr hΦ_out hΦ_norm).presentsBall
      (splitInner B.link) { B with label := fun i => some i } := by
  let S := cobordismOfAmbientDiffeo Φ hΦ_op hΦ_in hr hΦ_out hΦ_norm
  have hsubst0 : ((SphericalCobordism.radial (splitInputs B.link)).labelled
      (H := fun _ => Option (Fin B.n)) none).IsSubst
      (SphericalCobordism.radial (splitInputs B.link)).inputIndex
      (splitInner B.link) ((splitInner B.link).scale (1 / 2) (by norm_num)) :=
    (radial_isOrderedSubst_scaleHalf (splitInner B.link) (splitInner_unitBall B.link) none).imp
      fun _ h => h.2
  have hsubst := hsubst0.map hΦ_op hmap
  exact SphericalCobordism.presentsBall_of_labelledSubst S (splitInner B.link)
    { B with label := fun i => some i }
    (((splitInner B.link).scale (1 / 2) (by norm_num)).map Φ hΦ_op hmap) hsubst hiso

/-! ### Section 2: `LasagnaAlgebra` evaluation of `splitInner` and presented fillings -/

/-- Equip the `n`-input split ball `splitInner links` with arbitrary labels `v i : H (links i)`. -/
def splitInnerLabelled {H : FramedLink → Type} {n : ℕ} (links : Fin n → FramedLink)
    (v : ∀ i : Fin n, H (links i)) : BallFilling H (splitInputs links) where
  n := (splitInner links).n
  chart := (splitInner links).chart
  link := (splitInner links).link
  label i := (splitInner_link links i).symm ▸ v (splitOrder links i)
  surface := (splitInner links).surface
  isBallChart := (splitInner links).isBallChart
  disjoint := (splitInner links).disjoint
  isFramedSurface := (splitInner links).isFramedSurface
  collar := (splitInner links).collar
  end_eq := (splitInner links).end_eq

theorem splitInnerLabelled_isInUnitBall {H : FramedLink → Type} {n : ℕ}
    (links : Fin n → FramedLink) (v : ∀ i : Fin n, H (links i)) :
    (splitInnerLabelled links v).IsInUnitBall :=
  splitInner_unitBall links

/-- At `n = 0`, `splitInnerLabelled` evaluates to the empty ball in any `LasagnaAlgebra k`
(MWW l.1045–1076; F l.1294–1302). -/
theorem splitInner_eval_zero {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (links : Fin 0 → FramedLink) (v : ∀ i : Fin 0, A.H (links i)) :
    A.ev (splitInnerLabelled links v) = A.ev (Filling.emptyBall A.H) := by
  have h : splitInnerLabelled links v = Filling.emptyBall A.H := by
    unfold splitInnerLabelled
    simp only [splitInner_zero, nullaryInner, Filling.emptyBall, Filling.empty]
    congr 1
    funext i
    exact i.elim0
  exact congrArg A.ev h

/-- At `n = 1`, `splitInnerLabelled` evaluates to the unique label `v 0` in any `LasagnaAlgebra k`
(MWW l.1045–1076; F l.1294–1302). -/
theorem splitInner_eval_one {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (links : Fin 1 → FramedLink) (v : ∀ i : Fin 1, A.H (links i)) :
    A.ev (splitInnerLabelled links v) = v 0 := by
  have hrad : (splitInnerLabelled links v).IsRadial (v 0) := by
    refine ⟨rfl, 1 / 2, by norm_num, ?_, Eventually.of_forall fun _ => rfl, rfl,
      Eventually.of_forall fun _ => rfl⟩
    rfl
  exact A.ev_radial _ (v 0) hrad

/-- The `splitOrder` enumeration of `splitInner links` is strictly monotone for every `n : ℕ`. -/
theorem strictMono_splitOrder : ∀ {n : ℕ} (links : Fin n → FramedLink),
    StrictMono (splitOrder links)
  | 0, _ => fun i => i.elim0
  | 1, _ => fun a b hab => by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      change a.val < b.val at hab
      omega
  | _ + 2, _ => strictMono_id

/-- Homogeneous labels on `splitInnerLabelled` evaluate into the sum of their homological degrees
(F l.203–207, 1294–1302). -/
theorem splitInner_eval_mem_grade {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {n : ℕ} (links : Fin n → FramedLink) (degree : Fin n → ℤ)
    (v : ∀ i : Fin n, A.H (links i)) (hv : ∀ i, v i ∈ A.grade (links i) (degree i)) :
    A.ev (splitInnerLabelled links v) ∈ A.grade (splitInputs links) (∑ i, degree i) := by
  have hsum : (∑ i : Fin (splitInner links).n, degree (splitOrder links i)) = ∑ i, degree i :=
    Equiv.sum_comp (splitOrder links) degree
  rw [← hsum]
  refine A.ev_mem_grade (splitInnerLabelled links v)
    (fun i => degree (splitOrder links i)) fun i => ?_
  have hmem : ∀ {ℓ₁ ℓ₂ : FramedLink} (h : ℓ₁ = ℓ₂) {d : ℤ} {x : A.H ℓ₂},
      x ∈ A.grade ℓ₂ d → (h.symm ▸ x : A.H ℓ₁) ∈ A.grade ℓ₁ d := by
    rintro ℓ₁ ℓ₂ rfl _ _ hx
    exact hx
  exact hmem (splitInner_link links i) (hv (splitOrder links i))

/-- **Evaluation of any `splitInner`-presented ball filling**: if a spherical cobordism
`S : SphericalCobordism (splitInputs B.link) ℓ` presents `{ B.geometry with label := some }`
from `splitInner B.link`, then evaluating `B` in ANY `LasagnaAlgebra k` `A` equals applying
`S.eval A` to `A.ev (splitInnerLabelled B.link B.label)` — with no homogeneity assumption on
the labels `B.label` (MWW l.1045–1076; F l.203–210, 1294–1302). -/
theorem splitInner_eval_lasagnaAlgebra {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {ℓ : FramedLink} (B : BallFilling A.H ℓ)
    (S : SphericalCobordism (splitInputs B.link) ℓ)
    (hS : S.presentsBall (splitInner B.link) { B.geometry with label := fun i => some i }) :
    S.eval A (A.ev (splitInnerLabelled B.link B.label)) = A.ev B := by
  rcases S with ⟨⟨N, chart, link, label, surface, hb, hd, hf, hc, he⟩, one, input, ic, iu⟩
  dsimp only at one input hS ⊢
  subst one
  have hlink : link = fun _ => splitInputs B.link := funext fun i =>
    (congrArg link (Subsingleton.elim i ⟨0, by decide⟩)).trans input
  subst hlink
  let S : SphericalCobordism (splitInputs B.link) ℓ :=
    ⟨⟨1, chart, fun _ => splitInputs B.link, label, surface, hb, hd, hf, hc, he⟩,
      rfl, rfl, ic, iu⟩
  obtain ⟨grafted, ⟨e_sub, _, hsub_in, hsub_car, hsub_f1, hsub_f2⟩,
    ⟨Φ, e_iso, hK, htag_iso, hchart_iso, hcar_iso, hf_iso⟩⟩ := hS
  have hlink_iso : ∀ j : Fin grafted.n, grafted.link j = B.link (e_iso j) := fun j =>
    (congrArg Sigma.fst (htag_iso j)).symm
  have hlabel_iso : ∀ j : Fin grafted.n, grafted.label j = some (e_iso j) := fun j =>
    (eq_of_heq (Sigma.mk.inj_iff.mp (htag_iso j)).2).symm
  let graftedA : BallFilling A.H ℓ :=
    { n := grafted.n
      chart := grafted.chart
      link := grafted.link
      label := fun j => (hlink_iso j).symm ▸ B.label (e_iso j)
      surface := grafted.surface
      isBallChart := grafted.isBallChart
      disjoint := grafted.disjoint
      isFramedSurface := grafted.isFramedSurface
      collar := grafted.collar
      end_eq := grafted.end_eq }
  let graftedA' : BallFilling A.H ℓ := graftedA.reindex e_iso.symm
  have hisoA : graftedA'.IsotopicAlong B Φ (Equiv.refl _) := by
    refine ⟨hK, fun i => ?_, fun i => ?_, hcar_iso, hf_iso⟩
    · refine Sigma.ext ?_ ?_
      · change B.link i = grafted.link (e_iso.symm i)
        rw [hlink_iso (e_iso.symm i)]
        exact congrArg B.link (e_iso.apply_symm_apply i).symm
      · change HEq (B.label i) ((hlink_iso (e_iso.symm i)).symm ▸ B.label (e_iso (e_iso.symm i)))
        have hcast : ∀ {a b : FramedLink} (hab : a = b) (x : A.H b), HEq x (hab.symm ▸ x) := by
          rintro a b rfl x; exact HEq.rfl
        have hbi : HEq (B.label i) (B.label (e_iso (e_iso.symm i))) :=
          (congr_arg_heq B.label (e_iso.apply_symm_apply i)).symm
        exact hbi.trans (hcast (hlink_iso (e_iso.symm i)) (B.label (e_iso (e_iso.symm i))))
    · have hci := hchart_iso (e_iso.symm i)
      have heq : e_iso (e_iso.symm i) = i := e_iso.apply_symm_apply i
      rw [heq] at hci
      exact hci
  have hev_iso : A.ev graftedA' = A.ev B := by
    simpa using A.ev_isotopic graftedA' B (.ordered hisoA strictMono_id)
  have hE : IsEmpty {j : Fin S.filling.n // j ≠ S.inputIndex} :=
    ⟨fun j => j.property (Subsingleton.elim (α := Fin 1) j.val S.inputIndex)⟩
  have he_order : ∀ m : Fin (splitInner B.link).n,
      e_iso (e_sub.symm (.inr m)) = splitOrder B.link m := by
    intro m
    have ht := (hsub_in m).1
    have hlab := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
    have h1 := hlabel_iso (e_sub.symm (.inr m))
    have h2 := splitInner_label B.link m
    exact Option.some.inj (h1.symm.trans (hlab.trans h2))
  let e_ord : Fin graftedA'.n ≃
      {j : Fin (S.labelled (A.ev (splitInnerLabelled B.link B.label))).n //
      j ≠ S.inputIndex} ⊕ Fin (splitInnerLabelled B.link B.label).n :=
    e_iso.symm.trans e_sub
  have hord_symm_inr : ∀ m : Fin (splitInner B.link).n,
      e_ord.symm (.inr m) = splitOrder B.link m := fun m => he_order m
  have hord_apply : ∀ a : Fin B.n, e_ord a = .inr ((splitOrder B.link).symm a) := by
    intro a
    apply e_ord.symm.injective
    have hl : e_ord.symm (e_ord a) = a := e_ord.symm_apply_apply a
    rw [hl, hord_symm_inr, Equiv.apply_symm_apply]
  have hstrict : StrictMono (Filling.graftPosition S.inputIndex ∘ e_ord) := by
    intro a b hab
    change Filling.graftPosition S.inputIndex (e_ord a) <
      Filling.graftPosition S.inputIndex (e_ord b)
    rw [hord_apply a, hord_apply b]
    simp only [Filling.graftPosition]
    have hlt : (splitOrder B.link).symm a < (splitOrder B.link).symm b := by
      refine (strictMono_splitOrder B.link).lt_iff_lt.mp ?_
      have ha : (splitOrder B.link) ((splitOrder B.link).symm a) = a :=
        Equiv.apply_symm_apply (splitOrder B.link) a
      have hb : (splitOrder B.link) ((splitOrder B.link).symm b) = b :=
        Equiv.apply_symm_apply (splitOrder B.link) b
      rw [ha, hb]
      exact hab
    exact Nat.add_lt_add_left hlt _
  have hsubstA : (S.labelled (A.ev (splitInnerLabelled B.link B.label))).IsOrderedSubst
      S.inputIndex (splitInnerLabelled B.link B.label) graftedA' := by
    refine ⟨e_ord, hstrict, fun j => hE.elim j, fun m => ⟨?_, ?_⟩, hsub_car, hsub_f1, hsub_f2⟩
    · refine Sigma.ext ?_ ?_
      · change grafted.link (e_iso.symm (e_ord.symm (.inr m))) = (splitInner B.link).link m
        rw [hlink_iso]
        have heq1 : e_iso (e_iso.symm (e_ord.symm (.inr m))) = splitOrder B.link m :=
          (e_iso.apply_symm_apply _).trans (hord_symm_inr m)
        rw [heq1]
        exact (splitInner_link B.link m).symm
      · change HEq
          ((hlink_iso (e_iso.symm (e_ord.symm (.inr m)))).symm ▸
            B.label (e_iso (e_iso.symm (e_ord.symm (.inr m)))))
          ((splitInner_link B.link m).symm ▸ B.label (splitOrder B.link m))
        have hcast : ∀ {a b : FramedLink} (hab : a = b) (x : A.H b), HEq (hab.symm ▸ x) x := by
          rintro a b rfl x; exact HEq.rfl
        have h1 := hcast (hlink_iso (e_iso.symm (e_ord.symm (.inr m))))
          (B.label (e_iso (e_iso.symm (e_ord.symm (.inr m)))))
        have h2 := hcast (splitInner_link B.link m) (B.label (splitOrder B.link m))
        have heq1 : e_iso (e_iso.symm (e_ord.symm (.inr m))) = splitOrder B.link m :=
          (e_iso.apply_symm_apply _).trans (hord_symm_inr m)
        have h3 : HEq (B.label (e_iso (e_iso.symm (e_ord.symm (.inr m)))))
            (B.label (splitOrder B.link m)) := congr_arg_heq B.label heq1
        exact (h1.trans h3).trans h2.symm
    · have hch := (hsub_in m).2
      have hidx : e_iso.symm (e_ord.symm (.inr m)) = e_sub.symm (.inr m) :=
        e_iso.symm_apply_apply (e_sub.symm (.inr m))
      change ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
        grafted.chart (e_iso.symm (e_ord.symm (.inr m))) y =
          chart ⟨0, by decide⟩ ((splitInner B.link).chart m y)
      rw [hidx]
      exact hch
  have hgraft := S.eval_signed_graft A (splitInnerLabelled B.link B.label) graftedA'
    (splitInnerLabelled_isInUnitBall B.link B.label) (.ordered hsubstA)
  simpa only [Units.val_one, Int.cast_one, one_smul, hev_iso] using hgraft


/-! ### Section 3: Radial lift of `S³` diffeotopies, stereographic caps, and cap boosts -/

section StereographicCaps

/-- The base point `(1, 0, 0, 0) ∈ S³`. -/
def basePole : Sphere :=
  ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![1, 0, 0, 0] : E4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0, 0] : E4)]⟩

/-- Inverse stereographic projection from `-basePole` mapping `ℝ³` onto `S³ \ {-basePole}`. -/
def invStereoVec (w : EuclideanSpace ℝ (Fin 3)) : E4 :=
  let d : ℝ := 1 + ‖w‖ ^ 2
  WithLp.toLp 2 ![(1 - ‖w‖ ^ 2) / d, 2 * w 0 / d, 2 * w 1 / d, 2 * w 2 / d]

theorem norm_invStereoVec (w : EuclideanSpace ℝ (Fin 3)) : ‖invStereoVec w‖ = 1 := by
  have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hwsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hsq : ‖invStereoVec w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [invStereoVec, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
      WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hd.ne']
    rw [← hwsq]
    ring
  nlinarith [norm_nonneg (invStereoVec w)]

/-- Inverse stereographic projection as a map `EuclideanSpace ℝ (Fin 3) → S³`. -/
def invStereo0 (w : EuclideanSpace ℝ (Fin 3)) : Sphere :=
  ⟨invStereoVec w, mem_sphere_zero_iff_norm.mpr (norm_invStereoVec w)⟩

/-- Forward stereographic projection from `-basePole` on `E4` (smooth where `1 + x 0 ≠ 0`). -/
def stereo0 (x : E4) : EuclideanSpace ℝ (Fin 3) :=
  (1 + x 0)⁻¹ • WithLp.toLp 2 ![x 1, x 2, x 3]

theorem stereo0_invStereo0 (w : EuclideanSpace ℝ (Fin 3)) : stereo0 (invStereo0 w : E4) = w := by
  have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1p : 1 + (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 / (1 + ‖w‖ ^ 2) := by
    field_simp [hd.ne']; ring
  ext i
  change (1 + (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2))⁻¹ *
    (WithLp.toLp 2 ![2 * w 0 / (1 + ‖w‖ ^ 2), 2 * w 1 / (1 + ‖w‖ ^ 2),
      2 * w 2 / (1 + ‖w‖ ^ 2)] : EuclideanSpace ℝ (Fin 3)) i = w i
  rw [h1p]
  fin_cases i <;> simp <;> field_simp [hd.ne']

theorem invStereo0_stereo0 {u : Sphere} (hu : (u : E4) 0 ≠ -1) :
    invStereo0 (stereo0 (u : E4)) = u := by
  have h1p : 1 + (u : E4) 0 ≠ 0 := by intro h; exact hu (by linarith)
  have hnsq : (u : E4) 0 ^ 2 + (u : E4) 1 ^ 2 + (u : E4) 2 ^ 2 + (u : E4) 3 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere u
    have h2 : ‖(u : E4)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hwsq : ‖stereo0 (u : E4)‖ ^ 2 = (1 - (u : E4) 0) / (1 + (u : E4) 0) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [stereo0, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    change ((1 + (u : E4) 0)⁻¹ * (u : E4) 1) ^ 2 + ((1 + (u : E4) 0)⁻¹ * (u : E4) 2) ^ 2 +
      ((1 + (u : E4) 0)⁻¹ * (u : E4) 3) ^ 2 = (1 - (u : E4) 0) / (1 + (u : E4) 0)
    field_simp [h1p]
    nlinarith [hnsq]
  have hd : 1 + ‖stereo0 (u : E4)‖ ^ 2 = 2 / (1 + (u : E4) 0) := by
    rw [hwsq]; field_simp [h1p]; ring
  apply Subtype.ext
  ext i
  change invStereoVec (stereo0 (u : E4)) i = (u : E4) i
  fin_cases i
  · change (1 - ‖stereo0 (u : E4)‖ ^ 2) / (1 + ‖stereo0 (u : E4)‖ ^ 2) = (u : E4) 0
    rw [hwsq]
    field_simp [h1p]
    ring
  · change 2 * ((1 + (u : E4) 0)⁻¹ * (u : E4) 1) / (1 + ‖stereo0 (u : E4)‖ ^ 2) = (u : E4) 1
    rw [hd]; field_simp [h1p]
  · change 2 * ((1 + (u : E4) 0)⁻¹ * (u : E4) 2) / (1 + ‖stereo0 (u : E4)‖ ^ 2) = (u : E4) 2
    rw [hd]; field_simp [h1p]
  · change 2 * ((1 + (u : E4) 0)⁻¹ * (u : E4) 3) / (1 + ‖stereo0 (u : E4)‖ ^ 2) = (u : E4) 3
    rw [hd]; field_simp [h1p]

theorem inner_invStereo0_basePole (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪(invStereo0 w : E4), (basePole : E4)⟫ = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [invStereo0, invStereoVec, basePole, dotProduct, Fin.sum_univ_four]

theorem invStereo0_mem_openCone {α : ℝ} (hα_lo : -1 < α) (hα_hi : α < 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (invStereo0 w : E4) ∈ openCone (basePole : E4) α ↔
      ‖w‖ < Real.sqrt ((1 - α) / (1 + α)) := by
  have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1a : 0 < 1 + α := by linarith
  change α * ‖(invStereo0 w : E4)‖ < ⟪(invStereo0 w : E4), (basePole : E4)⟫ ↔ _
  rw [norm_eq_of_mem_sphere, mul_one, inner_invStereo0_basePole, lt_div_iff₀ hd]
  have hsq_iff : ‖w‖ < Real.sqrt ((1 - α) / (1 + α)) ↔ ‖w‖ ^ 2 < (1 - α) / (1 + α) := by
    constructor
    · intro h
      have h1 := sq_lt_sq'
        (by linarith [norm_nonneg w, Real.sqrt_nonneg ((1 - α) / (1 + α))]) h
      rwa [Real.sq_sqrt (div_nonneg (by linarith) h1a.le)] at h1
    · intro h
      rw [← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h
  rw [hsq_iff, lt_div_iff₀ h1a]
  constructor <;> intro h <;> nlinarith [sq_nonneg ‖w‖]

/-- In stereographic coordinates around `basePole`, `mobiusBoost basePole lam` is exact linear
scaling by `lam`. -/
theorem mobiusBoost_invStereo0 {lam : ℝ} (hlam : 0 < lam) (w : EuclideanSpace ℝ (Fin 3)) :
    mobiusBoost (basePole : E4) lam (invStereo0 w : E4) = (invStereo0 (lam • w) : E4) := by
  have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hnw : ‖lam • w‖ ^ 2 = lam ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
  have hn1 : ‖(invStereo0 w : E4)‖ = 1 := norm_eq_of_mem_sphere _
  have hin : ⟪(invStereo0 w : E4), (basePole : E4)⟫ = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) :=
    inner_invStereo0_basePole w
  have hplus : 1 + (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 / (1 + ‖w‖ ^ 2) := by
    field_simp [hd.ne']; ring
  have hminus : 1 - (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
    field_simp [hd.ne']; ring
  have hD : mobiusDenom (basePole : E4) lam (invStereo0 w : E4) =
      2 * (1 + lam ^ 2 * ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
    unfold mobiusDenom
    rw [hn1, hin, hplus, hminus]
    field_simp [hd.ne']
  have hden2 : 1 + lam ^ 2 * ‖w‖ ^ 2 ≠ 0 := by positivity
  ext i
  simp only [mobiusBoost, mobiusNum, hn1, hin, hplus, hminus, hD]
  fin_cases i
  · change (1 / (2 * (1 + lam ^ 2 * ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2))) *
      (((2 / (1 + ‖w‖ ^ 2) - lam ^ 2 * (2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2))) * 1) +
        (2 * lam) * ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) - (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) * 1)) =
      (1 - ‖lam • w‖ ^ 2) / (1 + ‖lam • w‖ ^ 2)
    rw [hnw]; field_simp [hd.ne', hden2]; ring
  · change (1 / (2 * (1 + lam ^ 2 * ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2))) *
      (((2 / (1 + ‖w‖ ^ 2) - lam ^ 2 * (2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2))) * 0) +
        (2 * lam) * (2 * w 0 / (1 + ‖w‖ ^ 2) - (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) * 0)) =
      2 * (lam * w 0) / (1 + ‖lam • w‖ ^ 2)
    rw [hnw]; field_simp [hd.ne', hden2]; ring
  · change (1 / (2 * (1 + lam ^ 2 * ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2))) *
      (((2 / (1 + ‖w‖ ^ 2) - lam ^ 2 * (2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2))) * 0) +
        (2 * lam) * (2 * w 1 / (1 + ‖w‖ ^ 2) - (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) * 0)) =
      2 * (lam * w 1) / (1 + ‖lam • w‖ ^ 2)
    rw [hnw]; field_simp [hd.ne', hden2]; ring
  · change (1 / (2 * (1 + lam ^ 2 * ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2))) *
      (((2 / (1 + ‖w‖ ^ 2) - lam ^ 2 * (2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2))) * 0) +
        (2 * lam) * (2 * w 2 / (1 + ‖w‖ ^ 2) - (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) * 0)) =
      2 * (lam * w 2) / (1 + ‖lam • w‖ ^ 2)
    rw [hnw]; field_simp [hd.ne', hden2]; ring

theorem contDiff_invStereoVec : ContDiff ℝ ∞ invStereoVec := by
  have hd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) + ‖w‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hd_ne : ∀ w : EuclideanSpace ℝ (Fin 3), (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := fun w => by positivity
  have hproj : ∀ j : Fin 3, ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hc0 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div hd hd_ne
  have hc1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => 2 * w 0 / (1 + ‖w‖ ^ 2)) :=
    (contDiff_const.mul (hproj 0)).div hd hd_ne
  have hc2 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => 2 * w 1 / (1 + ‖w‖ ^ 2)) :=
    (contDiff_const.mul (hproj 1)).div hd hd_ne
  have hc3 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => 2 * w 2 / (1 + ‖w‖ ^ 2)) :=
    (contDiff_const.mul (hproj 2)).div hd hd_ne
  have hpi : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) =>
      ![((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)), 2 * w 0 / (1 + ‖w‖ ^ 2),
        2 * w 1 / (1 + ‖w‖ ^ 2), 2 * w 2 / (1 + ‖w‖ ^ 2)]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  exact (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

theorem contMDiff_invStereo0 : ContMDiff (𝓡 3) (𝓡 3) ∞ invStereo0 :=
  contDiff_invStereoVec.contMDiff.codRestrict_sphere fun w =>
    mem_sphere_zero_iff_norm.mpr (norm_invStereoVec w)

theorem contDiffAt_stereo0 {x : E4} (hx : 1 + x 0 ≠ 0) : ContDiffAt ℝ ∞ stereo0 x := by
  have hproj : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z : E4 => z j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hden : ContDiffAt ℝ ∞ (fun z : E4 => (1 + z 0)⁻¹) x :=
    (contDiffAt_const.add (hproj 0).contDiffAt).inv hx
  have hvec : ContDiffAt ℝ ∞ (fun z : E4 =>
      (WithLp.toLp 2 ![z 1, z 2, z 3] : EuclideanSpace ℝ (Fin 3))) x := by
    have hpi : ContDiff ℝ ∞ (fun z : E4 => ![z 1, z 2, z 3]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact hproj 1
      · exact hproj 2
      · exact hproj 3
    exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      hpi).contDiffAt
  exact hden.smul hvec

theorem isLocalDiffeomorph_invStereo0 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ invStereo0 := by
  let U_dst : Set Sphere := {u : Sphere | (u : E4) 0 ≠ -1}
  have hU_open : IsOpen U_dst :=
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
      continuous_subtypeVal)
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Sphere ∞ :=
    { toFun := invStereo0
      invFun := fun u => stereo0 (u : E4)
      source := univ
      target := U_dst
      map_source' := fun w _ => by
        change (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) ≠ -1
        have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
        intro h
        have h1 : 1 - ‖w‖ ^ 2 = -1 * (1 + ‖w‖ ^ 2) := (div_eq_iff hd.ne').mp h
        linarith
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => stereo0_invStereo0 w
      right_inv' := fun u hu => invStereo0_stereo0 hu
      open_source := isOpen_univ
      open_target := hU_open
      contMDiffOn_toFun := contMDiff_invStereo0.contMDiffOn
      contMDiffOn_invFun := fun u hu => by
        have h1p : 1 + (u : E4) 0 ≠ 0 := by intro h; exact hu (by linarith)
        exact ((contDiffAt_stereo0 h1p).contMDiffAt.comp u
          contMDiff_coe_sphere.contMDiffAt).contMDiffWithinAt }
  intro w
  exact isLocalDiffeomorphAt_of_eqOn (Φ := Φ) (mem_univ w) fun _ _ => rfl

/-- Smooth diffeotopy of `S³` from `id` to `rotPath p q 1` (pure `SO(4)` rotation). -/
def rotSphereDiffeotopy (p q : Sphere) : Diffeotopy (𝓡 3) ∞ Sphere where
  toDiffeomorph :=
    { toFun := fun z =>
        (z.1, ⟨rotPath p q (z.1 : ℝ) (z.2 : E4), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩)
      invFun := fun z =>
        (z.1, ⟨(rotPath p q (z.1 : ℝ)).symm (z.2 : E4), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩)
      left_inv := fun z => Prod.ext rfl (Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _))
      right_inv := fun z => Prod.ext rfl (Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _))
      contMDiff_toFun := contMDiff_fst.prodMk <|
        ((contDiff_rotPath p q).contMDiff.comp
          ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
            (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere _
      contMDiff_invFun := contMDiff_fst.prodMk <|
        ((contDiff_rotPath_symm p q).contMDiff.comp
          ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
            (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere _ }
  fst_apply _ := rfl
  snd_apply_zero' x := Subtype.ext (rotPath_zero p q (x : E4))

theorem rotSphereDiffeotopy_final (p q : Sphere) (u : Sphere) :
    ((rotSphereDiffeotopy p q).final u : E4) = rotPath p q 1 (u : E4) := by
  rw [Diffeotopy.final_apply]
  rfl

/-- Smooth diffeotopy of `S³` from `id` to `mobiusBoost c lam` along axis `c` (`lam > 0`). -/
def boostSphereDiffeotopy (c : Sphere) (lam : ℝ) :
    Diffeotopy (𝓡 3) ∞ Sphere where
  toDiffeomorph :=
    { toFun := fun z =>
        (z.1, ⟨mobiusBoost (c : E4) (Real.exp ((z.1 : ℝ) * Real.log lam)) (z.2 : E4), by
          rw [mem_sphere_zero_iff_norm,
            norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _), norm_eq_of_mem_sphere]⟩)
      invFun := fun z =>
        (z.1, ⟨mobiusBoost (c : E4) (Real.exp (-((z.1 : ℝ) * Real.log lam))) (z.2 : E4), by
          rw [mem_sphere_zero_iff_norm,
            norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _), norm_eq_of_mem_sphere]⟩)
      left_inv := fun z => Prod.ext rfl (Subtype.ext (by
        simp only
        rw [mobiusBoost_comp (norm_eq_of_mem_sphere c) (Real.exp_pos _) (Real.exp_pos _),
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mobiusBoost_one]))
      right_inv := fun z => Prod.ext rfl (Subtype.ext (by
        simp only
        rw [mobiusBoost_comp (norm_eq_of_mem_sphere c) (Real.exp_pos _) (Real.exp_pos _),
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mobiusBoost_one]))
      contMDiff_toFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun w : unitInterval × Sphere => (w.1 : ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : unitInterval × Sphere => (w.2 : E4)) :=
          contMDiff_coe_sphere.comp contMDiff_snd
        have hexp : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun w : unitInterval × Sphere => Real.exp ((w.1 : ℝ) * Real.log lam)) :=
          Real.contDiff_exp.contMDiff.comp (ht.mul contMDiff_const)
        have hmob : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : unitInterval × Sphere =>
              mobiusBoost (c : E4) (Real.exp ((w.1 : ℝ) * Real.log lam)) (w.2 : E4)) :=
          fun w => contMDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c)
            (hexp w) (hx w) (Real.exp_pos _) (ne_zero_of_mem_unit_sphere w.2)
        exact contMDiff_fst.prodMk (hmob.codRestrict_sphere _)
      contMDiff_invFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun w : unitInterval × Sphere => (w.1 : ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : unitInterval × Sphere => (w.2 : E4)) :=
          contMDiff_coe_sphere.comp contMDiff_snd
        have hexp : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun w : unitInterval × Sphere => Real.exp (-((w.1 : ℝ) * Real.log lam))) :=
          Real.contDiff_exp.contMDiff.comp ((ht.mul contMDiff_const).neg)
        have hmob : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : unitInterval × Sphere =>
              mobiusBoost (c : E4) (Real.exp (-((w.1 : ℝ) * Real.log lam))) (w.2 : E4)) :=
          fun w => contMDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c)
            (hexp w) (hx w) (Real.exp_pos _) (ne_zero_of_mem_unit_sphere w.2)
        exact contMDiff_fst.prodMk (hmob.codRestrict_sphere _) }
  fst_apply _ := rfl
  snd_apply_zero' x := Subtype.ext (by
    change mobiusBoost (c : E4) (Real.exp ((0 : ℝ) * Real.log lam)) (x : E4) = (x : E4)
    rw [zero_mul, Real.exp_zero, mobiusBoost_one])

theorem boostSphereDiffeotopy_final (c : Sphere) {lam : ℝ} (hlam : 0 < lam) (u : Sphere) :
    ((boostSphereDiffeotopy c lam).final u : E4) = mobiusBoost (c : E4) lam (u : E4) := by
  rw [Diffeotopy.final_apply]
  change mobiusBoost (c : E4) (Real.exp ((1 : ℝ) * Real.log lam)) (u : E4) = _
  rw [one_mul, Real.exp_log hlam]

/-- The outward-normal orientation of `S³`. -/
def sphereOrientation3 : Manifold.Orientation (𝓡 3) Sphere (Fin 3) :=
  (Module.finBasisOfFinrankEq ℝ E4 (by simp)).orientation.sphereOrientation

/-- Smooth embedding of `ℝ³` onto the hemisphere `openCone basePole 0 ∩ S³`. -/
def baseCapEmb : SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
  let ρ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hρ_local : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ρ := fun y =>
    isLocalDiffeomorphAt_of_eqOn
      (Φ := PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞) ρ
        OpenPartialHomeomorph.contDiff_univBall.contDiffOn
        (by simpa [ρ, OpenPartialHomeomorph.univBall_target _ one_pos] using
          (OpenPartialHomeomorph.contDiffOn_univBall_symm
            (c := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1))))
      (by simp [ρ]) (fun _ _ => by
        rw [PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]; rfl)
  have hρ_openEmb : IsOpenEmbedding ρ := ρ.isOpenEmbedding (by simp [ρ])
  have hf_local : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (invStereo0 ∘ ρ) := fun y =>
    (hρ_local y).comp (hg := isLocalDiffeomorph_invStereo0 (ρ y))
  have hf_openEmb : IsOpenEmbedding (invStereo0 ∘ ρ) :=
    hf_local.isLocalHomeomorph.isOpenEmbedding_of_injective fun y z hyz =>
      hρ_openEmb.injective (by
        simp only [Function.comp_apply] at hyz
        have := congrArg (fun u : Sphere => stereo0 (u : E4)) hyz
        rwa [stereo0_invStereo0, stereo0_invStereo0] at this)
  SmoothEmbedding.ofIsSmoothEmbedding (invStereo0 ∘ ρ)
    ⟨isImmersion_isLocalDiffeomorphAt_comp (f := id) hf_local Manifold.IsImmersion.id,
      hf_openEmb.isEmbedding⟩

theorem baseCapEmb_apply (w : EuclideanSpace ℝ (Fin 3)) :
    baseCapEmb w =
      invStereo0 (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1 w) := by
  change (SmoothEmbedding.ofIsSmoothEmbedding _ _) w = _
  rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
  rfl

/-- Orientation on `ℝ³` pulled back from `sphereOrientation3` along `baseCapEmb`. -/
def baseCapOrientation : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
  sphereOrientation3.pullback (baseCapEmb.contMDiff.of_le (by simp))
    (fun w => (baseCapEmb.isLocalDiffeomorph rfl (by simp) w).isInvertible_mfderiv (by simp))
    (by simp)

theorem isOrientationPreservingAt_baseCapEmb (w : EuclideanSpace ℝ (Fin 3)) :
    baseCapOrientation.IsOrientationPreservingAt sphereOrientation3 baseCapEmb w :=
  Manifold.Orientation.isOrientationPreservingAt_pullback sphereOrientation3
    (baseCapEmb.contMDiff.of_le (by simp))
    (fun z => (baseCapEmb.isLocalDiffeomorph rfl (by simp) z).isInvertible_mfderiv (by simp))
    (by simp) w

/-- Smooth orientation-preserving embedding of `ℝ³` onto the open spherical cap
`openCone c α ∩ S³` (for `-1 < α < 1`). -/
def capEmb (c : Sphere) (α : ℝ) :
    SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
  let R : ℝ := Real.sqrt ((1 - α) / (1 + α))
  (baseCapEmb.transDiffeomorph (boostSphereDiffeotopy basePole R).final).transDiffeomorph
    (rotSphereDiffeotopy basePole c).final

theorem isOrientationPreservingAt_capEmb (c : Sphere) (α : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    baseCapOrientation.IsOrientationPreservingAt sphereOrientation3 (capEmb c α) w := by
  let R : ℝ := Real.sqrt ((1 - α) / (1 + α))
  have h1 : baseCapOrientation.IsOrientationPreservingAt sphereOrientation3
      (baseCapEmb.transDiffeomorph (boostSphereDiffeotopy basePole R).final) w := by
    rw [SmoothEmbedding.coe_transDiffeomorph]
    exact ((boostSphereDiffeotopy basePole R).isOrientationPreservingAt_final (by simp)
      sphereOrientation3 _).comp (isOrientationPreservingAt_baseCapEmb w)
  rw [capEmb, SmoothEmbedding.coe_transDiffeomorph]
  exact ((rotSphereDiffeotopy basePole c).isOrientationPreservingAt_final (by simp)
    sphereOrientation3 _).comp h1

theorem range_capEmb (c : Sphere) {α : ℝ} (hα_lo : -1 < α) (hα_hi : α < 1) :
    range (capEmb c α) = {u : Sphere | (u : E4) ∈ openCone (c : E4) α} := by
  let R : ℝ := Real.sqrt ((1 - α) / (1 + α))
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    rw [mem_ofPred_eq]
    have hval : ((capEmb c α w : Sphere) : E4) =
        rotPath basePole c 1
          (invStereo0 (R • OpenPartialHomeomorph.univBall
            (0 : EuclideanSpace ℝ (Fin 3)) 1 w) : E4) := by
      simp only [capEmb, SmoothEmbedding.transDiffeomorph_apply, rotSphereDiffeotopy_final]
      congr 1
      change ((boostSphereDiffeotopy basePole R).final (baseCapEmb w) : E4) = _
      rw [boostSphereDiffeotopy_final basePole hR, baseCapEmb_apply, mobiusBoost_invStereo0 hR]
    rw [hval]
    have hmem : ‖OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1 w‖ < 1 := by
      simpa [mem_ball_zero_iff, OpenPartialHomeomorph.univBall_target _ one_pos] using
        (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1).map_source (by simp)
    have hRmem : ‖R • OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1 w‖ < R := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    have hbase := (invStereo0_mem_openCone hα_lo hα_hi _).mpr hRmem
    change α * ‖rotPath basePole c 1 _‖ < ⟪rotPath basePole c 1 _, (c : E4)⟫
    rw [LinearIsometryEquiv.norm_map, ← rotPath_one_pole basePole c,
      LinearIsometryEquiv.inner_map_map]
    exact hbase
  · intro hu
    let v : Sphere := (rotSphereDiffeotopy basePole c).final.symm u
    have hv_cone : (v : E4) ∈ openCone (basePole : E4) α := by
      have huv : rotPath basePole c 1 (v : E4) = (u : E4) := by
        have := (rotSphereDiffeotopy basePole c).final.apply_symm_apply u
        exact (rotSphereDiffeotopy_final basePole c v).symm.trans (congrArg Subtype.val this)
      change α * ‖(v : E4)‖ < ⟪(v : E4), (basePole : E4)⟫
      rw [← LinearIsometryEquiv.norm_map (rotPath basePole c 1),
        ← LinearIsometryEquiv.inner_map_map (rotPath basePole c 1),
        rotPath_one_pole, huv]
      exact hu
    have hv0 : (v : E4) 0 ≠ -1 := by
      have h1 : α < ⟪(v : E4), (basePole : E4)⟫ := by
        simpa [openCone, norm_eq_of_mem_sphere] using hv_cone
      have h2 : ⟪(v : E4), (basePole : E4)⟫ = (v : E4) 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [basePole, dotProduct, Fin.sum_univ_four]
      linarith
    have hv_st : ‖stereo0 (v : E4)‖ < R := by
      have := invStereo0_stereo0 hv0
      rw [← this] at hv_cone
      exact (invStereo0_mem_openCone hα_lo hα_hi _).mp hv_cone
    have hscaled : R⁻¹ • stereo0 (v : E4) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_lt_iff₀ hR, mul_one]
      exact hv_st
    refine ⟨(OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1).symm
      (R⁻¹ • stereo0 (v : E4)), ?_⟩
    apply Subtype.ext
    simp only [capEmb, SmoothEmbedding.transDiffeomorph_apply, rotSphereDiffeotopy_final,
      baseCapEmb_apply,
      (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1).right_inv
        (by simpa [OpenPartialHomeomorph.univBall_target _ one_pos] using hscaled)]
    change rotPath basePole c 1
      ((boostSphereDiffeotopy basePole R).final
        (invStereo0 (R⁻¹ • stereo0 (v : E4))) : E4) = (u : E4)
    rw [boostSphereDiffeotopy_final basePole hR, mobiusBoost_invStereo0 hR, smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul, invStereo0_stereo0 hv0]
    have := (rotSphereDiffeotopy basePole c).final.apply_symm_apply u
    exact (rotSphereDiffeotopy_final basePole c v).symm.trans (congrArg Subtype.val this)

end StereographicCaps

section RadialSphereLift

/-- Smooth radial transition in `unitInterval` equal to `0` for `r ≤ r₁` and `1` for `r₂ ≤ r`. -/
def radialUnitTransition (r₁ r₂ r : ℝ) : unitInterval :=
  collaredSmoothTransitionUnit ((r - r₁) / (r₂ - r₁))

theorem contMDiff_radialUnitTransition (r₁ r₂ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (radialUnitTransition r₁ r₂) :=
  (contMDiff_collaredSmoothTransitionUnit le_rfl).comp
    ((contDiff_id.sub contDiff_const).div_const _).contMDiff

theorem radialUnitTransition_of_le {r₁ r₂ r : ℝ} (hr₁₂ : r₁ < r₂) (hr : r ≤ r₁) :
    radialUnitTransition r₁ r₂ r = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le <|
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by norm_num)

theorem radialUnitTransition_of_ge {r₁ r₂ r : ℝ} (hr₁₂ : r₁ < r₂) (hr : r₂ ≤ r) :
    radialUnitTransition r₁ r₂ r = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge <|
    (by norm_num : (3 / 4 : ℝ) ≤ 1).trans ((one_le_div (by linarith)).mpr (by linarith))

/-- Smooth normalization of nonzero vectors in `E4` onto `S³`, extended by `basePole` at `0`. -/
def puncturedNormalize (z : puncturedSpace E4) : Sphere :=
  ((radialPolarDiffeomorph (V := E4) (n := 3)).symm z).2

theorem coe_puncturedNormalize (z : puncturedSpace E4) :
    (puncturedNormalize z : E4) = ‖(z : E4)‖⁻¹ • (z : E4) :=
  coe_radialPolarDiffeomorph_symm_apply_snd z

theorem contMDiff_puncturedNormalize : ContMDiff (𝓡 4) (𝓡 3) ∞ puncturedNormalize :=
  contMDiff_snd.comp (radialPolarDiffeomorph (V := E4) (n := 3)).symm.contMDiff

/-- Global extension of `puncturedNormalize` to `E4`, smooth away from `0`. -/
def normalizeSphere (y : E4) : Sphere :=
  Function.extend (Subtype.val : puncturedSpace E4 → E4) puncturedNormalize (fun _ => basePole) y

theorem normalizeSphere_apply {y : E4} (hy : y ≠ 0) :
    (normalizeSphere y : E4) = ‖y‖⁻¹ • y := by
  let yp : puncturedSpace E4 := ⟨y, mem_puncturedSpace.mpr hy⟩
  change ((Function.extend (Subtype.val : puncturedSpace E4 → E4) puncturedNormalize
    (fun _ => basePole) (yp : E4) : Sphere) : E4) = ‖y‖⁻¹ • y
  rw [Subtype.val_injective.extend_apply]
  exact coe_puncturedNormalize yp

theorem normalizeSphere_eq_mk {y : E4} (hy : y ≠ 0) :
    normalizeSphere y = ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩ :=
  Subtype.ext (normalizeSphere_apply hy)

theorem contMDiffAt_normalizeSphere {y : E4} (hy : y ≠ 0) :
    ContMDiffAt (𝓡 4) (𝓡 3) ∞ normalizeSphere y :=
  (contMDiff_puncturedNormalize ⟨y, mem_puncturedSpace.mpr hy⟩).extend_subtypeVal _

/-- Underlying function of `radialSphereDiffeo`, kept as a standalone definition for clean
unfolding. -/
def radialSphereFun (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (r₁ r₂ : ℝ) (y : E4) : E4 :=
  if y = 0 then 0 else ‖y‖ • (Φ (radialUnitTransition r₁ r₂ ‖y‖, normalizeSphere y) : E4)

theorem norm_radialSphereFun (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (r₁ r₂ : ℝ) (y : E4) :
    ‖radialSphereFun Φ r₁ r₂ y‖ = ‖y‖ := by
  unfold radialSphereFun
  split_ifs with hy
  · simp [hy]
  · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y), norm_eq_of_mem_sphere, mul_one]

theorem radialSphereFun_symm_comp (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (r₁ r₂ : ℝ) (y : E4) :
    radialSphereFun Φ.symm r₁ r₂ (radialSphereFun Φ r₁ r₂ y) = y := by
  by_cases hy : y = 0
  · simp [radialSphereFun, hy]
  · have hFy : radialSphereFun Φ r₁ r₂ y ≠ 0 := by
      intro h; have := norm_radialSphereFun Φ r₁ r₂ y; rw [h, norm_zero] at this
      exact hy (norm_eq_zero.mp this.symm)
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hnorm := norm_radialSphereFun Φ r₁ r₂ y
    have hu : normalizeSphere (radialSphereFun Φ r₁ r₂ y) =
        Φ (radialUnitTransition r₁ r₂ ‖y‖, normalizeSphere y) := by
      apply Subtype.ext
      rw [normalizeSphere_apply hFy, hnorm]
      change ‖y‖⁻¹ • (if y = 0 then (0 : E4) else _) = _
      simp only [hy, ↓reduceIte, smul_smul, inv_mul_cancel₀ hny, one_smul]
    change (if radialSphereFun Φ r₁ r₂ y = 0 then (0 : E4) else _) = y
    simp only [hFy, ↓reduceIte]
    rw [hnorm, hu]
    change ‖y‖ • (Φ.symm (radialUnitTransition r₁ r₂ ‖y‖,
      Φ (radialUnitTransition r₁ r₂ ‖y‖, normalizeSphere y)) : E4) = y
    rw [Φ.symm_apply_apply_mk, normalizeSphere_apply hy, smul_smul,
      mul_inv_cancel₀ hny, one_smul]

theorem radialSphereFun_of_le (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {y : E4} (hy : ‖y‖ ≤ r₁) : radialSphereFun Φ r₁ r₂ y = y := by
  unfold radialSphereFun
  split_ifs with hy0
  · exact hy0.symm
  · rw [radialUnitTransition_of_le hr₁₂ hy, Φ.apply_zero, normalizeSphere_apply hy0, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]

theorem contMDiff_radialSphereFun (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) : ContMDiff (𝓡 4) (𝓡 4) ∞ (radialSphereFun Φ r₁ r₂) := by
  intro y
  by_cases hy : y = 0
  · subst hy
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with z hz
    exact radialSphereFun_of_le Φ hr₁₂ (mem_ball_zero_iff.mp hz).le
  · have hnorm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z : E4 => ‖z‖) y :=
      (contDiffAt_id.norm ℝ hy).contMDiffAt
    have hτ : ContMDiffAt (𝓡 4) (𝓡∂ 1) ∞ (fun z : E4 => radialUnitTransition r₁ r₂ ‖z‖) y :=
      (contMDiff_radialUnitTransition r₁ r₂ ‖y‖).comp y hnorm
    have hΦ : ContMDiffAt (𝓡 4) (𝓡 4) ∞
        (fun z : E4 => (Φ (radialUnitTransition r₁ r₂ ‖z‖, normalizeSphere z) : E4)) y :=
      contMDiff_coe_sphere.contMDiffAt.comp y
        (Φ.contMDiff.contMDiffAt.comp y (hτ.prodMk (contMDiffAt_normalizeSphere hy)))
    refine (hnorm.smul hΦ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    unfold radialSphereFun
    simp only [hz, ↓reduceIte]
    rfl

/-- Smooth radial lift of a diffeotopy `Φ` of `S³` to a norm-preserving orientation-preserving
diffeomorphism of `E4`, equal to `id` for `‖y‖ ≤ r₁` and to the homogeneous extension of
`Φ.final` for `r₂ ≤ ‖y‖` (MWW l.1045–1095; F l.1294–1302). -/
def radialSphereDiffeo (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 where
  toFun := radialSphereFun Φ r₁ r₂
  invFun := radialSphereFun Φ.symm r₁ r₂
  left_inv := radialSphereFun_symm_comp Φ r₁ r₂
  right_inv := fun y => by
    have h := radialSphereFun_symm_comp Φ.symm r₁ r₂ y
    rwa [Diffeotopy.symm_symm] at h
  contMDiff_toFun := contMDiff_radialSphereFun Φ hr₁ hr₁₂
  contMDiff_invFun := contMDiff_radialSphereFun Φ.symm hr₁ hr₁₂

theorem radialSphereDiffeo_apply (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    radialSphereDiffeo Φ hr₁ hr₁₂ y = radialSphereFun Φ r₁ r₂ y := rfl

theorem radialSphereDiffeo_symm_apply (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    (radialSphereDiffeo Φ hr₁ hr₁₂).symm y = radialSphereFun Φ.symm r₁ r₂ y := rfl

theorem norm_radialSphereDiffeo (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    ‖radialSphereDiffeo Φ hr₁ hr₁₂ y‖ = ‖y‖ :=
  norm_radialSphereFun Φ r₁ r₂ y

theorem norm_radialSphereDiffeo_symm (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    ‖(radialSphereDiffeo Φ hr₁ hr₁₂).symm y‖ = ‖y‖ :=
  norm_radialSphereFun Φ.symm r₁ r₂ y

theorem radialSphereDiffeo_of_le (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : ‖y‖ ≤ r₁) :
    radialSphereDiffeo Φ hr₁ hr₁₂ y = y :=
  radialSphereFun_of_le Φ hr₁₂ hy

theorem radialSphereDiffeo_symm_of_le (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : ‖y‖ ≤ r₁) :
    (radialSphereDiffeo Φ hr₁ hr₁₂).symm y = y :=
  radialSphereFun_of_le Φ.symm hr₁₂ hy

theorem radialSphereDiffeo_of_ge (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : r₂ ≤ ‖y‖) :
    radialSphereDiffeo Φ hr₁ hr₁₂ y = ‖y‖ • (Φ.final (normalizeSphere y) : E4) := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp ((hr₁.trans hr₁₂).trans_le hy)
  rw [radialSphereDiffeo_apply, radialSphereFun]
  simp only [hy0, ↓reduceIte]
  rw [radialUnitTransition_of_ge hr₁₂ hy, Diffeotopy.final_apply]

theorem radialSphereDiffeo_symm_of_ge (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : r₂ ≤ ‖y‖) :
    (radialSphereDiffeo Φ hr₁ hr₁₂).symm y = ‖y‖ • (Φ.final.symm (normalizeSphere y) : E4) := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp ((hr₁.trans hr₁₂).trans_le hy)
  rw [radialSphereDiffeo_symm_apply, radialSphereFun]
  simp only [hy0, ↓reduceIte]
  rw [radialUnitTransition_of_ge hr₁₂ hy, ← Diffeotopy.final_symm, Diffeotopy.final_apply]

/-- `radialSphereDiffeo` respects pointwise diffeotopy composition on the nose. -/
theorem radialSphereDiffeo_trans (Φ₁ Φ₂ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    radialSphereDiffeo (Φ₁.trans Φ₂) hr₁ hr₁₂ y =
      radialSphereDiffeo Φ₂ hr₁ hr₁₂ (radialSphereDiffeo Φ₁ hr₁ hr₁₂ y) := by
  by_cases hy : y = 0
  · subst hy
    rw [radialSphereDiffeo_of_le (Φ₁.trans Φ₂) hr₁ hr₁₂ (by rw [norm_zero]; exact hr₁.le),
      radialSphereDiffeo_of_le Φ₁ hr₁ hr₁₂ (by rw [norm_zero]; exact hr₁.le),
      radialSphereDiffeo_of_le Φ₂ hr₁ hr₁₂ (by rw [norm_zero]; exact hr₁.le)]
  · have h1 : radialSphereDiffeo Φ₁ hr₁ hr₁₂ y ≠ 0 := by
      intro h; have := norm_radialSphereDiffeo Φ₁ hr₁ hr₁₂ y; rw [h, norm_zero] at this
      exact hy (norm_eq_zero.mp this.symm)
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hnorm := norm_radialSphereDiffeo Φ₁ hr₁ hr₁₂ y
    have hu : normalizeSphere (radialSphereDiffeo Φ₁ hr₁ hr₁₂ y) =
        Φ₁ (radialUnitTransition r₁ r₂ ‖y‖, normalizeSphere y) := by
      apply Subtype.ext
      rw [normalizeSphere_apply h1, hnorm, radialSphereDiffeo_apply, radialSphereFun]
      simp only [hy, ↓reduceIte, smul_smul, inv_mul_cancel₀ hny, one_smul]
    rw [radialSphereDiffeo_apply, radialSphereDiffeo_apply, radialSphereFun, radialSphereFun]
    simp only [hy, h1, ↓reduceIte]
    rw [hnorm, hu]
    change ‖y‖ • ((Φ₁.trans Φ₂) (radialUnitTransition r₁ r₂ ‖y‖, normalizeSphere y) : E4) =
      ‖y‖ • (Φ₂ (radialUnitTransition r₁ r₂ ‖y‖,
        Φ₁ (radialUnitTransition r₁ r₂ ‖y‖, normalizeSphere y)) : E4)
    rw [Diffeotopy.trans_apply]

theorem isOrientationPreservingAt_radialSphereDiffeo (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation
      (radialSphereDiffeo Φ hr₁ hr₁₂) y := by
  let Ψ := radialSphereDiffeo Φ hr₁ hr₁₂
  have h0 : Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation Ψ 0 := by
    refine isOrientationPreservingAt_congr
      (Manifold.Orientation.isOrientationPreservingAt_id stdOrientation 0) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with z hz
    exact radialSphereDiffeo_of_le Φ hr₁ hr₁₂ (mem_ball_zero_iff.mp hz).le
  exact (isPreconnected_univ.isOrientationPreservingAt_iff
    (fun z _ => Ψ.contMDiff.contMDiffAt.of_le (by simp))
    (fun z _ => Ψ.isInvertible_mfderiv (by simp))
    stdOrientation stdOrientation (mem_univ 0) (mem_univ y)).mp h0

/-- Underlying function of `radialSpherePushDiffeotopy`. -/
def radialSpherePushFun (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (s₁ s₂ r₁ r₂ : ℝ)
    (p : unitInterval × E4) : E4 :=
  if p.2 = 0 then 0 else
    ‖p.2‖ • (Φ (Set.Icc.convexComb (radialUnitTransition r₁ r₂ ‖p.2‖)
      (radialUnitTransition s₁ s₂ ‖p.2‖) p.1, normalizeSphere p.2) : E4)

theorem norm_radialSpherePushFun (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (s₁ s₂ r₁ r₂ : ℝ)
    (p : unitInterval × E4) : ‖radialSpherePushFun Φ s₁ s₂ r₁ r₂ p‖ = ‖p.2‖ := by
  unfold radialSpherePushFun
  split_ifs with hy
  · simp [hy]
  · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere, mul_one]

theorem radialSpherePushFun_symm_comp (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (s₁ s₂ r₁ r₂ : ℝ)
    (t : unitInterval) (y : E4) :
    radialSpherePushFun Φ.symm s₁ s₂ r₁ r₂ (t, radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, y)) = y := by
  by_cases hy : y = 0
  · simp [radialSpherePushFun, hy]
  · have hFy : radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, y) ≠ 0 := by
      intro h; have := norm_radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, y)
      rw [h, norm_zero] at this
      exact hy (norm_eq_zero.mp this.symm)
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hnorm := norm_radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, y)
    have hu : normalizeSphere (radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, y)) =
        Φ (Set.Icc.convexComb (radialUnitTransition r₁ r₂ ‖y‖)
          (radialUnitTransition s₁ s₂ ‖y‖) t, normalizeSphere y) := by
      apply Subtype.ext
      rw [normalizeSphere_apply hFy, hnorm]
      change ‖y‖⁻¹ • (if y = 0 then (0 : E4) else _) = _
      simp only [hy, ↓reduceIte, smul_smul, inv_mul_cancel₀ hny, one_smul]
    change (if radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, y) = 0 then (0 : E4) else _) = y
    simp only [hFy, ↓reduceIte]
    rw [hnorm, hu]
    change ‖y‖ • (Φ.symm (Set.Icc.convexComb (radialUnitTransition r₁ r₂ ‖y‖)
      (radialUnitTransition s₁ s₂ ‖y‖) t,
      Φ (Set.Icc.convexComb (radialUnitTransition r₁ r₂ ‖y‖)
        (radialUnitTransition s₁ s₂ ‖y‖) t, normalizeSphere y)) : E4) = y
    rw [Φ.symm_apply_apply_mk, normalizeSphere_apply hy, smul_smul,
      mul_inv_cancel₀ hny, one_smul]

theorem contMDiffAt_convexComb {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {f g h : M → unitInterval} {x : M}
    (hf : ContMDiffAt I (𝓡∂ 1) ∞ f x) (hg : ContMDiffAt I (𝓡∂ 1) ∞ g x)
    (hh : ContMDiffAt I (𝓡∂ 1) ∞ h x) :
    ContMDiffAt I (𝓡∂ 1) ∞ (fun y => Set.Icc.convexComb (f y) (g y) (h y)) x := by
  have hglobal : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ 1))) (𝓡∂ 1) ∞
      (fun p : unitInterval × unitInterval × unitInterval =>
        Set.Icc.convexComb p.1 p.2.1 p.2.2) :=
    contMDiff_fst.convexComb (contMDiff_fst.comp contMDiff_snd)
      (contMDiff_snd.comp contMDiff_snd)
  exact hglobal.contMDiffAt.comp x (hf.prodMk (hg.prodMk hh))

theorem contMDiff_radialSpherePushFun (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    {s₁ s₂ r₁ r₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (radialSpherePushFun Φ s₁ s₂ r₁ r₂) := by
  intro p
  by_cases hy : p.2 = 0
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hball : ball (0 : E4) (min s₁ r₁) ∈ 𝓝 p.2 :=
      isOpen_ball.mem_nhds (by rw [hy]; exact mem_ball_self (lt_min hs₁ hr₁))
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, ball (0 : E4) (min s₁ r₁),
      hball, Subset.rfl⟩] with q hq
    have hqr : ‖q.2‖ ≤ min s₁ r₁ := (mem_ball_zero_iff.mp hq.2).le
    unfold radialSpherePushFun
    split_ifs with hq0
    · exact hq0.symm
    · have h1 : radialUnitTransition r₁ r₂ ‖q.2‖ = 0 :=
        radialUnitTransition_of_le hr₁₂ (hqr.trans (min_le_right _ _))
      have h2 : radialUnitTransition s₁ s₂ ‖q.2‖ = 0 :=
        radialUnitTransition_of_le hs₁₂ (hqr.trans (min_le_left _ _))
      rw [h1, h2, Set.Icc.convexComb_eq, Φ.apply_zero, normalizeSphere_apply hq0, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0), one_smul]
  · have hnorm : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : unitInterval × E4 => ‖q.2‖) p :=
      (contDiffAt_id.norm ℝ hy).contMDiffAt.comp p contMDiffAt_snd
    have hτ : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡∂ 1) ∞
        (fun q : unitInterval × E4 =>
          Set.Icc.convexComb (radialUnitTransition r₁ r₂ ‖q.2‖)
            (radialUnitTransition s₁ s₂ ‖q.2‖) q.1) p :=
      contMDiffAt_convexComb ((contMDiff_radialUnitTransition r₁ r₂).contMDiffAt.comp p hnorm)
        ((contMDiff_radialUnitTransition s₁ s₂).contMDiffAt.comp p hnorm) contMDiffAt_fst
    have hns : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡 3) ∞
        (fun q : unitInterval × E4 => normalizeSphere q.2) p :=
      (contMDiffAt_normalizeSphere hy).comp p contMDiffAt_snd
    have hΦ : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : unitInterval × E4 =>
          (Φ (Set.Icc.convexComb (radialUnitTransition r₁ r₂ ‖q.2‖)
            (radialUnitTransition s₁ s₂ ‖q.2‖) q.1, normalizeSphere q.2) : E4)) p :=
      contMDiff_coe_sphere.contMDiffAt.comp p (Φ.contMDiff.contMDiffAt.comp p (hτ.prodMk hns))
    refine (hnorm.smul hΦ).congr_of_eventuallyEq ?_
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, {z : E4 | z ≠ 0},
      isOpen_ne.mem_nhds hy, Subset.rfl⟩] with q hq
    unfold radialSpherePushFun
    simp only [show q.2 ≠ 0 from hq.2, ↓reduceIte]
    rfl

/-- Compactly supported diffeotopy of `E4` interpolating the transition radii of
`radialSphereDiffeo Φ` from `[r₁, r₂]` to `[s₁, s₂]` (fixing `{‖y‖ ≥ r₂}`). -/
def radialSpherePushDiffeotopy (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    {s₁ s₂ r₁ r₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (_hsr : s₂ ≤ r₂) : Diffeotopy (𝓡 4) ∞ E4 :=
  let Ψ₀ := radialSphereDiffeo Φ hr₁ hr₁₂
  { toDiffeomorph :=
      { toFun := fun p => (p.1, radialSpherePushFun Φ s₁ s₂ r₁ r₂ (p.1, Ψ₀.symm p.2))
        invFun := fun p => (p.1, Ψ₀ (radialSpherePushFun Φ.symm s₁ s₂ r₁ r₂ p))
        left_inv := fun p => Prod.ext rfl (by
          simp only [radialSpherePushFun_symm_comp, Diffeomorph.apply_symm_apply])
        right_inv := fun p => Prod.ext rfl (by
          simp only [Diffeomorph.symm_apply_apply]
          have h := radialSpherePushFun_symm_comp Φ.symm s₁ s₂ r₁ r₂ p.1 p.2
          rwa [Diffeotopy.symm_symm] at h)
        contMDiff_toFun := contMDiff_fst.prodMk
          ((contMDiff_radialSpherePushFun Φ hs₁ hs₁₂ hr₁ hr₁₂).comp
            (contMDiff_fst.prodMk (Ψ₀.symm.contMDiff.comp contMDiff_snd)))
        contMDiff_invFun := contMDiff_fst.prodMk
          (Ψ₀.contMDiff.comp (contMDiff_radialSpherePushFun Φ.symm hs₁ hs₁₂ hr₁ hr₁₂)) }
    fst_apply _ := rfl
    snd_apply_zero' x := by
      change radialSpherePushFun Φ s₁ s₂ r₁ r₂ (0, Ψ₀.symm x) = x
      have h0 : ∀ y, radialSpherePushFun Φ s₁ s₂ r₁ r₂ (0, y) = Ψ₀ y := fun y => by
        rw [radialSphereDiffeo_apply]
        unfold radialSpherePushFun radialSphereFun
        split_ifs with hy
        · rfl
        · rw [Set.Icc.convexComb_zero]
      rw [h0, Diffeomorph.apply_symm_apply] }

theorem radialSpherePushDiffeotopy_eq_self (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    {s₁ s₂ r₁ r₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hsr : s₂ ≤ r₂) (t : unitInterval) {x : E4} (hx : r₂ ≤ ‖x‖) :
    radialSpherePushDiffeotopy Φ hs₁ hs₁₂ hr₁ hr₁₂ hsr (t, x) = x := by
  let Ψ₀ := radialSphereDiffeo Φ hr₁ hr₁₂
  have hy_norm : ‖Ψ₀.symm x‖ = ‖x‖ := norm_radialSphereDiffeo_symm Φ hr₁ hr₁₂ x
  have hy0 : Ψ₀.symm x ≠ 0 := norm_pos_iff.mp (by linarith [hr₁.trans hr₁₂])
  change radialSpherePushFun Φ s₁ s₂ r₁ r₂ (t, Ψ₀.symm x) = x
  unfold radialSpherePushFun
  simp only [hy0, ↓reduceIte]
  rw [hy_norm, radialUnitTransition_of_ge hr₁₂ hx,
    radialUnitTransition_of_ge hs₁₂ (hsr.trans hx), Set.Icc.convexComb_eq]
  have hΨ := radialSphereDiffeo_of_ge Φ hr₁ hr₁₂ (y := Ψ₀.symm x) (by rwa [hy_norm])
  rw [Diffeomorph.apply_symm_apply, hy_norm] at hΨ
  rw [Diffeotopy.final_apply] at hΨ
  exact hΨ.symm

theorem radialSpherePushDiffeotopy_final (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    {s₁ s₂ r₁ r₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hsr : s₂ ≤ r₂) (y : E4) :
    (radialSpherePushDiffeotopy Φ hs₁ hs₁₂ hr₁ hr₁₂ hsr).final
      (radialSphereDiffeo Φ hr₁ hr₁₂ y) = radialSphereDiffeo Φ hs₁ hs₁₂ y := by
  rw [Diffeotopy.final_apply]
  change radialSpherePushFun Φ s₁ s₂ r₁ r₂
    (1, (radialSphereDiffeo Φ hr₁ hr₁₂).symm (radialSphereDiffeo Φ hr₁ hr₁₂ y)) =
    radialSphereFun Φ s₁ s₂ y
  rw [Diffeomorph.symm_apply_apply]
  unfold radialSpherePushFun radialSphereFun
  split_ifs with hy
  · rfl
  · rw [Set.Icc.convexComb_one]

/-- Helper: the exterior open cone `{z | r₂ < ‖z‖ ∧ normalizeSphere z ∈ W_dst}` is open in `E4`. -/
private theorem isOpen_radialSphereSector {r₂ : ℝ} (hr₂ : 0 < r₂) {W : Set Sphere}
    (hW : IsOpen W) : IsOpen {z : E4 | r₂ < ‖z‖ ∧ normalizeSphere z ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hrz, hzw⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hr₂.trans hrz)
  have hcont : ContinuousAt normalizeSphere z := (contMDiffAt_normalizeSphere hz0).continuousAt
  exact Filter.inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hrz)
    (hcont.preimage_mem_nhds (hW.mem_nhds hzw))

/-- Lift any smooth diffeotopy `Φ` of `S³` carrying `src` to `dst` on a neighborhood of
`src.cone ∩ S³` to an explicit `SphericalCobordism src dst`, transitioning radially on
`[r₁, r₂]` and matching `dst` pointwise outside `ball 0 rcut`
(MWW l.1045–1095; F l.1294–1302). -/
def cobordismOfSphereDiffeotopy {src dst : FramedLink}
    (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    (hcone : ∀ u : Sphere, (Φ.final u : E4) ∈ dst.cone ↔ (u : E4) ∈ src.cone)
    (hf : ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹' (src.cone ∩ Sphere) : Set Sphere),
      dst.f (Φ.final u : E4) = src.f (u : E4))
    {r₁ r₂ rcut : ℝ} (hr₁ : 1 / 2 < r₁) (hr₁₂ : r₁ < r₂) (hr₂c : r₂ < rcut) (hrc : rcut < 1) :
    SphericalCobordism src dst :=
  let Ψ := radialSphereDiffeo Φ (by linarith) hr₁₂
  let S_car : Set E4 := Ψ '' (src.cone ∩ {y | 1 / 2 ≤ ‖y‖})
  let f_cob : E4 → E2 := fun x => if ‖x‖ < rcut then src.f (Ψ.symm x) else dst.f x
  have hcar_ge : ∀ x : E4, r₂ ≤ ‖x‖ → (x ∈ S_car ↔ x ∈ dst.cone) := fun x hx => by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hsymm := radialSphereDiffeo_symm_of_ge Φ (by linarith) hr₁₂ hx
    have hmem : x ∈ S_car ↔ Ψ.symm x ∈ src.cone ∩ {y | 1 / 2 ≤ ‖y‖} := by
      simp only [S_car, mem_image]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨Ψ.symm x, h, Ψ.apply_symm_apply x⟩⟩
    rw [hmem]
    change (Ψ.symm x ∈ src.cone ∧ 1 / 2 ≤ ‖Ψ.symm x‖) ↔ x ∈ dst.cone
    rw [norm_radialSphereDiffeo_symm Φ (by linarith) hr₁₂ x,
      and_iff_left (by linarith : (1 / 2 : ℝ) ≤ ‖x‖), hsymm,
      src.smul_mem_cone ‖x‖ hnx, ← hcone, Diffeomorph.apply_symm_apply,
      ← dst.smul_mem_cone ‖x‖ hnx, normalizeSphere_apply hx0, smul_smul,
      mul_inv_cancel₀ hnx.ne', one_smul]
  have hf_germ : f_cob =ᶠ[𝓝ˢ S_car] (src.f ∘ Ψ.symm) := by
    obtain ⟨W, hWo, hWsub, hWeq⟩ := eventually_nhdsSet_iff_exists.mp hf
    let W_dst : Set Sphere := Φ.final '' W
    have hWdst_open : IsOpen W_dst := Φ.final.toHomeomorph.isOpenMap W hWo
    have hO_open : IsOpen {z : E4 | r₂ < ‖z‖ ∧ normalizeSphere z ∈ W_dst} :=
      isOpen_radialSphereSector (by linarith) hWdst_open
    change ∀ᶠ x in 𝓝ˢ S_car, f_cob x = src.f (Ψ.symm x)
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    by_cases hlt : ‖x‖ < rcut
    · refine eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
        fun z hz => by simp [f_cob, show ‖z‖ < rcut from hz]
    · push Not at hlt
      have hx_dst : x ∈ dst.cone := (hcar_ge x (hr₂c.le.trans hlt)).mp hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hux_mem : normalizeSphere x ∈ W_dst := by
        refine ⟨Φ.final.symm (normalizeSphere x), hWsub ?_, Φ.final.apply_symm_apply _⟩
        refine ⟨?_, (Φ.final.symm (normalizeSphere x)).property⟩
        rw [← hcone, Diffeomorph.apply_symm_apply, normalizeSphere_apply hx0]
        exact (dst.smul_mem_cone ‖x‖⁻¹ (inv_pos.mpr hnx) x).mpr hx_dst
      refine eventually_of_mem (hO_open.mem_nhds ⟨hr₂c.trans_le hlt, hux_mem⟩) fun z hz => ?_
      change (if ‖z‖ < rcut then src.f (Ψ.symm z) else dst.f z) = src.f (Ψ.symm z)
      split_ifs with hzl
      · rfl
      · obtain ⟨hrz, ⟨w, hwW, hwu⟩⟩ := hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hsymm := radialSphereDiffeo_symm_of_ge Φ (by linarith) hr₁₂ hrz.le
        rw [hsymm, src.f_smul ‖z‖ hnz, ← dst.f_smul ‖z‖⁻¹ (inv_pos.mpr hnz) z,
          ← normalizeSphere_apply hz0, ← hwu, Diffeomorph.symm_apply_apply, hWeq w hwW]
  have hbase := (src.isFramedSurface_cone_inter (1 / 2) (by norm_num)).map Ψ
  have hhole : Ψ '' ball (0 : E4) (1 / 2) = ⋃ _ : Fin 1, (fun y : E4 => (1 / 2 : ℝ) • y) ''
      ball (0 : E4) 1 := by
    ext x
    simp only [mem_iUnion, mem_image, mem_ball_zero_iff, exists_const]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [radialSphereDiffeo_of_le Φ (by linarith) hr₁₂ (by linarith)]
      refine ⟨(2 : ℝ) • y, ?_, by rw [smul_smul]; norm_num⟩
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]
      linarith
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(1 / 2 : ℝ) • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      · refine radialSphereDiffeo_of_le Φ (by linarith) hr₁₂ ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  { filling :=
      { n := 1
        chart _ y := (1 / 2 : ℝ) • y
        link _ := src
        label _ := ()
        surface := ⟨S_car, f_cob⟩
        isBallChart _ := isBallChart_smul _ (by norm_num)
        disjoint := Subsingleton.pairwise
        isFramedSurface :=
          { isClosed := hbase.isClosed
            disjoint := hhole ▸ hbase.disjoint
            f_eq_zero := fun x hx => (hf_germ.self_of_nhdsSet hx).trans (hbase.f_eq_zero x hx)
            smooth := (hf_germ.eventually_nhdsSet.and hbase.smooth).mono fun _ ⟨he, hs⟩ =>
              hs.congr_of_eventuallyEq he
            zeros := (hf_germ.and hbase.zeros).mono fun _ ⟨he, hz⟩ h0 =>
              hhole ▸ hz (he.symm.trans h0)
            submersion := fun x hx => by
              rw [(hf_germ.filter_mono (nhds_le_nhdsSet hx)).mfderiv_eq]
              exact hbase.submersion x hx }
        collar _ := by
          have hrad : (1 : ℝ) < 2 * r₁ := by linarith
          have hsub : sphere (0 : E4) 1 ⊆ ball (0 : E4) (2 * r₁) :=
            sphere_subset_closedBall.trans (closedBall_subset_ball hrad)
          refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr hsub) fun y hy => ?_
          have hny : ‖(1 / 2 : ℝ) • y‖ < r₁ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hy' := mem_ball_zero_iff.mp hy
            linarith
          have hsymm : Ψ.symm ((1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • y :=
            radialSphereDiffeo_symm_of_le Φ (by linarith) hr₁₂ hny.le
          refine ⟨?_, fun h1 => ?_⟩
          · change (if ‖(1 / 2 : ℝ) • y‖ < rcut then src.f (Ψ.symm ((1 / 2 : ℝ) • y)) else _) =
              src.f y
            simp only [show ‖(1 / 2 : ℝ) • y‖ < rcut by linarith, ↓reduceIte]
            rw [hsymm, src.f_smul (1 / 2) (by norm_num) y]
          · change (1 / 2 : ℝ) • y ∈ S_car ↔ y ∈ src.cone
            have hmem : (1 / 2 : ℝ) • y ∈ S_car ↔
                Ψ.symm ((1 / 2 : ℝ) • y) ∈ src.cone ∩ {z | 1 / 2 ≤ ‖z‖} := by
              simp only [S_car, mem_image]
              exact ⟨by rintro ⟨z, hz, hzx⟩; rwa [← hzx, Ψ.symm_apply_apply],
                fun h => ⟨Ψ.symm _, h, Ψ.apply_symm_apply _⟩⟩
            rw [hmem, hsymm]
            change ((1 / 2 : ℝ) • y ∈ src.cone ∧ 1 / 2 ≤ ‖(1 / 2 : ℝ) • y‖) ↔ y ∈ src.cone
            rw [src.smul_mem_cone (1 / 2) (by norm_num), norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact and_iff_left (by linarith)
        end_eq := by
          filter_upwards [(isCompact_closedBall (0 : E4) rcut).compl_mem_cocompact] with x hx
          have hge : rcut ≤ ‖x‖ := by
            simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
            exact hx.le
          exact ⟨by change (if ‖x‖ < rcut then _ else dst.f x) = dst.f x
                    simp only [not_lt.mpr hge, ↓reduceIte],
            hcar_ge x (hr₂c.le.trans hge)⟩ }
    one := rfl
    input := rfl
    input_chart := Eventually.of_forall fun _ => rfl
    inUnitBall := ⟨fun _ => SphericalCobordism.halfBall_subset (by norm_num), rcut, hrc,
      fun x hx => ⟨by change (if ‖x‖ < rcut then _ else dst.f x) = dst.f x
                      simp only [not_lt.mpr hx, ↓reduceIte],
        hcar_ge x (hr₂c.le.trans hx)⟩⟩ }

private def cobordismOfSphereDiffeotopyGraftFilling {H : FramedLink → Type} {src dst : FramedLink}
    (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    (hcone : ∀ u : Sphere, (Φ.final u : E4) ∈ dst.cone ↔ (u : E4) ∈ src.cone)
    (hf : ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹' (src.cone ∩ Sphere) : Set Sphere),
      dst.f (Φ.final u : E4) = src.f (u : E4))
    {r₁ r₂ rcut : ℝ} (hr₁ : 1 / 2 < r₁) (hr₁₂ : r₁ < r₂) (hr₂c : r₂ < rcut)
    (G : BallFilling H src) (hG : G.IsInUnitBall) : BallFilling H dst :=
  let Ψ := radialSphereDiffeo Φ (by linarith) hr₁₂
  let Gs : BallFilling H src := G.scale (1 / 2) (by norm_num)
  have hinv2 : ∀ z : E4, (scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm z = (2 : ℝ) • z := by
    intro z; change (1 / 2 : ℝ)⁻¹ • z = (2 : ℝ) • z; norm_num
  have hballs := hG.1
  let rG : ℝ := hG.2.choose
  have hrG : rG < 1 := hG.2.choose_spec.1
  have hconeG := hG.2.choose_spec.2
  have hGs_ge : ∀ x : E4, 1 / 2 ≤ ‖x‖ →
      Gs.surface.f x = src.f x ∧ (x ∈ Gs.surface.carrier ↔ x ∈ src.cone) := fun x hx => by
    have h2x : rG ≤ ‖(2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; linarith
    have hc := hconeG ((2 : ℝ) • x) h2x
    simp only [Gs, Filling.scale, Filling.map_surface, SurfaceData.map_f,
      SurfaceData.mem_map_carrier, hinv2]
    exact ⟨hc.1.trans (src.f_smul 2 two_pos x), hc.2.trans (src.smul_mem_cone 2 two_pos x)⟩
  let car' : Set E4 := Ψ '' Gs.surface.carrier
  let f' : E4 → E2 := fun x => if ‖x‖ < rcut then Gs.surface.f (Ψ.symm x) else dst.f x
  have hcar'_ge : ∀ x : E4, r₂ ≤ ‖x‖ → (x ∈ car' ↔ x ∈ dst.cone) := fun x hx => by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hsymm := radialSphereDiffeo_symm_of_ge Φ (by linarith) hr₁₂ hx
    have hmem : x ∈ car' ↔ Ψ.symm x ∈ Gs.surface.carrier := by
      simp only [car', mem_image]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨Ψ.symm x, h, Ψ.apply_symm_apply x⟩⟩
    rw [hmem, (hGs_ge _ (by rw [norm_radialSphereDiffeo_symm Φ (by linarith) hr₁₂ x]; linarith)).2,
      hsymm, src.smul_mem_cone ‖x‖ hnx, ← hcone, Diffeomorph.apply_symm_apply,
      ← dst.smul_mem_cone ‖x‖ hnx, normalizeSphere_apply hx0, smul_smul,
      mul_inv_cancel₀ hnx.ne', one_smul]
  have hf'_germ : f' =ᶠ[𝓝ˢ car'] (Gs.surface.f ∘ Ψ.symm) := by
    obtain ⟨W, hWo, hWsub, hWeq⟩ := eventually_nhdsSet_iff_exists.mp hf
    let W_dst : Set Sphere := Φ.final '' W
    have hWdst_open : IsOpen W_dst := Φ.final.toHomeomorph.isOpenMap W hWo
    have hO_open : IsOpen {z : E4 | r₂ < ‖z‖ ∧ normalizeSphere z ∈ W_dst} :=
      isOpen_radialSphereSector (by linarith) hWdst_open
    change ∀ᶠ x in 𝓝ˢ car', f' x = Gs.surface.f (Ψ.symm x)
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    by_cases hlt : ‖x‖ < rcut
    · refine eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
        fun z hz => by simp [f', show ‖z‖ < rcut from hz]
    · push Not at hlt
      have hx_dst : x ∈ dst.cone := (hcar'_ge x (hr₂c.le.trans hlt)).mp hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hux_mem : normalizeSphere x ∈ W_dst := by
        refine ⟨Φ.final.symm (normalizeSphere x), hWsub ?_, Φ.final.apply_symm_apply _⟩
        refine ⟨?_, (Φ.final.symm (normalizeSphere x)).property⟩
        rw [← hcone, Diffeomorph.apply_symm_apply, normalizeSphere_apply hx0]
        exact (dst.smul_mem_cone ‖x‖⁻¹ (inv_pos.mpr hnx) x).mpr hx_dst
      refine eventually_of_mem (hO_open.mem_nhds ⟨hr₂c.trans_le hlt, hux_mem⟩) fun z hz => ?_
      change (if ‖z‖ < rcut then Gs.surface.f (Ψ.symm z) else dst.f z) = Gs.surface.f (Ψ.symm z)
      split_ifs with hzl
      · rfl
      · obtain ⟨hrz, ⟨w, hwW, hwu⟩⟩ := hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hsymm := radialSphereDiffeo_symm_of_ge Φ (by linarith) hr₁₂ hrz.le
        rw [(hGs_ge _ (by rw [norm_radialSphereDiffeo_symm Φ (by linarith) hr₁₂ z]; linarith)).1,
          hsymm, src.f_smul ‖z‖ hnz, ← dst.f_smul ‖z‖⁻¹ (inv_pos.mpr hnz) z,
          ← normalizeSphere_apply hz0, ← hwu, Diffeomorph.symm_apply_apply, hWeq w hwW]
  have hbase := Gs.isFramedSurface.map Ψ
  have hhole : Ψ '' (⋃ i : Fin G.n, Gs.chart i '' ball (0 : E4) 1) =
      ⋃ i : Fin G.n, (fun y : E4 => (1 / 2 : ℝ) • G.chart i y) '' ball (0 : E4) 1 := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    ext x
    simp only [mem_image, Gs, Filling.scale, Filling.map_chart, Function.comp_apply,
      scaleDiffeo_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      have hnb : ‖G.chart i y‖ < 1 :=
        mem_ball_zero_iff.mp (hballs i ⟨y, ball_subset_closedBall hy, rfl⟩)
      refine (radialSphereDiffeo_of_le Φ (by linarith) hr₁₂ ?_).symm
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(1 / 2 : ℝ) • G.chart i y, ⟨y, hy, rfl⟩, ?_⟩
      have hnb : ‖G.chart i y‖ < 1 :=
        mem_ball_zero_iff.mp (hballs i ⟨y, ball_subset_closedBall hy, rfl⟩)
      refine radialSphereDiffeo_of_le Φ (by linarith) hr₁₂ ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
  { n := G.n
    chart := fun i y => (1 / 2 : ℝ) • G.chart i y
    link := G.link
    label := G.label
    surface := ⟨car', f'⟩
    isBallChart := Gs.isBallChart
    disjoint := Gs.disjoint
    isFramedSurface :=
      { isClosed := hbase.isClosed
        disjoint := hhole ▸ hbase.disjoint
        f_eq_zero := fun x hx => (hf'_germ.self_of_nhdsSet hx).trans (hbase.f_eq_zero x hx)
        smooth := (hf'_germ.eventually_nhdsSet.and hbase.smooth).mono fun _ ⟨he, hs⟩ =>
          hs.congr_of_eventuallyEq he
        zeros := (hf'_germ.and hbase.zeros).mono fun _ ⟨he, hz⟩ h0 =>
          hhole ▸ hz (he.symm.trans h0)
        submersion := fun x hx => by
          rw [(hf'_germ.filter_mono (nhds_le_nhdsSet hx)).mfderiv_eq]
          exact hbase.submersion x hx }
    collar := fun i => by
      obtain ⟨U, hUo, hBU, -, hloc⟩ := G.isBallChart i
      have hcont : ContinuousOn (G.chart i) U := fun y hy =>
        (hloc y hy).1.contMDiffAt.continuousAt.continuousWithinAt
      have hopen : IsOpen (U ∩ G.chart i ⁻¹' ball (0 : E4) 1) :=
        hcont.isOpen_inter_preimage hUo isOpen_ball
      have hsub : sphere (0 : E4) 1 ⊆ U ∩ G.chart i ⁻¹' ball (0 : E4) 1 := fun y hy =>
        ⟨hBU (sphere_subset_closedBall hy), hballs i ⟨y, sphere_subset_closedBall hy, rfl⟩⟩
      filter_upwards [Gs.collar i, hopen.mem_nhdsSet.mpr hsub] with y hy hnb
      have hhalf : ‖(1 / 2 : ℝ) • G.chart i y‖ < 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h1 : ‖G.chart i y‖ < 1 := mem_ball_zero_iff.mp hnb.2
        linarith
      have hsymm : Ψ.symm ((1 / 2 : ℝ) • G.chart i y) = (1 / 2 : ℝ) • G.chart i y :=
        radialSphereDiffeo_symm_of_le Φ (by linarith) hr₁₂ (by linarith)
      refine ⟨?_, fun h1 => ?_⟩
      · change (if ‖(1 / 2 : ℝ) • G.chart i y‖ < rcut then
          Gs.surface.f (Ψ.symm ((1 / 2 : ℝ) • G.chart i y)) else _) = (G.link i).f y
        simp only [show ‖(1 / 2 : ℝ) • G.chart i y‖ < rcut by linarith, ↓reduceIte]
        rw [hsymm]
        exact hy.1
      · have hmem : (1 / 2 : ℝ) • G.chart i y ∈ car' ↔
            Ψ.symm ((1 / 2 : ℝ) • G.chart i y) ∈ Gs.surface.carrier := by
          simp only [car', mem_image]
          exact ⟨by rintro ⟨z, hz, hzx⟩; rwa [← hzx, Ψ.symm_apply_apply],
            fun h => ⟨Ψ.symm _, h, Ψ.apply_symm_apply _⟩⟩
        rw [hmem, hsymm]
        exact hy.2 h1
    end_eq := by
      filter_upwards [(isCompact_closedBall (0 : E4) rcut).compl_mem_cocompact] with x hx
      have hge : rcut ≤ ‖x‖ := by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le
      exact ⟨by change (if ‖x‖ < rcut then _ else dst.f x) = dst.f x
                simp only [not_lt.mpr hge, ↓reduceIte],
        hcar'_ge x (hr₂c.le.trans hge)⟩ }

/-- Substituting any unit-ball filling `G : BallFilling H src` into `cobordismOfSphereDiffeotopy`
produces an explicit grafted filling whose carrier is `Ψ '' ((1 / 2 • ·) '' G.surface.carrier)`
and whose defining map agrees with `(G.scale (1 / 2)).surface.f ∘ Ψ.symm` on a neighborhood of
the carrier (MWW l.1045–1095; F l.1294–1302). -/
theorem cobordismOfSphereDiffeotopy_graft {H : FramedLink → Type} {src dst : FramedLink}
    (Φ : Diffeotopy (𝓡 3) ∞ Sphere)
    (hcone : ∀ u : Sphere, (Φ.final u : E4) ∈ dst.cone ↔ (u : E4) ∈ src.cone)
    (hf : ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹' (src.cone ∩ Sphere) : Set Sphere),
      dst.f (Φ.final u : E4) = src.f (u : E4))
    {r₁ r₂ rcut : ℝ} (hr₁ : 1 / 2 < r₁) (hr₁₂ : r₁ < r₂) (hr₂c : r₂ < rcut) (hrc : rcut < 1)
    (G : BallFilling H src) (hG : G.IsInUnitBall) (v : H src) :
    let S := cobordismOfSphereDiffeotopy Φ hcone hf hr₁ hr₁₂ hr₂c hrc
    let Ψ := radialSphereDiffeo Φ (by linarith) hr₁₂
    ∃ (G' : BallFilling H dst) (hn : G'.n = G.n),
      (S.labelled v).IsOrderedSubst S.inputIndex G G' ∧
      (∀ i : Fin G.n, G'.tag (Fin.cast hn.symm i) = G.tag i) ∧
      (∀ i : Fin G.n, G'.chart (Fin.cast hn.symm i) = fun y => (1 / 2 : ℝ) • G.chart i y) ∧
      G'.surface.carrier = Ψ '' ((fun y : E4 => (1 / 2 : ℝ) • y) '' G.surface.carrier) ∧
      (∀ᶠ x in 𝓝ˢ G'.surface.carrier,
        G'.surface.f x = G.surface.f ((2 : ℝ) • Ψ.symm x)) := by
  let S := cobordismOfSphereDiffeotopy Φ hcone hf hr₁ hr₁₂ hr₂c hrc
  let Ψ := radialSphereDiffeo Φ (by linarith) hr₁₂
  let Gs : BallFilling H src := G.scale (1 / 2) (by norm_num)
  let G' := cobordismOfSphereDiffeotopyGraftFilling Φ hcone hf hr₁ hr₁₂ hr₂c G hG
  have hinv2 : ∀ z : E4, (scaleDiffeo (1 / 2) (by norm_num)).toEquiv.symm z = (2 : ℝ) • z := by
    intro z; change (1 / 2 : ℝ)⁻¹ • z = (2 : ℝ) • z; norm_num
  obtain ⟨hballs, rG, hrG, hconeG⟩ := hG
  have hGs_ge : ∀ x : E4, 1 / 2 ≤ ‖x‖ →
      Gs.surface.f x = src.f x ∧ (x ∈ Gs.surface.carrier ↔ x ∈ src.cone) := fun x hx => by
    have h2x : rG ≤ ‖(2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; linarith
    have hc := hconeG ((2 : ℝ) • x) h2x
    simp only [Gs, Filling.scale, Filling.map_surface, SurfaceData.map_f,
      SurfaceData.mem_map_carrier, hinv2]
    exact ⟨hc.1.trans (src.f_smul 2 two_pos x), hc.2.trans (src.smul_mem_cone 2 two_pos x)⟩
  have hE : IsEmpty {j : Fin (S.labelled v).n // j ≠ S.inputIndex} :=
    ⟨fun j => j.property (Fin.ext (by
      have hj : j.val.val < 1 := j.val.isLt
      change j.val.val = 0
      omega))⟩
  refine ⟨G', rfl, ⟨(@Equiv.emptySum _ (Fin G.n) hE).symm, ?_, fun j => hE.elim j,
    fun j => ⟨rfl, Eventually.of_forall fun _ => rfl⟩, ?_, ?_, ?_⟩,
    fun _ => rfl, fun _ => rfl, rfl, ?_⟩
  · intro a b hab
    change 0 * (G.n + 1) + a.val < 0 * (G.n + 1) + b.val
    simpa using hab
  · have hsubst := radial_isOrderedSubst_scaleHalf G ⟨hballs, rG, hrG, hconeG⟩ v
    obtain ⟨_, _, _, _, hcar0, _, _⟩ := hsubst
    have hcar_eq : Gs.surface.carrier =
        (src.cone ∩ {y | 1 / 2 ≤ ‖y‖}) ∪
          (fun y : E4 => (1 / 2 : ℝ) • y) '' (G.surface.carrier ∩ closedBall 0 1) := hcar0
    have himg : Ψ '' ((fun y : E4 => (1 / 2 : ℝ) • y) '' (G.surface.carrier ∩ closedBall 0 1)) =
        (fun y : E4 => (1 / 2 : ℝ) • y) '' (G.surface.carrier ∩ closedBall 0 1) := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_closedBall_zero_iff]
      constructor
      · rintro ⟨_, ⟨y, ⟨hyG, hy1⟩, rfl⟩, rfl⟩
        refine ⟨y, ⟨hyG, hy1⟩, ?_⟩
        refine (radialSphereDiffeo_of_le Φ (by linarith) hr₁₂ ?_).symm
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      · rintro ⟨y, ⟨hyG, hy1⟩, rfl⟩
        refine ⟨(1 / 2 : ℝ) • y, ⟨y, ⟨hyG, hy1⟩, rfl⟩, ?_⟩
        refine radialSphereDiffeo_of_le Φ (by linarith) hr₁₂ ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    change Ψ '' Gs.surface.carrier =
      Ψ '' (src.cone ∩ {y | 1 / 2 ≤ ‖y‖}) ∪
        (fun y : E4 => (1 / 2 : ℝ) • y) '' (G.surface.carrier ∩ closedBall 0 1)
    rw [hcar_eq, image_union, himg]
  · have hopen : IsOpen {x : E4 | rG / 2 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr ?_) fun x hx => ?_
    · rintro x ⟨y, hy, rfl⟩
      change rG / 2 < ‖Ψ y‖
      rw [norm_radialSphereDiffeo Φ (by linarith) hr₁₂ y]
      have hy' : (1 / 2 : ℝ) ≤ ‖y‖ := hy.2
      linarith
    · change (if ‖x‖ < rcut then Gs.surface.f (Ψ.symm x) else dst.f x) =
        (if ‖x‖ < rcut then src.f (Ψ.symm x) else dst.f x)
      split_ifs with hlt
      · have h2x : rG ≤ ‖(2 : ℝ) • Ψ.symm x‖ := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le,
            norm_radialSphereDiffeo_symm Φ (by linarith) hr₁₂ x]
          linarith [show rG / 2 < ‖x‖ from hx]
        simp only [Gs, Filling.scale, Filling.map_surface, SurfaceData.map_f, hinv2]
        exact (hconeG _ h2x).1.trans (src.f_smul 2 two_pos _)
      · rfl
  · have hsub : G.surface.carrier ∩ closedBall (0 : E4) 1 ⊆ ball (0 : E4) (2 * r₁) := fun y hy => by
      rw [mem_ball_zero_iff]
      have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy.2
      linarith
    refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr hsub) fun y hy => ?_
    have hny : ‖(1 / 2 : ℝ) • y‖ < r₁ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hy' := mem_ball_zero_iff.mp hy
      linarith
    have hsymm : Ψ.symm ((1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • y :=
      radialSphereDiffeo_symm_of_le Φ (by linarith) hr₁₂ hny.le
    change (if ‖(1 / 2 : ℝ) • y‖ < rcut then
      Gs.surface.f (Ψ.symm ((1 / 2 : ℝ) • y)) else dst.f _) = G.surface.f y
    simp only [show ‖(1 / 2 : ℝ) • y‖ < rcut by linarith, ↓reduceIte]
    rw [hsymm]
    simp only [Gs, Filling.scale, Filling.map_surface, SurfaceData.map_f, hinv2, smul_smul]
    norm_num
  · obtain ⟨W, hWo, hWsub, hWeq⟩ := eventually_nhdsSet_iff_exists.mp hf
    let W_dst : Set Sphere := Φ.final '' W
    have hWdst_open : IsOpen W_dst := Φ.final.toHomeomorph.isOpenMap W hWo
    have hO_open : IsOpen {z : E4 | r₂ < ‖z‖ ∧ normalizeSphere z ∈ W_dst} :=
      isOpen_radialSphereSector (by linarith) hWdst_open
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    by_cases hlt : ‖x‖ < rcut
    · refine eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
        fun z hz => by
          change (if ‖z‖ < rcut then Gs.surface.f (Ψ.symm z) else dst.f z) = _
          simp only [show ‖z‖ < rcut from hz, ↓reduceIte, Gs, Filling.scale, Filling.map_surface,
            SurfaceData.map_f, hinv2]
          rfl
    · push Not at hlt
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_dst : x ∈ dst.cone := by
        obtain ⟨y, hy, rfl⟩ := hx
        have hny : r₂ ≤ ‖y‖ := by
          have := norm_radialSphereDiffeo Φ (by linarith) hr₁₂ y; linarith
        have hy_src : y ∈ src.cone := (hGs_ge y (by linarith)).2.mp hy
        rw [radialSphereDiffeo_of_ge Φ (by linarith) hr₁₂ hny, dst.smul_mem_cone ‖y‖ (by linarith),
          hcone, normalizeSphere_apply (norm_pos_iff.mp (by linarith)),
          src.smul_mem_cone ‖y‖⁻¹ (inv_pos.mpr (by linarith))]
        exact hy_src
      have hux_mem : normalizeSphere x ∈ W_dst := by
        refine ⟨Φ.final.symm (normalizeSphere x), hWsub ?_, Φ.final.apply_symm_apply _⟩
        refine ⟨?_, (Φ.final.symm (normalizeSphere x)).property⟩
        rw [← hcone, Diffeomorph.apply_symm_apply, normalizeSphere_apply hx0]
        exact (dst.smul_mem_cone ‖x‖⁻¹ (inv_pos.mpr hnx) x).mpr hx_dst
      refine eventually_of_mem (hO_open.mem_nhds ⟨hr₂c.trans_le hlt, hux_mem⟩) fun z hz => ?_
      change (if ‖z‖ < rcut then Gs.surface.f (Ψ.symm z) else dst.f z) =
        G.surface.f ((2 : ℝ) • Ψ.symm z)
      split_ifs with hzl
      · simp only [Gs, Filling.scale, Filling.map_surface, SurfaceData.map_f, hinv2]
      · obtain ⟨hrz, ⟨w, hwW, hwu⟩⟩ := hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hsymm := radialSphereDiffeo_symm_of_ge Φ (by linarith) hr₁₂ hrz.le
        have hgs := (hGs_ge (Ψ.symm z)
          (by rw [norm_radialSphereDiffeo_symm Φ (by linarith) hr₁₂ z]; linarith)).1
        simp only [Gs, Filling.scale, Filling.map_surface, SurfaceData.map_f, hinv2] at hgs
        rw [hgs, hsymm, src.f_smul ‖z‖ hnz, ← dst.f_smul ‖z‖⁻¹ (inv_pos.mpr hnz) z,
          ← normalizeSphere_apply hz0, ← hwu, Diffeomorph.symm_apply_apply, hWeq w hwW]

end RadialSphereLift

section CapBoostFlow

/-- Compactly supported radial scaling vector field on `ℝ³`. -/
def radialFlowField3 (a₁ b c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(c * radialFlowCutoff a₁ b (‖w‖ ^ 2)) • w

theorem contDiff_radialFlowField3 (a₁ b c : ℝ) :
    ContDiff ℝ ∞ (radialFlowField3 a₁ b c) :=
  ((contDiff_const.mul ((contDiff_radialFlowCutoff a₁ b).comp
    (contDiff_norm_sq ℝ))).neg).smul contDiff_id

theorem contMDiff_radialFlowField3 (a₁ b c : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun w : EuclideanSpace ℝ (Fin 3) =>
        (⟨w, radialFlowField3 a₁ b c w⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :=
  (contMDiff_vectorSpace_iff_contDiff (V := radialFlowField3 a₁ b c)).mpr
    (contDiff_radialFlowField3 a₁ b c)

theorem radialFlowField3_eq_zero_of_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : b ≤ ‖w‖) : radialFlowField3 a₁ b c w = 0 := by
  have hsq : b ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
  simp [radialFlowField3, radialFlowCutoff_eq_zero_of_ge ha₁ hb hsq]

theorem isComplete_radialFlowField3 {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓡 3) (radialFlowField3 a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_radialFlowField3 a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) b) fun _ hw =>
      radialFlowField3_eq_zero_of_ge ha₁ hb
        (le_of_not_ge fun h => hw (mem_closedBall_zero_iff.mpr h))

/-- Compactly supported radial scaling flow on `ℝ³` run to time `s`. -/
def radialScaleFlow3 {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) (s : ℝ) :
    Diffeotopy (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
  globalFlowDiffeotopy le_top (contMDiff_radialFlowField3 a₁ b c)
    (isComplete_radialFlowField3 ha₁ hb) s

theorem radialScaleFlow3_eq_self {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) (s : ℝ)
    (t : unitInterval) {w : EuclideanSpace ℝ (Fin 3)} (hw : b ≤ ‖w‖) :
    radialScaleFlow3 (c := c) ha₁ hb s (t, w) = w :=
  globalFlowDiffeotopy_apply_of_eq_zero le_top (contMDiff_radialFlowField3 a₁ b c)
    (isComplete_radialFlowField3 ha₁ hb) s (radialFlowField3_eq_zero_of_ge ha₁ hb hw) t

/-- For any `c : ℝ` and `0 ≤ s`, whenever both `‖w‖ < a₁` and `exp (-c * s) * ‖w‖ < a₁`,
`radialScaleFlow3` acts as exact linear scaling `w ↦ exp (-c * (s * t)) • w`. -/
theorem radialScaleFlow3_apply_of_endpoints {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {s : ℝ} (hs0 : 0 ≤ s) (t : unitInterval) {w : EuclideanSpace ℝ (Fin 3)}
    (hw0 : ‖w‖ < a₁) (hw1 : Real.exp (-c * s) * ‖w‖ < a₁) :
    radialScaleFlow3 (c := c) ha₁ hb s (t, w) = Real.exp (-c * (s * (t : ℝ))) • w := by
  by_cases hwz : w = 0
  · subst hwz
    rw [smul_zero]
    exact globalFlowDiffeotopy_apply_of_eq_zero le_top (contMDiff_radialFlowField3 a₁ b c)
      (isComplete_radialFlowField3 ha₁ hb) s
      (show radialFlowField3 a₁ b c 0 = 0 by simp [radialFlowField3]) t
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hwz
    have hv : ContMDiff (𝓡 3) (𝓡 3).tangent 1
        (fun z : EuclideanSpace ℝ (Fin 3) =>
          (⟨z, radialFlowField3 a₁ b c z⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :=
      (contMDiff_radialFlowField3 a₁ b c).of_le (by simp)
    let M : ℝ := max ‖w‖ (Real.exp (-c * s) * ‖w‖)
    have hMpos : 0 < M := lt_max_of_lt_left hwn
    have hMlt : M < a₁ := max_lt hw0 hw1
    have hgap : 0 < Real.log (a₁ / M) := Real.log_pos ((one_lt_div hMpos).mpr hMlt)
    let ε : ℝ := Real.log (a₁ / M) / (2 * (|c| + 1))
    have hε : 0 < ε := div_pos hgap (by positivity)
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => Real.exp (-c * u) • w
    have hγ_curve :
        IsMIntegralCurveOn (I := 𝓡 3) γ (radialFlowField3 a₁ b c) (Ioo (-ε) (s + ε)) := by
      intro u hu
      have hnorm : ‖γ u‖ ≤ a₁ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hstep : -c * u ≤ max 0 (-c * s) + |c| * ε := by
          rcases le_or_gt 0 c with hc0 | hc0
          · rw [abs_of_nonneg hc0, max_eq_left (by nlinarith)]
            have : -c * u ≤ c * ε := by nlinarith [hu.1]
            linarith
          · rw [abs_of_neg hc0, max_eq_right (by nlinarith)]
            have : -c * u ≤ -c * (s + ε) := by nlinarith [hu.2]
            linarith
        have hce : |c| * ε ≤ Real.log (a₁ / M) := by
          have h1 : |c| ≤ 2 * (|c| + 1) := by linarith [abs_nonneg c]
          have h2 : |c| * ε ≤ (2 * (|c| + 1)) * ε := mul_le_mul_of_nonneg_right h1 hε.le
          have h3 : (2 * (|c| + 1)) * ε = Real.log (a₁ / M) := by
            dsimp only [ε]; field_simp [show (2 * (|c| + 1) : ℝ) ≠ 0 by positivity]
          linarith
        have hmax_exp : Real.exp (max 0 (-c * s)) * ‖w‖ = M := by
          rcases le_or_gt 0 (-c * s) with h | h
          · rw [max_eq_right h]
            dsimp only [M]
            rw [max_eq_right (le_mul_of_one_le_left hwn.le (Real.one_le_exp h))]
          · rw [max_eq_left h.le, Real.exp_zero, one_mul]
            dsimp only [M]
            rw [max_eq_left (mul_le_of_le_one_left hwn.le (Real.exp_le_one_iff.mpr h.le))]
        calc Real.exp (-c * u) * ‖w‖
            ≤ Real.exp (max 0 (-c * s) + Real.log (a₁ / M)) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hwn.le
          _ = Real.exp (Real.log (a₁ / M)) * (Real.exp (max 0 (-c * s)) * ‖w‖) := by
              rw [Real.exp_add]; ring
          _ = (a₁ / M) * M := by rw [hmax_exp, Real.exp_log (div_pos ha₁ hMpos)]
          _ = a₁ := div_mul_cancel₀ a₁ hMpos.ne'
      have hcut : radialFlowCutoff a₁ b (‖γ u‖ ^ 2) = 1 :=
        radialFlowCutoff_eq_one_of_le ha₁ hb (sq_le_sq' (by linarith [norm_nonneg (γ u)]) hnorm)
      have hd : HasDerivAt γ ((-c * Real.exp (-c * u)) • w) u := by
        have h1 : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * u) * (-c)) u := by
          simpa using ((hasDerivAt_id u).const_mul (-c)).exp
        exact (h1.smul_const w).congr_deriv (by ring_nf)
      have heq : (-c * Real.exp (-c * u)) • w = radialFlowField3 a₁ b c (γ u) := by
        rw [radialFlowField3, hcut]; simp [γ, smul_smul]
      exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hst_mem : s * (t : ℝ) ∈ Ioo (-ε) (s + ε) :=
      ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
    have heq := hγ_curve.eqOn_maximalIntegralCurve hv ⟨neg_lt_zero.mpr hε, by linarith⟩
      (x := w) (by simp [γ]) hst_mem
    have happly := globalFlowDiffeotopy_apply (I := 𝓡 3) le_top (contMDiff_radialFlowField3 a₁ b c)
      (isComplete_radialFlowField3 ha₁ hb) s (t, w)
    exact happly.trans (by simpa [γ, mul_comm] using heq)

/-- Evaluating `radialScaleFlow3` at time `t` only requires the endpoints `0` and `t` to lie
inside `ball 0 a₁`. -/
theorem radialScaleFlow3_apply_of_time {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (t : unitInterval) {w : EuclideanSpace ℝ (Fin 3)}
    (hw0 : ‖w‖ < a₁) (hwt : Real.exp (-c * (t : ℝ)) * ‖w‖ < a₁) :
    radialScaleFlow3 (c := c) ha₁ hb 1 (t, w) = Real.exp (-c * (t : ℝ)) • w := by
  have h1 := radialScaleFlow3_apply_of_endpoints (c := c) ha₁ hb (s := (t : ℝ))
    t.property.1 1 hw0 hwt
  have ha := globalFlowDiffeotopy_apply (I := 𝓡 3) le_top (contMDiff_radialFlowField3 a₁ b c)
    (isComplete_radialFlowField3 ha₁ hb) (t : ℝ) (1, w)
  have hb' := globalFlowDiffeotopy_apply (I := 𝓡 3) le_top (contMDiff_radialFlowField3 a₁ b c)
    (isComplete_radialFlowField3 ha₁ hb) 1 (t, w)
  have hmul : (1 : ℝ) * (t : ℝ) = (t : ℝ) * ((1 : unitInterval) : ℝ) := by
    change 1 * (t : ℝ) = (t : ℝ) * 1; ring
  have h1' := ha.symm.trans h1
  rw [hmul] at hb'
  exact hb'.trans (by simpa [mul_one] using h1')

open Classical in
/-- Underlying base-cap boost map on `S³`. -/
def baseCapBoostFun (α : ℝ) {a₁ b rate : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) (s : ℝ)
    (p : unitInterval × Sphere) : Sphere :=
  if (p.2 : E4) ∈ openCone (basePole : E4) α then
    invStereo0 (radialScaleFlow3 (c := rate) ha₁ hb s (p.1, stereo0 (p.2 : E4)))
  else p.2

open Classical in
/-- Smooth diffeotopy of `S³` supported strictly inside `openCone c α ∩ S³`,
acting as `mobiusBoost c (exp (-rate * s * t))` wherever the stereographic trajectory stays
inside `ball 0 a₁`. -/
def capBoostDiffeotopy (c : Sphere) {α a₁ b : ℝ} (hα_lo : -1 < α) (hα_hi : α < 1)
    (ha₁ : 0 < a₁) (hb : a₁ < b) (hbR : b < Real.sqrt ((1 - α) / (1 + α)))
    (rate s : ℝ) : Diffeotopy (𝓡 3) ∞ Sphere :=
  let R : ℝ := Real.sqrt ((1 - α) / (1 + α))
  let Φ₃ := radialScaleFlow3 (c := rate) ha₁ hb s
  let rot := (rotSphereDiffeotopy basePole c).final
  let F_base := baseCapBoostFun α ha₁ hb (rate := rate) s
  let G_base : unitInterval × Sphere → Sphere := fun p =>
    if (p.2 : E4) ∈ openCone (basePole : E4) α then
      invStereo0 (Φ₃.symm (p.1, stereo0 (p.2 : E4)))
    else p.2
  have h0_of_cone : ∀ {u : Sphere}, (u : E4) ∈ openCone (basePole : E4) α → (u : E4) 0 ≠ -1 :=
    fun {u} hu => by
      have h1 : α < ⟪(u : E4), (basePole : E4)⟫ := by
        simpa [openCone, norm_eq_of_mem_sphere] using hu
      have h2 : ⟪(u : E4), (basePole : E4)⟫ = (u : E4) 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [basePole, dotProduct, Fin.sum_univ_four]
      linarith
  have hstereo_lt : ∀ {u : Sphere}, (u : E4) ∈ openCone (basePole : E4) α →
      ‖stereo0 (u : E4)‖ < R := fun {u} hu => by
    have := invStereo0_stereo0 (h0_of_cone hu)
    rw [← this] at hu
    exact (invStereo0_mem_openCone hα_lo hα_hi _).mp hu
  have hΦ₃_maps : ∀ t {w : EuclideanSpace ℝ (Fin 3)}, ‖w‖ < R → ‖Φ₃ (t, w)‖ < R := fun t w hw => by
    by_contra hge
    push Not at hge
    have hfix : (Φ₃.timeSlice t) (Φ₃ (t, w)) = (Φ₃.timeSlice t) w := by
      simpa only [Diffeotopy.timeSlice_apply] using
        radialScaleFlow3_eq_self (c := rate) ha₁ hb s t (hbR.le.trans hge)
    have hweq : Φ₃ (t, w) = w := (Φ₃.timeSlice t).injective hfix
    change R ≤ ‖Φ₃ (t, w)‖ at hge
    rw [hweq] at hge
    linarith
  have hΦ₃s_maps : ∀ t {w : EuclideanSpace ℝ (Fin 3)}, ‖w‖ < R → ‖Φ₃.symm (t, w)‖ < R :=
    fun t w hw => by
      by_contra hge
      push Not at hge
      have hge' : R ≤ ‖Φ₃.symm (t, w)‖ := hge
      have hfix : Φ₃ (t, Φ₃.symm (t, w)) = Φ₃.symm (t, w) :=
        radialScaleFlow3_eq_self (c := rate) ha₁ hb s t (hbR.le.trans hge')
      rw [Φ₃.apply_symm_apply_mk] at hfix
      rw [← hfix] at hge'
      linarith
  have hF_mem : ∀ t {u : Sphere}, (u : E4) ∈ openCone (basePole : E4) α →
      (F_base (t, u) : E4) ∈ openCone (basePole : E4) α := fun t u hu => by
    dsimp only [F_base, baseCapBoostFun]
    simp only [hu, ↓reduceIte]
    exact (invStereo0_mem_openCone hα_lo hα_hi _).mpr (hΦ₃_maps t (hstereo_lt hu))
  have hG_mem : ∀ t {u : Sphere}, (u : E4) ∈ openCone (basePole : E4) α →
      (G_base (t, u) : E4) ∈ openCone (basePole : E4) α := fun t u hu => by
    dsimp only [G_base]
    simp only [hu, ↓reduceIte]
    exact (invStereo0_mem_openCone hα_lo hα_hi _).mpr (hΦ₃s_maps t (hstereo_lt hu))
  have hopen_cap : IsOpen {u : Sphere | (u : E4) ∈ openCone (basePole : E4) α} :=
    (isOpen_openCone _ _).preimage continuous_subtypeVal
  have hclosed_supp : IsClosed {u : Sphere | (u : E4) ∈ openCone (basePole : E4) α ∧
      ‖stereo0 (u : E4)‖ ≤ b} := by
    have hEq : {u : Sphere | (u : E4) ∈ openCone (basePole : E4) α ∧
        ‖stereo0 (u : E4)‖ ≤ b} = invStereo0 '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) b := by
      ext u
      constructor
      · rintro ⟨hu, hle⟩
        exact ⟨stereo0 (u : E4), mem_closedBall_zero_iff.mpr hle,
          invStereo0_stereo0 (h0_of_cone hu)⟩
      · rintro ⟨w, hw, rfl⟩
        have hle : ‖w‖ ≤ b := mem_closedBall_zero_iff.mp hw
        exact ⟨(invStereo0_mem_openCone hα_lo hα_hi w).mpr (hle.trans_lt hbR), by
          rw [stereo0_invStereo0]; exact hle⟩
    rw [hEq]
    exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) b).image
      contMDiff_invStereo0.continuous).isClosed
  have hcontF : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ F_base := by
    intro p
    by_cases hp : (p.2 : E4) ∈ openCone (basePole : E4) α
    · have h0 : 1 + (p.2 : E4) 0 ≠ 0 := by intro h; exact h0_of_cone hp (by linarith)
      have hst : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : unitInterval × Sphere => stereo0 (q.2 : E4)) p :=
        ((contDiffAt_stereo0 h0).contMDiffAt.comp p.2 contMDiff_coe_sphere.contMDiffAt).comp p
          contMDiffAt_snd
      have hmain : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : unitInterval × Sphere => invStereo0 (Φ₃ (q.1, stereo0 (q.2 : E4)))) p :=
        contMDiff_invStereo0.contMDiffAt.comp p
          (Φ₃.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk hst))
      refine hmain.congr_of_eventuallyEq ?_
      filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, _,
        hopen_cap.mem_nhds hp, Subset.rfl⟩] with q hq
      change (if (q.2 : E4) ∈ openCone (basePole : E4) α then
        invStereo0 (Φ₃ (q.1, stereo0 (q.2 : E4))) else q.2) = _
      simp only [show (q.2 : E4) ∈ openCone (basePole : E4) α from hq.2, ↓reduceIte]
    · have hnot : p.2 ∉ {u : Sphere | (u : E4) ∈ openCone (basePole : E4) α ∧
          ‖stereo0 (u : E4)‖ ≤ b} := fun h => hp h.1
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, _,
        hclosed_supp.isOpen_compl.mem_nhds hnot, Subset.rfl⟩] with q hq
      change (if (q.2 : E4) ∈ openCone (basePole : E4) α then
        invStereo0 (Φ₃ (q.1, stereo0 (q.2 : E4))) else q.2) = q.2
      split_ifs with hqc
      · have hgt : b < ‖stereo0 (q.2 : E4)‖ := lt_of_not_ge fun hle => hq.2 ⟨hqc, hle⟩
        have hfix : Φ₃ (q.1, stereo0 (q.2 : E4)) = stereo0 (q.2 : E4) :=
          radialScaleFlow3_eq_self (c := rate) ha₁ hb s q.1 hgt.le
        rw [hfix, invStereo0_stereo0 (h0_of_cone hqc)]
      · rfl
  have hcontG : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ G_base := by
    intro p
    by_cases hp : (p.2 : E4) ∈ openCone (basePole : E4) α
    · have h0 : 1 + (p.2 : E4) 0 ≠ 0 := by intro h; exact h0_of_cone hp (by linarith)
      have hst : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : unitInterval × Sphere => stereo0 (q.2 : E4)) p :=
        ((contDiffAt_stereo0 h0).contMDiffAt.comp p.2 contMDiff_coe_sphere.contMDiffAt).comp p
          contMDiffAt_snd
      have hmain : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : unitInterval × Sphere => invStereo0 (Φ₃.symm (q.1, stereo0 (q.2 : E4)))) p :=
        contMDiff_invStereo0.contMDiffAt.comp p
          (Φ₃.symm.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk hst))
      refine hmain.congr_of_eventuallyEq ?_
      filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, _,
        hopen_cap.mem_nhds hp, Subset.rfl⟩] with q hq
      change (if (q.2 : E4) ∈ openCone (basePole : E4) α then
        invStereo0 (Φ₃.symm (q.1, stereo0 (q.2 : E4))) else q.2) = _
      simp only [show (q.2 : E4) ∈ openCone (basePole : E4) α from hq.2, ↓reduceIte]
    · have hnot : p.2 ∉ {u : Sphere | (u : E4) ∈ openCone (basePole : E4) α ∧
          ‖stereo0 (u : E4)‖ ≤ b} := fun h => hp h.1
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, _,
        hclosed_supp.isOpen_compl.mem_nhds hnot, Subset.rfl⟩] with q hq
      change (if (q.2 : E4) ∈ openCone (basePole : E4) α then
        invStereo0 (Φ₃.symm (q.1, stereo0 (q.2 : E4))) else q.2) = q.2
      split_ifs with hqc
      · have hgt : b < ‖stereo0 (q.2 : E4)‖ := lt_of_not_ge fun hle => hq.2 ⟨hqc, hle⟩
        have hfix : Φ₃.symm (q.1, stereo0 (q.2 : E4)) = stereo0 (q.2 : E4) :=
          (congrArg (fun z => Φ₃.symm (q.1, z))
            (radialScaleFlow3_eq_self (c := rate) ha₁ hb s q.1 hgt.le)).symm.trans
            (Φ₃.symm_apply_apply_mk q.1 _)
        rw [hfix, invStereo0_stereo0 (h0_of_cone hqc)]
      · rfl
  let D_base : Diffeotopy (𝓡 3) ∞ Sphere :=
    { toDiffeomorph :=
        { toFun := fun p => (p.1, F_base p)
          invFun := fun p => (p.1, G_base p)
          left_inv := fun p => Prod.ext rfl (by
            by_cases hp : (p.2 : E4) ∈ openCone (basePole : E4) α
            · have hF := hF_mem p.1 hp
              change (if (F_base (p.1, p.2) : E4) ∈ openCone (basePole : E4) α then
                invStereo0 (Φ₃.symm (p.1, stereo0 (F_base (p.1, p.2) : E4))) else
                  F_base (p.1, p.2)) = p.2
              simp only [hF, ↓reduceIte]
              have hFv : F_base (p.1, p.2) = invStereo0 (Φ₃ (p.1, stereo0 (p.2 : E4))) := by
                change (if (p.2 : E4) ∈ openCone (basePole : E4) α then _ else p.2) = _
                simp only [hp, ↓reduceIte]
                rfl
              rw [hFv, stereo0_invStereo0]
              change invStereo0 (Φ₃.symm (p.1, Φ₃ (p.1, stereo0 (p.2 : E4)))) = p.2
              rw [Φ₃.symm_apply_apply_mk, invStereo0_stereo0 (h0_of_cone hp)]
            · have hFv : F_base (p.1, p.2) = p.2 := by
                change (if (p.2 : E4) ∈ openCone (basePole : E4) α then _ else p.2) = p.2
                simp only [hp, ↓reduceIte]
              change G_base (p.1, F_base (p.1, p.2)) = p.2
              rw [hFv]
              change (if (p.2 : E4) ∈ openCone (basePole : E4) α then _ else p.2) = p.2
              simp only [hp, ↓reduceIte])
          right_inv := fun p => Prod.ext rfl (by
            by_cases hp : (p.2 : E4) ∈ openCone (basePole : E4) α
            · have hG := hG_mem p.1 hp
              change (if (G_base (p.1, p.2) : E4) ∈ openCone (basePole : E4) α then
                invStereo0 (Φ₃ (p.1, stereo0 (G_base (p.1, p.2) : E4))) else
                  G_base (p.1, p.2)) = p.2
              simp only [hG, ↓reduceIte]
              have hGv : G_base (p.1, p.2) = invStereo0 (Φ₃.symm (p.1, stereo0 (p.2 : E4))) := by
                change (if (p.2 : E4) ∈ openCone (basePole : E4) α then _ else p.2) = _
                simp only [hp, ↓reduceIte]
              rw [hGv, stereo0_invStereo0]
              change invStereo0 (Φ₃ (p.1, Φ₃.symm (p.1, stereo0 (p.2 : E4)))) = p.2
              rw [Φ₃.apply_symm_apply_mk, invStereo0_stereo0 (h0_of_cone hp)]
            · have hGv : G_base (p.1, p.2) = p.2 := by
                change (if (p.2 : E4) ∈ openCone (basePole : E4) α then _ else p.2) = p.2
                simp only [hp, ↓reduceIte]
              change F_base (p.1, G_base (p.1, p.2)) = p.2
              rw [hGv]
              change (if (p.2 : E4) ∈ openCone (basePole : E4) α then _ else p.2) = p.2
              simp only [hp, ↓reduceIte])
          contMDiff_toFun := contMDiff_fst.prodMk hcontF
          contMDiff_invFun := contMDiff_fst.prodMk hcontG }
      fst_apply _ := rfl
      snd_apply_zero' u := by
        change (if (u : E4) ∈ openCone (basePole : E4) α then
          invStereo0 (Φ₃ (0, stereo0 (u : E4))) else u) = u
        split_ifs with hu
        · rw [Φ₃.apply_zero, invStereo0_stereo0 (h0_of_cone hu)]
        · rfl }
  D_base.transDiffeomorph rot

theorem capBoostDiffeotopy_eq_self_of_notMem (c : Sphere) {α a₁ b : ℝ}
    (hα_lo : -1 < α) (hα_hi : α < 1) (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hbR : b < Real.sqrt ((1 - α) / (1 + α))) (rate s : ℝ) (t : unitInterval)
    {u : Sphere} (hu : (u : E4) ∉ openCone (c : E4) α) :
    capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s (t, u) = u := by
  let rot := (rotSphereDiffeotopy basePole c).final
  have hnot : (rot.symm u : E4) ∉ openCone (basePole : E4) α := by
    intro hmem
    apply hu
    have huv : rotPath basePole c 1 (rot.symm u : E4) = (u : E4) :=
      (rotSphereDiffeotopy_final basePole c _).symm.trans
        (congrArg Subtype.val (rot.apply_symm_apply u))
    change α * ‖(u : E4)‖ < ⟪(u : E4), (c : E4)⟫
    rw [← huv, ← rotPath_one_pole basePole c, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map]
    exact hmem
  rw [capBoostDiffeotopy, Diffeotopy.transDiffeomorph_apply]
  change rot (baseCapBoostFun α ha₁ hb (rate := rate) s (t, rot.symm u)) = u
  unfold baseCapBoostFun
  simp only [hnot, ↓reduceIte]
  exact rot.apply_symm_apply u

theorem capBoostDiffeotopy_mapsTo_openCone (c : Sphere) {α a₁ b : ℝ}
    (hα_lo : -1 < α) (hα_hi : α < 1) (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hbR : b < Real.sqrt ((1 - α) / (1 + α))) (rate s : ℝ) (t : unitInterval)
    {u : Sphere} (hu : (u : E4) ∈ openCone (c : E4) α) :
    (capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s (t, u) : E4) ∈
      openCone (c : E4) α := by
  by_contra hnot
  have hback : ((capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s).timeSlice t)
      (capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s (t, u)) =
      ((capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s).timeSlice t) u := by
    simpa only [Diffeotopy.timeSlice_apply] using
      capBoostDiffeotopy_eq_self_of_notMem c hα_lo hα_hi ha₁ hb hbR rate s t hnot
  have heq : capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s (t, u) = u :=
    ((capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s).timeSlice t).injective hback
  rw [heq] at hnot
  exact hnot hu

/-- On any point in `openCone c α` whose stereographic trajectory endpoints both lie in
`ball 0 a₁`, `capBoostDiffeotopy` acts as exact `mobiusBoost c (exp (-rate * (s * t)))`. -/
theorem capBoostDiffeotopy_apply_of_endpoints (c : Sphere) {α a₁ b : ℝ}
    (hα_lo : -1 < α) (hα_hi : α < 1) (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hbR : b < Real.sqrt ((1 - α) / (1 + α))) {rate s : ℝ} (hs0 : 0 ≤ s)
    (t : unitInterval) {u : Sphere} (hu_cone : (u : E4) ∈ openCone (c : E4) α)
    (hw0 : ‖stereo0 (((rotSphereDiffeotopy basePole c).final.symm u : Sphere) : E4)‖ < a₁)
    (hw1 : Real.exp (-rate * s) *
      ‖stereo0 (((rotSphereDiffeotopy basePole c).final.symm u : Sphere) : E4)‖ < a₁) :
    (capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate s (t, u) : E4) =
      mobiusBoost (c : E4) (Real.exp (-rate * (s * (t : ℝ)))) (u : E4) := by
  let rot := (rotSphereDiffeotopy basePole c).final
  have hbase_cone : (rot.symm u : E4) ∈ openCone (basePole : E4) α := by
    have huv : rotPath basePole c 1 (rot.symm u : E4) = (u : E4) :=
      (rotSphereDiffeotopy_final basePole c _).symm.trans
        (congrArg Subtype.val (rot.apply_symm_apply u))
    change α * ‖(rot.symm u : E4)‖ < ⟪(rot.symm u : E4), (basePole : E4)⟫
    rw [← LinearIsometryEquiv.norm_map (rotPath basePole c 1),
      ← LinearIsometryEquiv.inner_map_map (rotPath basePole c 1), rotPath_one_pole, huv]
    exact hu_cone
  have h0 : (rot.symm u : E4) 0 ≠ -1 := by
    have h1 : α < ⟪(rot.symm u : E4), (basePole : E4)⟫ := by
      simpa [openCone, norm_eq_of_mem_sphere] using hbase_cone
    have h2 : ⟪(rot.symm u : E4), (basePole : E4)⟫ = (rot.symm u : E4) 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [basePole, dotProduct, Fin.sum_univ_four]
    linarith
  rw [capBoostDiffeotopy, Diffeotopy.transDiffeomorph_apply]
  change (rot (baseCapBoostFun α ha₁ hb (rate := rate) s (t, rot.symm u)) : E4) = _
  unfold baseCapBoostFun
  simp only [hbase_cone, ↓reduceIte]
  have hflow := radialScaleFlow3_apply_of_endpoints (c := rate) ha₁ hb hs0 t hw0 hw1
  change ((radialScaleFlow3 (c := rate) ha₁ hb s).toDiffeomorph
    (t, stereo0 (rot.symm u : E4))).2 = _ at hflow
  rw [rotSphereDiffeotopy_final, hflow,
    ← mobiusBoost_invStereo0 (Real.exp_pos _), invStereo0_stereo0 h0]
  have hmob_rot : ∀ (Q : E4 ≃ₗᵢ[ℝ] E4) (d x : E4) (lam : ℝ),
      Q (mobiusBoost d lam x) = mobiusBoost (Q d) lam (Q x) := fun Q d x lam => by
    simp only [mobiusBoost, mobiusDenom, mobiusNum, map_smul, map_add, map_sub,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
  rw [hmob_rot (rotPath basePole c 1), rotPath_one_pole]
  have huv : rotPath basePole c 1 (rot.symm u : E4) = (u : E4) :=
    (rotSphereDiffeotopy_final basePole c _).symm.trans
      (congrArg Subtype.val (rot.apply_symm_apply u))
  rw [huv]

/-- Evaluating `capBoostDiffeotopy` at time `t` (with `s = 1`) only requires the stereographic
positions at times `0` and `t` to lie inside `ball 0 a₁`. -/
theorem capBoostDiffeotopy_apply_of_time (c : Sphere) {α a₁ b : ℝ}
    (hα_lo : -1 < α) (hα_hi : α < 1) (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hbR : b < Real.sqrt ((1 - α) / (1 + α))) {rate : ℝ}
    (t : unitInterval) {u : Sphere} (hu_cone : (u : E4) ∈ openCone (c : E4) α)
    (hw0 : ‖stereo0 (((rotSphereDiffeotopy basePole c).final.symm u : Sphere) : E4)‖ < a₁)
    (hwt : Real.exp (-rate * (t : ℝ)) *
      ‖stereo0 (((rotSphereDiffeotopy basePole c).final.symm u : Sphere) : E4)‖ < a₁) :
    (capBoostDiffeotopy c hα_lo hα_hi ha₁ hb hbR rate 1 (t, u) : E4) =
      mobiusBoost (c : E4) (Real.exp (-rate * (t : ℝ))) (u : E4) := by
  let rot := (rotSphereDiffeotopy basePole c).final
  have hbase_cone : (rot.symm u : E4) ∈ openCone (basePole : E4) α := by
    have huv : rotPath basePole c 1 (rot.symm u : E4) = (u : E4) :=
      (rotSphereDiffeotopy_final basePole c _).symm.trans
        (congrArg Subtype.val (rot.apply_symm_apply u))
    change α * ‖(rot.symm u : E4)‖ < ⟪(rot.symm u : E4), (basePole : E4)⟫
    rw [← LinearIsometryEquiv.norm_map (rotPath basePole c 1),
      ← LinearIsometryEquiv.inner_map_map (rotPath basePole c 1), rotPath_one_pole, huv]
    exact hu_cone
  have h0 : (rot.symm u : E4) 0 ≠ -1 := by
    have h1 : α < ⟪(rot.symm u : E4), (basePole : E4)⟫ := by
      simpa [openCone, norm_eq_of_mem_sphere] using hbase_cone
    have h2 : ⟪(rot.symm u : E4), (basePole : E4)⟫ = (rot.symm u : E4) 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [basePole, dotProduct, Fin.sum_univ_four]
    linarith
  rw [capBoostDiffeotopy, Diffeotopy.transDiffeomorph_apply]
  change (rot (baseCapBoostFun α ha₁ hb (rate := rate) 1 (t, rot.symm u)) : E4) = _
  unfold baseCapBoostFun
  simp only [hbase_cone, ↓reduceIte]
  have hflow := radialScaleFlow3_apply_of_time (c := rate) ha₁ hb t hw0 hwt
  change ((radialScaleFlow3 (c := rate) ha₁ hb 1).toDiffeomorph
    (t, stereo0 (rot.symm u : E4))).2 = _ at hflow
  rw [rotSphereDiffeotopy_final, hflow,
    ← mobiusBoost_invStereo0 (Real.exp_pos _), invStereo0_stereo0 h0]
  have hmob_rot : ∀ (Q : E4 ≃ₗᵢ[ℝ] E4) (d x : E4) (lam : ℝ),
      Q (mobiusBoost d lam x) = mobiusBoost (Q d) lam (Q x) := fun Q d x lam => by
    simp only [mobiusBoost, mobiusDenom, mobiusNum, map_smul, map_add, map_sub,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
  rw [hmob_rot (rotPath basePole c 1), rotPath_one_pole]
  have huv : rotPath basePole c 1 (rot.symm u : E4) = (u : E4) :=
    (rotSphereDiffeotopy_final basePole c _).symm.trans
      (congrArg Subtype.val (rot.apply_symm_apply u))
  rw [huv]

end CapBoostFlow

/-! ### Section 4: Equatorial permutation cobordism and `S_n` symmetry -/

section PermutationSymmetry

/-- Finite composition of diffeotopies indexed by `Fin n`. -/
def compDiffeotopy {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ∀ {n : ℕ}, (Fin n → Diffeotopy I ∞ M) → Diffeotopy I ∞ M
  | 0, _ => Diffeotopy.refl I ∞ M
  | _ + 1, D => (compDiffeotopy (fun k => D k.castSucc)).trans (D (Fin.last _))

theorem compDiffeotopy_eq_self_of_forall {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ∀ {n : ℕ} (D : Fin n → Diffeotopy I ∞ M) (t : unitInterval) {x : M},
      (∀ i, D i (t, x) = x) → compDiffeotopy D (t, x) = x
  | 0, _, _, _, _ => by rw [compDiffeotopy, Diffeotopy.refl_apply]
  | _ + 1, D, t, x, h => by
      rw [compDiffeotopy, Diffeotopy.trans_apply,
        compDiffeotopy_eq_self_of_forall (fun k => D k.castSucc) t (fun k => h k.castSucc),
        h (Fin.last _)]

theorem compDiffeotopy_apply_of_disjoint {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ∀ {n : ℕ} (D : Fin n → Diffeotopy I ∞ M) (S : Fin n → Set M),
      Pairwise (Disjoint on S) →
      (∀ i t y, y ∉ S i → D i (t, y) = y) →
      (∀ i t y, y ∈ S i → D i (t, y) ∈ S i) →
      ∀ (j : Fin n) (t : unitInterval) {x : M}, x ∈ S j →
        compDiffeotopy D (t, x) = D j (t, x)
  | 0, _, _, _, _, _, j, _, _, _ => j.elim0
  | n + 1, D, S, hdisj, hfix, hmaps, j, t, x, hx => by
      rw [compDiffeotopy, Diffeotopy.trans_apply]
      revert hx
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro hx
        have hprev : compDiffeotopy (fun k : Fin n => D k.castSucc) (t, x) = x :=
          compDiffeotopy_eq_self_of_forall _ t fun k =>
            hfix k.castSucc t x (disjoint_left.mp (hdisj (Fin.castSucc_ne_last k).symm) hx)
        rw [hprev]
      · intro hx
        have hdisj' : Pairwise (Disjoint on fun m : Fin n => S m.castSucc) :=
          fun a b hab => hdisj (Fin.castSucc_injective n |>.ne hab)
        have hih := compDiffeotopy_apply_of_disjoint (fun m : Fin n => D m.castSucc)
          (fun m : Fin n => S m.castSucc) hdisj' (fun m => hfix m.castSucc)
          (fun m => hmaps m.castSucc) k t hx
        rw [hih]
        exact hfix (Fin.last n) t _
          (disjoint_left.mp (hdisj (Fin.castSucc_ne_last k)) (hmaps k.castSucc t x hx))

theorem compDiffeotopy_final_apply_of_disjoint {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (D : Fin n → Diffeotopy I ∞ M) (S : Fin n → Set M)
    (hdisj : Pairwise (Disjoint on S))
    (hfix : ∀ i t y, y ∉ S i → D i (t, y) = y)
    (hmaps : ∀ i t y, y ∈ S i → D i (t, y) ∈ S i)
    (j : Fin n) {x : M} (hx : x ∈ S j) :
    (compDiffeotopy D).final x = (D j).final x := by
  rw [Diffeotopy.final_apply, Diffeotopy.final_apply]
  exact compDiffeotopy_apply_of_disjoint D S hdisj hfix hmaps j 1 hx

theorem compDiffeotopy_final_eq_self_of_forall {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (D : Fin n → Diffeotopy I ∞ M) {x : M} (h : ∀ i t, D i (t, x) = x) :
    (compDiffeotopy D).final x = x := by
  rw [Diffeotopy.final_apply]
  exact compDiffeotopy_eq_self_of_forall D 1 (fun i => h i 1)

theorem mobiusBoost_linearIsometry (Q : E4 ≃ₗᵢ[ℝ] E4) (d x : E4) (lam : ℝ) :
    Q (mobiusBoost d lam x) = mobiusBoost (Q d) lam (Q x) := by
  simp only [mobiusBoost, mobiusDenom, mobiusNum, map_smul, map_add, map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]

theorem sectorShiftDiffeo_linearIsometry (Q : E4 ≃ₗᵢ[ℝ] E4) (c : Sphere) (z : E4) :
    Q (sectorShiftDiffeo c z) =
      sectorShiftDiffeo ⟨Q (c : E4), by
        rw [mem_sphere_zero_iff_norm, Q.norm_map, norm_eq_of_mem_sphere]⟩ (Q z) := by
  simp only [sectorShiftDiffeo_apply, map_add, map_smul, Q.norm_map]

/-- Every point of the `i`-th sector piece (both surface and input ball) has norm at least
`splitTransitionRadius n`. -/
theorem splitSectorPiece_norm_ge {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) :
    (∀ x ∈ (splitSectorPiece hn links i).surface.carrier, splitTransitionRadius n ≤ ‖x‖) ∧
    (∀ x ∈ (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) '' closedBall (0 : E4) 1,
      splitTransitionRadius n ≤ ‖x‖) := by
  let c := equatorCenter n i
  let P := chooseCompressionParams (links i) c (equatorRadius_pos hn)
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  have hδ_lt_half_shift : δ < shiftDist / 2 := by
    have h1 : δ ≤ (1 - equatorAlpha n) / (2 * (1 + equatorAlpha n)) * shiftDist := min_le_right _ _
    have hα0 : 0 < equatorAlpha n := equatorAlpha_pos n
    have h2 : (1 - equatorAlpha n) / (2 * (1 + equatorAlpha n)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h3 : (1 - equatorAlpha n) / (2 * (1 + equatorAlpha n)) * shiftDist <
        (1 / 2) * shiftDist := mul_lt_mul_of_pos_right h2 shiftDist_pos
    linarith
  constructor
  · rintro _ ⟨y, ⟨hyL, -⟩, rfl⟩
    let z := radialCompressDiffeo P.pole c P.lam (r₁ := δ / 2) (r₂ := δ)
      (half_pos hδ) (half_lt_self hδ) y
    have hnz : ‖z‖ = ‖y‖ := norm_radialCompressDiffeo P.pole c P.lam _ _ y
    change δ ≤ ‖sectorShiftDiffeo c z‖
    rcases le_total ‖y‖ δ with hle | hge
    · have hz_le : ‖z‖ ≤ δ := hnz.symm ▸ hle
      rw [sectorShiftDiffeo_of_le c (hz_le.trans hδq)]
      have htri : ‖shiftDist • (c : E4)‖ - ‖z‖ ≤ ‖z + shiftDist • (c : E4)‖ := by
        have h1 := norm_add_le (z + shiftDist • (c : E4)) (-z)
        rw [add_comm z, add_neg_cancel_right, norm_neg, add_comm (shiftDist • (c : E4))] at h1
        linarith
      rw [norm_smul, Real.norm_of_nonneg shiftDist_pos.le, norm_eq_of_mem_sphere c, mul_one] at htri
      linarith
    · have hz_eq : z = capCompressMap P.pole c P.lam y :=
        radialCompressDiffeo_of_ge P.pole c P.lam_pos _ _ hge
      have hz_cone : z ∈ openCone (c : E4) (equatorAlpha n) := by
        have hmin : min (equatorRadius n) 1 = equatorRadius n :=
          min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
        have hmem := P.cone_subset ⟨y, hyL, hz_eq.symm⟩
        simpa only [equatorAlpha, hmin] using hmem
      have hinner_pos : 0 ≤ ⟪z, (c : E4)⟫ :=
        (mul_nonneg (equatorAlpha_pos n).le (norm_nonneg z)).trans (le_of_lt hz_cone)
      rw [sectorShiftDiffeo_apply]
      have hsq : ‖z‖ ^ 2 ≤ ‖z + (radialCutoff ‖z‖ * shiftDist) • (c : E4)‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, norm_eq_of_mem_sphere c, mul_one]
        have ht : 0 ≤ radialCutoff ‖z‖ * shiftDist :=
          mul_nonneg (radialCutoff_nonneg _) shiftDist_pos.le
        nlinarith [sq_nonneg ‖radialCutoff ‖z‖ * shiftDist‖]
      have hge' : ‖z‖ ≤ ‖z + (radialCutoff ‖z‖ * shiftDist) • (c : E4)‖ := by
        nlinarith [norm_nonneg z, norm_nonneg (z + (radialCutoff ‖z‖ * shiftDist) • (c : E4))]
      linarith
  · rintro _ ⟨y, hy, rfl⟩
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    have hny : ‖(δ / 4 : ℝ) • y‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 4)]; nlinarith
    have hval : (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) y =
        (δ / 4 : ℝ) • y + shiftDist • (c : E4) := by
      change sectorShiftDiffeo c (radialCompressDiffeo _ c _ (half_pos hδ) (half_lt_self hδ)
        ((δ / 4 : ℝ) • y)) = _
      rw [radialCompressDiffeo_of_le _ c _ (half_pos hδ) (half_lt_self hδ) hny,
        sectorShiftDiffeo_of_le c (by linarith)]
    rw [hval]
    have htri : ‖shiftDist • (c : E4)‖ - ‖(δ / 4 : ℝ) • y‖ ≤
        ‖(δ / 4 : ℝ) • y + shiftDist • (c : E4)‖ := by
      have h1 := norm_add_le ((δ / 4 : ℝ) • y + shiftDist • (c : E4)) (-((δ / 4 : ℝ) • y))
      rw [add_comm ((δ / 4 : ℝ) • y), add_neg_cancel_right, norm_neg,
        add_comm (shiftDist • (c : E4))] at h1
      linarith
    rw [norm_smul, Real.norm_of_nonneg shiftDist_pos.le, norm_eq_of_mem_sphere c, mul_one] at htri
    linarith

/-- Each sector piece of `splitInnerMulti hn links` lies inside a strictly tighter open circular
cone `openCone (equatorCenter n i) α` with `equatorAlpha n < α < 1`. -/
theorem exists_splitSectorPiece_tight_cone {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (i : Fin n) :
    ∃ α : ℝ, equatorAlpha n < α ∧ α < 1 ∧
      (splitSectorPiece hn links i).surface.carrier ⊆ openCone (equatorCenter n i : E4) α ∧
      (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) '' closedBall (0 : E4) 1 ⊆
        openCone (equatorCenter n i : E4) α := by
  let c := equatorCenter n i
  let hε := equatorRadius_pos hn
  let P := chooseCompressionParams (links i) c hε
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  have hα_pos : 0 < equatorAlpha n := equatorAlpha_pos n
  have hα_lt : equatorAlpha n < 1 := equatorAlpha_lt_one hn
  -- Choose `α' ∈ (equatorAlpha n, 1)` preserving `δ < (1 - α') / (1 + α') * shiftDist`.
  have hα'_ex : ∃ α' : ℝ, equatorAlpha n < α' ∧ α' < 1 ∧
      δ < (1 - α') / (1 + α') * shiftDist := by
    have hlt : δ < (1 - equatorAlpha n) / (1 + equatorAlpha n) * shiftDist :=
      splitTransitionRadius_lt_cone_bound hn
    have hcont : ContinuousAt (fun a : ℝ => (1 - a) / (1 + a) * shiftDist) (equatorAlpha n) :=
      ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id)
        (show (1 : ℝ) + equatorAlpha n ≠ 0 by linarith)).mul continuousAt_const
    obtain ⟨η, hη, hηsub⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto
      (((1 - equatorAlpha n) / (1 + equatorAlpha n) * shiftDist - δ) / 2) (by linarith)
    let α' : ℝ := equatorAlpha n + min (η / 2) ((1 - equatorAlpha n) / 2)
    have hα'_gt : equatorAlpha n < α' := by
      dsimp only [α']; linarith [lt_min (half_pos hη) (half_pos (sub_pos.mpr hα_lt))]
    have hα'_lt : α' < 1 := by
      dsimp only [α']; linarith [min_le_right (η / 2) ((1 - equatorAlpha n) / 2)]
    have hdist : dist α' (equatorAlpha n) < η := by
      rw [Real.dist_eq, show α' - equatorAlpha n = min (η / 2) ((1 - equatorAlpha n) / 2) by
        dsimp only [α']; ring,
        abs_of_pos (lt_min (half_pos hη) (half_pos (sub_pos.mpr hα_lt)))]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)
    have hclose := hηsub hdist
    rw [Real.dist_eq] at hclose
    have hge := (abs_lt.mp hclose).1
    exact ⟨α', hα'_gt, hα'_lt, by linarith⟩
  obtain ⟨α', hα'_gt, hα'_lt, hδ_lt'⟩ := hα'_ex
  -- Choose `α'' ∈ (equatorAlpha n, 1)` so `compressLink (links i) c hε` lies in `openCone c α''`.
  let Lc := compressLink (links i) c hε
  have hα''_ex : ∃ α'' : ℝ, equatorAlpha n < α'' ∧ α'' < 1 ∧
      Lc.cone ⊆ openCone (c : E4) α'' := by
    let K : Set E4 := Movie.linkSupport Lc
    have hKcomp : IsCompact K := Movie.isCompact_linkSupport Lc
    by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun u : E4 => ⟪u, (c : E4)⟫) K :=
        (continuous_id.inner continuous_const).continuousOn
      obtain ⟨u₀, hu₀, hmin⟩ := hKcomp.exists_isMinOn hKne hcont
      have hmin_gt : equatorAlpha n < ⟪u₀, (c : E4)⟫ := by
        have hmin_eq : min (equatorRadius n) 1 = equatorRadius n :=
          min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
        have hmem := compressLink_cone_subset_openCone (links i) c hε hu₀.1
        rw [hmin_eq] at hmem
        change (1 - equatorRadius n ^ 2 / 2) * ‖u₀‖ < ⟪u₀, (c : E4)⟫ at hmem
        rw [mem_sphere_zero_iff_norm.mp hu₀.2, mul_one] at hmem
        exact hmem
      have hle1 : ⟪u₀, (c : E4)⟫ ≤ 1 := by
        calc ⟪u₀, (c : E4)⟫ ≤ |⟪u₀, (c : E4)⟫| := le_abs_self _
          _ ≤ ‖u₀‖ * ‖(c : E4)‖ := abs_real_inner_le_norm u₀ (c : E4)
          _ = 1 := by rw [mem_sphere_zero_iff_norm.mp hu₀.2, norm_eq_of_mem_sphere c, mul_one]
      let α'' : ℝ := (equatorAlpha n + ⟪u₀, (c : E4)⟫) / 2
      refine ⟨α'', by dsimp only [α'']; linarith, by dsimp only [α'']; linarith, fun z hz => ?_⟩
      have hz0 : z ≠ 0 := fun h => Lc.zero_notMem (h ▸ hz)
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have huK : ‖z‖⁻¹ • z ∈ K :=
        ⟨(Lc.smul_mem_cone _ (inv_pos.mpr hnz) z).mpr hz,
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz.ne'])⟩
      have hge := hmin huK
      change ⟪u₀, (c : E4)⟫ ≤ ⟪‖z‖⁻¹ • z, (c : E4)⟫ at hge
      rw [inner_smul_left, RCLike.conj_to_real] at hge
      have hgt : α'' < ‖z‖⁻¹ * ⟪z, (c : E4)⟫ := by dsimp only [α'']; linarith
      change α'' * ‖z‖ < ⟪z, (c : E4)⟫
      have hmul := mul_lt_mul_of_pos_left hgt hnz
      rwa [← mul_assoc, mul_inv_cancel₀ hnz.ne', one_mul, mul_comm] at hmul
    · rw [not_nonempty_iff_eq_empty] at hKne
      refine ⟨(equatorAlpha n + 1) / 2, by linarith, by linarith, fun z hz => ?_⟩
      have hz0 : z ≠ 0 := fun h => Lc.zero_notMem (h ▸ hz)
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have huK : ‖z‖⁻¹ • z ∈ K :=
        ⟨(Lc.smul_mem_cone _ (inv_pos.mpr hnz) z).mpr hz,
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz.ne'])⟩
      rw [hKne] at huK
      exact huK.elim
  obtain ⟨α'', hα''_gt, hα''_lt, hLc_sub⟩ := hα''_ex
  let α : ℝ := min α' α''
  have hα_gt : equatorAlpha n < α := lt_min hα'_gt hα''_gt
  have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) hα'_lt
  have hα_pos' : 0 < α := hα_pos.trans hα_gt
  have hδ_lt_α : δ < (1 - α) / (1 + α) * shiftDist := by
    have hle : α ≤ α' := min_le_left _ _
    have hmono : (1 - α') / (1 + α') ≤ (1 - α) / (1 + α) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact hδ_lt'.trans_le (mul_le_mul_of_nonneg_right hmono shiftDist_pos.le)
  refine ⟨α, hα_gt, hα_lt1, ?_, ?_⟩
  · rintro _ ⟨y, ⟨hyL, -⟩, rfl⟩
    let z := radialCompressDiffeo P.pole c P.lam (r₁ := δ / 2) (r₂ := δ)
      (half_pos hδ) (half_lt_self hδ) y
    have hnz : ‖z‖ = ‖y‖ := norm_radialCompressDiffeo P.pole c P.lam _ _ y
    change sectorShiftDiffeo c z ∈ openCone (c : E4) α
    rcases le_total ‖y‖ δ with hle | hge
    · have hz_le : ‖z‖ ≤ δ := hnz.symm ▸ hle
      rw [sectorShiftDiffeo_of_le c (hz_le.trans hδq)]
      exact add_smul_mem_openCone_of_norm_lt (norm_eq_of_mem_sphere c)
        hα_pos' hα_lt1 shiftDist_pos (hz_le.trans_lt hδ_lt_α)
    · have hz_eq : z = capCompressMap P.pole c P.lam y :=
        radialCompressDiffeo_of_ge P.pole c P.lam_pos _ _ hge
      have hz_cone'' : z ∈ openCone (c : E4) α'' := hLc_sub ⟨y, hyL, hz_eq.symm⟩
      have hz_cone : z ∈ openCone (c : E4) α :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right α' α'') (norm_nonneg z)) hz_cone''
      rw [sectorShiftDiffeo_apply]
      exact add_smul_mem_openCone (norm_eq_of_mem_sphere c) hα_pos'.le hα_lt1.le hz_cone
        (mul_nonneg (radialCutoff_nonneg _) shiftDist_pos.le)
  · rintro _ ⟨y, hy, rfl⟩
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    have hny : ‖(δ / 4 : ℝ) • y‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 4)]; nlinarith
    have hval : (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) y =
        (δ / 4 : ℝ) • y + shiftDist • (c : E4) := by
      change sectorShiftDiffeo c (radialCompressDiffeo _ c _ (half_pos hδ) (half_lt_self hδ)
        ((δ / 4 : ℝ) • y)) = _
      rw [radialCompressDiffeo_of_le _ c _ (half_pos hδ) (half_lt_self hδ) hny,
        sectorShiftDiffeo_of_le c (by linarith)]
    rw [hval]
    exact add_smul_mem_openCone_of_norm_lt (norm_eq_of_mem_sphere c) hα_pos' hα_lt1 shiftDist_pos
      (lt_of_le_of_lt (by linarith) hδ_lt_α)

/-- Stereographic coordinates around `c` turn `mobiusBoost c lam` into linear scaling by `lam`. -/
theorem stereo0_rot_mobiusBoost (c : Sphere) {lam : ℝ} (hlam : 0 < lam) (u : Sphere)
    (hu : (u : E4) ≠ -(c : E4)) :
    let rot := (rotSphereDiffeotopy basePole c).final
    let mu : Sphere := ⟨mobiusBoost (c : E4) lam (u : E4), by
      rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere c) hlam,
        norm_eq_of_mem_sphere]⟩
    stereo0 ((rot.symm mu : Sphere) : E4) = lam • stereo0 ((rot.symm u : Sphere) : E4) := by
  intro rot mu
  have hrot_symm : ∀ v : Sphere, ((rot.symm v : Sphere) : E4) =
      (rotPath basePole c 1).symm (v : E4) := fun v => by
    apply (rotPath basePole c 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (rotSphereDiffeotopy_final basePole c (rot.symm v)).symm.trans
      (congrArg Subtype.val (rot.apply_symm_apply v))
  have hne0 : ((rot.symm u : Sphere) : E4) 0 ≠ -1 := by
    intro h0
    have hnorm : ‖((rot.symm u : Sphere) : E4)‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h0] at hnorm
    have h1 : ((rot.symm u : Sphere) : E4) 1 = 0 := by
      nlinarith [sq_nonneg (((rot.symm u : Sphere) : E4) 1),
        sq_nonneg (((rot.symm u : Sphere) : E4) 2), sq_nonneg (((rot.symm u : Sphere) : E4) 3)]
    have h2 : ((rot.symm u : Sphere) : E4) 2 = 0 := by
      nlinarith [sq_nonneg (((rot.symm u : Sphere) : E4) 1),
        sq_nonneg (((rot.symm u : Sphere) : E4) 2), sq_nonneg (((rot.symm u : Sphere) : E4) 3)]
    have h3 : ((rot.symm u : Sphere) : E4) 3 = 0 := by
      nlinarith [sq_nonneg (((rot.symm u : Sphere) : E4) 1),
        sq_nonneg (((rot.symm u : Sphere) : E4) 2), sq_nonneg (((rot.symm u : Sphere) : E4) 3)]
    have heq_neg : ((rot.symm u : Sphere) : E4) = -(basePole : E4) := by
      ext k; fin_cases k <;> simp [basePole, h0, h1, h2, h3]
    apply hu
    have hru := (rotSphereDiffeotopy_final basePole c (rot.symm u)).symm.trans
      (congrArg Subtype.val (rot.apply_symm_apply u))
    rw [← hru, heq_neg, map_neg, rotPath_one_pole]
  rw [hrot_symm mu, show (mu : E4) = mobiusBoost (c : E4) lam (u : E4) from rfl,
    mobiusBoost_linearIsometry (rotPath basePole c 1).symm]
  have hrc : (rotPath basePole c 1).symm (c : E4) = (basePole : E4) := by
    apply (rotPath basePole c 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply, rotPath_one_pole]
  rw [hrc, ← hrot_symm u, ← invStereo0_stereo0 hne0,
    mobiusBoost_invStereo0 hlam, stereo0_invStereo0, stereo0_invStereo0]

/-- Choose stereographic boost radii `(a₁, b)` and nested open/compact neighborhoods `W_S ⊆ K_S`
of `linkSupport L` on `S³` such that for all `u ∈ K_S`, both `lam₁` and `lam₂` keep
`capCompressMap p c · u` strictly inside the linear-scaling zone `ball 0 a₁`. -/
theorem exists_capBoostRadii (L : FramedLink) (p c : Sphere) (hp : (p : E4) ∉ Movie.linkSupport L)
    {lam₁ lam₂ α : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα_lo : -1 < α) (hα_hi : α < 1)
    (hsub₁ : (pushLink L p c hlam₁).cone ⊆ openCone (c : E4) α)
    (hsub₂ : (pushLink L p c hlam₂).cone ⊆ openCone (c : E4) α) :
    ∃ (a₁ b : ℝ) (W_S K_S : Set Sphere),
      0 < a₁ ∧ a₁ < b ∧ b < Real.sqrt ((1 - α) / (1 + α)) ∧
      IsOpen W_S ∧ IsCompact K_S ∧
      (Subtype.val ⁻¹' Movie.linkSupport L : Set Sphere) ⊆ W_S ∧ W_S ⊆ K_S ∧
      ∀ u ∈ K_S,
        rotPath p (-c) 1 (u : E4) ≠ -(c : E4) ∧
        max lam₁ lam₂ * ‖stereo0 (((rotSphereDiffeotopy basePole c).final.symm
          ⟨rotPath p (-c) 1 (u : E4), by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
              norm_eq_of_mem_sphere]⟩ : Sphere) : E4)‖ < a₁ := by
  let R : ℝ := Real.sqrt ((1 - α) / (1 + α))
  have hRpos : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  let rot := (rotSphereDiffeotopy basePole c).final
  let Rp := (rotSphereDiffeotopy p (-c)).final
  have hRp_val : ∀ u : Sphere, (Rp u : E4) = rotPath p (-c) 1 (u : E4) :=
    rotSphereDiffeotopy_final p (-c)
  have hrot_val : ∀ u : Sphere, (rot u : E4) = rotPath basePole c 1 (u : E4) :=
    rotSphereDiffeotopy_final basePole c
  let K_L : Set Sphere := Subtype.val ⁻¹' Movie.linkSupport L
  have hK_L_comp : IsCompact K_L := by
    have hclosed : IsClosed K_L := L.isClosed.preimage continuous_subtypeVal
    exact isCompact_univ.of_isClosed_subset hclosed (subset_univ _)
  let g : Sphere → ℝ := fun u =>
    max lam₁ lam₂ * ‖stereo0 ((rot.symm (Rp u) : Sphere) : E4)‖
  have hne_c : ∀ u ∈ K_L, (Rp u : E4) ≠ -(c : E4) := fun u hu h => by
    rw [hRp_val] at h
    have hup : (u : E4) = (p : E4) :=
      (rotPath p (-c) 1).injective (h.trans (rotPath_one_pole p (-c)).symm)
    exact hp (hup ▸ hu)
  have hne_neg1 : ∀ u ∈ K_L, ((rot.symm (Rp u) : Sphere) : E4) 0 ≠ -1 := fun u hu h0 => by
    have hnorm : ‖((rot.symm (Rp u) : Sphere) : E4)‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h0] at hnorm
    have h1 : ((rot.symm (Rp u) : Sphere) : E4) 1 = 0 := by
      nlinarith [sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 1),
        sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 2),
        sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 3)]
    have h2 : ((rot.symm (Rp u) : Sphere) : E4) 2 = 0 := by
      nlinarith [sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 1),
        sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 2),
        sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 3)]
    have h3 : ((rot.symm (Rp u) : Sphere) : E4) 3 = 0 := by
      nlinarith [sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 1),
        sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 2),
        sq_nonneg (((rot.symm (Rp u) : Sphere) : E4) 3)]
    have heq : ((rot.symm (Rp u) : Sphere) : E4) = -(basePole : E4) := by
      ext k; fin_cases k <;> simp [basePole, h0, h1, h2, h3]
    apply hne_c u hu
    have hru := (hrot_val (rot.symm (Rp u))).symm.trans
      (congrArg Subtype.val (rot.apply_symm_apply (Rp u)))
    rw [← hru, heq, map_neg, rotPath_one_pole]
  have hg_lt : ∀ u ∈ K_L, g u < R := fun u hu => by
    have hlt_lam : ∀ {lam : ℝ} (hlam : 0 < lam),
        (pushLink L p c hlam).cone ⊆ openCone (c : E4) α →
        lam * ‖stereo0 ((rot.symm (Rp u) : Sphere) : E4)‖ < R := fun {lam} hlam hsub => by
      let mu : Sphere := ⟨mobiusBoost (c : E4) lam (Rp u : E4), by
        rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere c) hlam,
          norm_eq_of_mem_sphere]⟩
      have hmu_cone : (mu : E4) ∈ openCone (c : E4) α := by
        apply hsub
        exact ⟨(u : E4), hu.1, by simp [mu, capCompressMap, hRp_val]⟩
      have hrot_cone : ((rot.symm mu : Sphere) : E4) ∈ openCone (basePole : E4) α := by
        have hru := (hrot_val (rot.symm mu)).symm.trans
          (congrArg Subtype.val (rot.apply_symm_apply mu))
        change α * ‖((rot.symm mu : Sphere) : E4)‖ <
          ⟪((rot.symm mu : Sphere) : E4), (basePole : E4)⟫
        rw [← (rotPath basePole c 1).norm_map, ← (rotPath basePole c 1).inner_map_map,
          rotPath_one_pole, hru]
        exact hmu_cone
      have hst := stereo0_rot_mobiusBoost c hlam (Rp u) (hne_c u hu)
      have hmu_ne : ((rot.symm mu : Sphere) : E4) 0 ≠ -1 := by
        have h1 : α < ⟪((rot.symm mu : Sphere) : E4), (basePole : E4)⟫ := by
          simpa [openCone, norm_eq_of_mem_sphere] using hrot_cone
        have h2 : ⟪((rot.symm mu : Sphere) : E4), (basePole : E4)⟫ =
            ((rot.symm mu : Sphere) : E4) 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [basePole, dotProduct, Fin.sum_univ_four]
        linarith
      have hlt_R : ‖stereo0 ((rot.symm mu : Sphere) : E4)‖ < R := by
        rw [← invStereo0_stereo0 hmu_ne] at hrot_cone
        exact (invStereo0_mem_openCone hα_lo hα_hi _).mp hrot_cone
      rw [hst, norm_smul, Real.norm_of_nonneg hlam.le] at hlt_R
      exact hlt_R
    have h1 := hlt_lam hlam₁ hsub₁
    have h2 := hlt_lam hlam₂ hsub₂
    dsimp only [g]
    rcases le_total lam₁ lam₂ with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ M < R ∧ ∀ u ∈ K_L, g u ≤ M := by
    by_cases hne : K_L.Nonempty
    · have hcont : ContinuousOn g K_L := fun u hu => by
        have h0 : 1 + ((rot.symm (Rp u) : Sphere) : E4) 0 ≠ 0 :=
          fun h => hne_neg1 u hu (by linarith)
        have hst : ContinuousAt (fun v : Sphere => stereo0 ((rot.symm (Rp v) : Sphere) : E4)) u :=
          ContinuousAt.comp (f := fun v : Sphere => ((rot.symm (Rp v) : Sphere) : E4))
            (g := stereo0) (contDiffAt_stereo0 h0).continuousAt
            (continuous_subtypeVal.comp (rot.symm.continuous.comp Rp.continuous)).continuousAt
        exact (continuousAt_const.mul hst.norm).continuousWithinAt
      obtain ⟨u₀, hu₀, hmax⟩ := hK_L_comp.exists_isMaxOn hne hcont
      exact ⟨g u₀, mul_nonneg (le_max_of_le_left hlam₁.le) (norm_nonneg _), hg_lt u₀ hu₀,
        fun u hu => hmax hu⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, hRpos, fun u hu => (hne ▸ hu).elim⟩
  obtain ⟨M, hM0, hMR, hMbound⟩ := hM_ex
  let a₁ : ℝ := (M + R) / 2
  let b : ℝ := (a₁ + R) / 2
  let M' : ℝ := (M + a₁) / 2
  have hmax_pos : 0 < max lam₁ lam₂ := lt_max_of_lt_left hlam₁
  let r' : ℝ := M' / max lam₁ lam₂
  let ψ : EuclideanSpace ℝ (Fin 3) → Sphere := fun w => Rp.symm (rot (invStereo0 w))
  have hψ_cont : Continuous ψ :=
    Rp.symm.continuous.comp (rot.continuous.comp contMDiff_invStereo0.continuous)
  have hψ_open : IsOpenMap ψ :=
    Rp.symm.toHomeomorph.isOpenMap.comp
      (rot.toHomeomorph.isOpenMap.comp isLocalDiffeomorph_invStereo0.isLocalHomeomorph.isOpenMap)
  let W_S : Set Sphere := ψ '' ball (0 : EuclideanSpace ℝ (Fin 3)) r'
  let K_S : Set Sphere := ψ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) r'
  refine ⟨a₁, b, W_S, K_S, by dsimp only [a₁]; linarith, by dsimp only [a₁, b]; linarith,
    by dsimp only [a₁, b]; linarith,
    hψ_open _ isOpen_ball, (isCompact_closedBall _ _).image hψ_cont, ?_,
    image_mono ball_subset_closedBall, ?_⟩
  · intro u hu
    refine ⟨stereo0 ((rot.symm (Rp u) : Sphere) : E4), ?_, ?_⟩
    · rw [mem_ball_zero_iff, lt_div_iff₀' hmax_pos]
      have hgu : g u ≤ M := hMbound u hu
      dsimp only [g, M', a₁] at hgu ⊢
      linarith
    · dsimp only [ψ]
      rw [invStereo0_stereo0 (hne_neg1 u hu), rot.apply_symm_apply, Rp.symm_apply_apply]
  · rintro _ ⟨w, hw, rfl⟩
    have hRp_eq : Rp (ψ w) = rot (invStereo0 w) := Rp.apply_symm_apply _
    have hRp_val' : rotPath p (-c) 1 (ψ w : E4) = (rot (invStereo0 w) : E4) := by
      rw [← hRp_val, hRp_eq]
    constructor
    · rw [hRp_val', hrot_val]
      intro heq
      have h1 : (invStereo0 w : E4) = -(basePole : E4) := by
        apply (rotPath basePole c 1).injective
        rw [heq, map_neg, rotPath_one_pole]
      have h0 := congrArg (fun v : E4 => v 0) h1
      have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
      have hnum : (invStereo0 w : E4) 0 = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
        simp [invStereo0, invStereoVec]
      have hbp : (-(basePole : E4)) 0 = -1 := by simp [basePole]
      rw [hnum, hbp, div_eq_iff hden.ne'] at h0
      linarith
    · have hsub_eq : (⟨rotPath p (-c) 1 (ψ w : E4), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            norm_eq_of_mem_sphere]⟩ : Sphere) = rot (invStereo0 w) :=
        Subtype.ext hRp_val'
      rw [hsub_eq, rot.symm_apply_apply, stereo0_invStereo0]
      have hwr : ‖w‖ ≤ r' := mem_closedBall_zero_iff.mp hw
      have hmul : max lam₁ lam₂ * ‖w‖ ≤ M' := by
        calc max lam₁ lam₂ * ‖w‖ ≤ max lam₁ lam₂ * r' :=
              mul_le_mul_of_nonneg_left hwr hmax_pos.le
          _ = M' := mul_div_cancel₀ M' hmax_pos.ne'
      dsimp only [M', a₁] at hmul ⊢
      linarith

/-- Chosen tight cone angle for `splitSectorPiece hn links i`. -/
def splitSectorTightAlpha {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) : ℝ :=
  (exists_splitSectorPiece_tight_cone hn links i).choose

theorem splitSectorTightAlpha_spec {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) :
    equatorAlpha n < splitSectorTightAlpha hn links i ∧
    splitSectorTightAlpha hn links i < 1 ∧
    (splitSectorPiece hn links i).surface.carrier ⊆
      openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) ∧
    (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) '' closedBall (0 : E4) 1 ⊆
      openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) :=
  (exists_splitSectorPiece_tight_cone hn links i).choose_spec

/-- Linear isometry in `SO(4)` rotating the `i`-th equatorial cap to the `e⁻¹ i`-th equatorial cap
while aligning the pole-avoidance rotations `rotPath p (-c_i) 1` and `rotPath p (-c_j) 1`. -/
def splitPermRotIsometry {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (i : Fin n) : E4 ≃ₗᵢ[ℝ] E4 :=
  let p := (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).pole
  (rotPath p (-(equatorCenter n i)) 1).symm.trans (rotPath p (-(equatorCenter n (e.symm i))) 1)

theorem splitPermRotIsometry_center {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    splitPermRotIsometry hn links e i (equatorCenter n i : E4) =
      (equatorCenter n (e.symm i) : E4) := by
  let p := (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).pole
  have h1 : (rotPath p (-(equatorCenter n i)) 1).symm (-(equatorCenter n i : E4)) = (p : E4) := by
    apply (rotPath p (-(equatorCenter n i)) 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (rotPath_one_pole p (-(equatorCenter n i))).symm
  have hneg : splitPermRotIsometry hn links e i (-(equatorCenter n i : E4)) =
      -(equatorCenter n (e.symm i) : E4) := by
    change rotPath p (-(equatorCenter n (e.symm i))) 1
      ((rotPath p (-(equatorCenter n i)) 1).symm (-(equatorCenter n i : E4))) = _
    rw [h1]
    exact rotPath_one_pole p (-(equatorCenter n (e.symm i)))
  have := congrArg Neg.neg hneg
  simpa only [map_neg, neg_neg] using this

/-- Sphere diffeomorphism induced by `splitPermRotIsometry`. -/
def splitPermRotSphereDiffeo {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (i : Fin n) : Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere :=
  let p := (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).pole
  (rotSphereDiffeotopy p (-(equatorCenter n i))).final.symm.trans
    (rotSphereDiffeotopy p (-(equatorCenter n (e.symm i)))).final

theorem splitPermRotSphereDiffeo_apply {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (i : Fin n) (u : Sphere) :
    (splitPermRotSphereDiffeo hn links e i u : E4) =
      splitPermRotIsometry hn links e i (u : E4) := by
  let p := (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).pole
  let R₁ := (rotSphereDiffeotopy p (-(equatorCenter n i))).final
  have hR₁_symm : (R₁.symm u : E4) = (rotPath p (-(equatorCenter n i)) 1).symm (u : E4) := by
    apply (rotPath p (-(equatorCenter n i)) 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (rotSphereDiffeotopy_final p (-(equatorCenter n i)) (R₁.symm u)).symm.trans
      (congrArg Subtype.val (R₁.apply_symm_apply u))
  change ((rotSphereDiffeotopy p (-(equatorCenter n (e.symm i)))).final (R₁.symm u) : E4) = _
  rw [rotSphereDiffeotopy_final, hR₁_symm]
  rfl

/-- Existence of a smooth diffeotopy of `S³` agreeing with `splitPermRotSphereDiffeo hn links e i`
on the tight open cap `openCone (equatorCenter n i) (splitSectorTightAlpha hn links i) ∩ S³`. -/
theorem exists_splitPermRotDiffeotopy {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ Sphere, ∀ (i : Fin n) (u : Sphere),
      (u : E4) ∈ openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) →
      Φ.final u = splitPermRotSphereDiffeo hn links e i u := by
  have hα_lo : -1 < equatorAlpha n := by linarith [equatorAlpha_pos n]
  have hα_hi : equatorAlpha n < 1 := equatorAlpha_lt_one hn
  let f : Fin n → SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
    fun i => capEmb (equatorCenter n i) (equatorAlpha n)
  let g : Fin n → SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
    fun i => (f i).transDiffeomorph (splitPermRotSphereDiffeo hn links e i)
  have hfd : Pairwise (Disjoint on fun i => range (f i)) := by
    intro i j hij
    rw [Function.onFun, disjoint_left]
    intro u hui huj
    have hi : (u : E4) ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) :=
      (range_capEmb (equatorCenter n i) hα_lo hα_hi).subset hui
    have hj : (u : E4) ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) :=
      (range_capEmb (equatorCenter n j) hα_lo hα_hi).subset huj
    exact disjoint_left.mp (pairwise_disjoint_equatorCone hn hij) hi hj
  have hgd : Pairwise (Disjoint on fun i => range (g i)) := by
    intro i j hij
    rw [Function.onFun, disjoint_left]
    rintro u ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    have hcone_map : ∀ k w,
        ((g k w : Sphere) : E4) ∈ openCone (equatorCenter n (e.symm k) : E4) (equatorAlpha n) :=
      fun k w => by
        have hfk : (f k w : E4) ∈ openCone (equatorCenter n k : E4) (equatorAlpha n) :=
          (range_capEmb (equatorCenter n k) hα_lo hα_hi).subset (mem_range_self w)
        have hgk : (g k w : E4) = splitPermRotIsometry hn links e k (f k w : E4) := by
          dsimp only [g]
          rw [SmoothEmbedding.coe_transDiffeomorph, Function.comp_apply]
          exact splitPermRotSphereDiffeo_apply hn links e k (f k w)
        change equatorAlpha n * ‖(g k w : E4)‖ <
          ⟪(g k w : E4), (equatorCenter n (e.symm k) : E4)⟫
        rw [hgk, ← splitPermRotIsometry_center hn links e k,
          LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
        exact hfk
    have hi := hw₁ ▸ hcone_map i w₁
    have hj := hw₂ ▸ hcone_map j w₂
    exact disjoint_left.mp (pairwise_disjoint_equatorCone hn (e.symm.injective.ne hij)) hi hj
  have hfo : ∀ i, baseCapOrientation.IsOrientationPreservingAt sphereOrientation3 (f i) 0 :=
    fun i => isOrientationPreservingAt_capEmb (equatorCenter n i) (equatorAlpha n) 0
  have hgo : ∀ i, baseCapOrientation.IsOrientationPreservingAt sphereOrientation3 (g i) 0 := by
    intro i
    rw [SmoothEmbedding.coe_transDiffeomorph]
    let p := (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).pole
    have hop₁ : sphereOrientation3.IsOrientationPreservingAt sphereOrientation3
        (rotSphereDiffeotopy p (-(equatorCenter n i))).final.symm (f i 0) := by
      rw [← Diffeotopy.final_symm]
      exact (rotSphereDiffeotopy p (-(equatorCenter n i))).symm.isOrientationPreservingAt_final
        (by simp) sphereOrientation3 (f i 0)
    have hop₂ : sphereOrientation3.IsOrientationPreservingAt sphereOrientation3
        (rotSphereDiffeotopy p (-(equatorCenter n (e.symm i)))).final
        ((rotSphereDiffeotopy p (-(equatorCenter n i))).final.symm (f i 0)) :=
      (rotSphereDiffeotopy p (-(equatorCenter n (e.symm i)))).isOrientationPreservingAt_final
        (by simp) sphereOrientation3 _
    exact (hop₂.comp hop₁).comp (hfo i)
  -- Find one compact closed ball `closedBall 0 R_max` in `E3` whose image under each `f i`
  -- covers `openCone (equatorCenter n i) (splitSectorTightAlpha hn links i) ∩ Sphere`.
  have hrad : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ ∀ u : Sphere,
      (u : E4) ∈ openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) →
      u ∈ f i '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro i
    let α_i := splitSectorTightAlpha hn links i
    have hαi := splitSectorTightAlpha_spec hn links i
    let K_i : Set Sphere :=
      {u : Sphere | α_i ≤ ⟪(u : E4), (equatorCenter n i : E4)⟫}
    have hKi_comp : IsCompact K_i :=
      isCompact_univ.of_isClosed_subset
        (isClosed_le continuous_const ((continuous_subtypeVal).inner continuous_const))
        (subset_univ _)
    have hKi_sub : K_i ⊆ range (f i) := by
      intro u hu
      dsimp only [f]
      rw [range_capEmb (equatorCenter n i) hα_lo hα_hi]
      change equatorAlpha n * ‖(u : E4)‖ < ⟪(u : E4), (equatorCenter n i : E4)⟫
      rw [norm_eq_of_mem_sphere, mul_one]
      exact lt_of_lt_of_le hαi.1 hu
    have hf_openEmb : Topology.IsOpenEmbedding (f i) :=
      ((f i).isLocalDiffeomorph rfl (by simp)).isLocalHomeomorph.isOpenEmbedding_of_injective
        (f i).isSmoothEmbedding.isEmbedding.injective
    have hpre_comp : IsCompact (f i ⁻¹' K_i) :=
      hf_openEmb.isCompact_preimage_iff hKi_sub |>.mpr hKi_comp
    obtain ⟨r, hr⟩ := hpre_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    refine ⟨max r 1, lt_max_of_lt_right one_pos, fun u hu => ?_⟩
    have huK : u ∈ K_i := by
      have h1 : α_i < ⟪(u : E4), (equatorCenter n i : E4)⟫ := by
        simpa [openCone, norm_eq_of_mem_sphere] using hu
      exact h1.le
    obtain ⟨w, hw⟩ := hKi_sub huK
    exact ⟨w, closedBall_subset_closedBall (le_max_left r 1) (hr (by rwa [mem_preimage, hw])), hw⟩
  choose r hr_pos hr_cov using hrad
  let R_max : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ r
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hconn : IsPreconnected (univ : Set Sphere) := isPreconnected_univ
  obtain ⟨Φ, -, -, -, -, hΦ⟩ :=
    SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint hdim isOpen_univ hconn
      f g hfd hgd (fun _ => subset_univ _) (fun _ => subset_univ _)
      baseCapOrientation sphereOrientation3 hfo hgo
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R_max)
  refine ⟨Φ, fun i u hu => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hr_cov i u hu
  have hw_max : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R_max :=
    closedBall_subset_closedBall
      (Finset.le_sup' (f := r) (Finset.mem_univ i)) hw
  simpa only [g, SmoothEmbedding.transDiffeomorph_apply, Function.comp_apply] using hΦ i hw_max

/-- Rotation-stage sphere diffeotopy for equatorial permutation symmetry (`n ≥ 2`). -/
def splitPermRotDiffeotopy {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) : Diffeotopy (𝓡 3) ∞ Sphere :=
  (exists_splitPermRotDiffeotopy hn links e).choose

theorem splitPermRotDiffeotopy_final_eq {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (i : Fin n) (u : Sphere)
    (hu : (u : E4) ∈ openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i)) :
    (splitPermRotDiffeotopy hn links e).final u = splitPermRotSphereDiffeo hn links e i u :=
  (exists_splitPermRotDiffeotopy hn links e).choose_spec i u hu

/-- Per-sector Möbius boost diffeotopy adjusting the compression parameter of `links (e j)` at
`equatorCenter n j` from its source parameter (at `equatorCenter n (e j)`) to its target parameter
(at `equatorCenter n j`). -/
def splitPermSectorBoost {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) : Diffeotopy (𝓡 3) ∞ Sphere :=
  let c_src := equatorCenter n (e j)
  let c_dst := equatorCenter n j
  let hε := equatorRadius_pos hn
  let P_src := chooseCompressionParams (links (e j)) c_src hε
  let P_dst := chooseCompressionParams (links (e j)) c_dst hε
  have hmin : min (equatorRadius n) 1 = equatorRadius n :=
    min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
  have hsub₁ : (pushLink (links (e j)) P_dst.pole c_dst P_src.lam_pos).cone ⊆
      openCone (c_dst : E4) (equatorAlpha n) := by
    rintro _ ⟨z, hz, rfl⟩
    let Q := splitPermRotIsometry hn links e (e j)
    have hpole : P_src.pole = P_dst.pole := rfl
    have hQ_c : Q (c_src : E4) = (c_dst : E4) := by
      simpa only [Equiv.symm_apply_apply] using splitPermRotIsometry_center hn links e (e j)
    have hQ_rot : Q (rotPath P_src.pole (-c_src) 1 z) = rotPath P_dst.pole (-c_dst) 1 z := by
      change rotPath P_src.pole (-(equatorCenter n (e.symm (e j)))) 1
        ((rotPath P_src.pole (-c_src) 1).symm (rotPath P_src.pole (-c_src) 1 z)) = _
      rw [LinearIsometryEquiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    have hQ_map : Q (capCompressMap P_src.pole c_src P_src.lam z) =
        capCompressMap P_dst.pole c_dst P_src.lam z := by
      rw [capCompressMap, capCompressMap, mobiusBoost_linearIsometry, hQ_c, hQ_rot]
    have hmem_src : capCompressMap P_src.pole c_src P_src.lam z ∈
        openCone (c_src : E4) (equatorAlpha n) := by
      simpa only [equatorAlpha, hmin] using P_src.cone_subset ⟨z, hz, rfl⟩
    change equatorAlpha n * ‖capCompressMap P_dst.pole c_dst P_src.lam z‖ <
      ⟪capCompressMap P_dst.pole c_dst P_src.lam z, (c_dst : E4)⟫
    rw [← hQ_map, ← hQ_c, Q.norm_map, Q.inner_map_map]
    exact hmem_src
  have hsub₂ : (pushLink (links (e j)) P_dst.pole c_dst P_dst.lam_pos).cone ⊆
      openCone (c_dst : E4) (equatorAlpha n) := by
    simpa only [equatorAlpha, hmin] using P_dst.cone_subset
  have hα_lo : -1 < equatorAlpha n := by linarith [equatorAlpha_pos n]
  have hα_hi : equatorAlpha n < 1 := equatorAlpha_lt_one hn
  let hex := exists_capBoostRadii (links (e j)) P_dst.pole c_dst P_dst.avoids
    P_src.lam_pos P_dst.lam_pos hα_lo hα_hi hsub₁ hsub₂
  let a₁ := hex.choose
  let b := hex.choose_spec.choose
  let hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  capBoostDiffeotopy c_dst hα_lo hα_hi hspec.1 hspec.2.1 hspec.2.2.1
    (Real.log (P_src.lam / P_dst.lam)) 1

theorem splitPermSectorBoost_eq_self_of_notMem {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) (t : unitInterval) {u : Sphere}
    (hu : (u : E4) ∉ openCone (equatorCenter n j : E4) (equatorAlpha n)) :
    splitPermSectorBoost hn links e j (t, u) = u := by
  unfold splitPermSectorBoost
  exact capBoostDiffeotopy_eq_self_of_notMem _ _ _ _ _ _ _ _ t hu

theorem splitPermSectorBoost_mapsTo_openCone {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) (t : unitInterval) {u : Sphere}
    (hu : (u : E4) ∈ openCone (equatorCenter n j : E4) (equatorAlpha n)) :
    (splitPermSectorBoost hn links e j (t, u) : E4) ∈
      openCone (equatorCenter n j : E4) (equatorAlpha n) := by
  unfold splitPermSectorBoost
  exact capBoostDiffeotopy_mapsTo_openCone _ _ _ _ _ _ _ _ t hu

/-- Boost-stage sphere diffeotopy for equatorial permutation symmetry (`n ≥ 2`). -/
def splitPermBoostDiffeotopy {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) : Diffeotopy (𝓡 3) ∞ Sphere :=
  compDiffeotopy (splitPermSectorBoost hn links e)

theorem splitPermBoostDiffeotopy_apply_of_mem {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) (t : unitInterval) {u : Sphere}
    (hu : (u : E4) ∈ openCone (equatorCenter n j : E4) (equatorAlpha n)) :
    splitPermBoostDiffeotopy hn links e (t, u) = splitPermSectorBoost hn links e j (t, u) := by
  let S : Fin n → Set Sphere := fun k =>
    {v : Sphere | (v : E4) ∈ openCone (equatorCenter n k : E4) (equatorAlpha n)}
  have hdisj : Pairwise (Disjoint on S) := fun a b hab => by
    rw [Function.onFun, disjoint_left]
    intro v hva hvb
    exact disjoint_left.mp (pairwise_disjoint_equatorCone hn hab) hva hvb
  exact compDiffeotopy_apply_of_disjoint (splitPermSectorBoost hn links e) S hdisj
    (fun k s y hy => splitPermSectorBoost_eq_self_of_notMem hn links e k s hy)
    (fun k s y hy => splitPermSectorBoost_mapsTo_openCone hn links e k s hy) j t hu

/-- Smooth diffeotopy of `S³` carrying `splitInputs links` to `splitInputs (links ∘ e)` for every
`n : ℕ`, `links : Fin n → FramedLink`, and `e : Equiv.Perm (Fin n)`
(MWW l.1070–1095; F l.203–210, 1294–1302). -/
def splitPermSphereDiffeotopy : ∀ {n : ℕ}, (Fin n → FramedLink) → Equiv.Perm (Fin n) →
    Diffeotopy (𝓡 3) ∞ Sphere
  | 0, _, _ => Diffeotopy.refl (𝓡 3) ∞ Sphere
  | 1, _, _ => Diffeotopy.refl (𝓡 3) ∞ Sphere
  | n + 2, links, e =>
      (splitPermRotDiffeotopy (by omega : 2 ≤ n + 2) links e).trans
        (splitPermBoostDiffeotopy (by omega : 2 ≤ n + 2) links e)

theorem splitPermSectorBoost_spec_open {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) :
    let c_src := equatorCenter n (e j)
    let c_dst := equatorCenter n j
    let hε := equatorRadius_pos hn
    let P_src := chooseCompressionParams (links (e j)) c_src hε
    let P_dst := chooseCompressionParams (links (e j)) c_dst hε
    ∃ (W_S K_S : Set Sphere),
      IsOpen W_S ∧ IsCompact K_S ∧
      (Subtype.val ⁻¹' Movie.linkSupport (links (e j)) : Set Sphere) ⊆ W_S ∧ W_S ⊆ K_S ∧
      ∀ (t : unitInterval) (u : Sphere), u ∈ K_S →
        let lam_t := Real.exp ((1 - (t : ℝ)) * Real.log P_src.lam + (t : ℝ) * Real.log P_dst.lam)
        let v_t : Sphere :=
          ⟨mobiusBoost (c_dst : E4) lam_t (rotPath P_dst.pole (-c_dst) 1 (u : E4)),
          by
            rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere c_dst)
              (Real.exp_pos _), LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
        (v_t : E4) ∈ openCone (c_dst : E4) (equatorAlpha n) ∧
        (splitPermSectorBoost hn links e j (unitInterval.symm t, v_t) : E4) =
          capCompressMap P_dst.pole c_dst P_dst.lam (u : E4) := by
  intro c_src c_dst hε P_src P_dst
  have hmin : min (equatorRadius n) 1 = equatorRadius n :=
    min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
  have hsub₁ : (pushLink (links (e j)) P_dst.pole c_dst P_src.lam_pos).cone ⊆
      openCone (c_dst : E4) (equatorAlpha n) := by
    rintro _ ⟨z, hz, rfl⟩
    let Q := splitPermRotIsometry hn links e (e j)
    have hQ_c : Q (c_src : E4) = (c_dst : E4) := by
      simpa only [Equiv.symm_apply_apply] using splitPermRotIsometry_center hn links e (e j)
    have hQ_rot : Q (rotPath P_src.pole (-c_src) 1 z) = rotPath P_dst.pole (-c_dst) 1 z := by
      change rotPath P_src.pole (-(equatorCenter n (e.symm (e j)))) 1
        ((rotPath P_src.pole (-c_src) 1).symm (rotPath P_src.pole (-c_src) 1 z)) = _
      rw [LinearIsometryEquiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    have hQ_map : Q (capCompressMap P_src.pole c_src P_src.lam z) =
        capCompressMap P_dst.pole c_dst P_src.lam z := by
      rw [capCompressMap, capCompressMap, mobiusBoost_linearIsometry, hQ_c, hQ_rot]
    have hmem_src : capCompressMap P_src.pole c_src P_src.lam z ∈
        openCone (c_src : E4) (equatorAlpha n) := by
      simpa only [equatorAlpha, hmin] using P_src.cone_subset ⟨z, hz, rfl⟩
    change equatorAlpha n * ‖capCompressMap P_dst.pole c_dst P_src.lam z‖ <
      ⟪capCompressMap P_dst.pole c_dst P_src.lam z, (c_dst : E4)⟫
    rw [← hQ_map, ← hQ_c, Q.norm_map, Q.inner_map_map]
    exact hmem_src
  have hsub₂ : (pushLink (links (e j)) P_dst.pole c_dst P_dst.lam_pos).cone ⊆
      openCone (c_dst : E4) (equatorAlpha n) := by
    simpa only [equatorAlpha, hmin] using P_dst.cone_subset
  have hα_lo : -1 < equatorAlpha n := by linarith [equatorAlpha_pos n]
  have hα_hi : equatorAlpha n < 1 := equatorAlpha_lt_one hn
  let hex := exists_capBoostRadii (links (e j)) P_dst.pole c_dst P_dst.avoids
    P_src.lam_pos P_dst.lam_pos hα_lo hα_hi hsub₁ hsub₂
  let a₁ := hex.choose
  let b := hex.choose_spec.choose
  let W_S := hex.choose_spec.choose_spec.choose
  let K_S := hex.choose_spec.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨W_S, K_S, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.1, fun t u hu => ?_⟩
  obtain ⟨hne, hbound⟩ := hspec.2.2.2.2.2.2.2 u hu
  let lam_t := Real.exp ((1 - (t : ℝ)) * Real.log P_src.lam + (t : ℝ) * Real.log P_dst.lam)
  have hlam_t_pos : 0 < lam_t := Real.exp_pos _
  have hlam_t_le : lam_t ≤ max P_src.lam P_dst.lam := by
    have hlog1 : Real.log P_src.lam ≤ Real.log (max P_src.lam P_dst.lam) :=
      Real.log_le_log P_src.lam_pos (le_max_left _ _)
    have hlog2 : Real.log P_dst.lam ≤ Real.log (max P_src.lam P_dst.lam) :=
      Real.log_le_log P_dst.lam_pos (le_max_right _ _)
    have hcomb : (1 - (t : ℝ)) * Real.log P_src.lam + (t : ℝ) * Real.log P_dst.lam ≤
        Real.log (max P_src.lam P_dst.lam) := by
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
      nlinarith
    exact (Real.exp_le_exp.mpr hcomb).trans_eq (Real.exp_log (lt_max_of_lt_left P_src.lam_pos))
  let r_u : Sphere := ⟨rotPath P_dst.pole (-c_dst) 1 (u : E4), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  let v_t : Sphere := ⟨mobiusBoost (c_dst : E4) lam_t (r_u : E4), by
    rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere c_dst) hlam_t_pos,
      norm_eq_of_mem_sphere]⟩
  let rot := (rotSphereDiffeotopy basePole c_dst).final
  have hst_vt : stereo0 ((rot.symm v_t : Sphere) : E4) =
      lam_t • stereo0 ((rot.symm r_u : Sphere) : E4) :=
    stereo0_rot_mobiusBoost c_dst hlam_t_pos r_u hne
  have hw0 : ‖stereo0 ((rot.symm v_t : Sphere) : E4)‖ < a₁ := by
    rw [hst_vt, norm_smul, Real.norm_of_nonneg hlam_t_pos.le]
    exact (mul_le_mul_of_nonneg_right hlam_t_le (norm_nonneg _)).trans_lt hbound
  have hsymm_val : ((unitInterval.symm t : unitInterval) : ℝ) = 1 - (t : ℝ) := rfl
  have hexp_prod : Real.exp (-(Real.log (P_src.lam / P_dst.lam)) * (1 - (t : ℝ))) * lam_t =
      P_dst.lam := by
    dsimp only [lam_t]
    rw [← Real.exp_add, Real.log_div P_src.lam_pos.ne' P_dst.lam_pos.ne']
    have hsimp : -(Real.log P_src.lam - Real.log P_dst.lam) * (1 - (t : ℝ)) +
        ((1 - (t : ℝ)) * Real.log P_src.lam + (t : ℝ) * Real.log P_dst.lam) =
        Real.log P_dst.lam := by ring
    rw [hsimp, Real.exp_log P_dst.lam_pos]
  have hwt : Real.exp (-(Real.log (P_src.lam / P_dst.lam)) *
      ((unitInterval.symm t : unitInterval) : ℝ)) *
      ‖stereo0 ((rot.symm v_t : Sphere) : E4)‖ < a₁ := by
    rw [hsymm_val, hst_vt, norm_smul, Real.norm_of_nonneg hlam_t_pos.le, ← mul_assoc, hexp_prod]
    exact (mul_le_mul_of_nonneg_right (le_max_right P_src.lam P_dst.lam) (norm_nonneg _)).trans_lt
      hbound
  have hv_cone : (v_t : E4) ∈ openCone (c_dst : E4) (equatorAlpha n) := by
    have hlt_R : ‖stereo0 ((rot.symm v_t : Sphere) : E4)‖ <
        Real.sqrt ((1 - equatorAlpha n) / (1 + equatorAlpha n)) :=
      hw0.trans (hspec.2.1.trans hspec.2.2.1)
    have hbase := (invStereo0_mem_openCone hα_lo hα_hi _).mpr hlt_R
    have hrot_ru_ne : ((rot.symm r_u : Sphere) : E4) 0 ≠ -1 := by
      intro h0
      have hnorm : ‖((rot.symm r_u : Sphere) : E4)‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h0] at hnorm
      have h1 : ((rot.symm r_u : Sphere) : E4) 1 = 0 := by
        nlinarith [sq_nonneg (((rot.symm r_u : Sphere) : E4) 1),
          sq_nonneg (((rot.symm r_u : Sphere) : E4) 2),
          sq_nonneg (((rot.symm r_u : Sphere) : E4) 3)]
      have h2 : ((rot.symm r_u : Sphere) : E4) 2 = 0 := by
        nlinarith [sq_nonneg (((rot.symm r_u : Sphere) : E4) 1),
          sq_nonneg (((rot.symm r_u : Sphere) : E4) 2),
          sq_nonneg (((rot.symm r_u : Sphere) : E4) 3)]
      have h3 : ((rot.symm r_u : Sphere) : E4) 3 = 0 := by
        nlinarith [sq_nonneg (((rot.symm r_u : Sphere) : E4) 1),
          sq_nonneg (((rot.symm r_u : Sphere) : E4) 2),
          sq_nonneg (((rot.symm r_u : Sphere) : E4) 3)]
      have heq : ((rot.symm r_u : Sphere) : E4) = -(basePole : E4) := by
        ext k; fin_cases k <;> simp [basePole, h0, h1, h2, h3]
      apply hne
      have hru := (rotSphereDiffeotopy_final basePole c_dst (rot.symm r_u)).symm.trans
        (congrArg Subtype.val (rot.apply_symm_apply r_u))
      change (r_u : E4) = -(c_dst : E4)
      rw [← hru, heq, map_neg, rotPath_one_pole]
    have hrot_vt_eq : ((rot.symm v_t : Sphere) : E4) =
        (invStereo0 (stereo0 ((rot.symm v_t : Sphere) : E4)) : E4) := by
      rw [hst_vt, ← mobiusBoost_invStereo0 hlam_t_pos, invStereo0_stereo0 hrot_ru_ne]
      have hrot_symm : ∀ w : Sphere, ((rot.symm w : Sphere) : E4) =
          (rotPath basePole c_dst 1).symm (w : E4) := fun w => by
        apply (rotPath basePole c_dst 1).injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact (rotSphereDiffeotopy_final basePole c_dst (rot.symm w)).symm.trans
          (congrArg Subtype.val (rot.apply_symm_apply w))
      have hrc : (rotPath basePole c_dst 1).symm (c_dst : E4) = (basePole : E4) := by
        apply (rotPath basePole c_dst 1).injective
        rw [LinearIsometryEquiv.apply_symm_apply, rotPath_one_pole]
      rw [hrot_symm v_t, hrot_symm r_u, show (v_t : E4) = mobiusBoost (c_dst : E4) lam_t (r_u : E4)
        from rfl, mobiusBoost_linearIsometry (rotPath basePole c_dst 1).symm, hrc]
    rw [← hrot_vt_eq] at hbase
    have hvt_eq : (v_t : E4) = rotPath basePole c_dst 1 ((rot.symm v_t : Sphere) : E4) :=
      (congrArg Subtype.val (rot.apply_symm_apply v_t)).symm.trans
        (rotSphereDiffeotopy_final basePole c_dst (rot.symm v_t))
    change equatorAlpha n * ‖(v_t : E4)‖ < ⟪(v_t : E4), (c_dst : E4)⟫
    rw [hvt_eq, ← rotPath_one_pole basePole c_dst, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map]
    exact hbase
  refine ⟨hv_cone, ?_⟩
  have happ := capBoostDiffeotopy_apply_of_time c_dst hα_lo hα_hi hspec.1 hspec.2.1 hspec.2.2.1
    (unitInterval.symm t) hv_cone hw0 hwt
  change (capBoostDiffeotopy c_dst hα_lo hα_hi hspec.1 hspec.2.1 hspec.2.2.1
    (Real.log (P_src.lam / P_dst.lam)) 1 (unitInterval.symm t, v_t) : E4) = _
  rw [happ, hsymm_val]
  change mobiusBoost (c_dst : E4) (Real.exp (-(Real.log (P_src.lam / P_dst.lam)) * (1 - (t : ℝ))))
    (mobiusBoost (c_dst : E4) lam_t (rotPath P_dst.pole (-c_dst) 1 (u : E4))) = _
  rw [mobiusBoost_comp (norm_eq_of_mem_sphere c_dst) hlam_t_pos (Real.exp_pos _), mul_comm,
    hexp_prod]
  rfl

/-- `splitPermSphereDiffeotopy` maps `splitInputs links` to `splitInputs (links ∘ e)` on `S³`. -/
theorem splitPermSphereDiffeotopy_cone {n : ℕ} (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (u : Sphere) :
    ((splitPermSphereDiffeotopy links e).final u : E4) ∈ (splitInputs (links ∘ e)).cone ↔
      (u : E4) ∈ (splitInputs links).cone := by
  match n with
  | 0 =>
    rw [splitPermSphereDiffeotopy, Diffeotopy.final_refl]
    rfl
  | 1 =>
    have he : e = Equiv.refl _ := Subsingleton.elim _ _
    subst he
    rw [splitPermSphereDiffeotopy, Diffeotopy.final_refl]
    rfl
  | n + 2 =>
    have hn : 2 ≤ n + 2 := by omega
    let Φ_rot := splitPermRotDiffeotopy hn links e
    let Φ_boost := splitPermBoostDiffeotopy hn links e
    let hε := equatorRadius_pos hn
    have hmin : min (equatorRadius (n + 2)) 1 = equatorRadius (n + 2) :=
      min_eq_left ((equatorRadius_le_half (n + 2)).trans (by norm_num))
    have hfinal_comp : ∀ v : Sphere,
        (splitPermSphereDiffeotopy links e).final v = Φ_boost.final (Φ_rot.final v) := fun v => by
      rw [splitPermSphereDiffeotopy, Diffeotopy.final_trans]
      rfl
    have hfwd : ∀ (i : Fin (n + 2)) (v : Sphere),
        (v : E4) ∈ (compressLink (links i) (equatorCenter (n + 2) i) hε).cone →
        ((splitPermSphereDiffeotopy links e).final v : E4) ∈
          (compressLink ((links ∘ e) (e.symm i)) (equatorCenter (n + 2) (e.symm i)) hε).cone := by
      intro i v hv
      let j := e.symm i
      have hej : e j = i := Equiv.apply_symm_apply e i
      have hv_tight : (v : E4) ∈ openCone (equatorCenter (n + 2) i : E4)
          (splitSectorTightAlpha hn links i) := by
        have hmem_piece : (v : E4) ∈ (splitSectorPiece hn links i).surface.carrier :=
          (splitSectorPiece_end_ge hn links i (by rw [norm_eq_of_mem_sphere]; norm_num)).2.mpr hv
        exact (splitSectorTightAlpha_spec hn links i).2.2.1 hmem_piece
      obtain ⟨z, hzL, hzv⟩ := hv
      have hnz : ‖z‖ = 1 := by
        have h := norm_capCompressMap
          (chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε).pole
          (equatorCenter (n + 2) i)
          (chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε).lam_pos z
        rw [hzv, norm_eq_of_mem_sphere] at h
        exact h.symm
      let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
      have hzS_mem : zS ∈ (Subtype.val ⁻¹' Movie.linkSupport (links (e j)) : Set Sphere) := by
        rw [hej]; exact ⟨hzL, zS.property⟩
      obtain ⟨W_S, K_S, -, -, hsubW, hWK, hspec⟩ := splitPermSectorBoost_spec_open hn links e j
      have hrot_eq : Φ_rot.final v = splitPermRotSphereDiffeo hn links e i v :=
        splitPermRotDiffeotopy_final_eq hn links e i v hv_tight
      have hrot_val : (Φ_rot.final v : E4) =
          mobiusBoost (equatorCenter (n + 2) j : E4)
            (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam
            (rotPath (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).pole
              (-(equatorCenter (n + 2) j)) 1 (zS : E4)) := by
        rw [hrot_eq, splitPermRotSphereDiffeo_apply, ← hzv, capCompressMap,
          mobiusBoost_linearIsometry, splitPermRotIsometry_center]
        have h1 : splitPermRotIsometry hn links e i
            (rotPath (chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε).pole
              (-(equatorCenter (n + 2) i)) 1 z) =
            rotPath (chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε).pole
              (-(equatorCenter (n + 2) j)) 1 z := by
          change rotPath _ (-(equatorCenter (n + 2) j)) 1
            ((rotPath _ (-(equatorCenter (n + 2) i)) 1).symm
              (rotPath _ (-(equatorCenter (n + 2) i)) 1 z)) = _
          rw [LinearIsometryEquiv.symm_apply_apply]
        rw [h1]
        have hlam_eq : (chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε).lam =
            (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam := by
          rw [hej]
        have hpole_eq : (chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε).pole =
            (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).pole := by
          rw [hej]; rfl
        rw [hlam_eq, hpole_eq]
      obtain ⟨hv0_cone, hv0_eq⟩ := hspec 0 zS (hWK (hsubW hzS_mem))
      have hlam0 : Real.exp ((1 - (0 : ℝ)) * Real.log (chooseCompressionParams (links (e j))
          (equatorCenter (n + 2) (e j)) hε).lam + (0 : ℝ) * Real.log (chooseCompressionParams
          (links (e j)) (equatorCenter (n + 2) j) hε).lam) =
          (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam := by
        rw [sub_zero, one_mul, zero_mul, add_zero,
          Real.exp_log (chooseCompressionParams _ _ _).lam_pos]
      have hrot_eq_v0 : Φ_rot.final v = ⟨mobiusBoost (equatorCenter (n + 2) j : E4)
          (Real.exp ((1 - ((0 : unitInterval) : ℝ)) *
            Real.log (chooseCompressionParams (links (e j))
            (equatorCenter (n + 2) (e j)) hε).lam + ((0 : unitInterval) : ℝ) * Real.log
            (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).lam))
          (rotPath (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).pole
            (-(equatorCenter (n + 2) j)) 1 (zS : E4)), by
            rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere _)
              (Real.exp_pos _), LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ := by
        apply Subtype.ext
        rw [hrot_val]
        change mobiusBoost _ _ _ = mobiusBoost _ _ _
        have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
        rw [h0, hlam0]
      have hfinal_val : ((splitPermSphereDiffeotopy links e).final v : E4) =
          capCompressMap (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).pole
            (equatorCenter (n + 2) j)
            (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).lam (zS : E4) := by
        rw [hfinal_comp, Diffeotopy.final_apply, hrot_eq_v0,
          splitPermBoostDiffeotopy_apply_of_mem hn links e j 1 hv0_cone]
        have hsymm0 : unitInterval.symm (0 : unitInterval) = 1 :=
          Subtype.ext (by change (1 : ℝ) - 0 = 1; norm_num)
        rw [hsymm0] at hv0_eq
        exact hv0_eq
      rw [hfinal_val]
      exact ⟨z, by rw [Function.comp_apply, hej]; exact hzL, rfl⟩
    constructor
    · intro hdst
      obtain ⟨j, hj⟩ := mem_iUnion.mp hdst
      obtain ⟨z, hzL, hzu⟩ := hj
      have hnz : ‖z‖ = 1 := by
        have h := norm_capCompressMap
          (chooseCompressionParams ((links ∘ e) j) (equatorCenter (n + 2) j) hε).pole
          (equatorCenter (n + 2) j)
          (chooseCompressionParams ((links ∘ e) j) (equatorCenter (n + 2) j) hε).lam_pos z
        rw [hzu, norm_eq_of_mem_sphere] at h
        exact h.symm
      let i := e j
      let P_src := chooseCompressionParams (links i) (equatorCenter (n + 2) i) hε
      let v : Sphere := ⟨capCompressMap P_src.pole (equatorCenter (n + 2) i) P_src.lam z, by
        rw [mem_sphere_zero_iff_norm, norm_capCompressMap _ _ P_src.lam_pos, hnz]⟩
      have hv_mem : (v : E4) ∈ (compressLink (links i) (equatorCenter (n + 2) i) hε).cone :=
        ⟨z, hzL, rfl⟩
      have hfv_eq : ((splitPermSphereDiffeotopy links e).final v : E4) =
          ((splitPermSphereDiffeotopy links e).final u : E4) := by
        have hv_tight : (v : E4) ∈ openCone (equatorCenter (n + 2) i : E4)
            (splitSectorTightAlpha hn links i) :=
          (splitSectorTightAlpha_spec hn links i).2.2.1
            ((splitSectorPiece_end_ge hn links i (by rw [norm_eq_of_mem_sphere]; norm_num)).2.mpr
              hv_mem)
        let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
        obtain ⟨W_S, K_S, -, -, hsubW, hWK, hspec⟩ := splitPermSectorBoost_spec_open hn links e j
        have hrot_eq := splitPermRotDiffeotopy_final_eq hn links e i v hv_tight
        obtain ⟨hv0_cone, hv0_eq⟩ := hspec 0 zS (hWK (hsubW ⟨hzL, zS.property⟩))
        have hlam0 : Real.exp ((1 - (0 : ℝ)) * Real.log (chooseCompressionParams (links (e j))
            (equatorCenter (n + 2) (e j)) hε).lam + (0 : ℝ) * Real.log (chooseCompressionParams
            (links (e j)) (equatorCenter (n + 2) j) hε).lam) =
            (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam := by
          rw [sub_zero, one_mul, zero_mul, add_zero,
            Real.exp_log (chooseCompressionParams _ _ _).lam_pos]
        have hrot_eq_v0 : Φ_rot.final v = ⟨mobiusBoost (equatorCenter (n + 2) j : E4)
            (Real.exp ((1 - ((0 : unitInterval) : ℝ)) * Real.log
              (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam +
              ((0 : unitInterval) : ℝ) * Real.log
              (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).lam))
            (rotPath (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) j) hε).pole
              (-(equatorCenter (n + 2) j)) 1 (zS : E4)), by
              rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere _)
                (Real.exp_pos _), LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ := by
          apply Subtype.ext
          rw [hrot_eq, splitPermRotSphereDiffeo_apply]
          change splitPermRotIsometry hn links e i (capCompressMap P_src.pole
            (equatorCenter (n + 2) i) P_src.lam z) = mobiusBoost _ _ _
          rw [capCompressMap, mobiusBoost_linearIsometry, splitPermRotIsometry_center]
          have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
          rw [h0, hlam0]
          have h1 : splitPermRotIsometry hn links e i
              (rotPath P_src.pole (-(equatorCenter (n + 2) i)) 1 z) =
              rotPath P_src.pole (-(equatorCenter (n + 2) j)) 1 z := by
            change rotPath P_src.pole (-(equatorCenter (n + 2) (e.symm (e j)))) 1
              ((rotPath P_src.pole (-(equatorCenter (n + 2) (e j))) 1).symm
                (rotPath P_src.pole (-(equatorCenter (n + 2) (e j))) 1 z)) = _
            rw [LinearIsometryEquiv.symm_apply_apply, Equiv.symm_apply_apply]
          rw [h1]
          simp only [i, Equiv.symm_apply_apply]
          rfl
        have hsymm0 : unitInterval.symm (0 : unitInterval) = 1 :=
          Subtype.ext (by change (1 : ℝ) - 0 = 1; norm_num)
        rw [hsymm0] at hv0_eq
        rw [hfinal_comp, Diffeotopy.final_apply, hrot_eq_v0,
          splitPermBoostDiffeotopy_apply_of_mem hn links e j 1 hv0_cone, hv0_eq]
        exact hzu
      have hvu : v = u := (splitPermSphereDiffeotopy links e).final.injective (Subtype.ext hfv_eq)
      exact mem_iUnion.mpr ⟨i, hvu ▸ hv_mem⟩
    · intro hsrc
      obtain ⟨i, hi⟩ := mem_iUnion.mp hsrc
      exact mem_iUnion.mpr ⟨e.symm i, hfwd i u hi⟩

/-- `splitPermSphereDiffeotopy` pulls back the framing germ of `splitInputs (links ∘ e)` to that of
`splitInputs links` on a neighborhood of `linkSupport (splitInputs links)` in `S³`. -/
theorem splitPermSphereDiffeotopy_f {n : ℕ} (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) :
    ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹' ((splitInputs links).cone ∩ Sphere) : Set Sphere),
      (splitInputs (links ∘ e)).f ((splitPermSphereDiffeotopy links e).final u : E4) =
        (splitInputs links).f (u : E4) := by
  match n with
  | 0 =>
    exact Eventually.of_forall fun _ => by
      rw [splitPermSphereDiffeotopy, Diffeotopy.final_refl]; rfl
  | 1 =>
    have he : e = Equiv.refl _ := Subsingleton.elim _ _
    subst he
    exact Eventually.of_forall fun _ => by
      rw [splitPermSphereDiffeotopy, Diffeotopy.final_refl]; rfl
  | n + 2 =>
    have hn : 2 ≤ n + 2 := by omega
    let Φ_rot := splitPermRotDiffeotopy hn links e
    let Φ_boost := splitPermBoostDiffeotopy hn links e
    let hε := equatorRadius_pos hn
    have hfinal_comp : ∀ v : Sphere,
        (splitPermSphereDiffeotopy links e).final v = Φ_boost.final (Φ_rot.final v) := fun v => by
      rw [splitPermSphereDiffeotopy, Diffeotopy.final_trans]
      rfl
    rw [eventually_nhdsSet_iff_forall]
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu.1
    let j := e.symm i
    have hej : e j = i := Equiv.apply_symm_apply e i
    let c_i := equatorCenter (n + 2) i
    let c_j := equatorCenter (n + 2) j
    let P_i := chooseCompressionParams (links i) c_i hε
    let P_j := chooseCompressionParams (links (e j)) c_j hε
    obtain ⟨W_S, K_S, hW_open, -, hsubW, hWK, hspec⟩ := splitPermSectorBoost_spec_open hn links e j
    -- Pull `W_S` back to an open neighborhood `O` of `u` inside `openCone c_i α_i ∩ Sphere`.
    let cap_i : Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere :=
      (capCompressSphereDiffeotopy P_i.pole c_i P_i.lam).final
    let O : Set Sphere :=
      {v : Sphere | (v : E4) ∈ openCone (c_i : E4) (splitSectorTightAlpha hn links i)} ∩
        cap_i.symm ⁻¹' W_S
    have hO_open : IsOpen O :=
      ((isOpen_openCone _ _).preimage continuous_subtypeVal).inter
        (hW_open.preimage cap_i.symm.continuous)
    have hu_tight : (u : E4) ∈ openCone (c_i : E4) (splitSectorTightAlpha hn links i) :=
      (splitSectorTightAlpha_spec hn links i).2.2.1
        ((splitSectorPiece_end_ge hn links i (by rw [norm_eq_of_mem_sphere]; norm_num)).2.mpr hi)
    have hu_in_W : cap_i.symm u ∈ W_S := by
      obtain ⟨z, hzL, hzu⟩ := hi
      have hnz : ‖z‖ = 1 := by
        have h := norm_capCompressMap P_i.pole c_i P_i.lam_pos z
        rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
      let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
      have hcap_z : cap_i zS = u := Subtype.ext ((capCompressSphereDiffeotopy_final P_i.pole c_i
        P_i.lam_pos zS).trans hzu)
      rw [← hcap_z, cap_i.symm_apply_apply]
      exact hsubW (by rw [hej]; exact ⟨hzL, zS.property⟩)
    refine eventually_of_mem (hO_open.mem_nhds ⟨hu_tight, hu_in_W⟩) fun v ⟨hv_tight, hv_W⟩ => ?_
    let zS : Sphere := cap_i.symm v
    have hv_eq_cap : (v : E4) = capCompressMap P_i.pole c_i P_i.lam (zS : E4) := by
      have h1 := congrArg Subtype.val (cap_i.apply_symm_apply v)
      exact h1.symm.trans (capCompressSphereDiffeotopy_final P_i.pole c_i P_i.lam_pos zS)
    have hv_cone_i : (v : E4) ∈ openCone (c_i : E4) (equatorAlpha (n + 2)) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (splitSectorTightAlpha_spec hn links i).1.le (norm_nonneg _)) hv_tight
    obtain ⟨hv0_cone, hv0_eq⟩ := hspec 0 zS (hWK hv_W)
    have hlam0 : Real.exp ((1 - (0 : ℝ)) * Real.log (chooseCompressionParams (links (e j))
        (equatorCenter (n + 2) (e j)) hε).lam + (0 : ℝ) * Real.log P_j.lam) =
        (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam := by
      rw [sub_zero, one_mul, zero_mul, add_zero,
        Real.exp_log (chooseCompressionParams _ _ _).lam_pos]
    have hrot_eq_v0 : Φ_rot.final v = ⟨mobiusBoost (c_j : E4)
        (Real.exp ((1 - ((0 : unitInterval) : ℝ)) * Real.log
          (chooseCompressionParams (links (e j)) (equatorCenter (n + 2) (e j)) hε).lam +
          ((0 : unitInterval) : ℝ) * Real.log P_j.lam))
        (rotPath P_j.pole (-c_j) 1 (zS : E4)), by
          rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere _)
            (Real.exp_pos _), LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ := by
      apply Subtype.ext
      rw [splitPermRotDiffeotopy_final_eq hn links e i v hv_tight, splitPermRotSphereDiffeo_apply,
        hv_eq_cap, capCompressMap, mobiusBoost_linearIsometry, splitPermRotIsometry_center]
      change mobiusBoost _ _ _ = mobiusBoost _ _ _
      have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [h0, hlam0]
      have h1 : splitPermRotIsometry hn links e i (rotPath P_i.pole (-c_i) 1 (zS : E4)) =
          rotPath P_i.pole (-c_j) 1 (zS : E4) := by
        change rotPath P_i.pole (-c_j) 1
          ((rotPath P_i.pole (-c_i) 1).symm (rotPath P_i.pole (-c_i) 1 (zS : E4))) = _
        rw [LinearIsometryEquiv.symm_apply_apply]
      have hlam_eq : P_i.lam = (chooseCompressionParams (links (e j))
          (equatorCenter (n + 2) (e j)) hε).lam := by dsimp only [P_i, c_i]; rw [hej]
      have hpole_eq : P_i.pole = P_j.pole := by dsimp only [P_i, P_j, c_i]; rw [hej]; rfl
      rw [h1, hlam_eq, hpole_eq]
    have hfinal_val : ((splitPermSphereDiffeotopy links e).final v : E4) =
        capCompressMap P_j.pole c_j P_j.lam (zS : E4) := by
      have hsymm0 : unitInterval.symm (0 : unitInterval) = 1 :=
        Subtype.ext (by change (1 : ℝ) - 0 = 1; norm_num)
      rw [hsymm0] at hv0_eq
      rw [hfinal_comp, Diffeotopy.final_apply, hrot_eq_v0,
        splitPermBoostDiffeotopy_apply_of_mem hn links e j 1 hv0_cone]
      exact hv0_eq
    have hfinal_cone_j : ((splitPermSphereDiffeotopy links e).final v : E4) ∈
        openCone (c_j : E4) (equatorAlpha (n + 2)) := by
      rw [hfinal_comp, Diffeotopy.final_apply, hrot_eq_v0,
        splitPermBoostDiffeotopy_apply_of_mem hn links e j 1 hv0_cone]
      exact splitPermSectorBoost_mapsTo_openCone hn links e j 1 hv0_cone
    change equatorPiecewise (fun k => (compressLink ((links ∘ e) k)
        (equatorCenter (n + 2) k) hε).f) ((splitPermSphereDiffeotopy links e).final v : E4) =
      equatorPiecewise (fun k => (compressLink (links k) (equatorCenter (n + 2) k) hε).f) (v : E4)
    rw [equatorPiecewise_of_mem hn _ j hfinal_cone_j, equatorPiecewise_of_mem hn _ i hv_cone_i,
      hfinal_val, hv_eq_cap]
    change (links (e j)).f (capCompressInv P_j.pole c_j P_j.lam
        (capCompressMap P_j.pole c_j P_j.lam (zS : E4))) =
      (links i).f (capCompressInv P_i.pole c_i P_i.lam
        (capCompressMap P_i.pole c_i P_i.lam (zS : E4)))
    rw [capCompressInv_capCompressMap P_j.pole c_j P_j.lam_pos,
      capCompressInv_capCompressMap P_i.pole c_i P_i.lam_pos, hej]

/-- Explicit radial spherical cobordism realizing the equatorial permutation
`e : Equiv.Perm (Fin n)` from `splitInputs links` to `splitInputs (links ∘ e)`
(MWW l.1070–1095; F l.203–210, 1294–1302). -/
def splitPermCobordism : ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
    Movie.SphericalCobordism (splitInputs links) (splitInputs (links ∘ e))
  | 0, _, _ => Movie.SphericalCobordism.radial FramedLink.empty
  | 1, links, e => by
      have he : e = Equiv.refl _ := Subsingleton.elim _ _
      exact he ▸ Movie.SphericalCobordism.radial (links 0)
  | n + 2, links, e =>
      cobordismOfSphereDiffeotopy (splitPermSphereDiffeotopy links e)
        (splitPermSphereDiffeotopy_cone links e) (splitPermSphereDiffeotopy_f links e)
        (r₁ := 15 / 16) (r₂ := 31 / 32) (rcut := 63 / 64)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Smooth unit-quaternion homotopy interpolating `splitPermRotIsometry ∘ rotPath p (-c_i) u`
(at `t = 0`) to `rotPath p (-c_j) u` (at `t = 1`), constant at `rotPath p (-c_j) 1` when `u = 1`. -/
def sectorUnwindQuat (p c_i c_j : Sphere) (t u : ℝ) : ℍ :=
  quatPath p (-c_j) (u + (1 - t) * (1 - u)) *
    star (quatPath p (-c_i) (u + (1 - t) * (1 - u))) *
    quatPath p (-c_i) u

theorem normSq_sectorUnwindQuat (p c_i c_j : Sphere) (t u : ℝ) :
    Quaternion.normSq (sectorUnwindQuat p c_i c_j t u) = 1 := by
  simp only [sectorUnwindQuat, map_mul, Quaternion.normSq_star, normSq_quatPath, mul_one]

theorem norm_sectorUnwindQuat (p c_i c_j : Sphere) (t u : ℝ) :
    ‖sectorUnwindQuat p c_i c_j t u‖ = 1 := by
  rw [show ‖sectorUnwindQuat p c_i c_j t u‖ =
    Real.sqrt (Quaternion.normSq (sectorUnwindQuat p c_i c_j t u)) by
      rw [Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg _)],
    normSq_sectorUnwindQuat, Real.sqrt_one]

theorem sectorUnwindQuat_zero (p c_i c_j : Sphere) (u : ℝ) :
    sectorUnwindQuat p c_i c_j 0 u =
      rotTargetQuat p (-c_j) * star (rotTargetQuat p (-c_i)) * quatPath p (-c_i) u := by
  have h1 : u + (1 - (0 : ℝ)) * (1 - u) = 1 := by ring
  rw [sectorUnwindQuat, h1, quatPath_one, quatPath_one]

theorem sectorUnwindQuat_one (p c_i c_j : Sphere) (u : ℝ) :
    sectorUnwindQuat p c_i c_j 1 u = quatPath p (-c_j) u := by
  have h1 : u + (1 - (1 : ℝ)) * (1 - u) = u := by ring
  rw [sectorUnwindQuat, h1, mul_assoc, Quaternion.star_mul_self, normSq_quatPath,
    Quaternion.coe_one, mul_one]

theorem sectorUnwindQuat_at_one (p c_i c_j : Sphere) (t : ℝ) :
    sectorUnwindQuat p c_i c_j t 1 = rotTargetQuat p (-c_j) := by
  have h1 : (1 : ℝ) + (1 - t) * (1 - 1) = 1 := by ring
  rw [sectorUnwindQuat, h1, quatPath_one, quatPath_one, mul_assoc, Quaternion.star_mul_self]
  have hns : Quaternion.normSq (rotTargetQuat p (-c_i)) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_rotTargetQuat, mul_one]
  rw [hns, Quaternion.coe_one, mul_one]

theorem contDiff_sectorUnwindQuat (p c_i c_j : Sphere) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => sectorUnwindQuat p c_i c_j z.1 z.2) := by
  let conjCLM : ℍ →L[ℝ] ℍ :=
    (show ℍ →ₗ[ℝ] ℍ from {
      toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }).mkContinuous 1 (by simp)
  have harg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.2 + (1 - z.1) * (1 - z.2)) :=
    contDiff_snd.add ((contDiff_const.sub contDiff_fst).mul (contDiff_const.sub contDiff_snd))
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => quatPath p (-c_j) (z.2 + (1 - z.1) * (1 - z.2))) :=
    (contDiff_quatPath p (-c_j)).comp harg
  have h2 : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => star (quatPath p (-c_i) (z.2 + (1 - z.1) * (1 - z.2)))) :=
    conjCLM.contDiff.comp ((contDiff_quatPath p (-c_i)).comp harg)
  have h3 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => quatPath p (-c_i) z.2) :=
    (contDiff_quatPath p (-c_i)).comp contDiff_snd
  exact (h1.mul h2).mul h3

/-- Radial-cutoff transition parameter `θ r = smoothTransition ((r - δ/2) / (δ - δ/2))`. -/
def sectorRadialTheta (δ r : ℝ) : ℝ :=
  Real.smoothTransition ((r - δ / 2) / (δ - δ / 2))

theorem sectorRadialTheta_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ / 2) :
    sectorRadialTheta δ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem sectorRadialTheta_of_ge {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) :
    sectorRadialTheta δ r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

theorem contDiff_sectorRadialTheta (δ : ℝ) : ContDiff ℝ ∞ (sectorRadialTheta δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- One-parameter norm-preserving family of `E4` diffeomorphisms unwinding the `j`-th sector from
`S_j ∘ U_j(δ/2, δ) ∘ Q_i ∘ radialCompressDiffeo p c_i λ₁` (at `t = 0`) to
`splitSectorDiffeo hn (links ∘ e) j` (at `t = 1`). -/
def sectorUnwindFamilyFun (p c_i c_j : Sphere) (lam₁ lam₂ δ : ℝ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) (q : unitInterval × E4) : E4 :=
  let t : ℝ := q.1
  let y : E4 := q.2
  let θy : ℝ := sectorRadialTheta δ ‖y‖
  let y1 : E4 := quatCoords (sectorUnwindQuat p c_i c_j t θy * quatCoords.symm y)
  let y2 : E4 := if y1 = 0 then 0 else
    mobiusBoost (c_j : E4) (Real.exp (θy * ((1 - t) * Real.log lam₁ + t * Real.log lam₂))) y1
  let y3 : E4 := if y2 = 0 then 0 else
    ‖y2‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y2‖) 0 q.1,
      normalizeSphere y2) : E4)
  sectorShiftDiffeo c_j y3

/-- Inverse of `sectorUnwindFamilyFun` at fixed `t : unitInterval`. -/
def sectorUnwindFamilyInv (p c_i c_j : Sphere) (lam₁ lam₂ δ : ℝ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) (q : unitInterval × E4) : E4 :=
  let t : ℝ := q.1
  let z3 : E4 := (sectorShiftDiffeo c_j).symm q.2
  let z2 : E4 := if z3 = 0 then 0 else
    ‖z3‖ • (B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖z3‖) 0 q.1,
      normalizeSphere z3) : E4)
  let θz : ℝ := sectorRadialTheta δ ‖z2‖
  let z1 : E4 := if z2 = 0 then 0 else
    mobiusBoost (c_j : E4) (Real.exp (-(θz * ((1 - t) * Real.log lam₁ + t * Real.log lam₂)))) z2
  quatCoords (star (sectorUnwindQuat p c_i c_j t (sectorRadialTheta δ ‖z1‖)) * quatCoords.symm z1)

theorem sectorUnwindFamily_left_inv (p c_i c_j : Sphere) (lam₁ lam₂ δ : ℝ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) (t : unitInterval) (y : E4) :
    sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B
      (t, sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B (t, y)) = y := by
  dsimp only [sectorUnwindFamilyInv, sectorUnwindFamilyFun]
  rw [(sectorShiftDiffeo c_j).symm_apply_apply]
  set θy := sectorRadialTheta δ ‖y‖
  set y1 := quatCoords (sectorUnwindQuat p c_i c_j t θy * quatCoords.symm y)
  have hny1 : ‖y1‖ = ‖y‖ := by
    simp only [y1, quatCoords.norm_map, norm_mul, norm_sectorUnwindQuat, one_mul,
      quatCoords.symm.norm_map]
  set y2 : E4 := if y1 = 0 then 0 else
    mobiusBoost (c_j : E4) (Real.exp (θy * ((1 - (t : ℝ)) * Real.log lam₁ +
      (t : ℝ) * Real.log lam₂))) y1
  have hny2 : ‖y2‖ = ‖y‖ := by
    by_cases h1 : y1 = 0
    · have hy0 : y = 0 := norm_eq_zero.mp (by rw [← hny1, h1, norm_zero])
      rw [show y2 = 0 by simp [y2, h1], hy0]
    · simp only [y2, h1, ↓reduceIte, norm_mobiusBoost (norm_eq_of_mem_sphere c_j) (Real.exp_pos _),
        hny1]
  set y3 : E4 := if y2 = 0 then 0 else
    ‖y2‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y2‖) 0 t,
      normalizeSphere y2) : E4)
  have hny3 : ‖y3‖ = ‖y2‖ := by
    by_cases h2 : y2 = 0
    · simp [y3, h2]
    · simp only [y3, h2, ↓reduceIte, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        norm_eq_of_mem_sphere, mul_one]
  have hz2_eq : (if y3 = 0 then (0 : E4) else
      ‖y3‖ • (B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y3‖) 0 t,
        normalizeSphere y3) : E4)) = y2 := by
    by_cases h2 : y2 = 0
    · have h3 : y3 = 0 := by simp [y3, h2]
      simp [h2, h3]
    · have h3 : y3 ≠ 0 := by
        intro h; exact h2 (norm_eq_zero.mp (by rw [← hny3, h, norm_zero]))
      have hnu : normalizeSphere y3 =
          B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y2‖) 0 t, normalizeSphere y2) := by
        apply Subtype.ext
        rw [normalizeSphere_apply h3, hny3]
        simp only [y3, h2, ↓reduceIte, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2),
          one_smul]
      simp only [h3, ↓reduceIte]
      rw [hny3, hnu]
      change ‖y2‖ • (B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y2‖) 0 t,
        B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y2‖) 0 t,
          normalizeSphere y2)) : E4) = y2
      rw [B.symm_apply_apply_mk, normalizeSphere_apply h2, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2), one_smul]
  rw [hz2_eq, hny2]
  have hz1_eq : (if y2 = 0 then (0 : E4) else
      mobiusBoost (c_j : E4)
        (Real.exp (-(θy * ((1 - (t : ℝ)) * Real.log lam₁ + (t : ℝ) * Real.log lam₂)))) y2) =
      y1 := by
    by_cases h1 : y1 = 0
    · have h2 : y2 = 0 := by simp [y2, h1]
      simp [h1, h2]
    · have h2 : y2 ≠ 0 := by
        intro h; have := hny2; rw [h, norm_zero] at this
        exact h1 (norm_eq_zero.mp (by rw [hny1, ← this]))
      simp only [h2, ↓reduceIte]
      simp only [y2, h1, ↓reduceIte]
      rw [mobiusBoost_comp (norm_eq_of_mem_sphere c_j) (Real.exp_pos _) (Real.exp_pos _),
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mobiusBoost_one]
  rw [hz1_eq, hny1]
  simp only [y1, θy, quatCoords.symm_apply_apply, ← mul_assoc, Quaternion.star_mul_self,
    normSq_sectorUnwindQuat, Quaternion.coe_one, one_mul, quatCoords.apply_symm_apply]

theorem sectorUnwindFamily_right_inv (p c_i c_j : Sphere) (lam₁ lam₂ δ : ℝ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) (t : unitInterval) (x : E4) :
    sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B
      (t, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B (t, x)) = x := by
  dsimp only [sectorUnwindFamilyFun, sectorUnwindFamilyInv]
  set z3 := (sectorShiftDiffeo c_j).symm x
  set z2 : E4 := if z3 = 0 then 0 else
    ‖z3‖ • (B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖z3‖) 0 t,
      normalizeSphere z3) : E4)
  have hnz2 : ‖z2‖ = ‖z3‖ := by
    by_cases h3 : z3 = 0
    · simp [z2, h3]
    · simp only [z2, h3, ↓reduceIte, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        norm_eq_of_mem_sphere, mul_one]
  set θz := sectorRadialTheta δ ‖z2‖
  set z1 : E4 := if z2 = 0 then 0 else
    mobiusBoost (c_j : E4)
      (Real.exp (-(θz * ((1 - (t : ℝ)) * Real.log lam₁ + (t : ℝ) * Real.log lam₂)))) z2
  have hnz1 : ‖z1‖ = ‖z2‖ := by
    by_cases h2 : z2 = 0
    · simp [z1, h2]
    · simp only [z1, h2, ↓reduceIte,
        norm_mobiusBoost (norm_eq_of_mem_sphere c_j) (Real.exp_pos _)]
  set y := quatCoords (star (sectorUnwindQuat p c_i c_j t (sectorRadialTheta δ ‖z1‖)) *
    quatCoords.symm z1)
  have hny : ‖y‖ = ‖z1‖ := by
    simp only [y, quatCoords.norm_map, norm_mul, norm_star, norm_sectorUnwindQuat, one_mul,
      quatCoords.symm.norm_map]
  have hy1_eq : quatCoords (sectorUnwindQuat p c_i c_j t (sectorRadialTheta δ ‖y‖) *
      quatCoords.symm y) = z1 := by
    rw [hny]
    simp only [y, quatCoords.symm_apply_apply, ← mul_assoc, Quaternion.self_mul_star,
      normSq_sectorUnwindQuat, Quaternion.coe_one, one_mul, quatCoords.apply_symm_apply]
  rw [hy1_eq, hny, hnz1]
  have hy2_eq : (if z1 = 0 then (0 : E4) else
      mobiusBoost (c_j : E4) (Real.exp (θz * ((1 - (t : ℝ)) * Real.log lam₁ +
        (t : ℝ) * Real.log lam₂))) z1) = z2 := by
    by_cases h2 : z2 = 0
    · have h1 : z1 = 0 := by simp [z1, h2]
      simp [h1, h2]
    · have h1 : z1 ≠ 0 := by
        intro h; exact h2 (norm_eq_zero.mp (by rw [← hnz1, h, norm_zero]))
      simp only [h1, ↓reduceIte]
      simp only [z1, h2, ↓reduceIte]
      rw [mobiusBoost_comp (norm_eq_of_mem_sphere c_j) (Real.exp_pos _) (Real.exp_pos _),
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mobiusBoost_one]
  rw [hy2_eq]
  have hy3_eq : (if z2 = 0 then (0 : E4) else
      ‖z2‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖z2‖) 0 t,
        normalizeSphere z2) : E4)) = z3 := by
    by_cases h3 : z3 = 0
    · have h2 : z2 = 0 := by simp [z2, h3]
      simp [h2, h3]
    · have h2 : z2 ≠ 0 := by
        intro h; exact h3 (norm_eq_zero.mp (by rw [← hnz2, h, norm_zero]))
      have hnu : normalizeSphere z2 =
          B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖z3‖) 0 t,
            normalizeSphere z3) := by
        apply Subtype.ext
        rw [normalizeSphere_apply h2, hnz2]
        simp only [z2, h3, ↓reduceIte, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h3),
          one_smul]
      simp only [h2, ↓reduceIte]
      rw [hnz2, hnu]
      change ‖z3‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖z3‖) 0 t,
        B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖z3‖) 0 t,
          normalizeSphere z3)) : E4) = z3
      rw [B.apply_symm_apply_mk, normalizeSphere_apply h3, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr h3), one_smul]
  rw [hy3_eq]
  exact (sectorShiftDiffeo c_j).apply_symm_apply x

private theorem contDiff_sectorUnwindQ (p c_i c_j : Sphere) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun w : ℝ × E4 =>
      quatCoords (sectorUnwindQuat p c_i c_j w.1 (sectorRadialTheta δ ‖w.2‖) *
        quatCoords.symm w.2)) := by
  have hq : ContDiff ℝ ∞ (fun z : ℝ × ℝ => sectorUnwindQuat p c_i c_j z.1 z.2) :=
    contDiff_sectorUnwindQuat p c_i c_j
  have he : ContDiff ℝ ∞ (quatCoords : ℍ → E4) := quatCoords.toContinuousLinearEquiv.contDiff
  have hes : ContDiff ℝ ∞ (fun z : ℝ × E4 => quatCoords.symm z.2) :=
    quatCoords.toContinuousLinearEquiv.symm.contDiff.comp contDiff_snd
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hy : w.2 = 0
  · have hq0 : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => sectorUnwindQuat p c_i c_j z.1 0) w :=
      hq.contDiffAt.comp (f := fun z : ℝ × E4 => (z.1, (0 : ℝ))) w
        (contDiffAt_fst.prodMk contDiffAt_const)
    have hbase : ContDiffAt ℝ ∞ (fun z : ℝ × E4 =>
        quatCoords (sectorUnwindQuat p c_i c_j z.1 0 * quatCoords.symm z.2)) w :=
      he.contDiffAt.comp (f := fun z : ℝ × E4 =>
        sectorUnwindQuat p c_i c_j z.1 0 * quatCoords.symm z.2) w (hq0.mul hes.contDiffAt)
    refine hbase.congr_of_eventuallyEq ?_
    have hball : ball (0 : E4) (δ / 2) ∈ 𝓝 w.2 :=
      isOpen_ball.mem_nhds (by rw [hy]; exact mem_ball_self (half_pos hδ))
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, ball (0 : E4) (δ / 2),
      hball, Subset.rfl⟩] with z hz
    rw [sectorRadialTheta_of_le hδ (mem_ball_zero_iff.mp hz.2).le]
  · have hθ : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => sectorRadialTheta δ ‖z.2‖) w :=
      (contDiff_sectorRadialTheta δ).contDiffAt.comp (f := fun z : ℝ × E4 => ‖z.2‖) w
        ((contDiffAt_id.norm ℝ hy).comp (f := Prod.snd) w contDiffAt_snd)
    have hqt : ContDiffAt ℝ ∞ (fun z : ℝ × E4 =>
        sectorUnwindQuat p c_i c_j z.1 (sectorRadialTheta δ ‖z.2‖)) w :=
      hq.contDiffAt.comp (f := fun z : ℝ × E4 => (z.1, sectorRadialTheta δ ‖z.2‖)) w
        (contDiffAt_fst.prodMk hθ)
    exact he.contDiffAt.comp (f := fun z : ℝ × E4 =>
      sectorUnwindQuat p c_i c_j z.1 (sectorRadialTheta δ ‖z.2‖) * quatCoords.symm z.2) w
      (hqt.mul hes.contDiffAt)

private theorem contMDiff_sectorUnwindQ (p c_i c_j : Sphere) {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : unitInterval × E4 =>
        quatCoords (sectorUnwindQuat p c_i c_j (q.1 : ℝ) (sectorRadialTheta δ ‖q.2‖) *
          quatCoords.symm q.2)) :=
  (contDiff_sectorUnwindQ p c_i c_j hδ).contMDiff.comp
    (f := fun q : unitInterval × E4 => ((q.1 : ℝ), q.2))
    ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd)

private theorem contDiff_sectorUnwindQInv (p c_i c_j : Sphere) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun w : ℝ × E4 =>
      quatCoords (star (sectorUnwindQuat p c_i c_j w.1 (sectorRadialTheta δ ‖w.2‖)) *
        quatCoords.symm w.2)) := by
  let conjCLM : ℍ →L[ℝ] ℍ :=
    (show ℍ →ₗ[ℝ] ℍ from {
      toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }).mkContinuous 1 (by simp)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × ℝ => star (sectorUnwindQuat p c_i c_j z.1 z.2)) :=
    conjCLM.contDiff.comp (contDiff_sectorUnwindQuat p c_i c_j)
  have he : ContDiff ℝ ∞ (quatCoords : ℍ → E4) := quatCoords.toContinuousLinearEquiv.contDiff
  have hes : ContDiff ℝ ∞ (fun z : ℝ × E4 => quatCoords.symm z.2) :=
    quatCoords.toContinuousLinearEquiv.symm.contDiff.comp contDiff_snd
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hy : w.2 = 0
  · have hq0 : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => star (sectorUnwindQuat p c_i c_j z.1 0)) w :=
      hq.contDiffAt.comp (f := fun z : ℝ × E4 => (z.1, (0 : ℝ))) w
        (contDiffAt_fst.prodMk contDiffAt_const)
    have hbase : ContDiffAt ℝ ∞ (fun z : ℝ × E4 =>
        quatCoords (star (sectorUnwindQuat p c_i c_j z.1 0) * quatCoords.symm z.2)) w :=
      he.contDiffAt.comp (f := fun z : ℝ × E4 =>
        star (sectorUnwindQuat p c_i c_j z.1 0) * quatCoords.symm z.2) w (hq0.mul hes.contDiffAt)
    refine hbase.congr_of_eventuallyEq ?_
    have hball : ball (0 : E4) (δ / 2) ∈ 𝓝 w.2 :=
      isOpen_ball.mem_nhds (by rw [hy]; exact mem_ball_self (half_pos hδ))
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, ball (0 : E4) (δ / 2),
      hball, Subset.rfl⟩] with z hz
    rw [sectorRadialTheta_of_le hδ (mem_ball_zero_iff.mp hz.2).le]
  · have hθ : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => sectorRadialTheta δ ‖z.2‖) w :=
      (contDiff_sectorRadialTheta δ).contDiffAt.comp (f := fun z : ℝ × E4 => ‖z.2‖) w
        ((contDiffAt_id.norm ℝ hy).comp (f := Prod.snd) w contDiffAt_snd)
    have hqt : ContDiffAt ℝ ∞ (fun z : ℝ × E4 =>
        star (sectorUnwindQuat p c_i c_j z.1 (sectorRadialTheta δ ‖z.2‖))) w :=
      hq.contDiffAt.comp (f := fun z : ℝ × E4 => (z.1, sectorRadialTheta δ ‖z.2‖)) w
        (contDiffAt_fst.prodMk hθ)
    exact he.contDiffAt.comp (f := fun z : ℝ × E4 =>
      star (sectorUnwindQuat p c_i c_j z.1 (sectorRadialTheta δ ‖z.2‖)) * quatCoords.symm z.2) w
      (hqt.mul hes.contDiffAt)

private theorem contMDiff_sectorUnwindQInv (p c_i c_j : Sphere) {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : unitInterval × E4 =>
        quatCoords (star (sectorUnwindQuat p c_i c_j (q.1 : ℝ) (sectorRadialTheta δ ‖q.2‖)) *
          quatCoords.symm q.2)) :=
  (contDiff_sectorUnwindQInv p c_i c_j hδ).contMDiff.comp
    (f := fun q : unitInterval × E4 => ((q.1 : ℝ), q.2))
    ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd)

private theorem contMDiff_sectorUnwindM (c_j : Sphere) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : unitInterval × E4 =>
        if q.2 = 0 then (0 : E4) else
          mobiusBoost (c_j : E4) (Real.exp (sectorRadialTheta δ ‖q.2‖ *
            ((1 - (q.1 : ℝ)) * a + (q.1 : ℝ) * b))) q.2) := by
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : unitInterval × E4 => (q.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  intro q
  by_cases hy : q.2 = 0
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hball : ball (0 : E4) (δ / 2) ∈ 𝓝 q.2 :=
      isOpen_ball.mem_nhds (by rw [hy]; exact mem_ball_self (half_pos hδ))
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, ball (0 : E4) (δ / 2),
      hball, Subset.rfl⟩] with w hw
    split_ifs with hw0
    · exact hw0.symm
    · rw [sectorRadialTheta_of_le hδ (mem_ball_zero_iff.mp hw.2).le, zero_mul, Real.exp_zero,
        mobiusBoost_one]
  · have hnorm : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun w : unitInterval × E4 => ‖w.2‖) q :=
      (contDiffAt_id.norm ℝ hy).contMDiffAt.comp q contMDiffAt_snd
    have hθ : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun w : unitInterval × E4 => sectorRadialTheta δ ‖w.2‖) q :=
      (contDiff_sectorRadialTheta δ).contMDiff.contMDiffAt.comp q hnorm
    have hexp : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun w : unitInterval × E4 => Real.exp (sectorRadialTheta δ ‖w.2‖ *
          ((1 - (w.1 : ℝ)) * a + (w.1 : ℝ) * b))) q :=
      Real.contDiff_exp.contMDiff.contMDiffAt.comp q
        (hθ.mul (((contMDiffAt_const.sub (ht q)).mul contMDiffAt_const).add
          ((ht q).mul contMDiffAt_const)))
    have hmob := contMDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c_j)
      hexp contMDiffAt_snd (Real.exp_pos _) hy
    refine hmob.congr_of_eventuallyEq ?_
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, {z : E4 | z ≠ 0},
      isOpen_ne.mem_nhds hy, Subset.rfl⟩] with w hw
    simp only [show w.2 ≠ 0 from hw.2, ↓reduceIte]

private theorem contMDiff_sectorUnwindU {δ : ℝ} (hδ : 0 < δ) (B : Diffeotopy (𝓡 3) ∞ Sphere) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : unitInterval × E4 =>
        if q.2 = 0 then (0 : E4) else
          ‖q.2‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖q.2‖) 0 q.1,
            normalizeSphere q.2) : E4)) := by
  intro q
  by_cases hy : q.2 = 0
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hball : ball (0 : E4) (δ / 2) ∈ 𝓝 q.2 :=
      isOpen_ball.mem_nhds (by rw [hy]; exact mem_ball_self (half_pos hδ))
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, ball (0 : E4) (δ / 2),
      hball, Subset.rfl⟩] with w hw
    split_ifs with hw0
    · exact hw0.symm
    · have hB0 : ∀ u : Sphere, (B.toDiffeomorph (0, u)).2 = u := fun u => B.apply_zero u
      rw [radialUnitTransition_of_le (half_lt_self hδ) (mem_ball_zero_iff.mp hw.2).le,
        Set.Icc.convexComb_eq, hB0, normalizeSphere_apply hw0, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
  · have hnorm : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun w : unitInterval × E4 => ‖w.2‖) q :=
      (contDiffAt_id.norm ℝ hy).contMDiffAt.comp q contMDiffAt_snd
    have hτ : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡∂ 1) ∞
        (fun w : unitInterval × E4 =>
          Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖w.2‖) 0 w.1) q :=
      contMDiffAt_convexComb ((contMDiff_radialUnitTransition (δ / 2) δ).contMDiffAt.comp q hnorm)
        contMDiffAt_const contMDiffAt_fst
    have hns : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡 3) ∞
        (fun w : unitInterval × E4 => normalizeSphere w.2) q :=
      (contMDiffAt_normalizeSphere hy).comp q contMDiffAt_snd
    have hB : ContMDiffAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
        (fun w : unitInterval × E4 =>
          (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖w.2‖) 0 w.1,
            normalizeSphere w.2) : E4)) q :=
      contMDiff_coe_sphere.contMDiffAt.comp q (B.contMDiff.contMDiffAt.comp q (hτ.prodMk hns))
    refine (hnorm.smul hB).congr_of_eventuallyEq ?_
    filter_upwards [mem_nhds_prod_iff.mpr ⟨univ, Filter.univ_mem, {z : E4 | z ≠ 0},
      isOpen_ne.mem_nhds hy, Subset.rfl⟩] with w hw
    simp only [show w.2 ≠ 0 from hw.2, ↓reduceIte]
    rfl

theorem contMDiff_sectorUnwindFamilyFun (p c_i c_j : Sphere) (lam₁ lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B) := by
  have hQ := contMDiff_sectorUnwindQ p c_i c_j hδ
  have hM := contMDiff_sectorUnwindM c_j (Real.log lam₁) (Real.log lam₂) hδ
  have hU := contMDiff_sectorUnwindU hδ B
  have hnorm_Q : ∀ q : unitInterval × E4,
      ‖quatCoords (sectorUnwindQuat p c_i c_j (q.1 : ℝ) (sectorRadialTheta δ ‖q.2‖) *
        quatCoords.symm q.2)‖ = ‖q.2‖ := fun q => by
    simp only [quatCoords.norm_map, norm_mul, norm_sectorUnwindQuat, one_mul,
      quatCoords.symm.norm_map]
  have hcomp : sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B =
      (fun q : unitInterval × E4 =>
        sectorShiftDiffeo c_j
          ((fun w : unitInterval × E4 =>
            if w.2 = 0 then (0 : E4) else
              ‖w.2‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖w.2‖) 0 w.1,
                normalizeSphere w.2) : E4))
            (q.1, (fun w : unitInterval × E4 =>
              if w.2 = 0 then (0 : E4) else
                mobiusBoost (c_j : E4) (Real.exp (sectorRadialTheta δ ‖w.2‖ *
                  ((1 - (w.1 : ℝ)) * Real.log lam₁ + (w.1 : ℝ) * Real.log lam₂))) w.2)
              (q.1, quatCoords (sectorUnwindQuat p c_i c_j (q.1 : ℝ) (sectorRadialTheta δ ‖q.2‖) *
                quatCoords.symm q.2))))) := by
    funext q
    simp only [sectorUnwindFamilyFun, hnorm_Q]
  rw [hcomp]
  exact (sectorShiftDiffeo c_j).contMDiff.comp
    (hU.comp (contMDiff_fst.prodMk (hM.comp (contMDiff_fst.prodMk hQ))))

theorem contMDiff_sectorUnwindFamilyInv (p c_i c_j : Sphere) (lam₁ lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B) := by
  have hU := contMDiff_sectorUnwindU hδ B.symm
  have hM := contMDiff_sectorUnwindM c_j (-Real.log lam₁) (-Real.log lam₂) hδ
  have hQ := contMDiff_sectorUnwindQInv p c_i c_j hδ
  have hneg : ∀ (θ t : ℝ), -(θ * ((1 - t) * Real.log lam₁ + t * Real.log lam₂)) =
      θ * ((1 - t) * (-Real.log lam₁) + t * (-Real.log lam₂)) := fun _ _ => by ring
  have hcomp : sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B =
      (fun q : unitInterval × E4 =>
        (fun w : unitInterval × E4 =>
          quatCoords (star (sectorUnwindQuat p c_i c_j (w.1 : ℝ) (sectorRadialTheta δ ‖w.2‖)) *
            quatCoords.symm w.2))
          (q.1, (fun w : unitInterval × E4 =>
            if w.2 = 0 then (0 : E4) else
              mobiusBoost (c_j : E4) (Real.exp (sectorRadialTheta δ ‖w.2‖ *
                ((1 - (w.1 : ℝ)) * (-Real.log lam₁) + (w.1 : ℝ) * (-Real.log lam₂)))) w.2)
            (q.1, (fun w : unitInterval × E4 =>
              if w.2 = 0 then (0 : E4) else
                ‖w.2‖ • (B.symm (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖w.2‖) 0 w.1,
                  normalizeSphere w.2) : E4))
              (q.1, (sectorShiftDiffeo c_j).symm q.2)))) := by
    funext q
    simp only [sectorUnwindFamilyInv, hneg]
  rw [hcomp]
  exact hQ.comp (contMDiff_fst.prodMk (hM.comp (contMDiff_fst.prodMk
    (hU.comp (contMDiff_fst.prodMk ((sectorShiftDiffeo c_j).symm.contMDiff.comp contMDiff_snd))))))

theorem contMDiff_sectorUnwindDiffeotopy_toFun (p c_i c_j : Sphere) (lam₁ lam₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (B : Diffeotopy (𝓡 3) ∞ Sphere) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) ((𝓡∂ 1).prod (𝓡 4)) ∞
      (fun q : unitInterval × E4 =>
        (q.1, sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B
          (q.1, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B (0, q.2)))) := by
  have hF := contMDiff_sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ hδ B
  have hG := contMDiff_sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ hδ B
  have hG0 : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun x : E4 => sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B (0, x)) :=
    hG.comp (f := fun x : E4 => ((0 : unitInterval), x)) (contMDiff_const.prodMk contMDiff_id)
  exact contMDiff_fst.prodMk (hF.comp
    (f := fun q : unitInterval × E4 =>
      (q.1, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B (0, q.2)))
    (contMDiff_fst.prodMk (hG0.comp contMDiff_snd)))

theorem contMDiff_sectorUnwindDiffeotopy_invFun (p c_i c_j : Sphere) (lam₁ lam₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (B : Diffeotopy (𝓡 3) ∞ Sphere) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) ((𝓡∂ 1).prod (𝓡 4)) ∞
      (fun q : unitInterval × E4 =>
        (q.1, sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B
          (0, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B q))) := by
  have hF := contMDiff_sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ hδ B
  have hG := contMDiff_sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ hδ B
  have hF0 : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun y : E4 => sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B (0, y)) :=
    hF.comp (f := fun y : E4 => ((0 : unitInterval), y)) (contMDiff_const.prodMk contMDiff_id)
  exact contMDiff_fst.prodMk (hF0.comp hG)

/-- Global diffeotopy of `E4` unwinding the `j`-th sector. -/
def sectorUnwindDiffeotopy (p c_i c_j : Sphere) (lam₁ lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (B : Diffeotopy (𝓡 3) ∞ Sphere) : Diffeotopy (𝓡 4) ∞ E4 where
  toDiffeomorph :=
    { toFun := fun q => (q.1, sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B
        (q.1, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B (0, q.2)))
      invFun := fun q => (q.1, sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B
        (0, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B q))
      left_inv := fun q => by
        refine Prod.ext rfl ?_
        dsimp only
        rw [sectorUnwindFamily_left_inv, sectorUnwindFamily_right_inv]
      right_inv := fun q => by
        refine Prod.ext rfl ?_
        dsimp only
        rw [sectorUnwindFamily_left_inv, sectorUnwindFamily_right_inv]
      contMDiff_toFun := contMDiff_sectorUnwindDiffeotopy_toFun p c_i c_j lam₁ lam₂ hδ B
      contMDiff_invFun := contMDiff_sectorUnwindDiffeotopy_invFun p c_i c_j lam₁ lam₂ hδ B }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    rw [← Diffeomorph.coe_toEquiv]
    dsimp only [Equiv.coe_fn_mk]
    exact sectorUnwindFamily_right_inv p c_i c_j lam₁ lam₂ δ B 0 x

theorem sectorUnwindDiffeotopy_toDiffeomorph_snd (p c_i c_j : Sphere) (lam₁ lam₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (B : Diffeotopy (𝓡 3) ∞ Sphere) (t : unitInterval) (x : E4) :
    ((sectorUnwindDiffeotopy p c_i c_j lam₁ lam₂ hδ B).toDiffeomorph (t, x)).2 =
      sectorUnwindFamilyFun p c_i c_j lam₁ lam₂ δ B
        (t, sectorUnwindFamilyInv p c_i c_j lam₁ lam₂ δ B (0, x)) := by
  rw [← Diffeomorph.coe_toEquiv]
  dsimp only [sectorUnwindDiffeotopy, Equiv.coe_fn_mk]

private theorem sectorUnwindFamilyFun_one {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) (y : E4) :
    let i := e j
    let c_i := equatorCenter n i
    let c_j := equatorCenter n j
    let hε := equatorRadius_pos hn
    let P_i := chooseCompressionParams (links i) c_i hε
    let P_j := chooseCompressionParams (links i) c_j hε
    let δ := splitTransitionRadius n
    let B := splitPermSectorBoost hn links e j
    sectorUnwindFamilyFun P_j.pole c_i c_j P_i.lam P_j.lam δ B (1, y) =
      splitSectorDiffeo hn (links ∘ e) j y := by
  intro i c_i c_j hε P_i P_j δ B
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  dsimp only [sectorUnwindFamilyFun]
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h1, sectorUnwindQuat_one]
  have hrot : quatCoords (quatPath P_j.pole (-c_j) (sectorRadialTheta δ ‖y‖) *
      quatCoords.symm y) = rotPath P_j.pole (-c_j) (sectorRadialTheta δ ‖y‖) y := rfl
  rw [hrot]
  have hcomb : (1 - (1 : ℝ)) * Real.log P_i.lam + (1 : ℝ) * Real.log P_j.lam =
      Real.log P_j.lam := by ring
  rw [hcomb]
  have hU1 : ∀ w : E4, (if w = 0 then (0 : E4) else
      ‖w‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖w‖) 0 1,
        normalizeSphere w) : E4)) = w := fun w => by
    by_cases hw : w = 0
    · simp [hw]
    · have hB0 : ∀ u : Sphere, (B.toDiffeomorph (0, u)).2 = u := fun u => B.apply_zero u
      simp only [hw, ↓reduceIte]
      rw [Set.Icc.convexComb_one, hB0, normalizeSphere_apply hw, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
  rw [hU1, splitSectorDiffeo, Diffeomorph.coe_trans, Function.comp_apply]
  congr 1
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, ↓reduceIte]
    exact (radialCompressDiffeo_of_le P_j.pole c_j P_j.lam (half_pos hδ) (half_lt_self hδ)
      (by simp [(half_pos hδ).le])).symm
  · have hry : rotPath P_j.pole (-c_j) (sectorRadialTheta δ ‖y‖) y ≠ 0 := by
      intro h; exact hy ((rotPath P_j.pole (-c_j) (sectorRadialTheta δ ‖y‖)).injective
        (h.trans (map_zero _).symm))
    simp only [hry, ↓reduceIte]
    change mobiusBoost (c_j : E4) (Real.exp (sectorRadialTheta δ ‖y‖ * Real.log P_j.lam))
        (rotPath P_j.pole (-c_j) (sectorRadialTheta δ ‖y‖) y) =
      if y = 0 then 0 else mobiusBoost (c_j : E4)
        (Real.exp (Real.smoothTransition ((‖y‖ - δ / 2) / (δ - δ / 2)) * Real.log P_j.lam))
        (rotPath P_j.pole (-c_j) (Real.smoothTransition ((‖y‖ - δ / 2) / (δ - δ / 2))) y)
    simp only [hy, ↓reduceIte]
    rfl

private theorem sectorUnwindFamilyFun_small {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) (t : unitInterval) {y : E4}
    (hy : ‖y‖ ≤ splitTransitionRadius n) :
    let i := e j
    let c_i := equatorCenter n i
    let c_j := equatorCenter n j
    let hε := equatorRadius_pos hn
    let P_i := chooseCompressionParams (links i) c_i hε
    let P_j := chooseCompressionParams (links i) c_j hε
    let δ := splitTransitionRadius n
    let B := splitPermSectorBoost hn links e j
    sectorUnwindFamilyFun P_j.pole c_i c_j P_i.lam P_j.lam δ B (t, y) ∈
      openCone (c_j : E4) (equatorAlpha n) ∩ ball (0 : E4) (15 / 16) := by
  intro i c_i c_j hε P_i P_j δ B
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  dsimp only [sectorUnwindFamilyFun]
  set θy := sectorRadialTheta δ ‖y‖
  set y1 := quatCoords (sectorUnwindQuat P_j.pole c_i c_j (t : ℝ) θy * quatCoords.symm y)
  have hny1 : ‖y1‖ = ‖y‖ := by
    simp only [y1, quatCoords.norm_map, norm_mul, norm_sectorUnwindQuat, one_mul,
      quatCoords.symm.norm_map]
  set y2 : E4 := if y1 = 0 then 0 else
    mobiusBoost (c_j : E4) (Real.exp (θy * ((1 - (t : ℝ)) * Real.log P_i.lam +
      (t : ℝ) * Real.log P_j.lam))) y1
  have hny2 : ‖y2‖ = ‖y‖ := by
    by_cases h1 : y1 = 0
    · have hy0 : y = 0 := norm_eq_zero.mp (by rw [← hny1, h1, norm_zero])
      simp [y2, h1, hy0]
    · simp only [y2, h1, ↓reduceIte,
        norm_mobiusBoost (norm_eq_of_mem_sphere c_j) (Real.exp_pos _), hny1]
  set y3 : E4 := if y2 = 0 then 0 else
    ‖y2‖ • (B (Set.Icc.convexComb (radialUnitTransition (δ / 2) δ ‖y2‖) 0 t,
      normalizeSphere y2) : E4)
  have hny3 : ‖y3‖ = ‖y‖ := by
    by_cases h2 : y2 = 0
    · have hy0 : y = 0 := norm_eq_zero.mp (by rw [← hny2, h2, norm_zero])
      simp [y3, h2, hy0]
    · simp only [y3, h2, ↓reduceIte, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        norm_eq_of_mem_sphere, mul_one, hny2]
  rw [sectorShiftDiffeo_of_le c_j (by linarith)]
  refine ⟨add_smul_mem_openCone_of_norm_lt (norm_eq_of_mem_sphere c_j) (equatorAlpha_pos n)
    (equatorAlpha_lt_one hn) shiftDist_pos
    (lt_of_le_of_lt (hny3.trans_le hy) (splitTransitionRadius_lt_cone_bound hn)), ?_⟩
  rw [mem_ball_zero_iff]
  calc ‖y3 + shiftDist • (c_j : E4)‖ ≤ ‖y3‖ + ‖shiftDist • (c_j : E4)‖ := norm_add_le _ _
    _ = ‖y‖ + shiftDist := by
        rw [hny3, norm_smul, Real.norm_of_nonneg shiftDist_pos.le,
          norm_eq_of_mem_sphere c_j, mul_one]
    _ < 15 / 16 := by linarith [shiftDist_le_eighth]

/-- Per-sector compactly supported diffeotopy of `E4` supported inside
`openCone (equatorCenter n j) (equatorAlpha n) ∩ ball 0 (15 / 16)` that unwinds
`F_0 = S_j ∘ U_j(δ/2, δ) ∘ Q_i ∘ radialCompressDiffeo p c_i λ₁` to
`F_1 = splitSectorDiffeo hn (links ∘ e) j` on an open neighborhood of the input ball and surface
of `Filling.radial (links (e j)) (δ / 4)`. -/
theorem exists_sectorUnwind_diffeotopy {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) :
    let i := e j
    let c_i := equatorCenter n i
    let c_j := equatorCenter n j
    let hε := equatorRadius_pos hn
    let P_i := chooseCompressionParams (links i) c_i hε
    let P_j := chooseCompressionParams (links i) c_j hε
    let δ := splitTransitionRadius n
    let B := splitPermSectorBoost hn links e j
    let F0 : E4 → E4 := fun y =>
      sectorUnwindFamilyFun P_j.pole c_i c_j P_i.lam P_j.lam δ B (0, y)
    ∃ (Φ : Diffeotopy (𝓡 4) ∞ E4) (V : Set E4),
      IsOpen V ∧
      (closedBall (0 : E4) (δ / 4) ⊆ V) ∧
      ((links i).cone ∩ {y : E4 | δ / 4 ≤ ‖y‖} ⊆ V) ∧
      (∀ t : unitInterval, ∀ x : E4,
        x ∉ openCone (c_j : E4) (equatorAlpha n) ∩ ball (0 : E4) (15 / 16) → Φ (t, x) = x) ∧
      (∀ y ∈ V, Φ.final (F0 y) = splitSectorDiffeo hn (links ∘ e) j y) := by
  intro i c_i c_j hε P_i P_j δ B F0
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  let F := sectorUnwindFamilyFun P_j.pole c_i c_j P_i.lam P_j.lam δ B
  let D := sectorUnwindDiffeotopy P_j.pole c_i c_j P_i.lam P_j.lam hδ B
  have hF_cont : Continuous (fun y : E4 => F (0, y)) :=
    ((contMDiff_sectorUnwindFamilyFun P_j.pole c_i c_j P_i.lam P_j.lam hδ B).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous
  obtain ⟨W_S, K_S, hW_open, hK_comp, hsubW, hWK, hspec⟩ :=
    splitPermSectorBoost_spec_open hn links e j
  -- Key property 1: for `‖y‖ ≥ δ` and `normalizeSphere y ∈ K_S`, `F (t, y)` is independent of `t`
  -- and equals `splitSectorDiffeo hn (links ∘ e) j y`.
  have hF_ge : ∀ (t : unitInterval) {y : E4}, δ ≤ ‖y‖ → normalizeSphere y ∈ K_S →
      F (t, y) = sectorShiftDiffeo c_j (capCompressMap P_j.pole c_j P_j.lam y) := by
    intro t y hy_ge hyK
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hδ.trans_le hy_ge)
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hθ1 : sectorRadialTheta δ ‖y‖ = 1 := sectorRadialTheta_of_ge hδ hy_ge
    let uS : Sphere := normalizeSphere y
    have hy_eq : y = ‖y‖ • (uS : E4) := by
      rw [normalizeSphere_apply hy0, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
    obtain ⟨hv_cone, hv_eq⟩ := hspec t uS hyK
    dsimp only [F, sectorUnwindFamilyFun]
    rw [hθ1, sectorUnwindQuat_at_one, one_mul]
    have hy1_eq : quatCoords (rotTargetQuat P_j.pole (-c_j) * quatCoords.symm y) =
        rotPath P_j.pole (-c_j) 1 y := by
      rw [rotPath_apply, quatPath_one]
    rw [hy1_eq]
    have hry0 : rotPath P_j.pole (-c_j) 1 y ≠ 0 := by
      intro h; exact hy0 ((rotPath P_j.pole (-c_j) 1).injective (h.trans (map_zero _).symm))
    simp only [hry0, ↓reduceIte]
    let lam_t := Real.exp ((1 - (t : ℝ)) * Real.log P_i.lam + (t : ℝ) * Real.log P_j.lam)
    have hlam_t_pos : 0 < lam_t := Real.exp_pos _
    let v_t : Sphere := ⟨mobiusBoost (c_j : E4) lam_t (rotPath P_j.pole (-c_j) 1 (uS : E4)), by
      rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere c_j) hlam_t_pos,
        LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
    have hy2_eq : mobiusBoost (c_j : E4) lam_t (rotPath P_j.pole (-c_j) 1 y) =
        ‖y‖ • (v_t : E4) := by
      conv_lhs => rw [hy_eq]
      rw [map_smul, mobiusBoost_smul _ _ hny]
    have hny2 : ‖mobiusBoost (c_j : E4) lam_t (rotPath P_j.pole (-c_j) 1 y)‖ = ‖y‖ := by
      rw [hy2_eq, norm_smul, Real.norm_of_nonneg hny.le, norm_eq_of_mem_sphere, mul_one]
    have hy2_ne : mobiusBoost (c_j : E4) lam_t (rotPath P_j.pole (-c_j) 1 y) ≠ 0 :=
      norm_pos_iff.mp (hny2.symm ▸ hny)
    dsimp only [lam_t] at hy2_ne hny2 hy2_eq
    simp only [hy2_ne, ↓reduceIte]
    rw [hny2, radialUnitTransition_of_ge (half_lt_self hδ) hy_ge]
    have hconv : Set.Icc.convexComb (1 : unitInterval) 0 t = unitInterval.symm t := by
      apply Subtype.ext
      change (1 - (t : ℝ)) * (1 : ℝ) + (t : ℝ) * (0 : ℝ) = 1 - (t : ℝ)
      ring
    have hns2 : normalizeSphere
        (mobiusBoost (c_j : E4)
          (Real.exp ((1 - (t : ℝ)) * Real.log P_i.lam + (t : ℝ) * Real.log P_j.lam))
          (rotPath P_j.pole (-c_j) 1 y)) = v_t := by
      apply Subtype.ext
      rw [normalizeSphere_apply hy2_ne, hny2, hy2_eq, smul_smul, inv_mul_cancel₀ hny.ne', one_smul]
    rw [hconv, hns2, hv_eq]
    congr 1
    conv_rhs => rw [hy_eq]
    rw [capCompressMap_smul _ _ _ hny]
  have hF_one : ∀ y : E4, F (1, y) = splitSectorDiffeo hn (links ∘ e) j y :=
    sectorUnwindFamilyFun_one hn links e j
  have hF_small : ∀ (t : unitInterval) {y : E4}, ‖y‖ ≤ δ →
      F (t, y) ∈ openCone (c_j : E4) (equatorAlpha n) ∩ ball (0 : E4) (15 / 16) :=
    fun t _ hy => sectorUnwindFamilyFun_small hn links e j t hy
  -- Apply `SmoothIsotopy.exists_diffeotopy_apply_eq_of_forall_notMem`.
  let A₀ : Set E4 := F0 '' closedBall (0 : E4) δ
  let K_nbhd : Set E4 :=
    (fun q : ℝ × Sphere => q.1 • (q.2 : E4)) '' (Icc δ 1 ×ˢ K_S)
  let A : Set E4 := A₀ ∪ F0 '' K_nbhd
  let C : Set E4 := (openCone (c_j : E4) (equatorAlpha n) ∩ ball (0 : E4) (15 / 16))ᶜ
  have hA₀_comp : IsCompact A₀ := (isCompact_closedBall (0 : E4) δ).image hF_cont
  have hK_nbhd_comp : IsCompact K_nbhd :=
    (isCompact_Icc.prod hK_comp).image
      (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))
  have hA_comp : IsCompact A := hA₀_comp.union (hK_nbhd_comp.image hF_cont)
  have hC_closed : IsClosed C := ((isOpen_openCone _ _).inter isOpen_ball).isClosed_compl
  let SI := D.smoothIsotopy ContMDiffMap.id ⟨Manifold.IsImmersion.id, IsEmbedding.id⟩
  have hId : ∀ x : E4, (ContMDiffMap.id : C^∞⟮𝓡 4, E4; 𝓡 4, E4⟯) x = x := fun _ => rfl
  have hA₀C : ∀ t, ∀ x ∈ A₀, SI (t, x) ∉ C := by
    rintro t _ ⟨y, hy, rfl⟩
    simp only [C, mem_compl_iff, not_not, SI, Diffeotopy.smoothIsotopy_apply, hId]
    have hDy : (D.toDiffeomorph (t, F (0, y))).2 = F (t, y) := by
      dsimp only [D, F]
      rw [sectorUnwindDiffeotopy_toDiffeomorph_snd, sectorUnwindFamily_left_inv]
    change (D.toDiffeomorph (t, F (0, y))).2 ∈ _
    rw [hDy]
    exact hF_small t (mem_closedBall_zero_iff.mp hy)
  have hstat : ∀ t, ∀ x ∈ A, x ∉ A₀ → SI (t, x) = x := by
    intro t x hx hx0
    have hxK : x ∈ F0 '' K_nbhd := hx.resolve_left hx0
    obtain ⟨y, ⟨⟨r, u⟩, ⟨⟨hr_lo, -⟩, huK⟩, rfl⟩, rfl⟩ := hxK
    have hr_pos : 0 < r := hδ.trans_le hr_lo
    have hnr : ‖r • (u : E4)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere, mul_one]
    have hns : normalizeSphere (r • (u : E4)) = u := by
      apply Subtype.ext
      rw [normalizeSphere_apply (norm_pos_iff.mp (hnr.symm ▸ hr_pos)), hnr, smul_smul,
        inv_mul_cancel₀ hr_pos.ne', one_smul]
    simp only [SI, Diffeotopy.smoothIsotopy_apply, hId]
    dsimp only [D, F0]
    rw [sectorUnwindDiffeotopy_toDiffeomorph_snd, sectorUnwindFamily_left_inv]
    change F (t, r • (u : E4)) = F (0, r • (u : E4))
    rw [hF_ge t (hnr.symm ▸ hr_lo) (hns.symm ▸ huK),
      hF_ge 0 (hnr.symm ▸ hr_lo) (hns.symm ▸ huK)]
  obtain ⟨Φ, -, -, -, hΦA, hΦC⟩ :=
    SI.exists_diffeotopy_apply_eq_of_forall_notMem (m := (⊤ : ℕ∞)) hA₀_comp hA_comp hC_closed
      hA₀C hstat (by simp) (by simp)
  -- Build open neighborhood `V` of `closedBall 0 (δ / 4)` and `(links i).cone ∩ {δ/4 ≤ ‖y‖}`.
  let V : Set E4 := ball (0 : E4) δ ∪ {y : E4 | δ / 2 < ‖y‖ ∧ normalizeSphere y ∈ W_S}
  have hV_open : IsOpen V := isOpen_ball.union (isOpen_radialSphereSector (half_pos hδ) hW_open)
  refine ⟨Φ, V, hV_open, fun y hy => Or.inl (mem_ball_zero_iff.mpr (by
    have := mem_closedBall_zero_iff.mp hy; linarith)), fun y hy => ?_,
    fun t x hx => hΦC t x hx, fun y hyV => ?_⟩
  · rcases lt_or_ge ‖y‖ δ with hlt | hge
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · refine Or.inr ⟨by linarith, hsubW ?_⟩
      have hy0 : y ≠ 0 := norm_pos_iff.mp (hδ.trans_le hge)
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine ⟨?_, (normalizeSphere y).property⟩
      rw [normalizeSphere_apply hy0]
      exact ((links i).smul_mem_cone ‖y‖⁻¹ (inv_pos.mpr hny) y).mpr hy.1
  · have hΦ_on_A : ∀ x ∈ A, Φ.final x = D.final x := fun x hx => by
      have h1 : Φ (1, x) = SI (unitInterval.smoothTransition (1 : ℝ), x) := by
        simpa only [hId, Set.Icc.coe_one] using hΦA 1 x hx
      rw [Diffeotopy.final_apply, h1, unitInterval.smoothTransition_one]
      simp only [SI, Diffeotopy.smoothIsotopy_apply, hId]
      exact (D.final_apply x).symm
    rcases le_or_gt ‖y‖ δ with hle | hgt
    · have hyA : F0 y ∈ A := Or.inl ⟨y, mem_closedBall_zero_iff.mpr hle, rfl⟩
      rw [hΦ_on_A _ hyA, Diffeotopy.final_apply]
      dsimp only [D, F0]
      rw [sectorUnwindDiffeotopy_toDiffeomorph_snd, sectorUnwindFamily_left_inv]
      exact hF_one y
    · have hyW : normalizeSphere y ∈ W_S := by
        rcases hyV with hb | ⟨-, hw⟩
        · exact (not_lt_of_ge hgt.le (mem_ball_zero_iff.mp hb)).elim
        · exact hw
      have hyK : normalizeSphere y ∈ K_S := hWK hyW
      rcases le_or_gt ‖y‖ 1 with hle1 | hgt1
      · have hy0 : y ≠ 0 := norm_pos_iff.mp (hδ.trans hgt)
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hyK_nbhd : y ∈ K_nbhd :=
          ⟨(‖y‖, normalizeSphere y), ⟨⟨hgt.le, hle1⟩, hyK⟩, by
            dsimp only
            rw [normalizeSphere_apply hy0, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]⟩
        have hyA : F0 y ∈ A := Or.inr ⟨y, hyK_nbhd, rfl⟩
        rw [hΦ_on_A _ hyA, Diffeotopy.final_apply]
        dsimp only [D, F0]
        rw [sectorUnwindDiffeotopy_toDiffeomorph_snd, sectorUnwindFamily_left_inv]
        exact hF_one y
      · -- For `‖y‖ > 1`, `F0 y = capCompressMap P_j.pole c_j P_j.lam y` has norm `> 1 ≥ 15/16`,
        -- so `Φ.final` fixes `F0 y`, and `F0 y = F (1, y) = splitSectorDiffeo hn (links ∘ e) j y`.
        have hF0_eq : F0 y = sectorShiftDiffeo c_j (capCompressMap P_j.pole c_j P_j.lam y) :=
          hF_ge 0 hgt.le hyK
        have hF1_eq : F (1, y) = sectorShiftDiffeo c_j (capCompressMap P_j.pole c_j P_j.lam y) :=
          hF_ge 1 hgt.le hyK
        have hnorm_F0 : 15 / 16 ≤ ‖F0 y‖ := by
          rw [hF0_eq, sectorShiftDiffeo_of_ge c_j (by
            rw [norm_capCompressMap P_j.pole c_j P_j.lam_pos]; linarith),
            norm_capCompressMap P_j.pole c_j P_j.lam_pos]
          linarith
        have hnotC : F0 y ∈ C := fun hmem =>
          not_lt_of_ge hnorm_F0 (mem_ball_zero_iff.mp hmem.2)
        rw [Diffeotopy.final_apply, hΦC 1 (F0 y) hnotC, hF0_eq, ← hF1_eq, hF_one]

private def splitPermScaleFlow : Diffeotopy (𝓡 4) ∞ E4 :=
  radialScaleFlow (a₁ := 59 / 64) (b := 15 / 16) (c := Real.log 2) (by norm_num) (by norm_num)

private def splitPermStepBDiffeotopy {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) : Diffeotopy (𝓡 4) ∞ E4 :=
  (radialSpherePushDiffeotopy (splitPermRotDiffeotopy hn links e)
    (s₁ := splitTransitionRadius n / 4) (s₂ := splitTransitionRadius n / 2)
    (r₁ := 15 / 16) (r₂ := 31 / 32)
    (by linarith [splitTransitionRadius_pos hn]) (by linarith [splitTransitionRadius_pos hn])
    (by norm_num) (by norm_num)
    (by linarith [splitTransitionRadius_le_quarter n])).transDiffeomorph
    (radialSphereDiffeo (splitPermBoostDiffeotopy hn links e)
      (r₁ := 15 / 16) (r₂ := 31 / 32) (by norm_num) (by norm_num))

private def splitPermStepDPiece {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (j : Fin n) : Diffeotopy (𝓡 4) ∞ E4 :=
  (radialSpherePushDiffeotopy (splitPermSectorBoost hn links e j)
    (s₁ := splitTransitionRadius n / 2) (s₂ := splitTransitionRadius n)
    (r₁ := 15 / 16) (r₂ := 31 / 32)
    (half_pos (splitTransitionRadius_pos hn)) (half_lt_self (splitTransitionRadius_pos hn))
    (by norm_num) (by norm_num)
    (by linarith [splitTransitionRadius_le_quarter n])).transDiffeomorph
    (sectorShiftDiffeo (equatorCenter n j))

private theorem splitPerm_stepA_scale {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (Φ_perm : Diffeotopy (𝓡 3) ∞ Sphere) (carG : Set E4) (fG : E4 → E2)
    (hG'car : carG = radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
      (by norm_num : (15 / 16 : ℝ) < 31 / 32) ''
        ((fun y : E4 => (1 / 2 : ℝ) • y) '' (splitInnerMulti hn links).surface.carrier))
    (hG'f : ∀ᶠ x in 𝓝ˢ carG,
      fG x = (splitInnerMulti hn links).surface.f
        ((2 : ℝ) • (radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
          (by norm_num : (15 / 16 : ℝ) < 31 / 32)).symm x)) :
    let σ_flow := splitPermScaleFlow
    let σ := σ_flow.final
    let Ψ_perm := radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
      (by norm_num : (15 / 16 : ℝ) < 31 / 32)
    (∀ (t : unitInterval) {x : E4}, 15 / 16 ≤ ‖x‖ → σ_flow.symm (t, x) = x) ∧
    (∀ {y : E4}, ‖y‖ ≤ 57 / 64 → σ y = (1 / 2 : ℝ) • y) ∧
    (∀ x : E4, σ x ∈ carG ↔ x ∈ Ψ_perm '' (splitInnerMulti hn links).surface.carrier) ∧
    (∀ᶠ x in 𝓝ˢ (Ψ_perm '' (splitInnerMulti hn links).surface.carrier),
      fG (σ x) = (splitInnerMulti hn links).surface.f (Ψ_perm.symm x)) := by
  intro σ_flow σ Ψ_perm
  have hr1_pos : (0 : ℝ) < 15 / 16 := by norm_num
  have hr12 : (15 / 16 : ℝ) < 31 / 32 := by norm_num
  let F_src := splitInnerMulti hn links
  have hσ_fix : ∀ (t : unitInterval) {x : E4}, 15 / 16 ≤ ‖x‖ → σ_flow (t, x) = x :=
    fun t _ hx => radialScaleFlow_eq_self (by norm_num) (by norm_num) t hx
  have hσ_symm_fix : ∀ (t : unitInterval) {x : E4}, 15 / 16 ≤ ‖x‖ → σ_flow.symm (t, x) = x :=
    fun t x hx => by
      have h1 := hσ_fix t hx
      exact (congrArg (fun z => σ_flow.symm (t, z)) h1).symm.trans (σ_flow.symm_apply_apply_mk t x)
  have hσ_le : ∀ {y : E4}, ‖y‖ ≤ 57 / 64 → σ y = (1 / 2 : ℝ) • y := fun {y} hy => by
    have h := radialScaleFlow_final_of_le (a := 57 / 64) (a₁ := 59 / 64) (b := 15 / 16)
      (c := Real.log 2) (by norm_num) (by norm_num) (by norm_num) (Real.log_pos one_lt_two) hy
    rw [Real.exp_neg, Real.exp_log two_pos] at h
    change (radialScaleFlow (a₁ := 59 / 64) (b := 15 / 16) (c := Real.log 2)
      (by norm_num) (by norm_num)).final y = (1 / 2 : ℝ) • y
    simpa only [one_div] using h
  have hσ_symm_le : ∀ {z : E4}, ‖z‖ ≤ 57 / 128 → σ.symm z = (2 : ℝ) • z := fun {z} hz => by
    have h2 : ‖(2 : ℝ) • z‖ ≤ 57 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; linarith
    have h := hσ_le h2
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
    exact (congrArg σ.symm h).symm.trans (σ.symm_apply_apply _)
  have hΨ_comm_σ : ∀ z : E4, Ψ_perm.symm (σ z) = σ (Ψ_perm.symm z) := fun z => by
    rcases le_or_gt (15 / 16 : ℝ) ‖z‖ with hge | hlt
    · have hσz : σ z = z := by rw [Diffeotopy.final_apply]; exact hσ_fix 1 hge
      have hnz : 15 / 16 ≤ ‖Ψ_perm.symm z‖ := by
        rw [norm_radialSphereDiffeo_symm Φ_perm hr1_pos hr12]; exact hge
      have hσpz : σ (Ψ_perm.symm z) = Ψ_perm.symm z := by
        rw [Diffeotopy.final_apply]; exact hσ_fix 1 hnz
      rw [hσz, hσpz]
    · have hσz_lt : ‖σ z‖ < 15 / 16 := by
        by_contra hge; push Not at hge
        have hfix : σ (σ z) = σ z := by rw [Diffeotopy.final_apply]; exact hσ_fix 1 hge
        have hzeq : σ z = z := σ.injective hfix
        rw [hzeq] at hge; linarith
      rw [radialSphereDiffeo_symm_of_le Φ_perm hr1_pos hr12 hσz_lt.le,
        radialSphereDiffeo_symm_of_le Φ_perm hr1_pos hr12 hlt.le]
  have hF_src_cone : ∀ x : E4, 7 / 8 ≤ ‖x‖ →
      F_src.surface.f x = (splitInputsMulti hn links).f x ∧
      (x ∈ F_src.surface.carrier ↔ x ∈ (splitInputsMulti hn links).cone) := fun x hx => by
    constructor
    · by_cases h : ∃ i : Fin n, x ∈ openCone (equatorCenter n i : E4) (equatorAlpha n)
      · obtain ⟨i, hi⟩ := h
        change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x =
          equatorPiecewise (fun j =>
            (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) x
        rw [equatorPiecewise_of_mem hn _ i hi, equatorPiecewise_of_mem hn _ i hi]
        exact (splitSectorPiece_end_ge hn links i hx).1
      · push Not at h
        change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x =
          equatorPiecewise (fun j =>
            (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) x
        rw [equatorPiecewise_of_notMem _ h, equatorPiecewise_of_notMem _ h]
    · change x ∈ ⋃ i : Fin n, (splitSectorPiece hn links i).surface.carrier ↔
        x ∈ ⋃ i : Fin n, (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).cone
      simp only [mem_iUnion]
      exact exists_congr fun i => (splitSectorPiece_end_ge hn links i hx).2
  have h2σ_rad : ∀ {z : E4}, 57 / 64 < ‖z‖ →
      ∃ r : ℝ, 0 < r ∧ 7 / 8 ≤ ‖(2 : ℝ) • σ z‖ ∧ (2 : ℝ) • σ z = (2 / r) • z := by
    intro z hgt
    have hσz_ge : 57 / 128 ≤ ‖σ z‖ := by
      by_contra hlt; push Not at hlt
      have h := hσ_symm_le hlt.le
      rw [σ.symm_apply_apply] at h
      have hn' := congrArg norm h
      rw [norm_smul, Real.norm_of_nonneg two_pos.le] at hn'
      linarith
    have h2σz_ge : 7 / 8 ≤ ‖(2 : ℝ) • σ z‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; linarith
    have hσz0 : σ z ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨r, hr1', hrad⟩ := radialScaleFlow_final_radial (a₁ := 59 / 64) (b := 15 / 16)
      (c := Real.log 2) (by norm_num) (by norm_num) (Real.log_pos one_lt_two) hσz0
    change σ.symm (σ z) = r • σ z at hrad
    rw [σ.symm_apply_apply] at hrad
    refine ⟨r, by linarith, h2σz_ge, ?_⟩
    conv_rhs => rw [hrad]
    rw [smul_smul, div_mul_cancel₀ 2 (by linarith)]
  have hA_car : ∀ x : E4, σ x ∈ carG ↔ x ∈ Ψ_perm '' F_src.surface.carrier := by
    intro x
    rw [hG'car]
    have hmem1 : σ x ∈ Ψ_perm '' ((fun y : E4 => (1 / 2 : ℝ) • y) '' F_src.surface.carrier) ↔
        (2 : ℝ) • Ψ_perm.symm (σ x) ∈ F_src.surface.carrier := by
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
        have hy' : (1 / 2 : ℝ) • y = Ψ_perm.symm (σ x) := by
          rw [← hxy, Ψ_perm.symm_apply_apply]
        rw [← hy', smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
        exact hy
      · intro h2
        refine ⟨(1 / 2 : ℝ) • ((2 : ℝ) • Ψ_perm.symm (σ x)), ⟨_, h2, rfl⟩, ?_⟩
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, Ψ_perm.apply_symm_apply]
    have hmem2 : x ∈ Ψ_perm '' F_src.surface.carrier ↔ Ψ_perm.symm x ∈ F_src.surface.carrier := by
      simp only [mem_image]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, Ψ_perm.apply_symm_apply x⟩⟩
    rw [hmem1, hmem2, hΨ_comm_σ]
    set z := Ψ_perm.symm x
    rcases le_or_gt ‖z‖ (57 / 64 : ℝ) with hle | hgt
    · rw [hσ_le hle, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    · obtain ⟨r, hrpos, h2σz_ge, hzeq⟩ := h2σ_rad hgt
      rw [(hF_src_cone _ h2σz_ge).2, (hF_src_cone z (by linarith)).2, hzeq,
        (splitInputsMulti hn links).smul_mem_cone (2 / r) (div_pos two_pos hrpos) z]
  have hA_f : ∀ᶠ x in 𝓝ˢ (Ψ_perm '' F_src.surface.carrier),
      fG (σ x) = F_src.surface.f (Ψ_perm.symm x) := by
    have hpull : ∀ᶠ x in 𝓝ˢ (Ψ_perm '' F_src.surface.carrier),
        fG (σ x) = F_src.surface.f ((2 : ℝ) • Ψ_perm.symm (σ x)) := by
      rw [eventually_nhdsSet_iff_forall]
      intro x hx
      exact σ.continuous.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.mp hG'f (σ x) ((hA_car x).mpr hx))
    rw [eventually_nhdsSet_iff_forall] at hpull ⊢
    intro x hx
    filter_upwards [hpull x hx] with w hw
    rw [hw, hΨ_comm_σ]
    set z := Ψ_perm.symm w
    rcases le_or_gt ‖z‖ (57 / 64 : ℝ) with hle | hgt
    · rw [hσ_le hle, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    · obtain ⟨r, hrpos, h2σz_ge, hzeq⟩ := h2σ_rad hgt
      rw [(hF_src_cone _ h2σz_ge).1, (hF_src_cone z (by linarith)).1, hzeq,
        (splitInputsMulti hn links).f_smul (2 / r) (div_pos two_pos hrpos) z]
  exact ⟨hσ_symm_fix, hσ_le, hA_car, hA_f⟩

private theorem splitPerm_stepD_props {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) :
    (∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∉ openCone (equatorCenter n j : E4) (equatorAlpha n) →
      splitPermStepDPiece hn links e j (t, x) = x) ∧
    (∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) →
      splitPermStepDPiece hn links e j (t, x) ∈
        openCone (equatorCenter n j : E4) (equatorAlpha n)) ∧
    (∀ (t : unitInterval) {x : E4}, 31 / 32 ≤ ‖x‖ →
      compDiffeotopy (splitPermStepDPiece hn links e) (t, x) = x) := by
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  have hr1_pos : (0 : ℝ) < 15 / 16 := by norm_num
  have hr12 : (15 / 16 : ℝ) < 31 / 32 := by norm_num
  have hfix_cone : ∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∉ openCone (equatorCenter n j : E4) (equatorAlpha n) →
      splitPermStepDPiece hn links e j (t, x) = x := by
    intro j t x hx
    let S_j := sectorShiftDiffeo (equatorCenter n j)
    let Bj := splitPermSectorBoost hn links e j
    let z := S_j.symm x
    have hz_not : z ∉ openCone (equatorCenter n j : E4) (equatorAlpha n) := fun hz => by
      apply hx
      have hxz : S_j z = x := S_j.apply_symm_apply x
      rw [← hxz, sectorShiftDiffeo_apply]
      exact add_smul_mem_openCone (norm_eq_of_mem_sphere _) (equatorAlpha_pos n).le
        (equatorAlpha_lt_one hn).le hz (mul_nonneg (radialCutoff_nonneg _) shiftDist_pos.le)
    change (radialSpherePushDiffeotopy Bj (half_pos hδ) (half_lt_self hδ) hr1_pos hr12
      (by linarith)).transDiffeomorph S_j (t, x) = x
    rw [Diffeotopy.transDiffeomorph_apply]
    have hfix_z : radialSpherePushDiffeotopy Bj (half_pos hδ) (half_lt_self hδ) hr1_pos hr12
        (by linarith) (t, z) = z := by
      let Ψ0 := radialSphereDiffeo Bj hr1_pos hr12
      have hΨ0_z : Ψ0.symm z = z := by
        apply Ψ0.injective
        simp only [Diffeomorph.coe_toEquiv]
        rw [Ψ0.apply_symm_apply, radialSphereDiffeo_apply, radialSphereFun]
        split_ifs with hz0
        · exact hz0
        · have hns_not : (normalizeSphere z : E4) ∉
              openCone (equatorCenter n j : E4) (equatorAlpha n) := fun hmem =>
            hz_not (by
              have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
              have := (smul_mem_openCone hnz).mpr hmem
              rwa [normalizeSphere_apply hz0, smul_smul, mul_inv_cancel₀ hnz.ne', one_smul] at this)
          rw [splitPermSectorBoost_eq_self_of_notMem hn links e j _ hns_not,
            normalizeSphere_apply hz0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0),
            one_smul]
      change radialSpherePushFun Bj (δ / 2) δ (15 / 16) (31 / 32) (t, Ψ0.symm z) = z
      rw [hΨ0_z]
      unfold radialSpherePushFun
      split_ifs with hz0
      · exact hz0.symm
      · have hns_not : (normalizeSphere z : E4) ∉
            openCone (equatorCenter n j : E4) (equatorAlpha n) := fun hmem =>
          hz_not (by
            have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            have := (smul_mem_openCone hnz).mpr hmem
            rwa [normalizeSphere_apply hz0, smul_smul, mul_inv_cancel₀ hnz.ne', one_smul] at this)
        rw [splitPermSectorBoost_eq_self_of_notMem hn links e j _ hns_not,
          normalizeSphere_apply hz0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0),
          one_smul]
    rw [hfix_z, S_j.apply_symm_apply]
  have hmaps : ∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) →
      splitPermStepDPiece hn links e j (t, x) ∈
        openCone (equatorCenter n j : E4) (equatorAlpha n) := by
    intro j t x hx
    by_contra hnot
    have hback : ((splitPermStepDPiece hn links e j).timeSlice t)
        (splitPermStepDPiece hn links e j (t, x)) =
        ((splitPermStepDPiece hn links e j).timeSlice t) x := by
      simpa only [Diffeotopy.timeSlice_apply] using hfix_cone j t _ hnot
    have heq : splitPermStepDPiece hn links e j (t, x) = x :=
      ((splitPermStepDPiece hn links e j).timeSlice t).injective hback
    rw [heq] at hnot
    exact hnot hx
  have hfix_norm : ∀ (t : unitInterval) {x : E4}, 31 / 32 ≤ ‖x‖ →
      compDiffeotopy (splitPermStepDPiece hn links e) (t, x) = x :=
    fun t x hx => compDiffeotopy_eq_self_of_forall (splitPermStepDPiece hn links e) t fun j => by
      change (radialSpherePushDiffeotopy (splitPermSectorBoost hn links e j) (half_pos hδ)
        (half_lt_self hδ) hr1_pos hr12 (by linarith)).transDiffeomorph
        (sectorShiftDiffeo (equatorCenter n j)) (t, x) = x
      rw [Diffeotopy.transDiffeomorph_apply, sectorShiftDiffeo_symm_of_ge _ (by linarith),
        radialSpherePushDiffeotopy_eq_self _ _ _ _ _ _ t hx,
        sectorShiftDiffeo_of_ge _ (by linarith)]
  exact ⟨hfix_cone, hmaps, hfix_norm⟩

private theorem splitPerm_sector_action {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (D_E_piece : Fin n → Diffeotopy (𝓡 4) ∞ E4) (V_E : Fin n → Set E4)
    (hD_E_fix_cone : ∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∉ openCone (equatorCenter n j : E4) (equatorAlpha n) → D_E_piece j (t, x) = x)
    (hD_E_maps : ∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) →
      D_E_piece j (t, x) ∈ openCone (equatorCenter n j : E4) (equatorAlpha n))
    (hD_E_final : ∀ (j : Fin n), ∀ y ∈ V_E j, (D_E_piece j).final
      (sectorUnwindFamilyFun
        (chooseCompressionParams (links (e j)) (equatorCenter n j) (equatorRadius_pos hn)).pole
        (equatorCenter n (e j)) (equatorCenter n j)
        (chooseCompressionParams (links (e j)) (equatorCenter n (e j)) (equatorRadius_pos hn)).lam
        (chooseCompressionParams (links (e j)) (equatorCenter n j) (equatorRadius_pos hn)).lam
        (splitTransitionRadius n) (splitPermSectorBoost hn links e j) (0, y)) =
      splitSectorDiffeo hn (links ∘ e) j y)
    (j : Fin n) (y : E4) (hyV : y ∈ V_E j)
    (hx_tight : splitSectorDiffeo hn links (e j) y ∈
      openCone (equatorCenter n (e j) : E4) (splitSectorTightAlpha hn links (e j)))
    (hx_norm : splitTransitionRadius n / 2 ≤ ‖splitSectorDiffeo hn links (e j) y‖) :
    let Φ_perm := (splitPermRotDiffeotopy hn links e).trans (splitPermBoostDiffeotopy hn links e)
    let Ψ_perm := radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
      (by norm_num : (15 / 16 : ℝ) < 31 / 32)
    (compDiffeotopy D_E_piece).final
      ((compDiffeotopy (splitPermStepDPiece hn links e)).final
        ((splitPermStepBDiffeotopy hn links e).final
          (Ψ_perm (splitSectorDiffeo hn links (e j) y)))) =
    splitSectorDiffeo hn (links ∘ e) j y := by
  intro Φ_perm Ψ_perm
  let i := e j
  let x := splitSectorDiffeo hn links i y
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  have hr1_pos : (0 : ℝ) < 15 / 16 := by norm_num
  have hr12 : (15 / 16 : ℝ) < 31 / 32 := by norm_num
  let Φ_rot := splitPermRotDiffeotopy hn links e
  let Φ_boost := splitPermBoostDiffeotopy hn links e
  let Ψ_boost := radialSphereDiffeo Φ_boost hr1_pos hr12
  let Ψ_rot_in := radialSphereDiffeo Φ_rot (r₁ := δ / 4) (r₂ := δ / 2) (by linarith) (by linarith)
  have hD_B_final : (splitPermStepBDiffeotopy hn links e).final (Ψ_perm x) =
      Ψ_boost (Ψ_rot_in x) := by
    rw [radialSphereDiffeo_trans Φ_rot Φ_boost hr1_pos hr12]
    change ((radialSpherePushDiffeotopy Φ_rot (s₁ := δ / 4) (s₂ := δ / 2) (r₁ := 15 / 16)
      (r₂ := 31 / 32) (by linarith) (by linarith) hr1_pos hr12 (by linarith)).transDiffeomorph
      Ψ_boost).final (Ψ_boost (radialSphereDiffeo Φ_rot hr1_pos hr12 x)) = Ψ_boost (Ψ_rot_in x)
    rw [Diffeotopy.final_apply, Diffeotopy.transDiffeomorph_apply,
      Ψ_boost.symm_apply_apply, ← Diffeotopy.final_apply,
      radialSpherePushDiffeotopy_final Φ_rot _ _ _ _ _ x]
  let c_i := equatorCenter n i
  let c_j := equatorCenter n j
  let hε := equatorRadius_pos hn
  let P_i := chooseCompressionParams (links i) c_i hε
  let P_j := chooseCompressionParams (links i) c_j hε
  let Q := splitPermRotIsometry hn links e i
  let S_j := sectorShiftDiffeo c_j
  let Bj := splitPermSectorBoost hn links e j
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hns_tight : (normalizeSphere x : E4) ∈
      openCone (c_i : E4) (splitSectorTightAlpha hn links i) := by
    rw [normalizeSphere_apply hx0]
    exact (smul_mem_openCone (inv_pos.mpr hnx)).mpr hx_tight
  have hΨ_rot_in_x : Ψ_rot_in x = Q x := by
    rw [radialSphereDiffeo_of_ge Φ_rot (by linarith) (by linarith) hx_norm,
      splitPermRotDiffeotopy_final_eq hn links e i _ hns_tight,
      splitPermRotSphereDiffeo_apply, normalizeSphere_apply hx0, map_smul, smul_smul,
      mul_inv_cancel₀ hnx.ne', one_smul]
  have hQ_c : Q (c_i : E4) = (c_j : E4) := by
    simpa only [i, Equiv.symm_apply_apply] using splitPermRotIsometry_center hn links e i
  have hQx_cone : Q x ∈ openCone (c_j : E4) (equatorAlpha n) := by
    have hx_cone : x ∈ openCone (c_i : E4) (equatorAlpha n) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (splitSectorTightAlpha_spec hn links i).1.le (norm_nonneg x)) hx_tight
    change equatorAlpha n * ‖Q x‖ < ⟪Q x, (c_j : E4)⟫
    rw [← hQ_c, Q.norm_map, Q.inner_map_map]
    exact hx_cone
  let Ψ_Bj_out := radialSphereDiffeo Bj hr1_pos hr12
  let Ψ_Bj_in := radialSphereDiffeo Bj (half_pos hδ) (half_lt_self hδ)
  have hΨ_boost_eq : Ψ_boost (Q x) = Ψ_Bj_out (Q x) := by
    rw [radialSphereDiffeo_apply, radialSphereDiffeo_apply, radialSphereFun, radialSphereFun]
    split_ifs with hq0
    · rfl
    · have hns_q : (normalizeSphere (Q x) : E4) ∈ openCone (c_j : E4) (equatorAlpha n) := by
        rw [normalizeSphere_apply hq0]
        exact (smul_mem_openCone (inv_pos.mpr (norm_pos_iff.mpr hq0))).mpr hQx_cone
      rw [splitPermBoostDiffeotopy_apply_of_mem hn links e j _ hns_q]
  have hΨ_boost_cone : Ψ_boost (Q x) ∈ openCone (c_j : E4) (equatorAlpha n) := by
    rw [hΨ_boost_eq, radialSphereDiffeo_apply, radialSphereFun]
    have hq0 : Q x ≠ 0 := by intro h; exact hx0 (Q.injective (h.trans (map_zero Q).symm))
    simp only [hq0, ↓reduceIte]
    have hns_q : (normalizeSphere (Q x) : E4) ∈ openCone (c_j : E4) (equatorAlpha n) := by
      rw [normalizeSphere_apply hq0]
      exact (smul_mem_openCone (inv_pos.mpr (norm_pos_iff.mpr hq0))).mpr hQx_cone
    exact (smul_mem_openCone (norm_pos_iff.mpr hq0)).mpr
      (splitPermSectorBoost_mapsTo_openCone hn links e j _ hns_q)
  set rc := radialCompressDiffeo P_i.pole c_i P_i.lam (r₁ := δ / 2) (r₂ := δ)
    (half_pos hδ) (half_lt_self hδ) y
  have hQx_eq : Q x = S_j (Q rc) := by
    have h1 := sectorShiftDiffeo_linearIsometry Q c_i rc
    have hsc : (⟨Q (c_i : E4), by
        rw [mem_sphere_zero_iff_norm, Q.norm_map, norm_eq_of_mem_sphere]⟩ : Sphere) = c_j :=
      Subtype.ext hQ_c
    rw [hsc] at h1
    exact h1
  have hcomm_S_Bj : Ψ_Bj_out (S_j (Q rc)) = S_j (Ψ_Bj_out (Q rc)) := by
    rcases le_or_gt (3 / 4 : ℝ) ‖Q rc‖ with hge | hlt
    · rw [sectorShiftDiffeo_of_ge c_j hge,
        sectorShiftDiffeo_of_ge c_j (by rw [norm_radialSphereDiffeo]; exact hge)]
    · have hS_le : ‖S_j (Q rc)‖ ≤ 15 / 16 := by
        rw [sectorShiftDiffeo_apply]
        calc ‖Q rc + (radialCutoff ‖Q rc‖ * shiftDist) • (c_j : E4)‖
            ≤ ‖Q rc‖ + ‖(radialCutoff ‖Q rc‖ * shiftDist) • (c_j : E4)‖ := norm_add_le _ _
          _ ≤ 3 / 4 + 1 / 8 := by
              rw [norm_smul, norm_eq_of_mem_sphere c_j, mul_one,
                Real.norm_of_nonneg (mul_nonneg (radialCutoff_nonneg _) shiftDist_pos.le)]
              have h1 := radialCutoff_le_one ‖Q rc‖
              have h2 := shiftDist_le_eighth
              nlinarith [shiftDist_pos]
          _ ≤ 15 / 16 := by norm_num
      rw [radialSphereDiffeo_of_le Bj hr1_pos hr12 hS_le,
        radialSphereDiffeo_of_le Bj hr1_pos hr12 (by linarith)]
  obtain ⟨hD_D_fix_cone, hD_D_maps, -⟩ := splitPerm_stepD_props hn links e
  have hD_D_act : (compDiffeotopy (splitPermStepDPiece hn links e)).final
      ((splitPermStepBDiffeotopy hn links e).final (Ψ_perm x)) = S_j (Ψ_Bj_in (Q rc)) := by
    rw [hD_B_final, hΨ_rot_in_x,
      compDiffeotopy_final_apply_of_disjoint (splitPermStepDPiece hn links e)
        (fun k => openCone (equatorCenter n k : E4) (equatorAlpha n))
        (pairwise_disjoint_equatorCone hn) hD_D_fix_cone hD_D_maps j hΨ_boost_cone,
      hΨ_boost_eq, hQx_eq, hcomm_S_Bj]
    dsimp only [splitPermStepDPiece]
    rw [Diffeotopy.final_apply, Diffeotopy.transDiffeomorph_apply, S_j.symm_apply_apply,
      ← Diffeotopy.final_apply, radialSpherePushDiffeotopy_final]
  have hF0_eq : S_j (Ψ_Bj_in (Q rc)) =
      sectorUnwindFamilyFun P_j.pole c_i c_j P_i.lam P_j.lam δ Bj (0, y) := by
    congr 1
    have hQrc_eq : Q rc = if quatCoords (sectorUnwindQuat P_j.pole c_i c_j 0
        (sectorRadialTheta δ ‖y‖) * quatCoords.symm y) = 0 then 0 else
        mobiusBoost (c_j : E4) (Real.exp (sectorRadialTheta δ ‖y‖ *
          ((1 - (0 : ℝ)) * Real.log P_i.lam + (0 : ℝ) * Real.log P_j.lam)))
        (quatCoords (sectorUnwindQuat P_j.pole c_i c_j 0 (sectorRadialTheta δ ‖y‖) *
          quatCoords.symm y)) := by
      have hpole : P_i.pole = P_j.pole := rfl
      have hquat_Q : Q (rotPath P_i.pole (-c_i) (sectorRadialTheta δ ‖y‖) y) =
          quatCoords (sectorUnwindQuat P_j.pole c_i c_j 0 (sectorRadialTheta δ ‖y‖) *
            quatCoords.symm y) := by
        rw [sectorUnwindQuat_zero]
        have hQ_def : Q (rotPath P_i.pole (-c_i) (sectorRadialTheta δ ‖y‖) y) =
            rotPath P_i.pole (-c_j) 1 ((rotPath P_i.pole (-c_i) 1).symm
              (rotPath P_i.pole (-c_i) (sectorRadialTheta δ ‖y‖) y)) := by
          change rotPath P_i.pole (-(equatorCenter n (e.symm (e j)))) 1
            ((rotPath P_i.pole (-c_i) 1).symm
              (rotPath P_i.pole (-c_i) (sectorRadialTheta δ ‖y‖) y)) = _
          rw [Equiv.symm_apply_apply]
        rw [hQ_def, rotPath_apply, rotPath_symm_apply, rotPath_apply, quatPath_one, quatPath_one,
          quatCoords.symm_apply_apply, quatCoords.symm_apply_apply, ← mul_assoc, ← mul_assoc, hpole]
      by_cases hy0 : y = 0
      · subst hy0
        have hrc0 : rc = 0 := radialCompressDiffeo_of_le P_i.pole c_i P_i.lam (half_pos hδ)
          (half_lt_self hδ) (by simp [(half_pos hδ).le])
        have hq0 : quatCoords (sectorUnwindQuat P_j.pole c_i c_j 0
            (sectorRadialTheta δ ‖(0 : E4)‖) * quatCoords.symm (0 : E4)) = 0 := by simp
        rw [hrc0, map_zero]
        simp only [hq0, ↓reduceIte]
      · have hq_ne : quatCoords (sectorUnwindQuat P_j.pole c_i c_j 0
            (sectorRadialTheta δ ‖y‖) * quatCoords.symm y) ≠ 0 := by
          rw [← hquat_Q]
          intro h
          have h1 := Q.injective (h.trans (map_zero Q).symm)
          exact hy0 ((rotPath P_i.pole (-c_i) (sectorRadialTheta δ ‖y‖)).injective
            (h1.trans (map_zero _).symm))
        simp only [hq_ne, ↓reduceIte]
        rw [← hquat_Q]
        have hrc_val : rc = mobiusBoost (c_i : E4) (Real.exp (sectorRadialTheta δ ‖y‖ *
            Real.log P_i.lam)) (rotPath P_i.pole (-c_i) (sectorRadialTheta δ ‖y‖) y) := by
          change (if y = 0 then 0 else mobiusBoost (c_i : E4)
            (Real.exp (Real.smoothTransition ((‖y‖ - δ / 2) / (δ - δ / 2)) * Real.log P_i.lam))
            (rotPath P_i.pole (-c_i) (Real.smoothTransition ((‖y‖ - δ / 2) / (δ - δ / 2))) y)) = _
          simp only [hy0, ↓reduceIte]; rfl
        rw [hrc_val, mobiusBoost_linearIsometry, hQ_c]
        congr 2; ring
    dsimp only [sectorUnwindFamilyFun]
    have h0_val : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0_val, ← hQrc_eq, radialSphereDiffeo_apply, radialSphereFun]
    split_ifs with h0
    · rfl
    · rw [Set.Icc.convexComb_zero]
  have hF0_cone : S_j (Ψ_Bj_in (Q rc)) ∈ openCone (c_j : E4) (equatorAlpha n) := by
    rw [← hD_D_act, compDiffeotopy_final_apply_of_disjoint (splitPermStepDPiece hn links e)
      (fun k => openCone (equatorCenter n k : E4) (equatorAlpha n))
      (pairwise_disjoint_equatorCone hn) hD_D_fix_cone hD_D_maps j
      (by rw [hD_B_final, hΨ_rot_in_x]; exact hΨ_boost_cone)]
    rw [Diffeotopy.final_apply]
    exact hD_D_maps j 1 _ (by rw [hD_B_final, hΨ_rot_in_x]; exact hΨ_boost_cone)
  rw [hD_D_act, compDiffeotopy_final_apply_of_disjoint D_E_piece
    (fun k => openCone (equatorCenter n k : E4) (equatorAlpha n))
    (pairwise_disjoint_equatorCone hn) hD_E_fix_cone hD_E_maps j hF0_cone, hF0_eq]
  exact hD_E_final j y hyV

private theorem splitPerm_chart_germ {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (V_E : Fin n → Set E4) (hV_open : ∀ j, IsOpen (V_E j))
    (hV_ball : ∀ j, closedBall (0 : E4) (splitTransitionRadius n / 4) ⊆ V_E j)
    (Φ_perm : Diffeotopy (𝓡 3) ∞ Sphere) (D_B D_D D_E : Diffeotopy (𝓡 4) ∞ E4)
    (hσ_le : ∀ {y : E4}, ‖y‖ ≤ 57 / 64 → splitPermScaleFlow.final y = (1 / 2 : ℝ) • y)
    (hsector_action : ∀ (j : Fin n) (y : E4), y ∈ V_E j →
      splitSectorDiffeo hn links (e j) y ∈
        openCone (equatorCenter n (e j) : E4) (splitSectorTightAlpha hn links (e j)) →
      splitTransitionRadius n / 2 ≤ ‖splitSectorDiffeo hn links (e j) y‖ →
      D_E.final (D_D.final (D_B.final
        (radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
          (by norm_num : (15 / 16 : ℝ) < 31 / 32) (splitSectorDiffeo hn links (e j) y)))) =
      splitSectorDiffeo hn (links ∘ e) j y)
    (G'_chart : E4 → E4) (i : Fin n)
    (hG'chart : ∀ z, G'_chart z = (1 / 2 : ℝ) • (splitInnerMulti hn links).chart i z) :
    ∀ᶠ z in 𝓝ˢ (closedBall (0 : E4) 1),
      ((splitInnerMulti hn (links ∘ e)).mapLabels (fun _ o => o.map e)).chart (e.symm i) z =
        D_E.final (D_D.final (D_B.final (splitPermScaleFlow.final.symm (G'_chart z)))) := by
  let F_src := splitInnerMulti hn links
  let F_dst := (splitInnerMulti hn (links ∘ e)).mapLabels (fun _ o => o.map e)
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  let j : Fin n := e.symm i
  have hej : e j = i := Equiv.apply_symm_apply e i
  have hO_ball : IsOpen {z : E4 | (δ / 4 : ℝ) • z ∈ V_E j ∧
      F_src.chart i z ∈ openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) ∧
      δ / 2 < ‖F_src.chart i z‖ ∧ ‖F_src.chart i z‖ < 57 / 64} := by
    have hchart_cont : Continuous (F_src.chart i) := by
      change Continuous (fun z : E4 => splitSectorDiffeo hn links i ((δ / 4 : ℝ) • z))
      exact (splitSectorDiffeo hn links i).continuous.comp (continuous_const_smul (δ / 4))
    exact ((hV_open j).preimage (continuous_const_smul (δ / 4))).inter
      (((isOpen_openCone _ _).preimage hchart_cont).inter
        ((isOpen_lt continuous_const hchart_cont.norm).inter
          (isOpen_lt hchart_cont.norm continuous_const)))
  have hsub_ball : closedBall (0 : E4) 1 ⊆
      {z : E4 | (δ / 4 : ℝ) • z ∈ V_E j ∧
        F_src.chart i z ∈ openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) ∧
        δ / 2 < ‖F_src.chart i z‖ ∧ ‖F_src.chart i z‖ < 57 / 64} := fun z hz => by
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h1 : (δ / 4 : ℝ) • z ∈ closedBall (0 : E4) (δ / 4) := by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 4)]
      nlinarith
    have h2 := (splitSectorTightAlpha_spec hn links i).2.2.2 ⟨z, hz, rfl⟩
    have h3 : δ ≤ ‖F_src.chart i z‖ := (splitSectorPiece_norm_ge hn links i).2 _ ⟨z, hz, rfl⟩
    have h4 : ‖F_src.chart i z‖ < 57 / 64 := by
      have hny : ‖(δ / 4 : ℝ) • z‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 4)]; nlinarith
      have hval : F_src.chart i z = (δ / 4 : ℝ) • z + shiftDist • (equatorCenter n i : E4) := by
        change sectorShiftDiffeo (equatorCenter n i)
          (radialCompressDiffeo _ _ _ (half_pos hδ) (half_lt_self hδ) ((δ / 4 : ℝ) • z)) = _
        rw [radialCompressDiffeo_of_le _ _ _ (half_pos hδ) (half_lt_self hδ) hny,
          sectorShiftDiffeo_of_le _ (by linarith)]
      rw [hval]
      calc ‖(δ / 4 : ℝ) • z + shiftDist • (equatorCenter n i : E4)‖
          ≤ ‖(δ / 4 : ℝ) • z‖ + ‖shiftDist • (equatorCenter n i : E4)‖ := norm_add_le _ _
        _ ≤ δ / 2 + shiftDist := add_le_add hny (by
            rw [norm_smul, Real.norm_of_nonneg shiftDist_pos.le, norm_eq_of_mem_sphere, mul_one])
        _ < 57 / 64 := by linarith [shiftDist_le_eighth]
    exact ⟨hV_ball j h1, h2, by linarith, h4⟩
  refine eventually_of_mem (hO_ball.mem_nhdsSet.mpr hsub_ball)
    fun z ⟨hzV, hztight, hzlo, hzhi⟩ => ?_
  rw [hG'chart z]
  have hσ_back : splitPermScaleFlow.final.symm ((1 / 2 : ℝ) • F_src.chart i z) =
      F_src.chart i z := by
    rw [← hσ_le hzhi.le, splitPermScaleFlow.final.symm_apply_apply]
  have hΨ_fix : radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
      (by norm_num : (15 / 16 : ℝ) < 31 / 32) (F_src.chart i z) = F_src.chart i z :=
    radialSphereDiffeo_of_le Φ_perm (by norm_num) (by norm_num) (by linarith)
  rw [hσ_back, ← hΨ_fix]
  have hchart_src : F_src.chart i z = splitSectorDiffeo hn links i ((δ / 4 : ℝ) • z) := rfl
  have hchart_dst : F_dst.chart j z = splitSectorDiffeo hn (links ∘ e) j ((δ / 4 : ℝ) • z) := rfl
  rw [hchart_src] at hztight hzlo ⊢
  have hact := hsector_action j ((δ / 4 : ℝ) • z) hzV (by simpa only [hej] using hztight)
    (by simpa only [hej] using hzlo.le)
  rw [hchart_dst, show splitSectorDiffeo hn links i ((δ / 4 : ℝ) • z) =
    splitSectorDiffeo hn links (e j) ((δ / 4 : ℝ) • z) by rw [hej], hact]

private theorem splitPerm_framing_germ {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) (V_E : Fin n → Set E4) (hV_open : ∀ j, IsOpen (V_E j))
    (hV_cone : ∀ j, (links (e j)).cone ∩ {y : E4 | splitTransitionRadius n / 4 ≤ ‖y‖} ⊆ V_E j)
    (Φ_perm : Diffeotopy (𝓡 3) ∞ Sphere) (D_B D_D D_E Φ_tot : Diffeotopy (𝓡 4) ∞ E4)
    (hΦ_tot_final : ∀ w : E4,
      Φ_tot.final w = D_E.final (D_D.final (D_B.final (splitPermScaleFlow.final.symm w))))
    (hsector_action : ∀ (j : Fin n) (y : E4), y ∈ V_E j →
      splitSectorDiffeo hn links (e j) y ∈
        openCone (equatorCenter n (e j) : E4) (splitSectorTightAlpha hn links (e j)) →
      splitTransitionRadius n / 2 ≤ ‖splitSectorDiffeo hn links (e j) y‖ →
      D_E.final (D_D.final (D_B.final
        (radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
          (by norm_num : (15 / 16 : ℝ) < 31 / 32) (splitSectorDiffeo hn links (e j) y)))) =
      splitSectorDiffeo hn (links ∘ e) j y)
    (carG : Set E4) (fG : E4 → E2)
    (hA_car : ∀ x : E4, splitPermScaleFlow.final x ∈ carG ↔
      x ∈ radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
        (by norm_num : (15 / 16 : ℝ) < 31 / 32) '' (splitInnerMulti hn links).surface.carrier)
    (hA_f : ∀ᶠ x in 𝓝ˢ (radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
        (by norm_num : (15 / 16 : ℝ) < 31 / 32) '' (splitInnerMulti hn links).surface.carrier),
      fG (splitPermScaleFlow.final x) = (splitInnerMulti hn links).surface.f
        ((radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
          (by norm_num : (15 / 16 : ℝ) < 31 / 32)).symm x)) :
    ∀ᶠ w in 𝓝ˢ carG,
      ((splitInnerMulti hn (links ∘ e)).mapLabels (fun _ o => o.map e)).surface.f (Φ_tot.final w) =
        fG w := by
  let σ := splitPermScaleFlow.final
  let Ψ_perm := radialSphereDiffeo Φ_perm (by norm_num : (0 : ℝ) < 15 / 16)
    (by norm_num : (15 / 16 : ℝ) < 31 / 32)
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  rw [eventually_nhdsSet_iff_forall]
  intro w hwG'
  have hw1 : σ.symm w ∈ Ψ_perm '' (splitInnerMulti hn links).surface.carrier := by
    rw [← hA_car, σ.apply_symm_apply]; exact hwG'
  obtain ⟨x, hxF, hxw⟩ := hw1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
  let j := e.symm i
  have hej : e j = i := Equiv.apply_symm_apply e i
  obtain ⟨y, hyrad, rfl⟩ := hi
  change y ∈ (links i).cone ∩ {u : E4 | δ / 4 ≤ ‖u‖} at hyrad
  simp only [Diffeomorph.coe_toEquiv] at hxF hxw
  let D_src := splitSectorDiffeo hn links i
  let D_dst := splitSectorDiffeo hn (links ∘ e) j
  have hyV : y ∈ V_E j := hV_cone j (by simpa only [hej] using hyrad)
  have hx_tight : D_src y ∈
      openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) :=
    (splitSectorTightAlpha_spec hn links i).2.2.1 ⟨y, hyrad, rfl⟩
  have hx_norm : δ ≤ ‖D_src y‖ := (splitSectorPiece_norm_ge hn links i).1 _ ⟨y, hyrad, rfl⟩
  let O_y : Set E4 := V_E j ∩
    (D_src ⁻¹' openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i)) ∩
    (D_src ⁻¹' {u : E4 | δ / 2 < ‖u‖})
  have hO_y_open : IsOpen O_y :=
    ((hV_open j).inter ((isOpen_openCone _ _).preimage D_src.continuous)).inter
      ((isOpen_lt continuous_const continuous_norm).preimage D_src.continuous)
  have hy_in_Oy : y ∈ O_y :=
    ⟨⟨hyV, hx_tight⟩, by change δ / 2 < ‖D_src y‖; linarith⟩
  let O_w : Set E4 := σ '' (Ψ_perm '' (D_src '' O_y)) ∩
    (Φ_tot.final ⁻¹' openCone (equatorCenter n j : E4) (equatorAlpha n))
  have hO_w_open : IsOpen O_w :=
    (σ.toHomeomorph.isOpenMap _
      (Ψ_perm.toHomeomorph.isOpenMap _ (D_src.toHomeomorph.isOpenMap _ hO_y_open))).inter
      ((isOpen_openCone _ _).preimage Φ_tot.final.continuous)
  have hw_eq : w = σ (Ψ_perm (D_src y)) := by rw [hxw, σ.apply_symm_apply]
  have hw_in_Ow : w ∈ O_w := by
    refine ⟨⟨Ψ_perm (D_src y), ⟨D_src y, ⟨y, hy_in_Oy, rfl⟩, rfl⟩, hw_eq.symm⟩, ?_⟩
    change Φ_tot.final w ∈ openCone (equatorCenter n j : E4) (equatorAlpha n)
    rw [hΦ_tot_final, ← hxw]
    have hact := hsector_action j y hyV (by simpa only [hej] using hx_tight)
      (by rw [hej]; linarith)
    rw [show D_src y = splitSectorDiffeo hn links (e j) y by dsimp only [D_src]; rw [hej], hact]
    exact splitSectorPiece_surface_subset hn (links ∘ e) j
      ⟨y, by change y ∈ (links (e j)).cone ∩ {u : E4 | δ / 4 ≤ ‖u‖}; rwa [hej], rfl⟩
  have hA_f_at := eventually_nhdsSet_iff_forall.mp hA_f (Ψ_perm (D_src y)) ⟨D_src y, hxF, rfl⟩
  have hpull_f : ∀ᶠ w' in 𝓝 w,
      fG w' = (splitInnerMulti hn links).surface.f (Ψ_perm.symm (σ.symm w')) := by
    rw [hxw] at hA_f_at
    filter_upwards [σ.symm.continuous.continuousAt.eventually hA_f_at] with w' hw'
    change fG (σ (σ.symm w')) = (splitInnerMulti hn links).surface.f (Ψ_perm.symm (σ.symm w'))
      at hw'
    simpa only [σ.apply_symm_apply] using hw'
  filter_upwards [hO_w_open.mem_nhds hw_in_Ow, hpull_f] with w' hw' hwf
  obtain ⟨⟨_, ⟨_, ⟨y', hy'O, rfl⟩, rfl⟩, rfl⟩, hw'_cone⟩ := hw'
  rw [hwf, σ.symm_apply_apply, Ψ_perm.symm_apply_apply, hΦ_tot_final, σ.symm_apply_apply]
  have h1_O : splitSectorDiffeo hn links i y' ∈
      openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) := hy'O.1.2
  have h2_O : δ / 2 < ‖splitSectorDiffeo hn links i y'‖ := hy'O.2
  have hact := hsector_action j y' hy'O.1.1 (by rwa [hej]) (by rw [hej]; exact le_of_lt h2_O)
  have hdst_eq : D_E.final (D_D.final (D_B.final (Ψ_perm (D_src y')))) = D_dst y' := by
    rw [show D_src y' = splitSectorDiffeo hn links (e j) y' by dsimp only [D_src]; rw [hej]]
    exact hact
  have hdst_cone : D_dst y' ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) := by
    have hcone : Φ_tot.final (σ (Ψ_perm (D_src y'))) ∈
        openCone (equatorCenter n j : E4) (equatorAlpha n) := hw'_cone
    rwa [hΦ_tot_final, σ.symm_apply_apply, hdst_eq] at hcone
  have hsrc_cone : D_src y' ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (splitSectorTightAlpha_spec hn links i).1.le (norm_nonneg _)) hy'O.1.2
  rw [hdst_eq]
  change equatorPiecewise (fun k => (splitSectorPiece hn (links ∘ e) k).surface.f) (D_dst y') =
    equatorPiecewise (fun k => (splitSectorPiece hn links k).surface.f) (D_src y')
  rw [equatorPiecewise_of_mem hn _ j hdst_cone, equatorPiecewise_of_mem hn _ i hsrc_cone]
  change (links (e j)).f (D_dst.symm (D_dst y')) = (links i).f (D_src.symm (D_src y'))
  rw [D_dst.symm_apply_apply, D_src.symm_apply_apply, hej]

/-- For `n ≥ 2`, gluing `splitInnerMulti hn links` into `splitPermCobordism links e` recovers
`splitInnerMulti hn (links ∘ e)` (with tags transported by `e`) up to compactly supported ambient
isotopy along `e.symm`. -/
theorem splitPermCobordism_presentsBall_multi {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) :
    let F_src := splitInnerMulti hn links
    let F_dst := (splitInnerMulti hn (links ∘ e)).mapLabels (fun _ o => o.map e)
    let S := cobordismOfSphereDiffeotopy
      ((splitPermRotDiffeotopy hn links e).trans (splitPermBoostDiffeotopy hn links e))
      (by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k => exact splitPermSphereDiffeotopy_cone links e)
      (by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k => exact splitPermSphereDiffeotopy_f links e)
      (r₁ := 15 / 16) (r₂ := 31 / 32) (rcut := 63 / 64)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ∃ (G' : BallFilling (fun _ => Option (Fin n)) (splitInputsMulti hn (links ∘ e)))
      (hGn : G'.n = n) (Φ : Diffeotopy (𝓡 4) ∞ E4),
      (S.labelled none).IsOrderedSubst S.inputIndex F_src G' ∧
      G'.IsotopicAlong F_dst Φ ((finCongr hGn).trans e.symm) := by
  intro F_src F_dst S
  let Φ_rot := splitPermRotDiffeotopy hn links e
  let Φ_boost := splitPermBoostDiffeotopy hn links e
  let Φ_perm := Φ_rot.trans Φ_boost
  have hr1 : (1 / 2 : ℝ) < 15 / 16 := by norm_num
  have hr12 : (15 / 16 : ℝ) < 31 / 32 := by norm_num
  have hr2c : (31 / 32 : ℝ) < 63 / 64 := by norm_num
  have hrc : (63 / 64 : ℝ) < 1 := by norm_num
  have hr1_pos : (0 : ℝ) < 15 / 16 := by norm_num
  let Ψ_boost := radialSphereDiffeo Φ_boost hr1_pos hr12
  let Ψ_perm := radialSphereDiffeo Φ_perm hr1_pos hr12
  obtain ⟨G', hG'n, hsubst, hG'tag, hG'chart, hG'car, hG'f⟩ :=
    cobordismOfSphereDiffeotopy_graft Φ_perm _ _ hr1 hr12 hr2c hrc F_src
      (splitInnerMulti_isInUnitBall hn links) none
  let σ_flow := splitPermScaleFlow
  let σ := σ_flow.final
  obtain ⟨hσ_symm_fix, hσ_le, hA_car, hA_f⟩ :=
    splitPerm_stepA_scale hn links Φ_perm G'.surface.carrier G'.surface.f hG'car hG'f
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  let D_B := splitPermStepBDiffeotopy hn links e
  have hD_B_fix : ∀ (t : unitInterval) {x : E4}, 31 / 32 ≤ ‖x‖ → D_B (t, x) = x := fun t x hx => by
    have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
    change (radialSpherePushDiffeotopy Φ_rot (s₁ := δ / 4) (s₂ := δ / 2) (r₁ := 15 / 16)
      (r₂ := 31 / 32) (by linarith) (by linarith) hr1_pos hr12 (by linarith)).transDiffeomorph
      Ψ_boost (t, x) = x
    rw [Diffeotopy.transDiffeomorph_apply]
    have hnorm : 31 / 32 ≤ ‖Ψ_boost.symm x‖ := by
      rw [norm_radialSphereDiffeo_symm Φ_boost hr1_pos hr12]; exact hx
    rw [radialSpherePushDiffeotopy_eq_self Φ_rot _ _ _ _ _ t hnorm, Ψ_boost.apply_symm_apply]
  let D_D := compDiffeotopy (splitPermStepDPiece hn links e)
  obtain ⟨-, -, hD_D_fix⟩ := splitPerm_stepD_props hn links e
  let D_E_piece : Fin n → Diffeotopy (𝓡 4) ∞ E4 :=
    fun j => (exists_sectorUnwind_diffeotopy hn links e j).choose
  let V_E : Fin n → Set E4 :=
    fun j => (exists_sectorUnwind_diffeotopy hn links e j).choose_spec.choose
  have hD_E_spec : ∀ j : Fin n,
      IsOpen (V_E j) ∧
      closedBall (0 : E4) (δ / 4) ⊆ V_E j ∧
      ((links (e j)).cone ∩ {y : E4 | δ / 4 ≤ ‖y‖} ⊆ V_E j) ∧
      (∀ t : unitInterval, ∀ x : E4,
        x ∉ openCone (equatorCenter n j : E4) (equatorAlpha n) ∩ ball (0 : E4) (15 / 16) →
        D_E_piece j (t, x) = x) ∧
      (∀ y ∈ V_E j, (D_E_piece j).final
        (sectorUnwindFamilyFun
          (chooseCompressionParams (links (e j)) (equatorCenter n j) (equatorRadius_pos hn)).pole
          (equatorCenter n (e j)) (equatorCenter n j)
          (chooseCompressionParams (links (e j)) (equatorCenter n (e j)) (equatorRadius_pos hn)).lam
          (chooseCompressionParams (links (e j)) (equatorCenter n j) (equatorRadius_pos hn)).lam
          δ (splitPermSectorBoost hn links e j) (0, y)) =
        splitSectorDiffeo hn (links ∘ e) j y) :=
    fun j => (exists_sectorUnwind_diffeotopy hn links e j).choose_spec.choose_spec
  let D_E : Diffeotopy (𝓡 4) ∞ E4 := compDiffeotopy D_E_piece
  have hD_E_piece_fix_cone : ∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∉ openCone (equatorCenter n j : E4) (equatorAlpha n) → D_E_piece j (t, x) = x :=
    fun j t x hx => (hD_E_spec j).2.2.2.1 t x (fun h => hx h.1)
  have hD_E_piece_maps : ∀ (j : Fin n) (t : unitInterval) (x : E4),
      x ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) →
      D_E_piece j (t, x) ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) := by
    intro j t x hx
    by_contra hnot
    have hback : ((D_E_piece j).timeSlice t) (D_E_piece j (t, x)) =
        ((D_E_piece j).timeSlice t) x := by
      simpa only [Diffeotopy.timeSlice_apply] using hD_E_piece_fix_cone j t _ hnot
    have heq : D_E_piece j (t, x) = x := ((D_E_piece j).timeSlice t).injective hback
    rw [heq] at hnot
    exact hnot hx
  have hD_E_fix : ∀ (t : unitInterval) {x : E4}, 31 / 32 ≤ ‖x‖ → D_E (t, x) = x :=
    fun t x hx => compDiffeotopy_eq_self_of_forall D_E_piece t fun j =>
      (hD_E_spec j).2.2.2.1 t x fun h => not_lt_of_ge (by linarith) (mem_ball_zero_iff.mp h.2)
  let Φ_tot : Diffeotopy (𝓡 4) ∞ E4 := ((σ_flow.symm.trans D_B).trans D_D).trans D_E
  have hΦ_tot_fix : ∀ (t : unitInterval) (x : E4),
      x ∉ closedBall (0 : E4) (31 / 32) → Φ_tot (t, x) = x := by
    intro t x hx
    have hge : 31 / 32 ≤ ‖x‖ := le_of_not_ge fun hle => hx (mem_closedBall_zero_iff.mpr hle)
    rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply, Diffeotopy.trans_apply,
      hσ_symm_fix t (by linarith), hD_B_fix t hge, hD_D_fix t hge, hD_E_fix t hge]
  have hsector_action := fun j y hyV hx_tight hx_norm =>
    splitPerm_sector_action hn links e D_E_piece V_E hD_E_piece_fix_cone hD_E_piece_maps
      (fun k => (hD_E_spec k).2.2.2.2) j y hyV hx_tight hx_norm
  have hΦ_tot_final : ∀ w : E4,
      Φ_tot.final w = D_E.final (D_D.final (D_B.final (σ.symm w))) := fun w => by
    rw [Diffeotopy.final_apply, Diffeotopy.trans_apply, Diffeotopy.trans_apply,
      Diffeotopy.trans_apply, ← Diffeotopy.final_apply, ← Diffeotopy.final_apply,
      ← Diffeotopy.final_apply, ← Diffeotopy.final_apply, Diffeotopy.final_symm]
  refine ⟨G', hG'n, Φ_tot, hsubst, ⟨closedBall (0 : E4) (31 / 32), isCompact_closedBall _ _,
    hΦ_tot_fix⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk_eq : k = Fin.cast hG'n.symm (Fin.cast hG'n k) := by ext; rfl
    rw [hk_eq, hG'tag (Fin.cast hG'n k)]
    change (⟨links (e (e.symm (Fin.cast hG'n k))),
      (some (e.symm (Fin.cast hG'n k))).map e⟩ : Σ ℓ, Option (Fin n)) =
      ⟨links (Fin.cast hG'n k), some (Fin.cast hG'n k)⟩
    simp only [Equiv.apply_symm_apply, Option.map_some]
  · intro k
    let i : Fin n := Fin.cast hG'n k
    have hk_eq : k = Fin.cast hG'n.symm i := by ext; rfl
    have hcg := splitPerm_chart_germ hn links e V_E (fun l => (hD_E_spec l).1)
      (fun l => (hD_E_spec l).2.1) Φ_perm D_B D_D D_E hσ_le hsector_action (G'.chart k) i
      (fun z => by rw [hk_eq, hG'chart i])
    filter_upwards [hcg] with z hz
    change F_dst.chart (e.symm i) z = Φ_tot.final (G'.chart k z)
    rw [hΦ_tot_final]
    exact hz
  · ext z
    constructor
    · intro hz
      obtain ⟨j, ⟨y, hyrad, rfl⟩⟩ := mem_iUnion.mp hz
      change y ∈ (links (e j)).cone ∩ {u : E4 | δ / 4 ≤ ‖u‖} at hyrad
      let i := e j
      have hyV : y ∈ V_E j := (hD_E_spec j).2.2.1 hyrad
      let x := splitSectorDiffeo hn links i y
      have hxF : x ∈ F_src.surface.carrier := mem_iUnion.mpr ⟨i, ⟨y, hyrad, rfl⟩⟩
      have hx_tight : x ∈ openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) :=
        (splitSectorTightAlpha_spec hn links i).2.2.1 ⟨y, hyrad, rfl⟩
      have hx_norm : δ ≤ ‖x‖ := (splitSectorPiece_norm_ge hn links i).1 _ ⟨y, hyrad, rfl⟩
      refine ⟨σ (Ψ_perm x), (hA_car (Ψ_perm x)).mpr ⟨x, hxF, rfl⟩, ?_⟩
      rw [hΦ_tot_final, σ.symm_apply_apply]
      exact hsector_action j y hyV hx_tight (by linarith)
    · rintro ⟨w, hwG', rfl⟩
      have hw1 : σ.symm w ∈ Ψ_perm '' F_src.surface.carrier := by
        rw [← hA_car, σ.apply_symm_apply]; exact hwG'
      obtain ⟨x, hxF, hxw⟩ := hw1
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
      let j := e.symm i
      have hej : e j = i := Equiv.apply_symm_apply e i
      obtain ⟨y, hyrad, rfl⟩ := hi
      change y ∈ (links i).cone ∩ {u : E4 | δ / 4 ≤ ‖u‖} at hyrad
      simp only [Diffeomorph.coe_toEquiv] at hxw ⊢
      have hyV : y ∈ V_E j := (hD_E_spec j).2.2.1 (by simpa only [hej] using hyrad)
      have hx_tight : splitSectorDiffeo hn links i y ∈
          openCone (equatorCenter n i : E4) (splitSectorTightAlpha hn links i) :=
        (splitSectorTightAlpha_spec hn links i).2.2.1 ⟨y, hyrad, rfl⟩
      have hx_norm : δ ≤ ‖splitSectorDiffeo hn links i y‖ :=
        (splitSectorPiece_norm_ge hn links i).1 _ ⟨y, hyrad, rfl⟩
      rw [hΦ_tot_final, ← hxw]
      have hact := hsector_action j y hyV (by simpa only [hej] using hx_tight)
        (by rw [hej]; linarith)
      rw [show splitSectorDiffeo hn links i y = splitSectorDiffeo hn links (e j) y by rw [hej],
        hact]
      exact mem_iUnion.mpr
        ⟨j, ⟨y, by change y ∈ (links (e j)).cone ∩ {u : E4 | δ / 4 ≤ ‖u‖}; rwa [hej], rfl⟩⟩
  · exact splitPerm_framing_germ hn links e V_E (fun l => (hD_E_spec l).1)
      (fun l => (hD_E_spec l).2.2.1) Φ_perm D_B D_D D_E Φ_tot hΦ_tot_final hsector_action
      G'.surface.carrier G'.surface.f hA_car hA_f

/-- **Equatorial permutation presentation**: for every `n : ℕ`, `links : Fin n → FramedLink`, and
`e : Equiv.Perm (Fin n)`, gluing `splitInner links` into `splitPermCobordism links e` recovers
`(splitInner (links ∘ e)).mapLabels (fun _ o => o.map e)` up to compactly supported isotopy
(MWW l.1070–1095; F l.203–210, 1294–1302). -/
theorem splitPermCobordism_presentsBall :
    ∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n)),
      (splitPermCobordism links e).presentsBall (splitInner links)
        ((splitInner (links ∘ e)).mapLabels (fun _ o => o.map e))
  | 0, links, e => by
      have he : e = Equiv.refl _ := Subsingleton.elim _ _
      subst he
      have hmap : (splitInner (links ∘ Equiv.refl _)).mapLabels (fun _ o => o.map (Equiv.refl _)) =
          splitInner links := by
        unfold Filling.mapLabels
        congr 1
        funext i
        exact i.elim0
      rw [hmap]
      exact splitInner_presents_self links
  | 1, links, e => by
      have he : e = Equiv.refl _ := Subsingleton.elim _ _
      subst he
      have hmap : (splitInner (links ∘ Equiv.refl _)).mapLabels (fun _ o => o.map (Equiv.refl _)) =
          splitInner links := by
        simp [Filling.mapLabels]
      rw [hmap]
      exact splitInner_presents_self links
  | n + 2, links, e => by
      obtain ⟨G', hGn, Φ, ⟨e_s, -, hs⟩, hiso⟩ :=
        splitPermCobordism_presentsBall_multi (by omega : 2 ≤ n + 2) links e
      exact ⟨G', ⟨e_s, hs⟩, Φ, (finCongr hGn).trans e.symm, hiso⟩

/-- Reindexed form of `splitPermCobordism_presentsBall`: gluing `splitInner links` into
`splitPermCobordism links e` presents `((splitInner (links ∘ e)).mapLabels ...).reindex` along
the induced permutation of input indices, retaining `Option (Fin n)` tags
(MWW l.1070–1095; F l.203–210, 1294–1302). -/
theorem splitPermCobordism_presentsBall_reindexed {n : ℕ} (links : Fin n → FramedLink)
    (e : Equiv.Perm (Fin n)) :
    (splitPermCobordism links e).presentsBall (splitInner links)
      (((splitInner (links ∘ e)).mapLabels (fun _ o => o.map e)).reindex
        (((splitOrder (links ∘ e)).trans e.symm).trans (splitOrder (links ∘ e)).symm)) := by
  obtain ⟨G', hsubst, Φ, e', hiso⟩ := splitPermCobordism_presentsBall links e
  let F := (splitInner (links ∘ e)).mapLabels (fun _ o => o.map e)
  let e_r : Equiv.Perm (Fin F.n) :=
    ((splitOrder (links ∘ e)).trans e.symm).trans (splitOrder (links ∘ e)).symm
  refine ⟨G', hsubst, Φ, e'.trans e_r.symm, hiso.1, fun i => ?_, fun i => ?_, hiso.2.2.2.1,
    hiso.2.2.2.2⟩
  · have hidx : e_r ((e'.trans e_r.symm) i) = e' i := by
      rw [Equiv.trans_apply e' e_r.symm i]
      exact e_r.apply_symm_apply (e' i)
    change F.tag (e_r ((e'.trans e_r.symm) i)) = G'.tag i
    rw [hidx]
    exact hiso.2.1 i
  · have hidx : e_r ((e'.trans e_r.symm) i) = e' i := by
      rw [Equiv.trans_apply e' e_r.symm i]
      exact e_r.apply_symm_apply (e' i)
    change ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      F.chart (e_r ((e'.trans e_r.symm) i)) y = Φ.final (G'.chart i y)
    rw [hidx]
    exact hiso.2.2.1 i

private theorem eval_radial_cobordism {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {ℓ : FramedLink} (x : A.H ℓ) :
    (SphericalCobordism.radial ℓ).eval A x = x := by
  rw [SphericalCobordism.eval_apply]
  exact A.ev_radial _ x ⟨rfl, 1 / 2, by norm_num, rfl,
    Eventually.of_forall fun _ => rfl, rfl, Eventually.of_forall fun _ => rfl⟩

/-- **Exact Koszul reindexing law on any `LasagnaAlgebra k`**: evaluating
`splitPermCobordism links e` on `A.ev (splitInnerLabelled links v)` multiplies
`A.ev (splitInnerLabelled (links ∘ e) (fun j => v (e j)))` by the exact Koszul sign
`Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e`
(MWW l.1070–1095; F l.203–210, 1294–1302). -/
theorem splitPermCobordism_eval_lasagnaAlgebra {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n))
    (v : ∀ i : Fin n, A.H (links i)) (degree : Fin n → ℤ)
    (hv : ∀ i : Fin n, v i ∈ A.grade (links i) (degree i)) :
    (splitPermCobordism links e).eval A (A.ev (splitInnerLabelled links v)) =
      ((Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e : ℤ) : k) •
        A.ev (splitInnerLabelled (links ∘ e) (fun j => v (e j))) := by
  match n with
  | 0 =>
    have he : e = Equiv.refl _ := Subsingleton.elim _ _
    subst he
    simp only [Lasagna.SignedInputs.sign_self, Units.val_one, Int.cast_one, one_smul]
    exact eval_radial_cobordism A _
  | 1 =>
    have he : e = Equiv.refl _ := Subsingleton.elim _ _
    subst he
    simp only [Lasagna.SignedInputs.sign_self, Units.val_one, Int.cast_one, one_smul]
    exact eval_radial_cobordism A _
  | n + 2 =>
    classical
    have hn : 2 ≤ n + 2 := by omega
    let S := splitPermCobordism links e
    let G_src := splitInnerLabelled links v
    let G_dst := splitInnerLabelled (links ∘ e) (fun j => v (e j))
    obtain ⟨G', hGn, Φ, hsubst_opt, hiso_opt⟩ :=
      splitPermCobordism_presentsBall_multi hn links e
    -- Relabel `splitInnerMulti hn links` (`Option (Fin (n+2))`) to `A.H` along `v`.
    let relab : ∀ ℓ, Option (Fin (n + 2)) → A.H ℓ := fun ℓ o =>
      match o with
      | none => 0
      | some i => if h : links i = ℓ then h ▸ v i else 0
    let G'_H : BallFilling A.H (splitInputs (links ∘ e)) := G'.mapLabels relab
    have hsubst_H : (S.labelled (A.ev G_src)).IsOrderedSubst S.inputIndex G_src G'_H := by
      obtain ⟨e_s, hmono_s, hs⟩ := hsubst_opt
      refine ⟨e_s, hmono_s, ?_⟩
      have hmaps := hs.mapLabels relab
      refine ⟨fun j => (Subsingleton.elim (α := Fin 1) j.val S.inputIndex |> j.property).elim,
        fun j => ⟨?_, (hmaps.2.1 j).2⟩, hmaps.2.2⟩
      refine (hmaps.2.1 j).1.trans ?_
      change (⟨links j, relab (links j) (some j)⟩ : Σ ℓ, A.H ℓ) = ⟨links j, v j⟩
      simp only [relab, ↓reduceDIte]
    have heval_subst : S.eval A (A.ev G_src) = A.ev G'_H := by
      have h := S.eval_signed_graft A G_src G'_H (splitInnerLabelled_isInUnitBall links v)
        (.ordered hsubst_H)
      simpa only [Units.val_one, Int.cast_one, one_smul] using h
    have hiso_H : G'_H.IsotopicAlong G_dst Φ ((finCongr hGn).trans e.symm) := by
      have hm := hiso_opt.mapLabels relab
      refine ⟨hm.1, fun k => ?_, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
      refine Eq.trans ?_ (hm.2.1 k)
      change (⟨links (e (((finCongr hGn).trans e.symm) k)),
        v (e (((finCongr hGn).trans e.symm) k))⟩ : Σ ℓ, A.H ℓ) =
        ⟨links (e (((finCongr hGn).trans e.symm) k)),
          relab (links (e (((finCongr hGn).trans e.symm) k)))
            (Option.map e (some (((finCongr hGn).trans e.symm) k)))⟩
      simp only [Option.map_some, relab, ↓reduceDIte]
    let deg' : Fin G'_H.n → ℤ := fun k => degree (Fin.cast hGn k)
    have hdeg_G' : ∀ k : Fin G'_H.n,
        G'_H.label k ∈ A.grade (G'_H.link k) (deg' k) := by
      intro k
      have htag : G_dst.tag (e.symm (Fin.cast hGn k)) = G'_H.tag k := hiso_H.2.1 k
      have hdst_mem : G_dst.label (e.symm (Fin.cast hGn k)) ∈
          A.grade (G_dst.link (e.symm (Fin.cast hGn k))) (deg' k) := by
        change v (e (e.symm (Fin.cast hGn k))) ∈
          A.grade (links (e (e.symm (Fin.cast hGn k)))) (degree (Fin.cast hGn k))
        rw [Equiv.apply_symm_apply]
        exact hv (Fin.cast hGn k)
      have hmem_of_tag : ∀ {ℓ₁ ℓ₂ : FramedLink} {x₁ : A.H ℓ₁} {x₂ : A.H ℓ₂} {d : ℤ},
          (⟨ℓ₁, x₁⟩ : Σ ℓ, A.H ℓ) = ⟨ℓ₂, x₂⟩ → x₁ ∈ A.grade ℓ₁ d → x₂ ∈ A.grade ℓ₂ d := by
        intro ℓ₁ ℓ₂ x₁ x₂ d h hx
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
        exact (eq_of_heq h2) ▸ hx
      exact hmem_of_tag htag hdst_mem
    have hsign_eq :
        Lasagna.SignedInputs.signOfPositions deg' Fin.val
          (Fin.val ∘ ((finCongr hGn).trans e.symm)) =
        Lasagna.SignedInputs.sign degree (Equiv.refl (Fin (n + 2))) e := by
      unfold Lasagna.SignedInputs.sign Lasagna.SignedInputs.signOfPositions
      let eFin : Fin G'_H.n ≃ Fin (n + 2) := finCongr hGn
      let eSym : Sym2 (Fin G'_H.n) ≃ Sym2 (Fin (n + 2)) :=
        { toFun := Sym2.map eFin
          invFun := Sym2.map eFin.symm
          left_inv := fun p => p.ind fun a b => by
            change s(eFin.symm (eFin a), eFin.symm (eFin b)) = s(a, b)
            simp only [Equiv.symm_apply_apply]
          right_inv := fun p => p.ind fun a b => by
            change s(eFin (eFin.symm a), eFin (eFin.symm b)) = s(a, b)
            simp only [Equiv.apply_symm_apply] }
      refine Fintype.prod_equiv eSym _ _ fun p => p.ind fun a b => ?_
      change Lasagna.SignedInputs.pairSignOfPositions deg' Fin.val
          (Fin.val ∘ ((finCongr hGn).trans e.symm)) s(a, b) =
        Lasagna.SignedInputs.pairSignOfPositions degree
          (Fin.val ∘ (Equiv.refl (Fin (n + 2))).symm) (Fin.val ∘ e.symm)
          s(eFin a, eFin b)
      dsimp only [Lasagna.SignedInputs.pairSignOfPositions, deg', eFin]
      rw [Sym2.lift_mk, Sym2.lift_mk]
      refine if_congr ?_ rfl rfl
      simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
      exact Iff.rfl
    have hsigned : G'_H.SignedIsotopy A.grade G_dst
        (Lasagna.SignedInputs.sign degree (Equiv.refl (Fin (n + 2))) e) :=
      hsign_eq ▸ .homogeneous hiso_H deg' hdeg_G'
    rw [heval_subst]
    exact A.ev_isotopic G'_H G_dst hsigned

end PermutationSymmetry

/-! ### Section 5a: General ball substitution and nested grafting of `splitInner` -/

section BallSubstitution

/-- Canonical graft-order bijection identifying `Fin ((n - 1) + m)` with
`{j : Fin n // j ≠ i} ⊕ Fin m` (F l.207–210). -/
def graftEquiv {n : ℕ} (i : Fin n) (m : ℕ) : Fin ((n - 1) + m) ≃ {j : Fin n // j ≠ i} ⊕ Fin m where
  toFun k :=
    if h1 : k.val < i.val then
      .inl ⟨⟨k.val, by have hi := i.isLt; omega⟩,
        fun h => Nat.ne_of_lt h1 (congrArg Fin.val h)⟩
    else if h2 : k.val < i.val + m then
      .inr ⟨k.val - i.val, by omega⟩
    else
      .inl ⟨⟨k.val - m + 1, by have hk := k.isLt; have hi := i.isLt; omega⟩,
        fun h => by
          have hv : k.val - m + 1 = i.val := congrArg Fin.val h
          omega⟩
  invFun s :=
    match s with
    | .inl ⟨j, hj⟩ =>
        if h : j.val < i.val then ⟨j.val, by have hi := i.isLt; omega⟩
        else ⟨j.val - 1 + m, by
          have hne : j.val ≠ i.val := fun heq => hj (Fin.ext heq)
          have hlt := j.isLt
          omega⟩
    | .inr k => ⟨i.val + k.val, by have hi := i.isLt; have hk := k.isLt; omega⟩
  left_inv k := by
    by_cases h1 : k.val < i.val
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : k.val < i.val + m
      · simp only [h1, h2, ↓reduceDIte]
        apply Fin.ext
        change i.val + (k.val - i.val) = k.val
        omega
      · simp only [h1, h2, ↓reduceDIte]
        have hnot : ¬ (k.val - m + 1 < i.val) := by omega
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext
        change k.val - m + 1 - 1 + m = k.val
        omega
  right_inv s := by
    rcases s with ⟨j, hj⟩ | k
    · have hne : j.val ≠ i.val := fun heq => hj (Fin.ext heq)
      by_cases h : j.val < i.val
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have h1 : ¬ (j.val - 1 + m < i.val) := by omega
        have h2 : ¬ (j.val - 1 + m < i.val + m) := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        apply Subtype.ext
        apply Fin.ext
        change j.val - 1 + m - m + 1 = j.val
        omega
    · have h1 : ¬ (i.val + k.val < i.val) := by omega
      have h2 : i.val + k.val < i.val + m := by have := k.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      apply Fin.ext
      change i.val + k.val - i.val = k.val
      omega

/-- `graftEquiv i m` enumerates the surviving outer balls and inserted inner balls strictly in
`Filling.graftPosition i` order (F l.207–210). -/
theorem strictMono_graftPosition_comp_graftEquiv {n : ℕ} (i : Fin n) (m : ℕ) :
    StrictMono (Filling.graftPosition i ∘ graftEquiv i m) := by
  intro a b hab
  change a.val < b.val at hab
  simp only [Function.comp_apply, graftEquiv, Equiv.coe_fn_mk]
  by_cases ha1 : a.val < i.val <;> by_cases hb1 : b.val < i.val
  · simp only [ha1, hb1, ↓reduceDIte, Filling.graftPosition]
    exact Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos m)
  · by_cases hb2 : b.val < i.val + m
    · simp only [ha1, hb1, hb2, ↓reduceDIte, Filling.graftPosition]
      have h1 : a.val * (m + 1) < i.val * (m + 1) :=
        Nat.mul_lt_mul_of_pos_right ha1 (Nat.succ_pos m)
      omega
    · simp only [ha1, hb1, hb2, ↓reduceDIte, Filling.graftPosition]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos m)
  · omega
  · by_cases ha2 : a.val < i.val + m <;> by_cases hb2 : b.val < i.val + m
    · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte, Filling.graftPosition]
      omega
    · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte, Filling.graftPosition]
      have h1 : i.val * (m + 1) + (a.val - i.val) < (i.val + 1) * (m + 1) := by
        rw [Nat.add_mul, one_mul]
        omega
      have h2 : (i.val + 1) * (m + 1) ≤ (b.val - m + 1) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) (by omega)
      omega
    · omega
    · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte, Filling.graftPosition]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos m)

/-- The flattened tuple of `(n - 1) + m` framed links obtained by replacing slot `i` of `outer`
by the `m`-tuple `inner` in graft order (MWW l.1070–1095; F l.207–210). -/
def graftLinks {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n) (inner : Fin m → FramedLink) :
    Fin ((n - 1) + m) → FramedLink :=
  fun k => (graftEquiv i m k).elim (fun j => outer j.val) inner

theorem substBallFilling_isBallChart_disjoint {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i)) (hG : G.IsInUnitBall)
    (ch : Fin ((F.n - 1) + G.n) → E4 → E4)
    (hch : ch = fun k => match graftEquiv i G.n k with
      | .inl j => F.chart j.val
      | .inr j => F.chart i ∘ G.chart j) :
    (∀ k, IsBallChart stdOrientation (ch k)) ∧
    Pairwise (Disjoint on fun k => ch k '' closedBall (0 : E4) 1) := by
  subst hch
  obtain ⟨U, hUo, hBU, hinj, hloc⟩ := F.isBallChart i
  constructor
  · intro k
    cases hk : graftEquiv i G.n k with
    | inl j => simpa only [hk] using F.isBallChart j.val
    | inr j =>
      simp only [hk]
      obtain ⟨V, hVo, hBV, hinjV, hlocV⟩ := G.isBallChart j
      have hcontV : ContinuousOn (G.chart j) V := fun y hy =>
        (hlocV y hy).1.contMDiffAt.continuousAt.continuousWithinAt
      have hopenW : IsOpen (V ∩ G.chart j ⁻¹' ball (0 : E4) 1) :=
        hcontV.isOpen_inter_preimage hVo isOpen_ball
      have hsubW : closedBall (0 : E4) 1 ⊆ V ∩ G.chart j ⁻¹' ball (0 : E4) 1 := fun y hy =>
        ⟨hBV hy, hG.1 j ⟨y, hy, rfl⟩⟩
      refine ⟨V ∩ G.chart j ⁻¹' ball (0 : E4) 1, hopenW, hsubW, ?_, fun y hy => ?_⟩
      · intro y hy z hz hyz
        exact hinjV hy.1 hz.1 (hinj (hBU (ball_subset_closedBall hy.2))
          (hBU (ball_subset_closedBall hz.2)) hyz)
      · have hgy : G.chart j y ∈ U := hBU (ball_subset_closedBall hy.2)
        exact ⟨(hlocV y hy.1).1.comp (hg := (hloc _ hgy).1),
          (hloc _ hgy).2.comp (hlocV y hy.1).2⟩
  · intro k₁ k₂ hne
    rw [Function.onFun, disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
    have he_ne : graftEquiv i G.n k₁ ≠ graftEquiv i G.n k₂ := (graftEquiv i G.n).injective.ne hne
    cases hk₁ : graftEquiv i G.n k₁ with
    | inl j₁ =>
      cases hk₂ : graftEquiv i G.n k₂ with
      | inl j₂ =>
        simp only [hk₁, hk₂] at hxy
        have hjne : j₁.val ≠ j₂.val := fun h =>
          he_ne (by rw [hk₁, hk₂]; exact congrArg Sum.inl (Subtype.ext h))
        exact disjoint_left.mp (F.disjoint hjne) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
      | inr j₂ =>
        simp only [hk₁, hk₂, Function.comp_apply] at hxy
        have hg₂ : G.chart j₂ y₂ ∈ closedBall (0 : E4) 1 :=
          ball_subset_closedBall (hG.1 j₂ ⟨y₂, hy₂, rfl⟩)
        exact disjoint_left.mp (F.disjoint j₁.property) ⟨y₁, hy₁, rfl⟩ ⟨G.chart j₂ y₂, hg₂, hxy⟩
    | inr j₁ =>
      cases hk₂ : graftEquiv i G.n k₂ with
      | inl j₂ =>
        simp only [hk₁, hk₂, Function.comp_apply] at hxy
        have hg₁ : G.chart j₁ y₁ ∈ closedBall (0 : E4) 1 :=
          ball_subset_closedBall (hG.1 j₁ ⟨y₁, hy₁, rfl⟩)
        exact disjoint_left.mp (F.disjoint j₂.property.symm) ⟨G.chart j₁ y₁, hg₁, rfl⟩
          ⟨y₂, hy₂, hxy⟩
      | inr j₂ =>
        simp only [hk₁, hk₂, Function.comp_apply] at hxy
        have hjne : j₁ ≠ j₂ := fun h => he_ne (by rw [hk₁, hk₂, h])
        have hg₁ : G.chart j₁ y₁ ∈ U := hBU (ball_subset_closedBall (hG.1 j₁ ⟨y₁, hy₁, rfl⟩))
        have hg₂ : G.chart j₂ y₂ ∈ U := hBU (ball_subset_closedBall (hG.1 j₂ ⟨y₂, hy₂, rfl⟩))
        have heq := hinj hg₂ hg₁ hxy
        exact disjoint_left.mp (G.disjoint hjne) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩

open Classical in
theorem substBallFilling_zeros {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i))
    (U : Set E4) (hUo : IsOpen U) (hBU : closedBall (0 : E4) 1 ⊆ U)
    (hinj : InjOn (F.chart i) U)
    (hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U)
    (f' : E4 → E2)
    (hf'_def : ∀ x, f' x = if x ∈ F.chart i '' ball (0 : E4) 1 then
      G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) x) else F.surface.f x)
    (hopen_ballImg : IsOpen (F.chart i '' ball (0 : E4) 1))
    (rG : ℝ) (hrG_lt : rG < 1)
    (hconeG : ∀ y : E4, rG ≤ ‖y‖ →
      G.surface.f y = (F.link i).f y ∧ (y ∈ G.surface.carrier ↔ y ∈ (F.link i).cone))
    (O_col : Set E4) (hO_col_sub : sphere (0 : E4) 1 ⊆ O_col)
    (hO_col_U : ∀ w ∈ O_col, w ∈ U)
    (hO_col_eq : ∀ w ∈ O_col,
      F.surface.f (F.chart i w) = (F.link i).f w ∧ G.surface.f w = (F.link i).f w ∧
      (1 ≤ ‖w‖ → (F.chart i w ∈ F.surface.carrier ↔ w ∈ (F.link i).cone)))
    (hf'_on_O : ∀ w ∈ O_col, f' (F.chart i w) = F.surface.f (F.chart i w) ∧
      f' (F.chart i w) = G.surface.f w)
    (hO_img_open : IsOpen (F.chart i '' O_col))
    (hclosed_img : IsClosed (F.chart i '' closedBall (0 : E4) 1)) :
    ∀ᶠ x in 𝓝ˢ (F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1)),
      f' x = 0 →
      x ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) ∨
      x ∈ (⋃ j : {j : Fin F.n // j ≠ i}, F.chart j.val '' ball (0 : E4) 1) ∪
        (F.chart i '' (⋃ j : Fin G.n, G.chart j '' ball (0 : E4) 1)) := by
  let ΦU := hlocOn.partialDiffeomorphOfInjOn hUo hinj
  have hΦU_src : ΦU.source = U := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..
  have hΦU_tgt : ΦU.target = F.chart i '' U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target ..
  have hΦU_coe : ∀ y, ΦU y = F.chart i y := fun y =>
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..) y
  have hΦU_symm_eq : ∀ {y : E4}, y ∈ U → ΦU.symm (F.chart i y) = y := fun {y} hy => by
    rw [← hΦU_coe]; exact ΦU.left_inv (hΦU_src ▸ hy)
  have hinv_eq_symm : ∀ {x : E4}, x ∈ F.chart i '' ball (0 : E4) 1 →
      Function.invFunOn (F.chart i) (ball (0 : E4) 1) x = ΦU.symm x := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hBU (ball_subset_closedBall hy)
    have hmem : Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y) ∈ ball (0 : E4) 1 :=
      Function.invFunOn_mem ⟨y, hy, rfl⟩
    have heq : F.chart i (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y)) =
        F.chart i y := Function.invFunOn_eq ⟨y, hy, rfl⟩
    rw [hΦU_symm_eq hyU]
    exact hinj (hBU (ball_subset_closedBall hmem)) hyU heq
  have hbdry : ∀ y : E4, y ∈ sphere (0 : E4) 1 → F.chart i y ∈ F.surface.carrier →
      y ∈ G.surface.carrier →
      ∀ᶠ z in 𝓝 (F.chart i y), f' z = 0 →
        z ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) ∨
        z ∈ (⋃ j : {j : Fin F.n // j ≠ i}, F.chart j.val '' ball (0 : E4) 1) ∪
          (F.chart i '' (⋃ j : Fin G.n, G.chart j '' ball (0 : E4) 1)) := by
    intro y hyS hxF hyG
    have hy1 : y ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall hyS
    have hF_z := eventually_nhdsSet_iff_forall.mp F.isFramedSurface.zeros (F.chart i y) hxF
    have hG_z := eventually_nhdsSet_iff_forall.mp G.isFramedSurface.zeros y hyG
    have hcont : ContinuousAt ΦU.symm (F.chart i y) :=
      (ΦU.contMDiffOn_invFun.contMDiffAt
        (ΦU.open_target.mem_nhds (hΦU_tgt ▸ ⟨y, hBU hy1, rfl⟩))).continuousAt
    have hG_pull : ∀ᶠ z in 𝓝 (F.chart i y), G.surface.f (ΦU.symm z) = 0 →
        ΦU.symm z ∈ G.surface.carrier ∨
          ΦU.symm z ∈ ⋃ j, G.chart j '' ball (0 : E4) 1 := by
      rw [← hΦU_symm_eq (hBU hy1)] at hG_z
      exact hcont.eventually hG_z
    filter_upwards [hO_img_open.mem_nhds ⟨y, hO_col_sub hyS, rfl⟩, hF_z, hG_pull] with
      z hz hFz hGz hf0
    obtain ⟨w, hw, rfl⟩ := hz
    have hOn := hf'_on_O w hw
    by_cases hwb : w ∈ ball (0 : E4) 1
    · rw [hΦU_symm_eq (hO_col_U w hw)] at hGz
      rcases hGz (hOn.2.symm.trans hf0) with hwG | hwH
      · exact .inl (.inr ⟨w, ⟨hwG, ball_subset_closedBall hwb⟩, rfl⟩)
      · exact .inr (.inr ⟨w, hwH, rfl⟩)
    · rcases hFz (hOn.1.symm.trans hf0) with hzF | hzH
      · exact .inl (.inl hzF)
      · obtain ⟨j, u, hu, huj⟩ := mem_iUnion.mp hzH
        by_cases hji : j = i
        · subst hji
          exact (hwb (hinj (hBU (ball_subset_closedBall hu)) (hO_col_U w hw) huj ▸ hu)).elim
        · exact .inr (.inl (mem_iUnion.mpr ⟨⟨j, hji⟩, u, hu, huj⟩))
  rw [eventually_nhdsSet_iff_forall]
  rintro x (hxF | hxG)
  · by_cases hcb : x ∈ F.chart i '' closedBall (0 : E4) 1
    · obtain ⟨y, hy1, rfl⟩ := hcb
      have hy_notBall : y ∉ ball (0 : E4) 1 := fun hyb =>
        disjoint_left.mp F.isFramedSurface.disjoint hxF (mem_iUnion.mpr ⟨i, y, hyb, rfl⟩)
      have hyS : y ∈ sphere (0 : E4) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy1
        have h2 : ¬ ‖y‖ < 1 := fun hlt => hy_notBall (mem_ball_zero_iff.mpr hlt)
        linarith
      have hyG : y ∈ G.surface.carrier := by
        have hc := hO_col_eq y (hO_col_sub hyS)
        have h1 : (1 : ℝ) ≤ ‖y‖ := (mem_sphere_zero_iff_norm.mp hyS).ge
        exact (hconeG y (hrG_lt.le.trans h1)).2.mpr ((hc.2.2 h1).mp hxF)
      exact hbdry y hyS hxF hyG
    · have hF_z := eventually_nhdsSet_iff_forall.mp F.isFramedSurface.zeros x hxF
      filter_upwards [hclosed_img.isOpen_compl.mem_nhds hcb, hF_z] with z hz hFz hf0
      have hnotb : z ∉ F.chart i '' ball (0 : E4) 1 :=
        fun hzb => hz (image_mono ball_subset_closedBall hzb)
      have hfF : F.surface.f z = 0 := by
        rw [hf'_def z] at hf0
        simp only [hnotb, ↓reduceIte] at hf0
        exact hf0
      rcases hFz hfF with hzF | hzH
      · exact .inl (.inl hzF)
      · obtain ⟨j, u, hu, huj⟩ := mem_iUnion.mp hzH
        by_cases hji : j = i
        · subst hji; exact (hnotb ⟨u, hu, huj⟩).elim
        · exact .inr (.inl (mem_iUnion.mpr ⟨⟨j, hji⟩, u, hu, huj⟩))
  · obtain ⟨y, ⟨hyG, hy1⟩, rfl⟩ := hxG
    by_cases hyb : y ∈ ball (0 : E4) 1
    · have hG_z := eventually_nhdsSet_iff_forall.mp G.isFramedSurface.zeros y hyG
      have hcont : ContinuousAt ΦU.symm (F.chart i y) :=
        (ΦU.contMDiffOn_invFun.contMDiffAt
          (ΦU.open_target.mem_nhds (hΦU_tgt ▸ ⟨y, hBU hy1, rfl⟩))).continuousAt
      have hG_pull : ∀ᶠ z in 𝓝 (F.chart i y), G.surface.f (ΦU.symm z) = 0 →
          ΦU.symm z ∈ G.surface.carrier ∨
            ΦU.symm z ∈ ⋃ j, G.chart j '' ball (0 : E4) 1 := by
        rw [← hΦU_symm_eq (hBU hy1)] at hG_z
        exact hcont.eventually hG_z
      filter_upwards [hopen_ballImg.mem_nhds ⟨y, hyb, rfl⟩, hG_pull] with z hz hGz hf0
      obtain ⟨w, hwb, rfl⟩ := hz
      have hwU : w ∈ U := hBU (ball_subset_closedBall hwb)
      have hfg : G.surface.f w = 0 := by
        have hmem : F.chart i w ∈ F.chart i '' ball (0 : E4) 1 := ⟨w, hwb, rfl⟩
        rw [hf'_def] at hf0
        simp only [hmem, ↓reduceIte] at hf0
        rw [hinv_eq_symm hmem, hΦU_symm_eq hwU] at hf0
        exact hf0
      rw [hΦU_symm_eq hwU] at hGz
      rcases hGz hfg with hwG | hwH
      · exact .inl (.inr ⟨w, ⟨hwG, ball_subset_closedBall hwb⟩, rfl⟩)
      · exact .inr (.inr ⟨w, hwH, rfl⟩)
    · have hyS : y ∈ sphere (0 : E4) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy1
        have h2 : ¬ ‖y‖ < 1 := fun hlt => hyb (mem_ball_zero_iff.mpr hlt)
        linarith
      have hc := hO_col_eq y (hO_col_sub hyS)
      have h1 : (1 : ℝ) ≤ ‖y‖ := (mem_sphere_zero_iff_norm.mp hyS).ge
      have hxF : F.chart i y ∈ F.surface.carrier :=
        (hc.2.2 h1).mpr ((hconeG y (hrG_lt.le.trans h1)).2.mp hyG)
      exact hbdry y hyS hxF hyG

theorem substBallFilling_smooth_submersion {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i))
    (U : Set E4) (hUo : IsOpen U) (hBU : closedBall (0 : E4) 1 ⊆ U)
    (hinj : InjOn (F.chart i) U)
    (hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U)
    (f' : E4 → E2)
    (hf'_germ_F : f' =ᶠ[𝓝ˢ F.surface.carrier] F.surface.f)
    (hf'_germ_G : f' =ᶠ[𝓝ˢ (F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1))]
      (G.surface.f ∘ (hlocOn.partialDiffeomorphOfInjOn hUo hinj).symm)) :
    (∀ᶠ x in 𝓝ˢ (F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1)),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ f' x) ∧
    (∀ x ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1),
      Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) f' x)) := by
  let ΦU := hlocOn.partialDiffeomorphOfInjOn hUo hinj
  have hΦU_src : ΦU.source = U := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..
  have hΦU_tgt : ΦU.target = F.chart i '' U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target ..
  have hΦU_coe : ∀ y, ΦU y = F.chart i y := fun y =>
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..) y
  have hΦU_symm_eq : ∀ {y : E4}, y ∈ U → ΦU.symm (F.chart i y) = y := fun {y} hy => by
    rw [← hΦU_coe]; exact ΦU.left_inv (hΦU_src ▸ hy)
  constructor
  · rw [eventually_nhdsSet_iff_forall]
    rintro x (hxF | hxG)
    · have h1 := eventually_nhdsSet_iff_forall.mp hf'_germ_F.eventually_nhdsSet x hxF
      have h2 := eventually_nhdsSet_iff_forall.mp F.isFramedSurface.smooth x hxF
      exact (h1.and h2).mono fun _ ⟨he, hs⟩ => hs.congr_of_eventuallyEq he
    · obtain ⟨y, ⟨hyG, hy1⟩, rfl⟩ := hxG
      have h1 := eventually_nhdsSet_iff_forall.mp hf'_germ_G.eventually_nhdsSet (F.chart i y)
        ⟨y, ⟨hyG, hy1⟩, rfl⟩
      have h2 : ∀ᶠ z in 𝓝 (F.chart i y), ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞
          (G.surface.f ∘ ΦU.symm) z := by
        have hGs := eventually_nhdsSet_iff_forall.mp G.isFramedSurface.smooth y hyG
        have hcont : ContinuousAt ΦU.symm (F.chart i y) :=
          (ΦU.contMDiffOn_invFun.contMDiffAt
            (ΦU.open_target.mem_nhds (hΦU_tgt ▸ ⟨y, hBU hy1, rfl⟩))).continuousAt
        have hsm_inv : ∀ᶠ z in 𝓝 (F.chart i y),
            ContMDiffAt (𝓡 4) (𝓡 4) ∞ ΦU.symm z :=
          eventually_of_mem
            (ΦU.open_target.mem_nhds (hΦU_tgt ▸ ⟨y, hBU hy1, rfl⟩)) fun z hz =>
            ΦU.contMDiffOn_invFun.contMDiffAt (ΦU.open_target.mem_nhds hz)
        have hsm_G : ∀ᶠ z in 𝓝 (F.chart i y),
            ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ G.surface.f (ΦU.symm z) := by
          rw [← hΦU_symm_eq (hBU hy1)] at hGs
          exact hcont.eventually hGs
        exact (hsm_G.and hsm_inv).mono fun z ⟨hGz, hiz⟩ => hGz.comp z hiz
      exact (h1.and h2).mono fun _ ⟨he, hs⟩ => hs.congr_of_eventuallyEq he
  · rintro x (hxF | hxG)
    · rw [(hf'_germ_F.filter_mono (nhds_le_nhdsSet hxF)).mfderiv_eq]
      exact F.isFramedSurface.submersion x hxF
    · obtain ⟨y, ⟨hyG, hy1⟩, rfl⟩ := hxG
      rw [(hf'_germ_G.filter_mono (nhds_le_nhdsSet ⟨y, ⟨hyG, hy1⟩, rfl⟩)).mfderiv_eq]
      have hinv_diff : MDifferentiableAt (𝓡 4) (𝓡 4) ΦU.symm (F.chart i y) :=
        (ΦU.contMDiffOn_invFun.contMDiffAt
          (ΦU.open_target.mem_nhds (hΦU_tgt ▸ ⟨y, hBU hy1, rfl⟩))).mdifferentiableAt (by simp)
      have hG_diff :
          MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) G.surface.f (ΦU.symm (F.chart i y)) := by
        rw [hΦU_symm_eq (hBU hy1)]
        exact (G.isFramedSurface.smooth.self_of_nhdsSet y hyG).mdifferentiableAt (by simp)
      change Function.Surjective
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) (G.surface.f ∘ ΦU.symm) (F.chart i y))
      rw [mfderiv_comp (F.chart i y) hG_diff hinv_diff, hΦU_symm_eq (hBU hy1)]
      have hinv_loc : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ΦU.symm (F.chart i y) :=
        isLocalDiffeomorphAt_of_eqOn (Φ := ΦU.symm)
          (show F.chart i y ∈ ΦU.symm.source from by
            change F.chart i y ∈ ΦU.target
            rw [hΦU_tgt]
            exact ⟨y, hBU hy1, rfl⟩)
          fun _ _ => rfl
      obtain ⟨eqv, heqv⟩ := hinv_loc.isInvertible_mfderiv (by simp)
      rw [← heqv]
      exact (G.isFramedSurface.submersion y hyG).comp eqv.surjective

open Classical in
theorem substBallFilling_isFramedSurface {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i)) (hG : G.IsInUnitBall)
    (ch : Fin ((F.n - 1) + G.n) → E4 → E4)
    (hch : ch = fun k => match graftEquiv i G.n k with
      | .inl j => F.chart j.val
      | .inr j => F.chart i ∘ G.chart j)
    (f' : E4 → E2)
    (hf'_def : ∀ x, f' x = if x ∈ F.chart i '' ball (0 : E4) 1 then
      G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) x) else F.surface.f x) :
    IsFramedSurface
      ⟨F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1), f'⟩
      (⋃ k, ch k '' ball (0 : E4) 1) := by
  let e := graftEquiv i G.n
  obtain ⟨U, hUo, hBU, hinj, hloc⟩ := F.isBallChart i
  have hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U := fun y => (hloc y y.property).1
  let ΦU := hlocOn.partialDiffeomorphOfInjOn hUo hinj
  have hΦU_src : ΦU.source = U := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..
  have hΦU_tgt : ΦU.target = F.chart i '' U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target ..
  have hΦU_coe : ∀ y, ΦU y = F.chart i y := fun y =>
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..) y
  have hΦU_symm_eq : ∀ {y : E4}, y ∈ U → ΦU.symm (F.chart i y) = y := fun {y} hy => by
    rw [← hΦU_coe]; exact ΦU.left_inv (hΦU_src ▸ hy)
  have hinv_eq_symm : ∀ {x : E4}, x ∈ F.chart i '' ball (0 : E4) 1 →
      Function.invFunOn (F.chart i) (ball (0 : E4) 1) x = ΦU.symm x := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hBU (ball_subset_closedBall hy)
    have hmem : Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y) ∈ ball (0 : E4) 1 :=
      Function.invFunOn_mem ⟨y, hy, rfl⟩
    have heq : F.chart i (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y)) =
        F.chart i y := Function.invFunOn_eq ⟨y, hy, rfl⟩
    rw [hΦU_symm_eq hyU]
    exact hinj (hBU (ball_subset_closedBall hmem)) hyU heq
  have hopen_ballImg : IsOpen (F.chart i '' ball (0 : E4) 1) := by
    have hEq : F.chart i '' ball (0 : E4) 1 = ΦU.target ∩ ΦU.symm ⁻¹' ball (0 : E4) 1 := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyU : y ∈ U := hBU (ball_subset_closedBall hy)
        exact ⟨hΦU_tgt ▸ ⟨y, hyU, rfl⟩, by rw [mem_preimage, hΦU_symm_eq hyU]; exact hy⟩
      · rintro ⟨hx, hxs⟩
        obtain ⟨y, hyU, rfl⟩ := hΦU_tgt ▸ hx
        rw [mem_preimage, hΦU_symm_eq hyU] at hxs
        exact ⟨y, hxs, rfl⟩
    rw [hEq]
    exact ΦU.toOpenPartialHomeomorph.symm.isOpen_inter_preimage isOpen_ball
  obtain ⟨rG, hrG_lt, hconeG⟩ := hG.2
  obtain ⟨Ucol, hUcol_open, hUcol_sub, hUcol_eq⟩ := eventually_nhdsSet_iff_exists.mp (F.collar i)
  let O_col : Set E4 := Ucol ∩ U ∩ {w : E4 | rG < ‖w‖}
  have hO_col_open : IsOpen O_col :=
    (hUcol_open.inter hUo).inter (isOpen_lt continuous_const continuous_norm)
  have hO_col_sub : sphere (0 : E4) 1 ⊆ O_col := fun y hy =>
    ⟨⟨hUcol_sub hy, hBU (sphere_subset_closedBall hy)⟩, by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hy]; exact hrG_lt⟩
  have hO_col_eq : ∀ w ∈ O_col,
      F.surface.f (F.chart i w) = (F.link i).f w ∧ G.surface.f w = (F.link i).f w ∧
      (1 ≤ ‖w‖ → (F.chart i w ∈ F.surface.carrier ↔ w ∈ (F.link i).cone)) := fun w hw =>
    let hc := hUcol_eq w hw.1.1
    ⟨hc.1, (hconeG w (le_of_lt hw.2)).1, hc.2⟩
  have hf'_on_O : ∀ w ∈ O_col, f' (F.chart i w) = F.surface.f (F.chart i w) ∧
      f' (F.chart i w) = G.surface.f w := fun w hw => by
    have hEq := hO_col_eq w hw
    by_cases hwb : w ∈ ball (0 : E4) 1
    · have hmem : F.chart i w ∈ F.chart i '' ball (0 : E4) 1 := ⟨w, hwb, rfl⟩
      have hval : f' (F.chart i w) = G.surface.f w := by
        rw [hf'_def]; simp only [hmem, ↓reduceIte]
        rw [hinv_eq_symm hmem, hΦU_symm_eq hw.1.2]
      exact ⟨hval.trans (hEq.2.1.trans hEq.1.symm), hval⟩
    · have hnot : F.chart i w ∉ F.chart i '' ball (0 : E4) 1 := by
        rintro ⟨z, hz, hzw⟩
        exact hwb (hinj (hBU (ball_subset_closedBall hz)) hw.1.2 hzw ▸ hz)
      have hval : f' (F.chart i w) = F.surface.f (F.chart i w) := by
        rw [hf'_def]; simp only [hnot, ↓reduceIte]
      exact ⟨hval, hval.trans (hEq.1.trans hEq.2.1.symm)⟩
  have hO_img_open : IsOpen (F.chart i '' O_col) := by
    have hEq : F.chart i '' O_col = ΦU.target ∩ ΦU.symm ⁻¹' O_col := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hΦU_tgt ▸ ⟨w, hw.1.2, rfl⟩, by rw [mem_preimage, hΦU_symm_eq hw.1.2]; exact hw⟩
      · rintro ⟨hx, hxs⟩
        obtain ⟨w, hwU, rfl⟩ := hΦU_tgt ▸ hx
        rw [mem_preimage, hΦU_symm_eq hwU] at hxs
        exact ⟨w, hxs, rfl⟩
    rw [hEq]
    exact ΦU.toOpenPartialHomeomorph.symm.isOpen_inter_preimage hO_col_open
  have hclosed_img : IsClosed (F.chart i '' closedBall (0 : E4) 1) :=
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (F.isBallChart i).continuousOn).isClosed
  have hf'_germ_F : f' =ᶠ[𝓝ˢ F.surface.carrier] F.surface.f := by
    change ∀ᶠ x in 𝓝ˢ F.surface.carrier, f' x = F.surface.f x
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    by_cases hcb : x ∈ F.chart i '' closedBall (0 : E4) 1
    · obtain ⟨y, hy, rfl⟩ := hcb
      have hy_notBall : y ∉ ball (0 : E4) 1 := fun hyb =>
        disjoint_left.mp F.isFramedSurface.disjoint hx (mem_iUnion.mpr ⟨i, y, hyb, rfl⟩)
      have hyS : y ∈ sphere (0 : E4) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        have h2 : ¬ ‖y‖ < 1 := fun hlt => hy_notBall (mem_ball_zero_iff.mpr hlt)
        linarith
      refine eventually_of_mem (hO_img_open.mem_nhds ⟨y, hO_col_sub hyS, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩; exact (hf'_on_O w hw).1
    · refine eventually_of_mem (hclosed_img.isOpen_compl.mem_nhds hcb) fun z hz => ?_
      rw [hf'_def]
      have hnotb : z ∉ F.chart i '' ball (0 : E4) 1 :=
        fun hzb => hz (image_mono ball_subset_closedBall hzb)
      simp only [hnotb, ↓reduceIte]
  have hf'_germ_G :
      f' =ᶠ[𝓝ˢ (F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1))]
        (G.surface.f ∘ ΦU.symm) := by
    change ∀ᶠ x in 𝓝ˢ (F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1)),
      f' x = G.surface.f (ΦU.symm x)
    rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨y, ⟨hyG, hy1⟩, rfl⟩
    by_cases hyb : y ∈ ball (0 : E4) 1
    · refine eventually_of_mem (hopen_ballImg.mem_nhds ⟨y, hyb, rfl⟩) fun z hz => ?_
      rw [hf'_def]; simp only [hz, ↓reduceIte]; rw [hinv_eq_symm hz]
    · have hyS : y ∈ sphere (0 : E4) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy1
        have h2 : ¬ ‖y‖ < 1 := fun hlt => hyb (mem_ball_zero_iff.mpr hlt)
        linarith
      refine eventually_of_mem (hO_img_open.mem_nhds ⟨y, hO_col_sub hyS, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩; rw [hΦU_symm_eq hw.1.2]; exact (hf'_on_O w hw).2
  have hhole_eq : (⋃ k, ch k '' ball (0 : E4) 1) =
      (⋃ j : {j : Fin F.n // j ≠ i}, F.chart j.val '' ball (0 : E4) 1) ∪
      (F.chart i '' (⋃ j : Fin G.n, G.chart j '' ball (0 : E4) 1)) := by
    ext x; simp only [mem_iUnion, mem_union, mem_image]; constructor
    · rintro ⟨k, y, hy, rfl⟩
      rw [hch]; cases hk : graftEquiv i G.n k with
      | inl j => simp only [hk]; exact .inl ⟨j, y, hy, rfl⟩
      | inr j => simp only [hk]; exact .inr ⟨G.chart j y, ⟨j, y, hy, rfl⟩, rfl⟩
    · rintro (⟨j, y, hy, rfl⟩ | ⟨_, ⟨j, y, hy, rfl⟩, rfl⟩)
      · refine ⟨e.symm (.inl j), y, hy, ?_⟩
        rw [hch]; simp only [e, Equiv.apply_symm_apply]
      · refine ⟨e.symm (.inr j), y, hy, ?_⟩
        rw [hch]; simp only [e, Equiv.apply_symm_apply, Function.comp_apply]
  have hss := substBallFilling_smooth_submersion F i G U hUo hBU hinj hlocOn f' hf'_germ_F
    hf'_germ_G
  exact
    { isClosed := F.isFramedSurface.isClosed.union
        (((isCompact_closedBall (0 : E4) 1).inter_left
          G.isFramedSurface.isClosed).image_of_continuousOn
          ((F.isBallChart i).continuousOn.mono inter_subset_right)).isClosed
      disjoint := by
        rw [hhole_eq, disjoint_left]
        intro x hx1 hx2
        rcases hx1 with hxF | ⟨y, ⟨hyG, hy1⟩, rfl⟩
        · rcases hx2 with h1 | h2
          · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp h1
            exact disjoint_left.mp F.isFramedSurface.disjoint hxF
              (mem_iUnion.mpr ⟨j.val, z, hz, rfl⟩)
          · obtain ⟨w, hw, hwx⟩ := h2
            obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
            rw [← hwx] at hxF
            have hgw : G.chart j z ∈ ball (0 : E4) 1 := hG.1 j ⟨z, ball_subset_closedBall hz, rfl⟩
            exact disjoint_left.mp F.isFramedSurface.disjoint hxF
              (mem_iUnion.mpr ⟨i, G.chart j z, hgw, rfl⟩)
        · rcases hx2 with h1 | h2
          · obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.mp h1
            exact disjoint_left.mp (F.disjoint j.property.symm) ⟨y, hy1, rfl⟩
              ⟨z, ball_subset_closedBall hz, hzx⟩
          · obtain ⟨w, hw, hwx⟩ := h2
            obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
            have hgw : G.chart j z ∈ U :=
              hBU (ball_subset_closedBall (hG.1 j ⟨z, ball_subset_closedBall hz, rfl⟩))
            have hyw : G.chart j z = y := hinj hgw (hBU hy1) hwx
            exact disjoint_left.mp G.isFramedSurface.disjoint hyG (mem_iUnion.mpr ⟨j, z, hz, hyw⟩)
      f_eq_zero := by
        rintro x (hxF | hxG)
        · exact (hf'_germ_F.self_of_nhdsSet hxF).trans (F.isFramedSurface.f_eq_zero x hxF)
        · obtain ⟨y, ⟨hyG, hy1⟩, rfl⟩ := hxG
          dsimp only
          rw [hf'_germ_G.self_of_nhdsSet ⟨y, ⟨hyG, hy1⟩, rfl⟩, Function.comp_apply,
            hΦU_symm_eq (hBU hy1)]
          exact G.isFramedSurface.f_eq_zero y hyG
      smooth := hss.1
      zeros := by
        rw [hhole_eq]
        exact substBallFilling_zeros F i G U hUo hBU hinj hlocOn f' hf'_def hopen_ballImg rG
          hrG_lt hconeG O_col hO_col_sub (fun _ hw => hw.1.2) hO_col_eq hf'_on_O hO_img_open
          hclosed_img
      submersion := hss.2 }

open Classical in
theorem substBallFilling_collar {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i)) (hG : G.IsInUnitBall)
    (ch : Fin ((F.n - 1) + G.n) → E4 → E4)
    (hch : ch = fun k => match graftEquiv i G.n k with
      | .inl j => F.chart j.val
      | .inr j => F.chart i ∘ G.chart j)
    (lk : Fin ((F.n - 1) + G.n) → FramedLink)
    (hlk : lk = fun k => match graftEquiv i G.n k with
      | .inl j => F.link j.val
      | .inr j => G.link j)
    (f' : E4 → E2)
    (hf'_def : ∀ x, f' x = if x ∈ F.chart i '' ball (0 : E4) 1 then
      G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) x) else F.surface.f x)
    (k : Fin ((F.n - 1) + G.n)) :
    ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      f' (ch k y) = (lk k).f y ∧
      (1 ≤ ‖y‖ →
        (ch k y ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) ↔
          y ∈ (lk k).cone)) := by
  subst hch; subst hlk
  obtain ⟨U, hUo, hBU, hinj, hloc⟩ := F.isBallChart i
  have hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U := fun y => (hloc y y.property).1
  let ΦU := hlocOn.partialDiffeomorphOfInjOn hUo hinj
  have hΦU_src : ΦU.source = U := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..
  have hΦU_coe : ∀ y, ΦU y = F.chart i y := fun y =>
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..) y
  have hΦU_symm_eq : ∀ {y : E4}, y ∈ U → ΦU.symm (F.chart i y) = y := fun {y} hy => by
    rw [← hΦU_coe]; exact ΦU.left_inv (hΦU_src ▸ hy)
  have hinv_eq_symm : ∀ {x : E4}, x ∈ F.chart i '' ball (0 : E4) 1 →
      Function.invFunOn (F.chart i) (ball (0 : E4) 1) x = ΦU.symm x := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hBU (ball_subset_closedBall hy)
    have hmem : Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y) ∈ ball (0 : E4) 1 :=
      Function.invFunOn_mem ⟨y, hy, rfl⟩
    have heq : F.chart i (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y)) =
        F.chart i y := Function.invFunOn_eq ⟨y, hy, rfl⟩
    rw [hΦU_symm_eq hyU]
    exact hinj (hBU (ball_subset_closedBall hmem)) hyU heq
  have hclosed_img : IsClosed (F.chart i '' closedBall (0 : E4) 1) :=
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (F.isBallChart i).continuousOn).isClosed
  cases hk : graftEquiv i G.n k with
  | inl j =>
    simp only [hk]
    obtain ⟨V, hVo, hBV, -, hlocV⟩ := F.isBallChart j.val
    have hcontV : ContinuousOn (F.chart j.val) V := fun y hy =>
      (hlocV y hy).1.contMDiffAt.continuousAt.continuousWithinAt
    have hopenV : IsOpen (V ∩ F.chart j.val ⁻¹' (F.chart i '' closedBall (0 : E4) 1)ᶜ) :=
      hcontV.isOpen_inter_preimage hVo hclosed_img.isOpen_compl
    have hsubV : sphere (0 : E4) 1 ⊆
        V ∩ F.chart j.val ⁻¹' (F.chart i '' closedBall (0 : E4) 1)ᶜ := fun y hy =>
      ⟨hBV (sphere_subset_closedBall hy), fun hmem =>
        disjoint_left.mp (F.disjoint j.property) ⟨y, sphere_subset_closedBall hy, rfl⟩ hmem⟩
    filter_upwards [F.collar j.val, hopenV.mem_nhdsSet.mpr hsubV] with y hy hdisj
    have hnotc : F.chart j.val y ∉ F.chart i '' closedBall (0 : E4) 1 := hdisj.2
    have hnotb : F.chart j.val y ∉ F.chart i '' ball (0 : E4) 1 :=
      fun hb => hnotc (image_mono ball_subset_closedBall hb)
    refine ⟨by rw [hf'_def]; simp only [hnotb, ↓reduceIte]; exact hy.1, fun h1 => ?_⟩
    have hnotG : F.chart j.val y ∉ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) :=
      fun hmem => hnotc (image_mono inter_subset_right hmem)
    simp only [mem_union, or_iff_left hnotG]
    exact hy.2 h1
  | inr j =>
    simp only [hk]
    obtain ⟨V, hVo, hBV, -, hlocV⟩ := G.isBallChart j
    have hcontV : ContinuousOn (G.chart j) V := fun y hy =>
      (hlocV y hy).1.contMDiffAt.continuousAt.continuousWithinAt
    have hopenV : IsOpen (V ∩ G.chart j ⁻¹' ball (0 : E4) 1) :=
      hcontV.isOpen_inter_preimage hVo isOpen_ball
    have hsubV : sphere (0 : E4) 1 ⊆ V ∩ G.chart j ⁻¹' ball (0 : E4) 1 := fun y hy =>
      ⟨hBV (sphere_subset_closedBall hy), hG.1 j ⟨y, sphere_subset_closedBall hy, rfl⟩⟩
    filter_upwards [G.collar j, hopenV.mem_nhdsSet.mpr hsubV] with y hy hnb
    have hgb : G.chart j y ∈ ball (0 : E4) 1 := hnb.2
    have hmem : F.chart i (G.chart j y) ∈ F.chart i '' ball (0 : E4) 1 := ⟨_, hgb, rfl⟩
    have hgu : G.chart j y ∈ U := hBU (ball_subset_closedBall hgb)
    refine ⟨?_, fun h1 => ?_⟩
    · rw [Function.comp_apply, hf'_def]; simp only [hmem, ↓reduceIte]
      rw [hinv_eq_symm hmem, hΦU_symm_eq hgu]; exact hy.1
    · change F.chart i (G.chart j y) ∈
          F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) ↔
        y ∈ (G.link j).cone
      have hnotF : F.chart i (G.chart j y) ∉ F.surface.carrier := fun hF =>
        disjoint_left.mp F.isFramedSurface.disjoint hF (mem_iUnion.mpr ⟨i, hmem⟩)
      simp only [mem_union, or_iff_right hnotF, mem_image, mem_inter_iff]
      constructor
      · rintro ⟨w, ⟨hwG, hw1⟩, hweq⟩
        have heq : w = G.chart j y := hinj (hBU hw1) hgu hweq
        exact (hy.2 h1).mp (heq ▸ hwG)
      · intro hyL
        exact ⟨G.chart j y, ⟨(hy.2 h1).mpr hyL, ball_subset_closedBall hgb⟩, rfl⟩

open Classical in
/-- Explicit geometric substitution of a unit-ball filling `G` into the `i`-th input ball of a
ball filling `F`, enumerated in graft order (MWW Definition 5.3, l.1762–1765; F l.207–210). -/
def substBallFilling {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i)) (hG : G.IsInUnitBall) :
    BallFilling H ℓ :=
  let e := graftEquiv i G.n
  let ch : Fin ((F.n - 1) + G.n) → E4 → E4 := fun k =>
    match e k with
    | .inl j => F.chart j.val
    | .inr j => F.chart i ∘ G.chart j
  let lk : Fin ((F.n - 1) + G.n) → FramedLink := fun k =>
    match e k with
    | .inl j => F.link j.val
    | .inr j => G.link j
  let lb : ∀ k, H (lk k) := fun k =>
    match hk : e k with
    | .inl j => by
        have hlk : lk k = F.link j.val := by simp [lk, hk]
        exact hlk.symm ▸ F.label j.val
    | .inr j => by
        have hlk : lk k = G.link j := by simp [lk, hk]
        exact hlk.symm ▸ G.label j
  let car' : Set E4 := F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1)
  let f' : E4 → E2 := fun x =>
    if x ∈ F.chart i '' ball (0 : E4) 1 then
      G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) x)
    else F.surface.f x
  { n := (F.n - 1) + G.n
    chart := ch
    link := lk
    label := lb
    surface := ⟨car', f'⟩
    isBallChart := (substBallFilling_isBallChart_disjoint F i G hG ch rfl).1
    disjoint := (substBallFilling_isBallChart_disjoint F i G hG ch rfl).2
    isFramedSurface := substBallFilling_isFramedSurface F i G hG ch rfl f' (fun _ => rfl)
    collar := fun k => substBallFilling_collar F i G hG ch rfl lk rfl f' (fun _ => rfl) k
    end_eq := by
      have hcomp : IsCompact (F.chart i '' closedBall (0 : E4) 1) :=
        (isCompact_closedBall (0 : E4) 1).image_of_continuousOn (F.isBallChart i).continuousOn
      filter_upwards [F.end_eq, hcomp.compl_mem_cocompact] with x hx hnx
      have hnotb : x ∉ F.chart i '' ball (0 : E4) 1 :=
        fun hb => hnx (image_mono ball_subset_closedBall hb)
      have hnotG : x ∉ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) :=
        fun hg => hnx (image_mono inter_subset_right hg)
      refine ⟨?_, ?_⟩
      · dsimp only [f']; simp only [hnotb, ↓reduceIte]; exact hx.1
      · simp only [car', mem_union, or_iff_left hnotG]
        exact hx.2 }

open Classical in
/-- `substBallFilling F i G hG` realizes an ordered ball substitution of `G` into slot `i` of `F`
(MWW Definition 5.3, l.1762–1765; F l.207–210). -/
theorem substBallFilling_isOrderedSubst {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i)) (hG : G.IsInUnitBall) :
    F.IsOrderedSubst i G (substBallFilling F i G hG) := by
  let F' := substBallFilling F i G hG
  let e := graftEquiv i G.n
  have hUi := F.isBallChart i
  let U : Set E4 := hUi.choose
  have hUo : IsOpen U := hUi.choose_spec.1
  have hBU : closedBall (0 : E4) 1 ⊆ U := hUi.choose_spec.2.1
  have hinj : InjOn (F.chart i) U := hUi.choose_spec.2.2.1
  have hloc : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (F.chart i) y ∧
      Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation
        (F.chart i) y := hUi.choose_spec.2.2.2
  have hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U := fun y => (hloc y y.property).1
  let ΦU := hlocOn.partialDiffeomorphOfInjOn hUo hinj
  have hΦU_src : ΦU.source = U := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..
  have hΦU_tgt : ΦU.target = F.chart i '' U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target ..
  have hΦU_coe : ∀ y, ΦU y = F.chart i y := fun y =>
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..) y
  have hΦU_symm_eq : ∀ {y : E4}, y ∈ U → ΦU.symm (F.chart i y) = y := fun {y} hy => by
    rw [← hΦU_coe]
    exact ΦU.left_inv (hΦU_src ▸ hy)
  have hinv_eq_symm : ∀ {x : E4}, x ∈ F.chart i '' ball (0 : E4) 1 →
      Function.invFunOn (F.chart i) (ball (0 : E4) 1) x = ΦU.symm x := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hBU (ball_subset_closedBall hy)
    have hmem : Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y) ∈ ball (0 : E4) 1 :=
      Function.invFunOn_mem ⟨y, hy, rfl⟩
    have heq : F.chart i (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i y)) =
        F.chart i y := Function.invFunOn_eq ⟨y, hy, rfl⟩
    rw [hΦU_symm_eq hyU]
    exact hinj (hBU (ball_subset_closedBall hmem)) hyU heq
  obtain ⟨_, rG, hrG_lt, hconeG⟩ := hG
  obtain ⟨Ucol, hUcol_open, hUcol_sub, hUcol_eq⟩ := eventually_nhdsSet_iff_exists.mp (F.collar i)
  let O_col : Set E4 := Ucol ∩ U ∩ {w : E4 | rG < ‖w‖}
  have hO_col_open : IsOpen O_col :=
    (hUcol_open.inter hUo).inter (isOpen_lt continuous_const continuous_norm)
  have hO_col_sub : sphere (0 : E4) 1 ⊆ O_col := fun y hy =>
    ⟨⟨hUcol_sub hy, hBU (sphere_subset_closedBall hy)⟩, by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hy]; exact hrG_lt⟩
  have hO_img_open : IsOpen (F.chart i '' O_col) := by
    have hEq : F.chart i '' O_col = ΦU.target ∩ ΦU.symm ⁻¹' O_col := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hΦU_tgt ▸ ⟨w, hw.1.2, rfl⟩, by rw [mem_preimage, hΦU_symm_eq hw.1.2]; exact hw⟩
      · rintro ⟨hx, hxs⟩
        obtain ⟨w, hwU, rfl⟩ := hΦU_tgt ▸ hx
        rw [mem_preimage, hΦU_symm_eq hwU] at hxs
        exact ⟨w, hxs, rfl⟩
    rw [hEq]
    exact ΦU.toOpenPartialHomeomorph.symm.isOpen_inter_preimage hO_col_open
  have hclosed_img : IsClosed (F.chart i '' closedBall (0 : E4) 1) :=
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (F.isBallChart i).continuousOn).isClosed
  refine ⟨e, strictMono_graftPosition_comp_graftEquiv i G.n, fun j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
    rfl, ?_, ?_⟩
  · refine Sigma.ext ?_ ?_
    · change (match e (e.symm (.inl j)) with | .inl j' => F.link j'.val | .inr j' => G.link j') =
        F.link j.val
      rw [Equiv.apply_symm_apply]
    · simp only [substBallFilling, Filling.tag]
      have hcast : ∀ {a b : FramedLink} (h : a = b) (x : H a), HEq (h ▸ x) x := by
        rintro a b rfl x; exact HEq.rfl
      have hlk : e (e.symm (.inl j)) = .inl j := Equiv.apply_symm_apply e (.inl j)
      split
      · rename_i j' h'
        have hjj : j' = j := Sum.inl.inj (h'.symm.trans hlk)
        subst hjj
        exact hcast _ _
      · rename_i j' h'
        exact absurd (h'.symm.trans hlk) (by simp)
  · refine Eventually.of_forall fun y => ?_
    change (match e (e.symm (.inl j)) with | .inl j' => F.chart j'.val | .inr j' => _) y =
      F.chart j.val y
    rw [Equiv.apply_symm_apply]
  · refine Sigma.ext ?_ ?_
    · change (match e (e.symm (.inr j)) with | .inl j' => F.link j'.val | .inr j' => G.link j') =
        G.link j
      rw [Equiv.apply_symm_apply]
    · simp only [substBallFilling, Filling.tag]
      have hcast : ∀ {a b : FramedLink} (h : a = b) (x : H a), HEq (h ▸ x) x := by
        rintro a b rfl x; exact HEq.rfl
      have hlk : e (e.symm (.inr j)) = .inr j := Equiv.apply_symm_apply e (.inr j)
      split
      · rename_i j' h'
        exact absurd (h'.symm.trans hlk) (by simp)
      · rename_i j' h'
        have hjj : j' = j := Sum.inr.inj (h'.symm.trans hlk)
        subst hjj
        exact hcast _ _
  · refine Eventually.of_forall fun y => ?_
    change (match e (e.symm (.inr j)) with | .inl j' => F.chart j'.val | .inr j' => _) y =
      F.chart i (G.chart j y)
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    by_cases hcb : x ∈ F.chart i '' closedBall (0 : E4) 1
    · obtain ⟨y, hy, rfl⟩ := hcb
      have hy_notBall : y ∉ ball (0 : E4) 1 := fun hyb =>
        disjoint_left.mp F.isFramedSurface.disjoint hx (mem_iUnion.mpr ⟨i, y, hyb, rfl⟩)
      have hyS : y ∈ sphere (0 : E4) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        have h2 : ¬ ‖y‖ < 1 := fun hlt => hy_notBall (mem_ball_zero_iff.mpr hlt)
        linarith
      refine eventually_of_mem (hO_img_open.mem_nhds ⟨y, hO_col_sub hyS, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      change (if F.chart i w ∈ F.chart i '' ball (0 : E4) 1 then
        G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i w)) else
        F.surface.f (F.chart i w)) = F.surface.f (F.chart i w)
      split_ifs with hwb
      · rw [hinv_eq_symm hwb, hΦU_symm_eq hw.1.2]
        exact (hconeG w (le_of_lt hw.2)).1.trans (hUcol_eq w hw.1.1).1.symm
      · rfl
    · refine eventually_of_mem (hclosed_img.isOpen_compl.mem_nhds hcb) fun z hz => ?_
      change (if z ∈ F.chart i '' ball (0 : E4) 1 then _ else F.surface.f z) = F.surface.f z
      have hnotb : z ∉ F.chart i '' ball (0 : E4) 1 :=
        fun hzb => hz (image_mono ball_subset_closedBall hzb)
      simp only [hnotb, ↓reduceIte]
  · rw [eventually_nhdsSet_iff_forall]
    rintro y ⟨hyG, hy1⟩
    by_cases hyb : y ∈ ball (0 : E4) 1
    · refine eventually_of_mem (isOpen_ball.mem_nhds hyb) fun w hwb => ?_
      have hmem : F.chart i w ∈ F.chart i '' ball (0 : E4) 1 := ⟨w, hwb, rfl⟩
      change (if F.chart i w ∈ F.chart i '' ball (0 : E4) 1 then
        G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i w)) else _) =
        G.surface.f w
      simp only [hmem, ↓reduceIte]
      rw [hinv_eq_symm hmem, hΦU_symm_eq (hBU (ball_subset_closedBall hwb))]
    · have hyS : y ∈ sphere (0 : E4) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy1
        have h2 : ¬ ‖y‖ < 1 := fun hlt => hyb (mem_ball_zero_iff.mpr hlt)
        linarith
      refine eventually_of_mem (hO_col_open.mem_nhds (hO_col_sub hyS)) fun w hw => ?_
      change (if F.chart i w ∈ F.chart i '' ball (0 : E4) 1 then
        G.surface.f (Function.invFunOn (F.chart i) (ball (0 : E4) 1) (F.chart i w)) else
        F.surface.f (F.chart i w)) = G.surface.f w
      split_ifs with hwb
      · rw [hinv_eq_symm hwb, hΦU_symm_eq hw.1.2]
      · exact (hUcol_eq w hw.1.1).1.trans (hconeG w (le_of_lt hw.2)).1.symm

open Classical in
/-- Substituting a unit-ball filling into a unit-ball filling produces a unit-ball filling
(MWW l.1070–1095; F l.1294–1302). -/
theorem substBallFilling_isInUnitBall {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (G : BallFilling H (F.link i))
    (hF : F.IsInUnitBall) (hG : G.IsInUnitBall) :
    (substBallFilling F i G hG).IsInUnitBall := by
  obtain ⟨hFballs, rF, hrF, hFcone⟩ := hF
  have hcomp : IsCompact (F.chart i '' closedBall (0 : E4) 1) :=
    (isCompact_closedBall (0 : E4) 1).image_of_continuousOn (F.isBallChart i).continuousOn
  obtain ⟨s, hs, hsub_s⟩ := exists_lt_subset_ball hcomp.isClosed (hFballs i)
  refine ⟨fun k => ?_, max rF s, max_lt hrF hs, fun x hx => ?_⟩
  · change (match graftEquiv i G.n k with
      | .inl j => F.chart j.val
      | .inr j => F.chart i ∘ G.chart j) '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) 1
    cases graftEquiv i G.n k with
    | inl j => exact hFballs j.val
    | inr j =>
      rintro _ ⟨y, hy, rfl⟩
      exact hFballs i ⟨G.chart j y, ball_subset_closedBall (hG.1 j ⟨y, hy, rfl⟩), rfl⟩
  · have hnotc : x ∉ F.chart i '' closedBall (0 : E4) 1 := fun hmem =>
      not_lt_of_ge ((le_max_right rF s).trans hx) (mem_ball_zero_iff.mp (hsub_s hmem))
    have hnotb : x ∉ F.chart i '' ball (0 : E4) 1 :=
      fun hb => hnotc (image_mono ball_subset_closedBall hb)
    have hnotG : x ∉ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) :=
      fun hg => hnotc (image_mono inter_subset_right hg)
    have hFc := hFcone x ((le_max_left rF s).trans hx)
    refine ⟨?_, ?_⟩
    · change (if x ∈ F.chart i '' ball (0 : E4) 1 then _ else F.surface.f x) = ℓ.f x
      simp only [hnotb, ↓reduceIte]
      exact hFc.1
    · change x ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) ↔
        x ∈ ℓ.cone
      simp only [mem_union, or_iff_left hnotG]
      exact hFc.2

theorem ballFilling_cast_isInUnitBall {H : FramedLink → Type} {a b : FramedLink}
    (h : a = b) (G : BallFilling H b) (hG : G.IsInUnitBall) :
    (h.symm ▸ G : BallFilling H a).IsInUnitBall := by
  subst h
  exact hG

theorem ballFilling_cast_n {H : FramedLink → Type} {a b : FramedLink}
    (h : a = b) (G : BallFilling H b) :
    (h.symm ▸ G : BallFilling H a).n = G.n := by
  subst h
  rfl

/-- The nested split-ball filling obtained by substituting `splitInner inner` into slot `i` of
`splitInner (Function.update outer i (splitInputs inner))`, labelled with its `(n - 1) + m`
graft-ordered input indices (MWW l.1070–1095; F l.207–210, 1294–1302). -/
def splitGraftFilling {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    BallFilling (fun _ => Option (Fin ((n - 1) + m)))
      (splitInputs (Function.update outer i (splitInputs inner))) :=
  let outer' := Function.update outer i (splitInputs inner)
  let F_raw := splitInner outer'
  let i₀ : Fin F_raw.n := (splitOrder outer').symm i
  have hlink : F_raw.link i₀ = splitInputs inner := by
    rw [splitInner_link, Equiv.apply_symm_apply]
    exact Function.update_self i (splitInputs inner) outer
  let F_unit : BallFilling (fun _ => Unit) (splitInputs outer') := F_raw.geometry
  let G_unit : BallFilling (fun _ => Unit) (F_unit.link i₀) :=
    hlink.symm ▸ (splitInner inner).geometry
  let sub := substBallFilling F_unit i₀ G_unit
    (ballFilling_cast_isInUnitBall hlink (splitInner inner).geometry (splitInner_unitBall inner))
  have hsub_n : sub.n = (n - 1) + m := by
    change (F_raw.n - 1) + (hlink.symm ▸ (splitInner inner).geometry :
      BallFilling (fun _ => Unit) (F_unit.link i₀)).n = (n - 1) + m
    rw [splitInner_n outer', ballFilling_cast_n hlink]
    change (n - 1) + (splitInner inner).n = (n - 1) + m
    rw [splitInner_n inner]
  { sub with label := fun k => some (Fin.cast hsub_n k) }

theorem splitGraftFilling_n {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    (splitGraftFilling outer i inner).n = (n - 1) + m := by
  dsimp only [splitGraftFilling]
  have hlink : (splitInner (Function.update outer i (splitInputs inner))).link
      ((splitOrder (Function.update outer i (splitInputs inner))).symm i) = splitInputs inner := by
    rw [splitInner_link, Equiv.apply_symm_apply]
    exact Function.update_self i (splitInputs inner) outer
  change ((splitInner (Function.update outer i (splitInputs inner))).n - 1) +
    (hlink.symm ▸ (splitInner inner).geometry :
      BallFilling (fun _ => Unit) _).n = (n - 1) + m
  rw [ballFilling_cast_n hlink, splitInner_n _]
  change (n - 1) + (splitInner inner).n = (n - 1) + m
  rw [splitInner_n inner]

theorem splitGraftFilling_unitBall {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    (splitGraftFilling outer i inner).IsInUnitBall := by
  let outer' := Function.update outer i (splitInputs inner)
  let i₀ : Fin (splitInner outer').n := (splitOrder outer').symm i
  have hlink : (splitInner outer').link i₀ = splitInputs inner := by
    rw [splitInner_link, Equiv.apply_symm_apply]
    exact Function.update_self i (splitInputs inner) outer
  exact substBallFilling_isInUnitBall (splitInner outer').geometry i₀
    (hlink.symm ▸ (splitInner inner).geometry) (splitInner_unitBall outer')
    (ballFilling_cast_isInUnitBall hlink (splitInner inner).geometry (splitInner_unitBall inner))

/-- `splitGraftFilling` realizes an ordered ball substitution from `splitInner` and `splitInner`
(MWW l.1070–1095; F l.207–210, 1294–1302). -/
theorem splitGraftFilling_isOrderedSubst {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    let outer' := Function.update outer i (splitInputs inner)
    let i₀ : Fin (splitInner outer').n := (splitOrder outer').symm i
    have hlink : (splitInner outer').link i₀ = splitInputs inner := by
      rw [splitInner_link, Equiv.apply_symm_apply]
      exact Function.update_self i (splitInputs inner) outer
    ((splitInner outer').geometry).IsOrderedSubst i₀
      (hlink.symm ▸ (splitInner inner).geometry) (splitGraftFilling outer i inner).geometry := by
  intro outer' i₀ hlink
  exact substBallFilling_isOrderedSubst (splitInner outer').geometry i₀
    (hlink.symm ▸ (splitInner inner).geometry)
    (ballFilling_cast_isInUnitBall hlink (splitInner inner).geometry (splitInner_unitBall inner))

/-- **Operadic associativity law on any `LasagnaAlgebra k`**: evaluating the nested grafted
split-ball filling `substBallFilling` of `splitInnerLabelled` into slot `i` of
`splitInnerLabelled` equals evaluating the inner split ball first and inserting its value into
slot `i` of the outer split ball (MWW l.1070–1095; F l.207–210, 1294–1302). -/
theorem splitGraft_eval_lasagnaAlgebra {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n) (inner : Fin m → FramedLink)
    (v_out : ∀ j : Fin n, A.H (Function.update outer i (splitInputs inner) j))
    (v_in : ∀ j : Fin m, A.H (inner j))
    (hv : A.ev (splitInnerLabelled inner v_in) =
      (Function.update_self i (splitInputs inner) outer) ▸ v_out i) :
    let outer' := Function.update outer i (splitInputs inner)
    let F_out := splitInnerLabelled outer' v_out
    let i₀ : Fin F_out.n := (splitOrder outer').symm i
    have hlink : F_out.link i₀ = splitInputs inner := by
      change (splitInner outer').link i₀ = splitInputs inner
      rw [splitInner_link, Equiv.apply_symm_apply]
      exact Function.update_self i (splitInputs inner) outer
    let G_in : BallFilling A.H (F_out.link i₀) := hlink.symm ▸ splitInnerLabelled inner v_in
    A.ev (substBallFilling F_out i₀ G_in
      (ballFilling_cast_isInUnitBall hlink (splitInnerLabelled inner v_in)
        (splitInnerLabelled_isInUnitBall inner v_in))) = A.ev F_out := by
  intro outer' F_out i₀ hlink G_in
  have hG_in : G_in.IsInUnitBall :=
    ballFilling_cast_isInUnitBall hlink (splitInnerLabelled inner v_in)
      (splitInnerLabelled_isInUnitBall inner v_in)
  refine A.ev_subst_ordered F_out i₀ G_in
    (substBallFilling F_out i₀ G_in hG_in) hG_in
    (substBallFilling_isOrderedSubst F_out i₀ G_in hG_in) ?_
  have hev_cast : ∀ {a b : FramedLink} (h : a = b) (G : BallFilling A.H b),
      A.ev (h.symm ▸ G : BallFilling A.H a) = h.symm ▸ A.ev G := by
    rintro a b rfl G; rfl
  rw [hev_cast hlink (splitInnerLabelled inner v_in), hv]
  change hlink.symm ▸ (Function.update_self i (splitInputs inner) outer ▸ v_out i) =
    (splitInner_link outer' i₀).symm ▸ v_out (splitOrder outer' i₀)
  have hcast_eq : ∀ {j₁ j₂ : Fin n} (hj : j₁ = j₂) {ℓ₀ ℓ₁ : FramedLink}
      (h1 : ℓ₀ = outer' j₁) (h2 : outer' j₂ = ℓ₁) (h3 : ℓ₀ = ℓ₁)
      (u : ∀ j, A.H (outer' j)),
      h3.symm ▸ (h2 ▸ u j₂) = h1.symm ▸ u j₁ := by
    rintro j₁ j₂ rfl ℓ₀ ℓ₁ rfl rfl h3 u
    rfl
  exact hcast_eq (Equiv.apply_symm_apply (splitOrder outer') i)
    (splitInner_link outer' i₀) (Function.update_self i (splitInputs inner) outer) hlink v_out

end BallSubstitution

/-! ### Section 5b: Link-complement connectedness and the nested grafting spherical cobordism -/

section GraftingCobordism

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The complement of any framed link's spherical support in `S³` is preconnected (codimension 2
avoidance via Sard's theorem on the regular-level 1-manifold `Movie.linkSupport L`). -/
theorem isPreconnected_sphere_diff_linkSupport (L : FramedLink) :
    IsPreconnected {u : Sphere | (u : E4) ∉ Movie.linkSupport L} := by
  let U : Set Sphere := {u : Sphere | (u : E4) ∉ Movie.linkSupport L}
  have hU_open : IsOpen U := (L.isClosed.preimage continuous_subtypeVal).isOpen_compl
  -- Show any two points `p₁, p₂ ∈ U` lie in a common preconnected subset of `U`.
  have hjoin : ∀ p₁ ∈ U, ∀ p₂ ∈ U,
      ∃ S : Set Sphere, S ⊆ U ∧ IsPreconnected S ∧ p₁ ∈ S ∧ p₂ ∈ S := by
    intro p₁ hp₁ p₂ hp₂
    by_cases h12 : p₁ = p₂
    · exact ⟨{p₁}, singleton_subset_iff.mpr hp₁, isPreconnected_singleton, rfl, h12.symm⟩
    · -- Rotate `p₁` to `-basePole`, sending `Sphere \ {p₁}` stereographically onto `ℝ³`.
      let Q : E4 ≃ₗᵢ[ℝ] E4 := rotPath p₁ (-basePole) 1
      let QS : Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere := (rotSphereDiffeotopy p₁ (-basePole)).final
      have hQS_val : ∀ u : Sphere, (QS u : E4) = Q (u : E4) :=
        rotSphereDiffeotopy_final p₁ (-basePole)
      have hQ_p1 : Q (p₁ : E4) = -(basePole : E4) := rotPath_one_pole p₁ (-basePole)
      have hne_neg1 : ∀ {u : Sphere}, u ≠ p₁ → (Q (u : E4)) 0 ≠ -1 := fun {u} hu h0 => by
        have hnorm : ‖Q (u : E4)‖ ^ 2 = 1 := by
          rw [Q.norm_map, norm_eq_of_mem_sphere, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hnorm
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h0] at hnorm
        have h1 : Q (u : E4) 1 = 0 := by
          nlinarith [sq_nonneg (Q (u : E4) 1), sq_nonneg (Q (u : E4) 2), sq_nonneg (Q (u : E4) 3)]
        have h2 : Q (u : E4) 2 = 0 := by
          nlinarith [sq_nonneg (Q (u : E4) 1), sq_nonneg (Q (u : E4) 2), sq_nonneg (Q (u : E4) 3)]
        have h3 : Q (u : E4) 3 = 0 := by
          nlinarith [sq_nonneg (Q (u : E4) 1), sq_nonneg (Q (u : E4) 2), sq_nonneg (Q (u : E4) 3)]
        have heq : Q (u : E4) = -(basePole : E4) := by
          ext k; fin_cases k <;> simp [basePole, h0, h1, h2, h3]
        exact hu (Subtype.ext (Q.injective (heq.trans hQ_p1.symm)))
      let w₂ : EuclideanSpace ℝ (Fin 3) := stereo0 (Q (p₂ : E4))
      -- Smooth radial projection from `w₂` of `Movie.linkSupport L` into `S²`.
      have hy_ne_p1 : ∀ y : Movie.linkSupport L, (⟨y.val, y.property.2⟩ : Sphere) ≠ p₁ :=
        fun y h => hp₁ (by rw [← congrArg Subtype.val h]; exact y.property)
      have hy_ne_p2 : ∀ y : Movie.linkSupport L, (⟨y.val, y.property.2⟩ : Sphere) ≠ p₂ :=
        fun y h => hp₂ (by rw [← congrArg Subtype.val h]; exact y.property)
      have hst_ne : ∀ y : Movie.linkSupport L, stereo0 (Q y.val) - w₂ ≠ 0 := by
        intro y hsub
        have heq : stereo0 (Q y.val) = w₂ := sub_eq_zero.mp hsub
        have hyS : (⟨y.val, y.property.2⟩ : Sphere) ≠ p₁ := hy_ne_p1 y
        have h1 : invStereo0 (stereo0 (Q y.val)) = QS ⟨y.val, y.property.2⟩ := by
          have := invStereo0_stereo0 (u := QS ⟨y.val, y.property.2⟩)
            (by rw [hQS_val]; exact hne_neg1 hyS)
          simpa only [hQS_val] using this
        have h2 : invStereo0 w₂ = QS p₂ := by
          have := invStereo0_stereo0 (u := QS p₂) (by rw [hQS_val]; exact hne_neg1 (Ne.symm h12))
          simpa only [w₂, hQS_val] using this
        rw [heq, h2] at h1
        exact hy_ne_p2 y (QS.injective h1.symm)
      let := Movie.framedLinkChartedSpace L
      have := Movie.isManifold_framedLink L
      have hemb := Movie.isSmoothEmbedding_framedLink L
      let π : Movie.linkSupport L → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y =>
        ⟨‖stereo0 (Q y.val) - w₂‖⁻¹ • (stereo0 (Q y.val) - w₂),
          mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hst_ne y))⟩
      have hπ_smooth : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) ∞ π := by
        have hval : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞ (fun y : Movie.linkSupport L => Q y.val) :=
          Q.toContinuousLinearEquiv.contDiff.contMDiff.comp hemb.contMDiff
        have hst : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞
            (fun y : Movie.linkSupport L => stereo0 (Q y.val) - w₂) := by
          intro y
          have h0 : 1 + Q y.val 0 ≠ 0 := fun h => hne_neg1 (hy_ne_p1 y) (by linarith)
          exact ((contDiffAt_stereo0 h0).contMDiffAt.comp y (hval y)).sub contMDiffAt_const
        have hunit : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞
            (fun y : Movie.linkSupport L =>
              ‖stereo0 (Q y.val) - w₂‖⁻¹ • (stereo0 (Q y.val) - w₂)) := by
          intro y
          have hnz := hst_ne y
          have hnorm : ContMDiffAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) ∞
              (fun z : Movie.linkSupport L => ‖stereo0 (Q z.val) - w₂‖) y :=
            (contDiffAt_id.norm ℝ hnz).contMDiffAt.comp y (hst y)
          exact ((contDiffAt_id.inv (norm_ne_zero_iff.mpr hnz)).contMDiffAt.comp y hnorm).smul
            (hst y)
        exact hunit.codRestrict_sphere _
      -- Apply Sard's theorem (`dense_isRegularValue`) to obtain a unit vector `v ∈ S² \ range π`.
      have hdense := hπ_smooth.dense_isRegularValue (by simp)
      have hne_s2 : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty :=
        ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩
      obtain ⟨v, -, hv_reg⟩ := hdense.inter_open_nonempty univ isOpen_univ hne_s2
      have hv_not_range : v ∉ range π := by
        rintro ⟨y, hy⟩
        have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) π y) :=
          TauCeti.isRegularPoint_iff.mp (hv_reg.isRegularPoint hy)
        have hle : Module.finrank ℝ (TangentSpace (𝓡 2) (π y)) ≤
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 1 → ℝ) y) := by
          have hr := LinearMap.finrank_range_le (mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) π y).toLinearMap
          rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
        have hdim2 : Module.finrank ℝ (TangentSpace (𝓡 2) (π y)) = 2 :=
          finrank_euclideanSpace_fin
        have hdim1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 1 → ℝ) y) = 1 :=
          Module.finrank_fin_fun ℝ
        omega
      -- Pick an open cap `openCone p₁ α_inf ∩ Sphere` around `p₁` completely inside `U`.
      have hcap_ex : ∃ α_inf : ℝ, -1 < α_inf ∧ α_inf < 1 ∧
          {u : Sphere | (u : E4) ∈ openCone (p₁ : E4) α_inf} ⊆ U := by
        obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hU_open p₁ hp₁
        let ε' : ℝ := min ε (1 / 2)
        have hε' : 0 < ε' := lt_min hε (by norm_num)
        have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        refine ⟨1 - ε' ^ 2 / 2, by nlinarith, by nlinarith, fun u hu => hεsub ?_⟩
        rw [Metric.mem_ball]
        change dist (u : E4) (p₁ : E4) < ε
        have hlt := (mem_openCone_iff_dist_lt_on_sphere (norm_eq_of_mem_sphere p₁)
          (norm_eq_of_mem_sphere u) hε').mp hu
        exact hlt.trans_le (min_le_left _ _)
      obtain ⟨α_inf, hα_lo, hα_hi, hcap_sub⟩ := hcap_ex
      -- Move along the ray `w₂ + (t * T) • v` into `openCone p₁ α_inf ∩ Sphere`.
      let T : ℝ := ‖w₂‖ + Real.sqrt ((1 + α_inf) / (1 - α_inf)) + 1
      have hT_pos : 0 < T := by positivity
      let γ : ℝ → Sphere :=
        fun t => QS.symm (invStereo0 (w₂ + (t * T) • (v : EuclideanSpace ℝ (Fin 3))))
      have hγ_cont : Continuous γ :=
        QS.symm.continuous.comp (contMDiff_invStereo0.continuous.comp
          (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
        intro t ht hmem
        have ht0 : 0 ≤ t := ht.1
        let yL : Movie.linkSupport L := ⟨(γ t : E4), hmem⟩
        have hst_y : stereo0 (Q yL.val) = w₂ + (t * T) • (v : EuclideanSpace ℝ (Fin 3)) := by
          have h1 : Q yL.val = (QS (γ t) : E4) := (hQS_val (γ t)).symm
          rw [h1]
          simp only [γ, QS.apply_symm_apply, stereo0_invStereo0]
        by_cases htz : t = 0
        · rw [htz, zero_mul, zero_smul, add_zero] at hst_y
          exact hst_ne yL (sub_eq_zero.mpr hst_y)
        · have ht_pos : 0 < t * T := mul_pos (lt_of_le_of_ne ht0 (Ne.symm htz)) hT_pos
          have hsub : stereo0 (Q yL.val) - w₂ = (t * T) • (v : EuclideanSpace ℝ (Fin 3)) := by
            rw [hst_y, add_sub_cancel_left]
          have hv_eq : π yL = v := by
            apply Subtype.ext
            change ‖stereo0 (Q yL.val) - w₂‖⁻¹ • (stereo0 (Q yL.val) - w₂) =
              (v : EuclideanSpace ℝ (Fin 3))
            rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le,
              mem_sphere_zero_iff_norm.mp v.property, mul_one, smul_smul,
              inv_mul_cancel₀ ht_pos.ne', one_smul]
          exact hv_not_range ⟨yL, hv_eq⟩
      have hγ0 : γ 0 = p₂ := by
        dsimp only [γ]
        rw [zero_mul, zero_smul, add_zero]
        have h2 : invStereo0 w₂ = QS p₂ := by
          have := invStereo0_stereo0 (u := QS p₂) (by rw [hQS_val]; exact hne_neg1 (Ne.symm h12))
          simpa only [w₂, hQS_val] using this
        rw [h2, QS.symm_apply_apply]
      have hγ1_cap : γ 1 ∈ {u : Sphere | (u : E4) ∈ openCone (p₁ : E4) α_inf} := by
        let w₁ := w₂ + (1 * T) • (v : EuclideanSpace ℝ (Fin 3))
        have hnw1 : Real.sqrt ((1 + α_inf) / (1 - α_inf)) < ‖w₁‖ := by
          have htri : ‖(1 * T) • (v : EuclideanSpace ℝ (Fin 3))‖ - ‖w₂‖ ≤ ‖w₁‖ := by
            have h1 := norm_add_le w₁ (-w₂)
            have hsub : w₁ + (-w₂) = (1 * T) • (v : EuclideanSpace ℝ (Fin 3)) := by
              dsimp only [w₁]; abel
            rw [hsub, norm_neg] at h1
            linarith
          rw [one_mul, norm_smul, Real.norm_of_nonneg hT_pos.le,
            mem_sphere_zero_iff_norm.mp v.property, mul_one] at htri
          dsimp only [T] at htri
          linarith
        have hsq : (1 + α_inf) / (1 - α_inf) < ‖w₁‖ ^ 2 := by
          have hnn : 0 ≤ (1 + α_inf) / (1 - α_inf) := div_nonneg (by linarith) (by linarith)
          rw [← Real.sq_sqrt hnn]
          exact sq_lt_sq' (by linarith [Real.sqrt_nonneg ((1 + α_inf) / (1 - α_inf))]) hnw1
        have hden : 0 < 1 + ‖w₁‖ ^ 2 := by positivity
        have hinner_base : α_inf < ⟪(invStereo0 w₁ : E4), -(basePole : E4)⟫ := by
          rw [inner_neg_right, inner_invStereo0_basePole]
          have h1 : (1 + α_inf) < ‖w₁‖ ^ 2 * (1 - α_inf) := (div_lt_iff₀ (by linarith)).mp hsq
          rw [lt_neg, div_lt_iff₀ hden]
          nlinarith
        have hQ_γ1 : Q (γ 1 : E4) = (invStereo0 w₁ : E4) :=
          (hQS_val (γ 1)).symm.trans (congrArg Subtype.val (QS.apply_symm_apply (invStereo0 w₁)))
        change α_inf * ‖(γ 1 : E4)‖ < ⟪(γ 1 : E4), (p₁ : E4)⟫
        rw [norm_eq_of_mem_sphere, mul_one, ← Q.inner_map_map, hQ_γ1, hQ_p1]
        exact hinner_base
      let Cap : Set Sphere := {u : Sphere | (u : E4) ∈ openCone (p₁ : E4) α_inf}
      have hCap_conn : IsPreconnected Cap := by
        dsimp only [Cap]
        rw [← range_capEmb p₁ hα_lo hα_hi]
        exact isPreconnected_range (capEmb p₁ α_inf).contMDiff.continuous
      have hp1_Cap : p₁ ∈ Cap := by
        change α_inf * ‖(p₁ : E4)‖ < ⟪(p₁ : E4), (p₁ : E4)⟫
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
        linarith
      refine ⟨γ '' Icc 0 1 ∪ Cap, union_subset (image_subset_iff.mpr hγ_mem) hcap_sub,
        (isPreconnected_Icc.image γ hγ_cont.continuousOn).union (γ 1)
          ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩ hγ1_cap hCap_conn,
        Or.inr hp1_Cap, Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, hγ0⟩⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hUsub hdisj
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  obtain ⟨p₁, hp₁U, hp₁nA⟩ := Set.not_subset.mp hnotA
  obtain ⟨p₂, hp₂U, hp₂nB⟩ := Set.not_subset.mp hnotB
  obtain ⟨S, hSU, hSconn, hp₁S, hp₂S⟩ := hjoin p₁ hp₁U p₂ hp₂U
  have hSsub : S ⊆ A ∪ B := hSU.trans hUsub
  have hSdisj : S ∩ (A ∩ B) = ∅ := eq_empty_of_subset (inter_subset_inter_left _ hSU) hdisj
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hSconn A B hA hB hSsub hSdisj with
    hSA | hSB
  · exact hp₁nA (hSA hp₁S)
  · exact hp₂nB (hSB hp₂S)

private theorem eq_neg_basePole_of_coord0_eq_neg_one (u : Sphere) (h0 : (u : E4) 0 = -1) :
    (u : E4) = -(basePole : E4) := by
  have hnorm : ‖(u : E4)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnorm
  simp only [Real.norm_eq_abs, sq_abs, h0] at hnorm
  have h1 : (u : E4) 1 = 0 := by
    nlinarith [sq_nonneg ((u : E4) 1), sq_nonneg ((u : E4) 2), sq_nonneg ((u : E4) 3)]
  have h2 : (u : E4) 2 = 0 := by
    nlinarith [sq_nonneg ((u : E4) 1), sq_nonneg ((u : E4) 2), sq_nonneg ((u : E4) 3)]
  have h3 : (u : E4) 3 = 0 := by
    nlinarith [sq_nonneg ((u : E4) 1), sq_nonneg ((u : E4) 2), sq_nonneg ((u : E4) 3)]
  ext idx; fin_cases idx <;> simp [basePole, h0, h1, h2, h3]

private theorem norm_sq_stereo0_eq (v : Sphere) (hv0 : (v : E4) 0 ≠ -1) :
    ‖stereo0 (v : E4)‖ ^ 2 = (1 - (v : E4) 0) / (1 + (v : E4) 0) := by
  have hden : 1 + (v : E4) 0 ≠ 0 := fun h => hv0 (by linarith)
  have hnv : ‖(v : E4)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnv
  simp only [Real.norm_eq_abs, sq_abs] at hnv
  have hsum : (v : E4) 1 ^ 2 + (v : E4) 2 ^ 2 + (v : E4) 3 ^ 2 = 1 - (v : E4) 0 ^ 2 := by
    linarith
  rw [stereo0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hden]
  nlinarith [hsum]

private theorem capCompress_trans_stereo0_norm (p c_src c_dst : Sphere)
    {lam_src lam_dst : ℝ} (hlam_src : 0 < lam_src) (hlam_dst : 0 < lam_dst)
    (u : Sphere) (hu_ne : (u : E4) ≠ -(c_src : E4)) :
    let h_cap : Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere :=
      (capCompressSphereDiffeotopy p c_src lam_src).final.symm.trans
        (capCompressSphereDiffeotopy p c_dst lam_dst).final
    (h_cap u : E4) ≠ -(c_dst : E4) ∧
    ‖stereo0 (((rotSphereDiffeotopy basePole c_dst).final.symm (h_cap u) : Sphere) : E4)‖ =
      (lam_dst / lam_src) *
        ‖stereo0 (((rotSphereDiffeotopy basePole c_src).final.symm u : Sphere) : E4)‖ := by
  intro h_cap
  let rot_s := (rotSphereDiffeotopy basePole c_src).final
  let rot_d := (rotSphereDiffeotopy basePole c_dst).final
  let Rs := rotPath p (-c_src) 1
  let Rd := rotPath p (-c_dst) 1
  let Q := Rs.symm.trans Rd
  have hQ_c : Q (c_src : E4) = (c_dst : E4) := by
    have h1 : Rs.symm (-(c_src : E4)) = (p : E4) := by
      apply Rs.injective
      rw [Rs.apply_symm_apply]
      exact (rotPath_one_pole p (-c_src)).symm
    have hneg : Q (-(c_src : E4)) = -(c_dst : E4) := by
      change Rd (Rs.symm (-(c_src : E4))) = -(c_dst : E4)
      rw [h1]; exact rotPath_one_pole p (-c_dst)
    simpa only [map_neg, neg_neg] using congrArg Neg.neg hneg
  have hcap_inv_val : (((capCompressSphereDiffeotopy p c_src lam_src).final.symm u :
      Sphere) : E4) = capCompressInv p c_src lam_src (u : E4) := by
    have h1 := capCompressSphereDiffeotopy_final p c_src hlam_src
      ((capCompressSphereDiffeotopy p c_src lam_src).final.symm u)
    rw [Diffeomorph.apply_symm_apply] at h1
    have h2 := congrArg (capCompressInv p c_src lam_src) h1
    rw [capCompressInv_capCompressMap p c_src hlam_src] at h2
    exact h2.symm
  have hh_val : (h_cap u : E4) =
      mobiusBoost (c_dst : E4) lam_dst
        (Q (mobiusBoost (c_src : E4) lam_src⁻¹ (u : E4))) := by
    change ((capCompressSphereDiffeotopy p c_dst lam_dst).final
      ((capCompressSphereDiffeotopy p c_src lam_src).final.symm u) : E4) = _
    rw [capCompressSphereDiffeotopy_final p c_dst hlam_dst, hcap_inv_val]
    rfl
  let m_u : Sphere := ⟨mobiusBoost (c_src : E4) lam_src⁻¹ (u : E4), by
    rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere _)
      (inv_pos.mpr hlam_src), norm_eq_of_mem_sphere]⟩
  have hmob_neg : ∀ (c : Sphere) {lam : ℝ}, 0 < lam →
      mobiusBoost (c : E4) lam (-(c : E4)) = -(c : E4) := fun c {lam} hlam => by
    simp only [mobiusBoost, mobiusDenom, mobiusNum, norm_neg, norm_eq_of_mem_sphere,
      inner_neg_left, real_inner_self_eq_norm_sq, one_pow]
    ext idx
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hlam.ne']
    ring
  have hm_ne : (m_u : E4) ≠ -(c_src : E4) := by
    intro h
    have h1 := congrArg (mobiusBoost (c_src : E4) lam_src) h
    change mobiusBoost (c_src : E4) lam_src
        (mobiusBoost (c_src : E4) lam_src⁻¹ (u : E4)) =
      mobiusBoost (c_src : E4) lam_src (-(c_src : E4)) at h1
    rw [mobiusBoost_comp (norm_eq_of_mem_sphere _) (inv_pos.mpr hlam_src) hlam_src,
      inv_mul_cancel₀ hlam_src.ne', mobiusBoost_one] at h1
    exact hu_ne (h1.trans (hmob_neg c_src hlam_src))
  let Qm : Sphere := ⟨Q (m_u : E4), by
    rw [mem_sphere_zero_iff_norm, Q.norm_map, norm_eq_of_mem_sphere]⟩
  have hQm_ne : (Qm : E4) ≠ -(c_dst : E4) := by
    intro h; apply hm_ne
    apply Q.injective; rw [map_neg, hQ_c]; exact h
  have hh_ne : (h_cap u : E4) ≠ -(c_dst : E4) := by
    intro h
    rw [hh_val] at h
    have h1 := congrArg (mobiusBoost (c_dst : E4) lam_dst⁻¹) h
    rw [mobiusBoost_comp (norm_eq_of_mem_sphere _) hlam_dst (inv_pos.mpr hlam_dst),
      mul_inv_cancel₀ hlam_dst.ne', mobiusBoost_one] at h1
    exact hQm_ne (h1.trans (hmob_neg c_dst (inv_pos.mpr hlam_dst)))
  refine ⟨hh_ne, ?_⟩
  have hst1 := stereo0_rot_mobiusBoost c_src (inv_pos.mpr hlam_src) u hu_ne
  have hst2 := stereo0_rot_mobiusBoost c_dst hlam_dst Qm hQm_ne
  have hh_eq_mu : h_cap u = ⟨mobiusBoost (c_dst : E4) lam_dst (Qm : E4), by
      rw [mem_sphere_zero_iff_norm, norm_mobiusBoost (norm_eq_of_mem_sphere _) hlam_dst,
        norm_eq_of_mem_sphere]⟩ := Subtype.ext hh_val
  rw [hh_eq_mu, hst2, norm_smul, Real.norm_of_nonneg hlam_dst.le]
  have hnorm_st : ‖stereo0 ((rot_d.symm Qm : Sphere) : E4)‖ =
      ‖stereo0 ((rot_s.symm m_u : Sphere) : E4)‖ := by
    have hrot_symm_eq : ∀ (c : Sphere) (v : Sphere),
        (((rotSphereDiffeotopy basePole c).final.symm v : Sphere) : E4) =
          (rotPath basePole c 1).symm (v : E4) := fun c v => by
      apply (rotPath basePole c 1).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (rotSphereDiffeotopy_final basePole c _).symm.trans
        (congrArg Subtype.val ((rotSphereDiffeotopy basePole c).final.apply_symm_apply v))
    let O := ((rotPath basePole c_src 1).trans Q).trans (rotPath basePole c_dst 1).symm
    have hO_bp : O (basePole : E4) = (basePole : E4) := by
      change (rotPath basePole c_dst 1).symm
        (Q (rotPath basePole c_src 1 (basePole : E4))) = _
      rw [rotPath_one_pole, hQ_c]
      apply (rotPath basePole c_dst 1).injective
      rw [LinearIsometryEquiv.apply_symm_apply, rotPath_one_pole]
    have hO_map : ((rot_d.symm Qm : Sphere) : E4) = O ((rot_s.symm m_u : Sphere) : E4) := by
      rw [hrot_symm_eq c_dst Qm, hrot_symm_eq c_src m_u]
      simp only [O, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, Qm]
    have h0_eq : ((rot_d.symm Qm : Sphere) : E4) 0 = ((rot_s.symm m_u : Sphere) : E4) 0 := by
      have hbp_in : ∀ x : E4, ⟪x, (basePole : E4)⟫ = x 0 := fun x => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [basePole, dotProduct, Fin.sum_univ_four]
      rw [← hbp_in, ← hbp_in, hO_map, ← hO_bp, O.inner_map_map, hO_bp]
    have hne0_s : ((rot_s.symm m_u : Sphere) : E4) 0 ≠ -1 := by
      intro h0
      have heq : ((rot_s.symm m_u : Sphere) : E4) = -(basePole : E4) :=
        eq_neg_basePole_of_coord0_eq_neg_one (rot_s.symm m_u) h0
      apply hm_ne
      have hru := (rotSphereDiffeotopy_final basePole c_src (rot_s.symm m_u)).symm.trans
        (congrArg Subtype.val (rot_s.apply_symm_apply m_u))
      rw [← hru, heq, map_neg, rotPath_one_pole]
    have hsq_eq : ‖stereo0 ((rot_d.symm Qm : Sphere) : E4)‖ ^ 2 =
        ‖stereo0 ((rot_s.symm m_u : Sphere) : E4)‖ ^ 2 := by
      rw [norm_sq_stereo0_eq _ (h0_eq.symm ▸ hne0_s), norm_sq_stereo0_eq _ hne0_s, h0_eq]
    nlinarith [norm_nonneg (stereo0 ((rot_d.symm Qm : Sphere) : E4)),
      norm_nonneg (stereo0 ((rot_s.symm m_u : Sphere) : E4))]
  rw [hnorm_st, hst1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam_src).le,
    div_eq_mul_inv, mul_assoc]

private theorem mem_openCone_iff_stereo0_norm_lt (c : Sphere) {α : ℝ} (hlo : -1 < α)
    (hhi : α < 1) (u : Sphere) :
    (u : E4) ∈ openCone (c : E4) α ↔
      (u : E4) ≠ -(c : E4) ∧
      ‖stereo0 (((rotSphereDiffeotopy basePole c).final.symm u : Sphere) : E4)‖ <
        Real.sqrt ((1 - α) / (1 + α)) := by
  let rot := (rotSphereDiffeotopy basePole c).final
  have hrot_cone : (u : E4) ∈ openCone (c : E4) α ↔
      ((rot.symm u : Sphere) : E4) ∈ openCone (basePole : E4) α := by
    have hru := (rotSphereDiffeotopy_final basePole c (rot.symm u)).symm.trans
      (congrArg Subtype.val (rot.apply_symm_apply u))
    change α * ‖(u : E4)‖ < ⟪(u : E4), (c : E4)⟫ ↔
      α * ‖((rot.symm u : Sphere) : E4)‖ < ⟪((rot.symm u : Sphere) : E4), (basePole : E4)⟫
    rw [← hru, ← rotPath_one_pole basePole c, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map]
  have hne_iff : (u : E4) ≠ -(c : E4) ↔ ((rot.symm u : Sphere) : E4) 0 ≠ -1 := by
    constructor
    · intro hu h0
      have heq := eq_neg_basePole_of_coord0_eq_neg_one (rot.symm u) h0
      apply hu
      have hru := (rotSphereDiffeotopy_final basePole c (rot.symm u)).symm.trans
        (congrArg Subtype.val (rot.apply_symm_apply u))
      rw [← hru, heq, map_neg, rotPath_one_pole]
    · intro h0 hu
      apply h0
      have hru := (rotSphereDiffeotopy_final basePole c (rot.symm u)).symm.trans
        (congrArg Subtype.val (rot.apply_symm_apply u))
      have heq : ((rot.symm u : Sphere) : E4) = -(basePole : E4) := by
        apply (rotPath basePole c 1).injective
        rw [hru, hu, map_neg, rotPath_one_pole]
      rw [heq]; simp [basePole]
  rw [hrot_cone, hne_iff]
  constructor
  · intro hcone
    have h0 : ((rot.symm u : Sphere) : E4) 0 ≠ -1 := by
      have h1 : α < ⟪((rot.symm u : Sphere) : E4), (basePole : E4)⟫ := by
        simpa [openCone, norm_eq_of_mem_sphere] using hcone
      have h2 : ⟪((rot.symm u : Sphere) : E4), (basePole : E4)⟫ =
          ((rot.symm u : Sphere) : E4) 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [basePole, dotProduct, Fin.sum_univ_four]
      linarith
    refine ⟨h0, ?_⟩
    rw [← invStereo0_stereo0 h0] at hcone
    exact (invStereo0_mem_openCone hlo hhi _).mp hcone
  · rintro ⟨h0, hlt⟩
    rw [← invStereo0_stereo0 h0]
    exact (invStereo0_mem_openCone hlo hhi _).mpr hlt

private theorem exists_ball_cover_pushLink (L : FramedLink) (p c_src c_dst : Sphere)
    {lam_src lam_dst α_src α_dst α_src' : ℝ}
    (hlam_src : 0 < lam_src) (hlam_dst : 0 < lam_dst)
    (hα_src_lo : -1 < α_src) (hα_src_hi : α_src < 1)
    (hα_dst_lo : -1 < α_dst) (hα_dst_hi : α_dst < 1)
    (hα'_lo : -1 < α_src') (hα'_hi : α_src' < 1)
    (hR_eq : Real.sqrt ((1 - α_src') / (1 + α_src')) =
      min (Real.sqrt ((1 - α_src) / (1 + α_src)))
        ((lam_src / lam_dst) * Real.sqrt ((1 - α_dst) / (1 + α_dst))))
    (hcone_src : (pushLink L p c_src hlam_src).cone ⊆ openCone (c_src : E4) α_src)
    (hcone_dst : (pushLink L p c_dst hlam_dst).cone ⊆ openCone (c_dst : E4) α_dst) :
    ∃ r : ℝ, 0 < r ∧
      (Subtype.val ⁻¹' Movie.linkSupport (pushLink L p c_src hlam_src) : Set Sphere) ⊆
        capEmb c_src α_src' '' ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
  let h_cap : Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere :=
    (capCompressSphereDiffeotopy p c_src lam_src).final.symm.trans
      (capCompressSphereDiffeotopy p c_dst lam_dst).final
  let K : Set Sphere := Subtype.val ⁻¹' Movie.linkSupport (pushLink L p c_src hlam_src)
  have hK_comp : IsCompact K :=
    isCompact_univ.of_isClosed_subset
      ((pushLink L p c_src hlam_src).isClosed.preimage continuous_subtypeVal) (subset_univ _)
  have hK_sub : K ⊆ range (capEmb c_src α_src') := by
    intro u hu
    rw [range_capEmb c_src hα'_lo hα'_hi]
    have hu_src : (u : E4) ∈ openCone (c_src : E4) α_src := hcone_src hu.1
    obtain ⟨hu_ne, hu_lt_src⟩ :=
      (mem_openCone_iff_stereo0_norm_lt c_src hα_src_lo hα_src_hi u).mp hu_src
    obtain ⟨z, hzL, hzu⟩ := hu.1
    have hnz : ‖z‖ = 1 := by
      have h := norm_capCompressMap p c_src hlam_src z
      rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
    let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
    have hcap_z : (capCompressSphereDiffeotopy p c_src lam_src).final zS = u :=
      Subtype.ext ((capCompressSphereDiffeotopy_final p c_src hlam_src zS).trans hzu)
    have hh_u_dst : (h_cap u : E4) ∈ openCone (c_dst : E4) α_dst := by
      apply hcone_dst
      refine ⟨z, hzL, ?_⟩
      change capCompressMap p c_dst lam_dst z =
        ((capCompressSphereDiffeotopy p c_dst lam_dst).final
          ((capCompressSphereDiffeotopy p c_src lam_src).final.symm u) : E4)
      rw [← hcap_z, Diffeomorph.symm_apply_apply,
        capCompressSphereDiffeotopy_final p c_dst hlam_dst]
    obtain ⟨-, hh_lt_dst⟩ :=
      (mem_openCone_iff_stereo0_norm_lt c_dst hα_dst_lo hα_dst_hi (h_cap u)).mp hh_u_dst
    obtain ⟨-, hh_eq⟩ := capCompress_trans_stereo0_norm p c_src c_dst hlam_src hlam_dst u hu_ne
    rw [hh_eq] at hh_lt_dst
    have hu_lt_dst : ‖stereo0 (((rotSphereDiffeotopy basePole c_src).final.symm u : Sphere) : E4)‖ <
        (lam_src / lam_dst) * Real.sqrt ((1 - α_dst) / (1 + α_dst)) := by
      have hmul := mul_lt_mul_of_pos_left hh_lt_dst (div_pos hlam_src hlam_dst)
      have hcancel : (lam_src / lam_dst) * ((lam_dst / lam_src) *
          ‖stereo0 (((rotSphereDiffeotopy basePole c_src).final.symm u : Sphere) : E4)‖) =
          ‖stereo0 (((rotSphereDiffeotopy basePole c_src).final.symm u : Sphere) : E4)‖ := by
        rw [← mul_assoc, div_mul_div_cancel₀ hlam_dst.ne', div_self hlam_src.ne', one_mul]
      linarith
    refine (mem_openCone_iff_stereo0_norm_lt c_src hα'_lo hα'_hi u).mpr ⟨hu_ne, ?_⟩
    rw [hR_eq]
    exact lt_min hu_lt_src hu_lt_dst
  have hf_openEmb : Topology.IsOpenEmbedding (capEmb c_src α_src') :=
    ((capEmb c_src α_src').isLocalDiffeomorph rfl
      (by simp)).isLocalHomeomorph.isOpenEmbedding_of_injective
      (capEmb c_src α_src').isSmoothEmbedding.isEmbedding.injective
  have hpre_comp : IsCompact (capEmb c_src α_src' ⁻¹' K) :=
    (hf_openEmb.isCompact_preimage_iff hK_sub).mpr hK_comp
  obtain ⟨r, hr⟩ := hpre_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  refine ⟨max r 0 + 1, by positivity, fun u hu => ?_⟩
  obtain ⟨w, hw⟩ := hK_sub hu
  refine ⟨w, mem_ball_zero_iff.mpr ?_, hw⟩
  have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp (hr (by rwa [mem_preimage, hw]))
  linarith [le_max_left r 0]

/-- Moving a finite family of cap-compressed links simultaneously inside any preconnected open
subset `U ⊆ S³` via `SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint`. -/
theorem exists_diffeotopy_capCompress_family {ι : Type*} [Finite ι]
    {U : Set Sphere} (hU : IsOpen U) (hUc : IsPreconnected U)
    (ψ_src : Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere)
    (hψ_op : ∀ u : Sphere, sphereOrientation3.IsOrientationPreservingAt sphereOrientation3 ψ_src u)
    (L : ι → FramedLink) (p c_src c_dst : ι → Sphere)
    (lam_src lam_dst α_src α_dst : ι → ℝ)
    (hlam_src : ∀ k, 0 < lam_src k) (hlam_dst : ∀ k, 0 < lam_dst k)
    (hα_src_lo : ∀ k, -1 < α_src k) (hα_src_hi : ∀ k, α_src k < 1)
    (hα_dst_lo : ∀ k, -1 < α_dst k) (hα_dst_hi : ∀ k, α_dst k < 1)
    (hsrc_disj : Pairwise (Disjoint on fun k =>
      {u : Sphere | (u : E4) ∈ openCone (c_src k : E4) (α_src k)}))
    (hdst_disj : Pairwise (Disjoint on fun k =>
      {u : Sphere | (u : E4) ∈ openCone (c_dst k : E4) (α_dst k)}))
    (hsrc_U : ∀ k, ψ_src '' {u : Sphere | (u : E4) ∈ openCone (c_src k : E4) (α_src k)} ⊆ U)
    (hdst_U : ∀ k, {u : Sphere | (u : E4) ∈ openCone (c_dst k : E4) (α_dst k)} ⊆ U)
    (hcone_src : ∀ k, (pushLink (L k) (p k) (c_src k) (hlam_src k)).cone ⊆
      openCone (c_src k : E4) (α_src k))
    (hcone_dst : ∀ k, (pushLink (L k) (p k) (c_dst k) (hlam_dst k)).cone ⊆
      openCone (c_dst k : E4) (α_dst k)) :
    ∃ (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (K : Set Sphere),
      IsCompact K ∧ K ⊆ U ∧ (∀ t, ∀ u ∉ K, Φ (t, u) = u) ∧
      ∀ k : ι, ∃ O : Set Sphere,
        IsOpen O ∧
        (Subtype.val ⁻¹' Movie.linkSupport (pushLink (L k) (p k) (c_src k) (hlam_src k)) :
          Set Sphere) ⊆ O ∧
        O ⊆ {u : Sphere | (u : E4) ∈ openCone (c_src k : E4) (α_src k)} ∧
        ∀ u ∈ O,
          Φ.final (ψ_src u) =
            (capCompressSphereDiffeotopy (p k) (c_dst k) (lam_dst k)).final
              ((capCompressSphereDiffeotopy (p k) (c_src k) (lam_src k)).final.symm u) := by
  by_cases hEmpty : IsEmpty ι
  · exact ⟨Diffeotopy.refl (𝓡 3) ∞ Sphere, ∅, isCompact_empty, empty_subset _,
      fun t u _ => Diffeotopy.refl_apply (t, u), fun k => hEmpty.elim k⟩
  let := Fintype.ofFinite ι
  have : Nonempty ι := not_isEmpty_iff.mp hEmpty
  let h_cap : ι → Sphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere := fun k =>
    (capCompressSphereDiffeotopy (p k) (c_src k) (lam_src k)).final.symm.trans
      (capCompressSphereDiffeotopy (p k) (c_dst k) (lam_dst k)).final
  have hh_norm : ∀ (k : ι) (u : Sphere),
      (u : E4) ≠ -(c_src k : E4) →
      (h_cap k u : E4) ≠ -(c_dst k : E4) ∧
      ‖stereo0 (((rotSphereDiffeotopy basePole (c_dst k)).final.symm (h_cap k u) : Sphere) : E4)‖ =
        (lam_dst k / lam_src k) *
          ‖stereo0 (((rotSphereDiffeotopy basePole (c_src k)).final.symm u : Sphere) : E4)‖ :=
    fun k u hu_ne => capCompress_trans_stereo0_norm (p k) (c_src k) (c_dst k)
      (hlam_src k) (hlam_dst k) u hu_ne
  -- Choose tightened source cap angle `α_src' k ∈ [α_src k, 1)` so `h_cap k` maps
  -- `openCone (c_src k) (α_src' k) ∩ Sphere` into `openCone (c_dst k) (α_dst k) ∩ Sphere`.
  let R_src' : ι → ℝ := fun k =>
    min (Real.sqrt ((1 - α_src k) / (1 + α_src k)))
      ((lam_src k / lam_dst k) * Real.sqrt ((1 - α_dst k) / (1 + α_dst k)))
  have hR_src'_pos : ∀ k, 0 < R_src' k := fun k =>
    lt_min (Real.sqrt_pos.mpr (div_pos (by linarith [hα_src_hi k]) (by linarith [hα_src_lo k])))
      (mul_pos (div_pos (hlam_src k) (hlam_dst k))
        (Real.sqrt_pos.mpr (div_pos (by linarith [hα_dst_hi k]) (by linarith [hα_dst_lo k]))))
  let α_src' : ι → ℝ := fun k => (1 - (R_src' k) ^ 2) / (1 + (R_src' k) ^ 2)
  have hα'_lo : ∀ k, -1 < α_src' k := fun k => by
    dsimp only [α_src']
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hR_src'_pos k]
  have hα'_hi : ∀ k, α_src' k < 1 := fun k => by
    dsimp only [α_src']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hR_src'_pos k]
  have hα'_ge : ∀ k, α_src k ≤ α_src' k := fun k => by
    have hle : (R_src' k) ^ 2 ≤ (1 - α_src k) / (1 + α_src k) := by
      have h1 : R_src' k ≤ Real.sqrt ((1 - α_src k) / (1 + α_src k)) := min_le_left _ _
      calc (R_src' k) ^ 2 ≤ (Real.sqrt ((1 - α_src k) / (1 + α_src k))) ^ 2 :=
            sq_le_sq' (by linarith [hR_src'_pos k]) h1
        _ = (1 - α_src k) / (1 + α_src k) :=
            Real.sq_sqrt (div_nonneg (by linarith [hα_src_hi k]) (by linarith [hα_src_lo k]))
    dsimp only [α_src']
    rw [le_div_iff₀ (by positivity)]
    have h2 : (R_src' k) ^ 2 * (1 + α_src k) ≤ 1 - α_src k :=
      (le_div_iff₀ (by linarith [hα_src_lo k])).mp hle
    nlinarith
  have hR_of_α' : ∀ k, Real.sqrt ((1 - α_src' k) / (1 + α_src' k)) = R_src' k := fun k => by
    have h1 : (1 - α_src' k) / (1 + α_src' k) = (R_src' k) ^ 2 := by
      dsimp only [α_src']
      have hden : 0 < 1 + (R_src' k) ^ 2 := by positivity
      field_simp [hden.ne']
      ring
    rw [h1, Real.sqrt_sq (hR_src'_pos k).le]
  have hcone_iff_st := mem_openCone_iff_stereo0_norm_lt
  -- Build the two families of smooth embeddings `f k` and `g k`.
  let f_raw : ι → SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
    fun k => capEmb (c_src k) (α_src' k)
  let f : ι → SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
    fun k => (f_raw k).transDiffeomorph ψ_src
  let g : ι → SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) Sphere :=
    fun k => (f_raw k).transDiffeomorph (h_cap k)
  have hf_raw_sub : ∀ k, range (f_raw k) ⊆
      {u : Sphere | (u : E4) ∈ openCone (c_src k : E4) (α_src k)} := fun k u hu => by
    dsimp only [f_raw] at hu
    rw [range_capEmb (c_src k) (hα'_lo k) (hα'_hi k)] at hu
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hα'_ge k) (norm_nonneg _)) hu
  have hg_sub : ∀ k, range (g k) ⊆
      {u : Sphere | (u : E4) ∈ openCone (c_dst k : E4) (α_dst k)} := by
    rintro k _ ⟨w, rfl⟩
    rw [SmoothEmbedding.coe_transDiffeomorph, Function.comp_apply]
    let u := f_raw k w
    have hu : (u : E4) ∈ openCone (c_src k : E4) (α_src' k) :=
      (range_capEmb (c_src k) (hα'_lo k) (hα'_hi k)).subset (mem_range_self w)
    obtain ⟨hu_ne, hu_lt⟩ := (hcone_iff_st (c_src k) (hα'_lo k) (hα'_hi k) u).mp hu
    rw [hR_of_α'] at hu_lt
    obtain ⟨hh_ne, hh_eq⟩ := hh_norm k u hu_ne
    refine (hcone_iff_st (c_dst k) (hα_dst_lo k) (hα_dst_hi k) (h_cap k u)).mpr ⟨hh_ne, ?_⟩
    rw [hh_eq]
    have hle2 : R_src' k ≤ (lam_src k / lam_dst k) *
        Real.sqrt ((1 - α_dst k) / (1 + α_dst k)) := min_le_right _ _
    have hlt2 := hu_lt.trans_le hle2
    have hmul := mul_lt_mul_of_pos_left hlt2 (div_pos (hlam_dst k) (hlam_src k))
    have hcancel : (lam_dst k / lam_src k) * ((lam_src k / lam_dst k) *
        Real.sqrt ((1 - α_dst k) / (1 + α_dst k))) =
        Real.sqrt ((1 - α_dst k) / (1 + α_dst k)) := by
      field_simp [(hlam_src k).ne', (hlam_dst k).ne']
    linarith
  have hfd : Pairwise (Disjoint on fun k => range (f k)) := fun a b hab => by
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw⟩
    rw [SmoothEmbedding.coe_transDiffeomorph, SmoothEmbedding.coe_transDiffeomorph,
      Function.comp_apply, Function.comp_apply] at hw
    have heq : f_raw a w₁ = f_raw b w₂ := ψ_src.injective hw.symm
    exact disjoint_left.mp (hsrc_disj hab) (hf_raw_sub a (mem_range_self w₁))
      (hf_raw_sub b (heq ▸ mem_range_self w₂))
  have hgd : Pairwise (Disjoint on fun k => range (g k)) := fun a b hab =>
    (hdst_disj hab).mono (hg_sub a) (hg_sub b)
  have hfU : ∀ k, range (f k) ⊆ U := fun k => by
    rintro _ ⟨w, rfl⟩
    rw [SmoothEmbedding.coe_transDiffeomorph, Function.comp_apply]
    exact hsrc_U k ⟨f_raw k w, hf_raw_sub k (mem_range_self w), rfl⟩
  have hgU : ∀ k, range (g k) ⊆ U := fun k => (hg_sub k).trans (hdst_U k)
  have hfo : ∀ k, baseCapOrientation.IsOrientationPreservingAt sphereOrientation3 (f k) 0 := by
    intro k
    rw [SmoothEmbedding.coe_transDiffeomorph]
    exact (hψ_op (f_raw k 0)).comp (isOrientationPreservingAt_capEmb (c_src k) (α_src' k) 0)
  have hgo : ∀ k, baseCapOrientation.IsOrientationPreservingAt sphereOrientation3 (g k) 0 := by
    intro k
    rw [SmoothEmbedding.coe_transDiffeomorph]
    have hop₁ : sphereOrientation3.IsOrientationPreservingAt sphereOrientation3
        (capCompressSphereDiffeotopy (p k) (c_src k) (lam_src k)).final.symm (f_raw k 0) := by
      rw [← Diffeotopy.final_symm]
      exact (capCompressSphereDiffeotopy (p k) (c_src k)
        (lam_src k)).symm.isOrientationPreservingAt_final (by simp) sphereOrientation3 (f_raw k 0)
    have hop₂ :=
      (capCompressSphereDiffeotopy (p k) (c_dst k) (lam_dst k)).isOrientationPreservingAt_final
        (by simp) sphereOrientation3
        ((capCompressSphereDiffeotopy (p k) (c_src k) (lam_src k)).final.symm (f_raw k 0))
    exact (hop₂.comp hop₁).comp (isOrientationPreservingAt_capEmb (c_src k) (α_src' k) 0)
  have hcov : ∀ k : ι, ∃ r : ℝ, 0 < r ∧
      (Subtype.val ⁻¹' Movie.linkSupport (pushLink (L k) (p k) (c_src k) (hlam_src k)) :
        Set Sphere) ⊆ f_raw k '' ball (0 : EuclideanSpace ℝ (Fin 3)) r :=
    fun k => exists_ball_cover_pushLink (L k) (p k) (c_src k) (c_dst k) (hlam_src k) (hlam_dst k)
      (hα_src_lo k) (hα_src_hi k) (hα_dst_lo k) (hα_dst_hi k) (hα'_lo k) (hα'_hi k) (hR_of_α' k)
      (hcone_src k) (hcone_dst k)
  choose r hr_pos hr_cov using hcov
  let R_max : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨Φ, K, hK, hKU, hfix, hΦ⟩ :=
    SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint hdim hU hUc f g hfd hgd hfU hgU
      baseCapOrientation sphereOrientation3 hfo hgo
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R_max)
  refine ⟨Φ, K, hK, hKU, hfix, fun k => ?_⟩
  let O : Set Sphere := f_raw k '' ball (0 : EuclideanSpace ℝ (Fin 3)) (r k)
  have hO_open : IsOpen O :=
    ((f_raw k).isLocalDiffeomorph rfl (by simp)).isLocalHomeomorph.isOpenMap _ isOpen_ball
  refine ⟨O, hO_open, hr_cov k, ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact hf_raw_sub k (mem_range_self w)
  · rintro _ ⟨w, hw, rfl⟩
    have hw_max : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R_max :=
      closedBall_subset_closedBall (Finset.le_sup' (f := r) (Finset.mem_univ k))
        (ball_subset_closedBall hw)
    simpa only [Function.comp_apply, f, g, h_cap, SmoothEmbedding.coe_transDiffeomorph,
      Diffeomorph.coe_trans] using hΦ k hw_max

/-- North pole `(0, 0, 0, 1) ∈ S³`, orthogonal to every equatorial center `equatorCenter m l`. -/
def northPole : Sphere :=
  ⟨EuclideanSpace.single 3 1, by simp⟩

/-- For any `d : ℕ` and `m ≥ 2`, there exist `d` pairwise disjoint open spherical caps on `S³`
that are all disjoint from every equatorial cone `openCone (equatorCenter m l) (equatorAlpha m)`. -/
theorem exists_disjoint_caps_avoiding_equator (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (c : Fin d → Sphere) (ε : Fin d → ℝ),
      (∀ j, 0 < ε j ∧ ε j < 1) ∧
      Pairwise (Disjoint on fun j =>
        {u : Sphere | (u : E4) ∈ openCone (c j : E4) (1 - (ε j) ^ 2 / 2)}) ∧
      ∀ (j : Fin d) (l : Fin m),
        Disjoint {u : Sphere | (u : E4) ∈ openCone (c j : E4) (1 - (ε j) ^ 2 / 2)}
          {u : Sphere | (u : E4) ∈ openCone (equatorCenter m l : E4) (equatorAlpha m)} := by
  have hαm_pos : 0 < equatorAlpha m := equatorAlpha_pos m
  have hαm_lt : equatorAlpha m < 1 := equatorAlpha_lt_one hm
  let α_N : ℝ := Real.sqrt (1 - (equatorAlpha m) ^ 2)
  have hαN_pos : 0 < α_N := Real.sqrt_pos.mpr (by nlinarith)
  have hαN_lt : α_N < 1 := by
    have h1 : 1 - (equatorAlpha m) ^ 2 < 1 ^ 2 := by nlinarith
    exact (Real.sqrt_lt' one_pos).mpr h1
  have hN_disj : ∀ l : Fin m,
      Disjoint {u : Sphere | (u : E4) ∈ openCone (northPole : E4) α_N}
        {u : Sphere | (u : E4) ∈ openCone (equatorCenter m l : E4) (equatorAlpha m)} := by
    intro l
    rw [disjoint_left]
    intro u huN huE
    have hu3 : α_N < (u : E4) 3 := by
      have h1 : α_N < ⟪(u : E4), (northPole : E4)⟫ := by
        simpa [openCone, norm_eq_of_mem_sphere] using huN
      have h2 : ⟪(u : E4), (northPole : E4)⟫ = (u : E4) 3 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [northPole, dotProduct]
      linarith
    have hnorm : ‖(u : E4)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    have hsq3 : 1 - (equatorAlpha m) ^ 2 < (u : E4) 3 ^ 2 := by
      have hsqN : α_N ^ 2 = 1 - (equatorAlpha m) ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith [sq_lt_sq' (by linarith) hu3]
    have h01 : (u : E4) 0 ^ 2 + (u : E4) 1 ^ 2 < (equatorAlpha m) ^ 2 := by
      nlinarith [sq_nonneg ((u : E4) 2)]
    have hcs : ⟪(u : E4), (equatorCenter m l : E4)⟫ ^ 2 ≤ (u : E4) 0 ^ 2 + (u : E4) 1 ^ 2 := by
      let θ : ℝ := (l.val : ℝ) * (Real.pi * 2) / (m : ℝ)
      have hin : ⟪(u : E4), (equatorCenter m l : E4)⟫ =
          (u : E4) 0 * Real.cos θ + (u : E4) 1 * Real.sin θ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [equatorCenter, θ, dotProduct, Fin.sum_univ_four, mul_comm]
      rw [hin]
      nlinarith [Real.cos_sq_add_sin_sq θ,
        sq_nonneg ((u : E4) 0 * Real.sin θ - (u : E4) 1 * Real.cos θ)]
    have huE' : equatorAlpha m < ⟪(u : E4), (equatorCenter m l : E4)⟫ := by
      simpa [openCone, norm_eq_of_mem_sphere] using huE
    nlinarith [sq_lt_sq' (by linarith) huE']
  let R_N : ℝ := Real.sqrt ((1 - α_N) / (1 + α_N))
  have hRN_pos : 0 < R_N := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  let rot := (rotSphereDiffeotopy basePole northPole).final
  let ψ : EuclideanSpace ℝ (Fin 3) → Sphere := fun w => rot (invStereo0 w)
  have hψ_open : IsOpenMap ψ :=
    rot.toHomeomorph.isOpenMap.comp isLocalDiffeomorph_invStereo0.isLocalHomeomorph.isOpenMap
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h => by
    have h1 := rot.injective h
    have h2 := congrArg (fun u : Sphere => stereo0 (u : E4)) h1
    rwa [stereo0_invStereo0, stereo0_invStereo0] at h2
  have hψ_in_N : ∀ {w : EuclideanSpace ℝ (Fin 3)}, ‖w‖ < R_N →
      (ψ w : E4) ∈ openCone (northPole : E4) α_N := fun {w} hw => by
    have hbase := (invStereo0_mem_openCone (by linarith) hαN_lt w).mpr hw
    change α_N * ‖(ψ w : E4)‖ < ⟪(ψ w : E4), (northPole : E4)⟫
    rw [show (ψ w : E4) = rotPath basePole northPole 1 (invStereo0 w : E4) from
      rotSphereDiffeotopy_final basePole northPole _,
      ← rotPath_one_pole basePole northPole, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map]
    exact hbase
  let s : ℝ := R_N / (2 * (d + 1 : ℝ))
  have hs_pos : 0 < s := div_pos hRN_pos (by positivity)
  have hnorm_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp
  let q : Fin d → EuclideanSpace ℝ (Fin 3) := fun j =>
    ((j.val : ℝ) * s) • EuclideanSpace.single 0 1
  have hq_norm : ∀ j : Fin d, ‖q j‖ < R_N / 2 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs_pos.le),
      hnorm_e0, mul_one]
    have hj : (j.val : ℝ) < (d + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt j.isLt
    have h1 : (j.val : ℝ) * s < (d + 1 : ℝ) * s := mul_lt_mul_of_pos_right hj hs_pos
    have h2 : (d + 1 : ℝ) * s = R_N / 2 := by
      dsimp only [s]; field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]
    linarith
  let W : Fin d → Set Sphere := fun j => ψ '' ball (q j) (s / 3)
  have hW_open : ∀ j, IsOpen (W j) := fun j => hψ_open _ isOpen_ball
  have hW_disj : Pairwise (Disjoint on W) := fun a b hab => by
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hw⟩
    have heq : w₁ = w₂ := hψ_inj hw.symm
    subst heq
    have hdist : dist (q a) (q b) < 2 * (s / 3) := by
      have h1 : dist (q a) w₁ < s / 3 := by rw [dist_comm]; exact mem_ball.mp hw₁
      have h2 : dist w₁ (q b) < s / 3 := mem_ball.mp hw₂
      linarith [dist_triangle (q a) w₁ (q b)]
    have hsep : s ≤ dist (q a) (q b) := by
      rw [dist_eq_norm, show q a - q b = (((a.val : ℝ) - (b.val : ℝ)) * s) •
        EuclideanSpace.single 0 1 by dsimp only [q]; rw [← sub_smul, ← sub_mul],
        norm_smul, hnorm_e0, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos hs_pos]
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have habs : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
          have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
          have : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hgt
          linarith
      nlinarith
    linarith
  have hW_sub_N : ∀ j, W j ⊆ {u : Sphere | (u : E4) ∈ openCone (northPole : E4) α_N} := by
    rintro j _ ⟨w, hw, rfl⟩
    refine hψ_in_N ?_
    have h1 : ‖w - q j‖ < s / 3 := by simpa [mem_ball, dist_eq_norm] using hw
    have h2 : s / 3 < R_N / 2 := by
      dsimp only [s]
      have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have : R_N / (2 * (d + 1 : ℝ)) / 3 ≤ R_N / 6 := by
        have hmul : (2 : ℝ) ≤ 2 * (d + 1 : ℝ) := by linarith
        have hdiv := div_le_div_of_nonneg_left hRN_pos.le (by norm_num : (0 : ℝ) < 2) hmul
        linarith
      linarith
    have htri := norm_add_le (w - q j) (q j)
    rw [sub_add_cancel] at htri
    linarith [hq_norm j]
  let c : Fin d → Sphere := fun j => ψ (q j)
  have hε_ex : ∀ j : Fin d, ∃ ε : ℝ, (0 < ε ∧ ε < 1) ∧
      {u : Sphere | (u : E4) ∈ openCone (c j : E4) (1 - ε ^ 2 / 2)} ⊆ W j := by
    intro j
    have hmem : c j ∈ W j := ⟨q j, mem_ball_self (by positivity), rfl⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (hW_open j) (c j) hmem
    let ε := min δ (1 / 2)
    refine ⟨ε, ⟨lt_min hδ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
      fun u hu => hδsub ?_⟩
    rw [Metric.mem_ball]
    change dist (u : E4) (c j : E4) < δ
    have hlt := (mem_openCone_iff_dist_lt_on_sphere (norm_eq_of_mem_sphere (c j))
      (norm_eq_of_mem_sphere u) (lt_min hδ (by norm_num))).mp hu
    exact hlt.trans_le (min_le_left _ _)
  choose ε hε_bnd hε_sub using hε_ex
  exact ⟨c, ε, hε_bnd, fun a b hab => (hW_disj hab).mono (hε_sub a) (hε_sub b),
    fun j l => (hN_disj l).mono_left ((hε_sub j).trans (hW_sub_N j))⟩

/-- Congruence lemma for `splitInputs` under a cast of index sizes. -/
theorem splitInputs_congr {a b : ℕ} (h : a = b) (f : Fin a → FramedLink) (g : Fin b → FramedLink)
    (hfg : ∀ k : Fin a, f k = g (Fin.cast h k)) :
    splitInputs f = splitInputs g := by
  subst h
  congr 1
  funext k
  exact hfg k

private theorem chooseCompressionParams_pole_eq (L : FramedLink) (c₁ c₂ : Sphere)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (chooseCompressionParams L c₁ hε₁).pole = (chooseCompressionParams L c₂ hε₂).pole :=
  rfl

private theorem exists_splitGraftSphereDiffeotopy_two_zero
    (outer : Fin 2 → FramedLink) (i : Fin 2) (inner : Fin 0 → FramedLink) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ Sphere,
      (∀ u : Sphere, (Φ.final u : E4) ∈ (splitInputs (graftLinks outer i inner)).cone ↔
        (u : E4) ∈ (splitInputs (Function.update outer i (splitInputs inner))).cone) ∧
      (∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹'
        ((splitInputs (Function.update outer i (splitInputs inner))).cone ∩ Sphere) : Set Sphere),
        (splitInputs (graftLinks outer i inner)).f (Φ.final u : E4) =
          (splitInputs (Function.update outer i (splitInputs inner))).f (u : E4)) := by
  let L_src := splitInputs (Function.update outer i (splitInputs inner))
  let L_dst := splitInputs (graftLinks outer i inner)
  let j₀ : Fin 2 := ⟨1 - i.val, by omega⟩
  have hj₀_ne : j₀ ≠ i := fun h => by
    have := congrArg Fin.val h; dsimp only [j₀] at this; omega
  have hdst_eq : L_dst = outer j₀ := by
    change (graftEquiv i 0 0).elim (fun j => outer j.val) inner = outer j₀
    have hge : graftEquiv i 0 0 = .inl ⟨j₀, hj₀_ne⟩ := by
      by_cases h0 : (0 : ℕ) < i.val
      · simp only [graftEquiv, Equiv.coe_fn_mk, Fin.val_zero, h0, ↓reduceDIte]
        congr 1; apply Subtype.ext; apply Fin.ext; dsimp only [j₀]; omega
      · have hi0 : i.val = 0 := by omega
        simp only [graftEquiv, Equiv.coe_fn_mk, Fin.val_zero, hi0, add_zero, lt_irrefl, ↓reduceDIte]
        congr 1; apply Subtype.ext; apply Fin.ext; dsimp only [j₀]; omega
    rw [hge]; rfl
  let hε2 := equatorRadius_pos (by norm_num : 2 ≤ 2)
  let c₀ := equatorCenter 2 j₀
  let P₀ := chooseCompressionParams (outer j₀) c₀ hε2
  let Φ := (capCompressSphereDiffeotopy P₀.pole c₀ P₀.lam).symm
  have hmin2 : min (equatorRadius 2) 1 = equatorRadius 2 :=
    min_eq_left ((equatorRadius_le_half 2).trans (by norm_num))
  have hL_src_cone : L_src.cone = (compressLink (outer j₀) c₀ hε2).cone := by
    ext x
    change x ∈ ⋃ k : Fin 2, (compressLink (Function.update outer i FramedLink.empty k)
      (equatorCenter 2 k) hε2).cone ↔ x ∈ (compressLink (outer j₀) c₀ hε2).cone
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki; rw [Function.update_self] at hk; obtain ⟨z, hz, -⟩ := hk; exact hz.elim
      · have hkj : k = j₀ := Fin.ext (by
          have := k.isLt; have := i.isLt
          have : k.val ≠ i.val := fun h => hki (Fin.ext h)
          dsimp only [j₀]; omega)
        subst hkj; rwa [Function.update_of_ne hj₀_ne] at hk
    · intro hx; refine ⟨j₀, ?_⟩; rwa [Function.update_of_ne hj₀_ne]
  have hΦ_val : ∀ u : Sphere, (Φ.final u : E4) = capCompressInv P₀.pole c₀ P₀.lam (u : E4) :=
    fun u => by
      have h1 := capCompressSphereDiffeotopy_final P₀.pole c₀ P₀.lam_pos (Φ.final u)
      dsimp only [Φ] at h1 ⊢
      rw [Diffeotopy.final_symm, Diffeomorph.apply_symm_apply] at h1
      have h2 := congrArg (capCompressInv P₀.pole c₀ P₀.lam) h1
      rw [capCompressInv_capCompressMap P₀.pole c₀ P₀.lam_pos] at h2
      rw [Diffeotopy.final_symm]; exact h2.symm
  refine ⟨Φ, fun u => ?_, ?_⟩
  · change (Φ.final u : E4) ∈ L_dst.cone ↔ (u : E4) ∈ L_src.cone
    rw [hdst_eq, hL_src_cone, hΦ_val]
    constructor
    · intro hu
      exact ⟨capCompressInv P₀.pole c₀ P₀.lam (u : E4), hu,
        capCompressMap_capCompressInv P₀.pole c₀ P₀.lam_pos (u : E4)⟩
    · rintro ⟨z, hz, hzu⟩
      rw [← hzu, capCompressInv_capCompressMap P₀.pole c₀ P₀.lam_pos]; exact hz
  · rw [eventually_nhdsSet_iff_forall]
    intro u hu
    have hu_cone : (u : E4) ∈ openCone (c₀ : E4) (equatorAlpha 2) := by
      have h1 : (u : E4) ∈ (compressLink (outer j₀) c₀ hε2).cone := hL_src_cone ▸ hu.1
      simpa only [equatorAlpha, hmin2] using compressLink_cone_subset_openCone (outer j₀) c₀ hε2 h1
    refine eventually_of_mem
      (((isOpen_openCone (c₀ : E4) (equatorAlpha 2)).preimage continuous_subtypeVal).mem_nhds
        hu_cone) fun v hv => ?_
    change L_dst.f (Φ.final v : E4) = L_src.f (v : E4)
    rw [hdst_eq, hΦ_val]
    change (outer j₀).f (capCompressInv P₀.pole c₀ P₀.lam (v : E4)) =
      equatorPiecewise (fun k =>
        (compressLink (Function.update outer i FramedLink.empty k) (equatorCenter 2 k) hε2).f)
        (v : E4)
    rw [equatorPiecewise_of_mem (by norm_num) _ j₀ hv, Function.update_of_ne hj₀_ne]
    rfl

private theorem splitGraft_ge3_zero_f {n'' : ℕ} (outer : Fin (n'' + 3) → FramedLink)
    (i : Fin (n'' + 3)) (inner : Fin 0 → FramedLink)
    (Φ : Diffeotopy (𝓡 3) ∞ Sphere) (O : Fin ((n'' + 3 - 1) + 0) → Set Sphere)
    (hO_open : ∀ k, IsOpen (O k))
    (hO_sub : ∀ k, Subtype.val ⁻¹'
      ((compressLink (outer ((graftEquiv i 0 k).elim id Fin.elim0).val)
        (equatorCenter (n'' + 3) ((graftEquiv i 0 k).elim id Fin.elim0).val)
        (equatorRadius_pos (by omega : 2 ≤ n'' + 3))).cone ∩ Sphere) ⊆ O k)
    (hO_cone : ∀ k, ∀ ⦃u : Sphere⦄, u ∈ O k →
      (u : E4) ∈ openCone (equatorCenter (n'' + 3) ((graftEquiv i 0 k).elim id Fin.elim0).val : E4)
        (equatorAlpha (n'' + 3)))
    (hO_eq : ∀ k (u : Sphere), u ∈ O k →
      let L_k := outer ((graftEquiv i 0 k).elim id Fin.elim0).val
      let c_s := equatorCenter (n'' + 3) ((graftEquiv i 0 k).elim id Fin.elim0).val
      let c_d := equatorCenter ((n'' + 3 - 1) + 0) k
      let p_k := (chooseCompressionParams L_k c_s (equatorRadius_pos (by omega : 2 ≤ n'' + 3))).pole
      Φ.final u =
        (capCompressSphereDiffeotopy p_k c_d
          (chooseCompressionParams L_k c_d
            (equatorRadius_pos (by omega : 2 ≤ (n'' + 3 - 1) + 0))).lam).final
          ((capCompressSphereDiffeotopy p_k c_s
            (chooseCompressionParams L_k c_s
              (equatorRadius_pos (by omega : 2 ≤ n'' + 3))).lam).final.symm u))
    (hfwd : ∀ k (u : Sphere),
      (u : E4) ∈ (compressLink (outer ((graftEquiv i 0 k).elim id Fin.elim0).val)
        (equatorCenter (n'' + 3) ((graftEquiv i 0 k).elim id Fin.elim0).val)
        (equatorRadius_pos (by omega : 2 ≤ n'' + 3))).cone →
      (Φ.final u : E4) ∈ (compressLink (outer ((graftEquiv i 0 k).elim id Fin.elim0).val)
        (equatorCenter ((n'' + 3 - 1) + 0) k)
        (equatorRadius_pos (by omega : 2 ≤ (n'' + 3 - 1) + 0))).cone) :
    ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹'
      ((splitInputs (Function.update outer i (splitInputs inner))).cone ∩ Sphere) : Set Sphere),
      (splitInputs (graftLinks outer i inner)).f (Φ.final u : E4) =
        (splitInputs (Function.update outer i (splitInputs inner))).f (u : E4) := by
  have hn_ge : 2 ≤ n'' + 3 := by omega
  have hdst_ge : 2 ≤ (n'' + 3 - 1) + 0 := by omega
  let hε_s := equatorRadius_pos hn_ge
  let hε_d := equatorRadius_pos hdst_ge
  have hmin_d : min (equatorRadius ((n'' + 3 - 1) + 0)) 1 = equatorRadius ((n'' + 3 - 1) + 0) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  let j_of : Fin ((n'' + 3 - 1) + 0) → {j : Fin (n'' + 3) // j ≠ i} :=
    fun k => (graftEquiv i 0 k).elim id Fin.elim0
  have hj_eq_graft : ∀ k, graftLinks outer i inner k = outer (j_of k).val := fun k => by
    dsimp only [graftLinks, j_of]
    cases graftEquiv i 0 k with | inl j => rfl | inr x => exact x.elim0
  let L_k : Fin ((n'' + 3 - 1) + 0) → FramedLink := fun k => outer (j_of k).val
  let c_s : Fin ((n'' + 3 - 1) + 0) → Sphere := fun k => equatorCenter (n'' + 3) (j_of k).val
  let c_d : Fin ((n'' + 3 - 1) + 0) → Sphere := fun k => equatorCenter ((n'' + 3 - 1) + 0) k
  let p_k : Fin ((n'' + 3 - 1) + 0) → Sphere :=
    fun k => (chooseCompressionParams (L_k k) (c_s k) hε_s).pole
  let lam_s : Fin ((n'' + 3 - 1) + 0) → ℝ :=
    fun k => (chooseCompressionParams (L_k k) (c_s k) hε_s).lam
  let lam_d : Fin ((n'' + 3 - 1) + 0) → ℝ :=
    fun k => (chooseCompressionParams (L_k k) (c_d k) hε_d).lam
  rw [eventually_nhdsSet_iff_forall]
  intro u hu
  obtain ⟨j, hj⟩ := mem_iUnion.mp hu.1
  by_cases hji : j = i
  · subst hji; rw [Function.update_self] at hj; obtain ⟨_, hz, -⟩ := hj; exact hz.elim
  · let k := (graftEquiv i 0).symm (.inl ⟨j, hji⟩)
    have hjk : (j_of k).val = j := by simp only [j_of, k, Equiv.apply_symm_apply]; rfl
    rw [Function.update_of_ne hji] at hj
    change (u : E4) ∈ (compressLink (outer j) (equatorCenter (n'' + 3) j) hε_s).cone at hj
    have huO : u ∈ O k :=
      hO_sub k ⟨by change (u : E4) ∈ (compressLink (L_k k) (c_s k) hε_s).cone
                   dsimp only [L_k, c_s]; rw [hjk]; exact hj, u.property⟩
    have hopen_dst : IsOpen (Φ.final ⁻¹'
        {v : Sphere | (v : E4) ∈ openCone (c_d k : E4) (equatorAlpha ((n'' + 3 - 1) + 0))}) :=
      ((isOpen_openCone _ _).preimage continuous_subtypeVal).preimage Φ.final.continuous
    have hu_dst_cone : (Φ.final u : E4) ∈
        openCone (c_d k : E4) (equatorAlpha ((n'' + 3 - 1) + 0)) := by
      have h1 := hfwd k u (by
        change (u : E4) ∈ (compressLink (L_k k) (c_s k) hε_s).cone
        dsimp only [L_k, c_s]; rw [hjk]; exact hj)
      simpa only [equatorAlpha, hmin_d] using
        compressLink_cone_subset_openCone (L_k k) (c_d k) hε_d h1
    refine eventually_of_mem ((hO_open k).inter hopen_dst |>.mem_nhds ⟨huO, hu_dst_cone⟩)
      fun v ⟨hvO, hv_dst⟩ => ?_
    have hv_src : (v : E4) ∈ openCone (c_s k : E4) (equatorAlpha (n'' + 3)) := hO_cone k hvO
    have hveq := hO_eq k v hvO
    change equatorPiecewise (fun l =>
        (compressLink (graftLinks outer i inner l)
          (equatorCenter ((n'' + 3 - 1) + 0) l) hε_d).f) (Φ.final v : E4) =
      equatorPiecewise (fun l =>
        (compressLink (Function.update outer i FramedLink.empty l)
          (equatorCenter (n'' + 3) l) hε_s).f) (v : E4)
    rw [equatorPiecewise_of_mem hdst_ge _ k hv_dst,
      equatorPiecewise_of_mem hn_ge _ (j_of k).val hv_src,
      Function.update_of_ne (j_of k).property, hj_eq_graft k, hveq]
    let zS := (capCompressSphereDiffeotopy (p_k k) (c_s k) (lam_s k)).final.symm v
    have hv_z : (v : E4) = capCompressMap (p_k k) (c_s k) (lam_s k) (zS : E4) :=
      (congrArg Subtype.val ((capCompressSphereDiffeotopy (p_k k) (c_s k)
        (lam_s k)).final.apply_symm_apply v)).symm.trans
        (capCompressSphereDiffeotopy_final (p_k k) (c_s k)
          (chooseCompressionParams (L_k k) (c_s k) hε_s).lam_pos zS)
    rw [capCompressSphereDiffeotopy_final (p_k k) (c_d k)
      (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos zS, hv_z]
    have hpole := chooseCompressionParams_pole_eq (L_k k) (c_s k) (c_d k) hε_s hε_d
    change (L_k k).f (capCompressInv (chooseCompressionParams (L_k k) (c_d k) hε_d).pole
        (c_d k) (lam_d k) (capCompressMap (p_k k) (c_d k) (lam_d k) (zS : E4))) =
      (L_k k).f (capCompressInv (p_k k) (c_s k) (lam_s k)
        (capCompressMap (p_k k) (c_s k) (lam_s k) (zS : E4)))
    rw [← hpole, capCompressInv_capCompressMap (p_k k) (c_d k)
        (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos,
      capCompressInv_capCompressMap (p_k k) (c_s k)
        (chooseCompressionParams (L_k k) (c_s k) hε_s).lam_pos]

private theorem exists_splitGraftSphereDiffeotopy_ge3_zero {n'' : ℕ}
    (outer : Fin (n'' + 3) → FramedLink) (i : Fin (n'' + 3)) (inner : Fin 0 → FramedLink) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ Sphere,
      (∀ u : Sphere, (Φ.final u : E4) ∈ (splitInputs (graftLinks outer i inner)).cone ↔
        (u : E4) ∈ (splitInputs (Function.update outer i (splitInputs inner))).cone) ∧
      (∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹'
        ((splitInputs (Function.update outer i (splitInputs inner))).cone ∩ Sphere) : Set Sphere),
        (splitInputs (graftLinks outer i inner)).f (Φ.final u : E4) =
          (splitInputs (Function.update outer i (splitInputs inner))).f (u : E4)) := by
  have hn_ge : 2 ≤ n'' + 3 := by omega
  have hdst_ge : 2 ≤ (n'' + 3 - 1) + 0 := by omega
  let hε_s := equatorRadius_pos hn_ge
  let hε_d := equatorRadius_pos hdst_ge
  have hmin_s : min (equatorRadius (n'' + 3)) 1 = equatorRadius (n'' + 3) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  have hmin_d : min (equatorRadius ((n'' + 3 - 1) + 0)) 1 = equatorRadius ((n'' + 3 - 1) + 0) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  let j_of : Fin ((n'' + 3 - 1) + 0) → {j : Fin (n'' + 3) // j ≠ i} :=
    fun k => (graftEquiv i 0 k).elim id Fin.elim0
  have hj_inj : Function.Injective j_of := fun a b hab => by
    apply (graftEquiv i 0).injective
    cases ha : graftEquiv i 0 a with
    | inr x => exact x.elim0
    | inl ja =>
      cases hb : graftEquiv i 0 b with
      | inr x => exact x.elim0
      | inl jb => have : ja = jb := by simpa [j_of, ha, hb] using hab
                  rw [this]
  have hj_eq_graft : ∀ k, graftLinks outer i inner k = outer (j_of k).val := fun k => by
    dsimp only [graftLinks, j_of]
    cases graftEquiv i 0 k with | inl j => rfl | inr x => exact x.elim0
  let L_k : Fin ((n'' + 3 - 1) + 0) → FramedLink := fun k => outer (j_of k).val
  let c_s : Fin ((n'' + 3 - 1) + 0) → Sphere := fun k => equatorCenter (n'' + 3) (j_of k).val
  let c_d : Fin ((n'' + 3 - 1) + 0) → Sphere := fun k => equatorCenter ((n'' + 3 - 1) + 0) k
  let p_k : Fin ((n'' + 3 - 1) + 0) → Sphere :=
    fun k => (chooseCompressionParams (L_k k) (c_s k) hε_s).pole
  let lam_s : Fin ((n'' + 3 - 1) + 0) → ℝ :=
    fun k => (chooseCompressionParams (L_k k) (c_s k) hε_s).lam
  let lam_d : Fin ((n'' + 3 - 1) + 0) → ℝ :=
    fun k => (chooseCompressionParams (L_k k) (c_d k) hε_d).lam
  obtain ⟨Φ, -, -, -, -, hΦ⟩ := exists_diffeotopy_capCompress_family
    isOpen_univ isPreconnected_univ (Diffeomorph.refl (𝓡 3) Sphere ∞)
    (fun u => Manifold.Orientation.isOrientationPreservingAt_id sphereOrientation3 u)
    L_k p_k c_s c_d lam_s lam_d
    (fun _ => equatorAlpha (n'' + 3)) (fun _ => equatorAlpha ((n'' + 3 - 1) + 0))
    (fun k => (chooseCompressionParams (L_k k) (c_s k) hε_s).lam_pos)
    (fun k => (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos)
    (fun _ => by linarith [equatorAlpha_pos (n'' + 3)]) (fun _ => equatorAlpha_lt_one hn_ge)
    (fun _ => by linarith [equatorAlpha_pos ((n'' + 3 - 1) + 0)])
    (fun _ => equatorAlpha_lt_one hdst_ge)
    (fun a b hab => by
      rw [Function.onFun, disjoint_left]; intro u ha hb
      exact disjoint_left.mp (pairwise_disjoint_equatorCone hn_ge
        (fun h => hab (hj_inj (Subtype.ext h)))) ha hb)
    (fun a b hab => by
      rw [Function.onFun, disjoint_left]; intro u ha hb
      exact disjoint_left.mp (pairwise_disjoint_equatorCone hdst_ge hab) ha hb)
    (fun _ => subset_univ _) (fun _ => subset_univ _)
    (fun k => by
      simpa only [equatorAlpha, hmin_s] using
        (chooseCompressionParams (L_k k) (c_s k) hε_s).cone_subset)
    (fun k => by
      have hpole := chooseCompressionParams_pole_eq (L_k k) (c_s k) (c_d k) hε_s hε_d
      simpa only [equatorAlpha, hmin_d, p_k, hpole] using
        (chooseCompressionParams (L_k k) (c_d k) hε_d).cone_subset)
  choose O hO_open hO_sub hO_cone hO_eq using hΦ
  have hfwd : ∀ k (u : Sphere),
      (u : E4) ∈ (compressLink (L_k k) (c_s k) hε_s).cone →
      (Φ.final u : E4) ∈ (compressLink (L_k k) (c_d k) hε_d).cone := by
    intro k u hu
    have heq := hO_eq k u (hO_sub k ⟨hu, u.property⟩)
    obtain ⟨z, hzL, hzu⟩ := hu
    have hnz : ‖z‖ = 1 := by
      have h := norm_capCompressMap (p_k k) (c_s k)
        (chooseCompressionParams (L_k k) (c_s k) hε_s).lam_pos z
      rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
    let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
    have hcap : (capCompressSphereDiffeotopy (p_k k) (c_s k) (lam_s k)).final zS = u :=
      Subtype.ext ((capCompressSphereDiffeotopy_final (p_k k) (c_s k)
        (chooseCompressionParams (L_k k) (c_s k) hε_s).lam_pos zS).trans hzu)
    have hpole := chooseCompressionParams_pole_eq (L_k k) (c_s k) (c_d k) hε_s hε_d
    change (Φ.final u : E4) ∈
      (pushLink (L_k k) (chooseCompressionParams (L_k k) (c_d k) hε_d).pole (c_d k)
        (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos).cone
    rw [← hpole]
    rw [show Φ.final u = (capCompressSphereDiffeotopy (p_k k) (c_d k) (lam_d k)).final zS by
      simpa only [Diffeomorph.coe_refl, id_eq, ← hcap, Diffeomorph.symm_apply_apply] using heq,
      capCompressSphereDiffeotopy_final (p_k k) (c_d k)
        (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos zS]
    exact ⟨z, hzL, rfl⟩
  refine ⟨Φ, fun u => ?_, splitGraft_ge3_zero_f outer i inner Φ O hO_open hO_sub hO_cone
    (fun k u hu => by simpa only [Diffeomorph.coe_refl, id_eq] using hO_eq k u hu) hfwd⟩
  constructor
  · intro hdst
    obtain ⟨k, hk⟩ := mem_iUnion.mp hdst
    rw [hj_eq_graft k] at hk
    obtain ⟨z, hzL, hzu⟩ := hk
    have hpole := chooseCompressionParams_pole_eq (L_k k) (c_s k) (c_d k) hε_s hε_d
    have hnz : ‖z‖ = 1 := by
      have h := norm_capCompressMap (chooseCompressionParams (L_k k) (c_d k) hε_d).pole
        (c_d k) (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos z
      dsimp only [L_k, c_d] at h
      change ‖capCompressMap
        (chooseCompressionParams (outer (j_of k).val) (equatorCenter (n'' + 2) k) _).pole
        (equatorCenter (n'' + 2) k)
        (chooseCompressionParams (outer (j_of k).val) (equatorCenter (n'' + 2) k) _).lam z‖
        = ‖z‖ at h
      rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
    let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
    let v : Sphere := (capCompressSphereDiffeotopy (p_k k) (c_s k) (lam_s k)).final zS
    have hv_cone : (v : E4) ∈ (compressLink (L_k k) (c_s k) hε_s).cone := by
      rw [capCompressSphereDiffeotopy_final (p_k k) (c_s k)
        (chooseCompressionParams (L_k k) (c_s k) hε_s).lam_pos zS]
      exact ⟨z, hzL, rfl⟩
    have hfv : Φ.final v = Φ.final u := by
      apply Subtype.ext
      have heq := hO_eq k v (hO_sub k ⟨hv_cone, v.property⟩)
      simp only [Diffeomorph.coe_refl, id_eq, v, Diffeomorph.symm_apply_apply] at heq
      rw [heq, capCompressSphereDiffeotopy_final (p_k k) (c_d k)
        (chooseCompressionParams (L_k k) (c_d k) hε_d).lam_pos zS]
      dsimp only [p_k]; rw [hpole]; exact hzu
    have hvu : v = u := Φ.final.injective hfv
    refine mem_iUnion.mpr ⟨(j_of k).val, ?_⟩
    rw [Function.update_of_ne (j_of k).property, ← hvu]; exact hv_cone
  · intro hsrc
    obtain ⟨j, hj⟩ := mem_iUnion.mp hsrc
    by_cases hji : j = i
    · subst hji; rw [Function.update_self] at hj; obtain ⟨_, hz, -⟩ := hj; exact hz.elim
    · let k := (graftEquiv i 0).symm (.inl ⟨j, hji⟩)
      have hjk : (j_of k).val = j := by simp only [j_of, k, Equiv.apply_symm_apply]; rfl
      rw [Function.update_of_ne hji] at hj
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [hj_eq_graft k]
      exact hfwd k u (by simpa only [L_k, c_s, hjk] using hj)

private structure SplitGraftCaps {n' m' : ℕ}
    (outer : Fin (n' + 2) → FramedLink) (i : Fin (n' + 2)) (inner : Fin (m' + 2) → FramedLink) where
  e_out : {j : Fin (n' + 2) // j ≠ i} ≃ Fin (n' + 1)
  c_tiny : Fin (n' + 1) → Sphere
  ε_tiny : Fin (n' + 1) → ℝ
  hε_tiny : ∀ q, 0 < ε_tiny q ∧ ε_tiny q < 1
  htiny_disj : Pairwise (Disjoint on fun q =>
    {u : Sphere | (u : E4) ∈ openCone (c_tiny q : E4) (1 - (ε_tiny q) ^ 2 / 2)})
  htiny_avoid : ∀ q (l : Fin (m' + 2)),
    Disjoint {u : Sphere | (u : E4) ∈ openCone (c_tiny q : E4) (1 - (ε_tiny q) ^ 2 / 2)}
      {u : Sphere | (u : E4) ∈ openCone (equatorCenter (m' + 2) l : E4) (equatorAlpha (m' + 2))}

private def SplitGraftCaps.c_mid_k {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink}
    (C : SplitGraftCaps outer i inner) (k : Fin ((n' + 2 - 1) + (m' + 2))) : Sphere :=
  match graftEquiv i (m' + 2) k with
  | .inl j => C.c_tiny (C.e_out j)
  | .inr l => equatorCenter (m' + 2) l

private def SplitGraftCaps.lam_mid_k {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink}
    (C : SplitGraftCaps outer i inner) (k : Fin ((n' + 2 - 1) + (m' + 2))) : ℝ :=
  match graftEquiv i (m' + 2) k with
  | .inl j =>
    (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j)) (C.hε_tiny (C.e_out j)).1).lam
  | .inr l =>
    (chooseCompressionParams (inner l) (equatorCenter (m' + 2) l)
      (equatorRadius_pos (by omega : 2 ≤ m' + 2))).lam

private theorem SplitGraftCaps.lam_mid_pos {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink}
    (C : SplitGraftCaps outer i inner) (k : Fin ((n' + 2 - 1) + (m' + 2))) :
    0 < C.lam_mid_k k := by
  dsimp only [SplitGraftCaps.lam_mid_k]
  cases graftEquiv i (m' + 2) k with
  | inl j => exact (chooseCompressionParams _ _ _).lam_pos
  | inr l => exact (chooseCompressionParams _ _ _).lam_pos

private def splitGraftStep2 {n' m' : ℕ} (i : Fin (n' + 2)) (inner : Fin (m' + 2) → FramedLink) :
    Diffeotopy (𝓡 3) ∞ Sphere :=
  let P_i := chooseCompressionParams (splitInputsMulti (by omega : 2 ≤ m' + 2) inner)
    (equatorCenter (n' + 2) i) (equatorRadius_pos (by omega : 2 ≤ n' + 2))
  capCompressSphereDiffeotopy P_i.pole (equatorCenter (n' + 2) i) P_i.lam

private theorem splitGraftStep2_final {n' m' : ℕ} (i : Fin (n' + 2))
    (inner : Fin (m' + 2) → FramedLink) (u : Sphere) :
    let P_i := chooseCompressionParams (splitInputsMulti (by omega : 2 ≤ m' + 2) inner)
      (equatorCenter (n' + 2) i) (equatorRadius_pos (by omega : 2 ≤ n' + 2))
    ((splitGraftStep2 i inner).final u : E4) =
      capCompressMap P_i.pole (equatorCenter (n' + 2) i) P_i.lam (u : E4) :=
  capCompressSphereDiffeotopy_final _ _ (chooseCompressionParams _ _ _).lam_pos u

private theorem exists_splitGraft_step1 {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink} (C : SplitGraftCaps outer i inner) :
    let hnm : 2 ≤ (n' + 2 - 1) + (m' + 2) := by omega
    let hε_nm := equatorRadius_pos hnm
    let L_k := graftLinks outer i inner
    let c_dst_k := fun k => equatorCenter ((n' + 2 - 1) + (m' + 2)) k
    let p_k := fun k => (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).pole
    let lam_dst_k := fun k => (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam
    ∃ (Φ₁ : Diffeotopy (𝓡 3) ∞ Sphere) (O₁ : Fin ((n' + 2 - 1) + (m' + 2)) → Set Sphere),
      (∀ k, IsOpen (O₁ k)) ∧
      (∀ k, Subtype.val ⁻¹' ((compressLink (L_k k) (c_dst_k k) hε_nm).cone ∩ Sphere) ⊆ O₁ k) ∧
      (∀ k, ∀ ⦃u : Sphere⦄, u ∈ O₁ k →
        (u : E4) ∈ openCone (c_dst_k k : E4) (equatorAlpha ((n' + 2 - 1) + (m' + 2)))) ∧
      (∀ k (u : Sphere), u ∈ O₁ k → Φ₁.final u =
        (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final
          ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm u)) := by
  intro hnm hε_nm L_k c_dst_k p_k lam_dst_k
  have hm : 2 ≤ m' + 2 := by omega
  let hε_m := equatorRadius_pos hm
  have hmin_m : min (equatorRadius (m' + 2)) 1 = equatorRadius (m' + 2) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  have hmin_nm : min (equatorRadius ((n' + 2 - 1) + (m' + 2))) 1 =
      equatorRadius ((n' + 2 - 1) + (m' + 2)) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  let α_tiny : Fin (n' + 1) → ℝ := fun q => 1 - (C.ε_tiny q) ^ 2 / 2
  have hα_tiny_lo : ∀ q, -1 < α_tiny q := fun q => by
    dsimp only [α_tiny]; nlinarith [(C.hε_tiny q).1, (C.hε_tiny q).2]
  have hα_tiny_hi : ∀ q, α_tiny q < 1 := fun q => by
    dsimp only [α_tiny]; nlinarith [(C.hε_tiny q).1, (C.hε_tiny q).2]
  let α_mid_k : Fin ((n' + 2 - 1) + (m' + 2)) → ℝ := fun k =>
    match graftEquiv i (m' + 2) k with
    | .inl j => α_tiny (C.e_out j)
    | .inr _ => equatorAlpha (m' + 2)
  have hcone_mid : ∀ k, (pushLink (L_k k) (p_k k) (C.c_mid_k k) (C.lam_mid_pos k)).cone ⊆
      openCone (C.c_mid_k k : E4) (α_mid_k k) := fun k => by
    cases hk : graftEquiv i (m' + 2) k with
    | inl j =>
      have hLk_eq : L_k k = outer j.val := by simp [L_k, graftLinks, hk]
      have hc_eq : C.c_mid_k k = C.c_tiny (C.e_out j) := by simp [SplitGraftCaps.c_mid_k, hk]
      have hα_eq : α_mid_k k = α_tiny (C.e_out j) := by simp [α_mid_k, hk]
      have hlam_eq : C.lam_mid_k k =
          (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
            (C.hε_tiny (C.e_out j)).1).lam := by simp [SplitGraftCaps.lam_mid_k, hk]
      have hp_eq : p_k k = (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).pole := by dsimp only [p_k]; rw [hLk_eq]; rfl
      have hmin_t : min (C.ε_tiny (C.e_out j)) 1 = C.ε_tiny (C.e_out j) :=
        min_eq_left (C.hε_tiny (C.e_out j)).2.le
      have hsub := (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
        (C.hε_tiny (C.e_out j)).1).cone_subset
      rw [hmin_t] at hsub
      rintro x ⟨z, hz, rfl⟩
      rw [hc_eq, hα_eq, hp_eq, hlam_eq]
      exact hsub ⟨z, hLk_eq ▸ hz, rfl⟩
    | inr l =>
      have hLk_eq : L_k k = inner l := by simp [L_k, graftLinks, hk]
      have hc_eq : C.c_mid_k k = equatorCenter (m' + 2) l := by simp [SplitGraftCaps.c_mid_k, hk]
      have hα_eq : α_mid_k k = equatorAlpha (m' + 2) := by simp [α_mid_k, hk]
      have hlam_eq : C.lam_mid_k k =
          (chooseCompressionParams (inner l) (equatorCenter (m' + 2) l) hε_m).lam := by
        simp [SplitGraftCaps.lam_mid_k, hk]
      have hp_eq : p_k k = (chooseCompressionParams (inner l)
          (equatorCenter (m' + 2) l) hε_m).pole := by dsimp only [p_k]; rw [hLk_eq]; rfl
      have hsub := (chooseCompressionParams (inner l) (equatorCenter (m' + 2) l) hε_m).cone_subset
      rw [hmin_m] at hsub
      rintro x ⟨z, hz, rfl⟩
      rw [hc_eq, hα_eq, hp_eq, hlam_eq]
      exact hsub ⟨z, hLk_eq ▸ hz, rfl⟩
  obtain ⟨Φ₁, -, -, -, -, hΦ₁⟩ := exists_diffeotopy_capCompress_family
    isOpen_univ isPreconnected_univ (Diffeomorph.refl (𝓡 3) Sphere ∞)
    (fun u => Manifold.Orientation.isOrientationPreservingAt_id sphereOrientation3 u)
    L_k p_k c_dst_k C.c_mid_k lam_dst_k C.lam_mid_k
    (fun _ => equatorAlpha ((n' + 2 - 1) + (m' + 2))) α_mid_k
    (fun k => (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos) C.lam_mid_pos
    (fun _ => by linarith [equatorAlpha_pos ((n' + 2 - 1) + (m' + 2))])
    (fun _ => equatorAlpha_lt_one hnm)
    (fun k => by dsimp only [α_mid_k]; cases graftEquiv i (m' + 2) k with
      | inl j => exact hα_tiny_lo (C.e_out j)
      | inr _ => linarith [equatorAlpha_pos (m' + 2)])
    (fun k => by dsimp only [α_mid_k]; cases graftEquiv i (m' + 2) k with
      | inl j => exact hα_tiny_hi (C.e_out j)
      | inr _ => exact equatorAlpha_lt_one hm)
    (fun a b hab => by
      rw [Function.onFun, disjoint_left]; intro u ha hb
      exact disjoint_left.mp (pairwise_disjoint_equatorCone hnm hab) ha hb)
    (fun a b hab => by
      have hne : graftEquiv i (m' + 2) a ≠ graftEquiv i (m' + 2) b :=
        (graftEquiv i (m' + 2)).injective.ne hab
      dsimp only [Function.onFun, SplitGraftCaps.c_mid_k, α_mid_k]
      cases ha : graftEquiv i (m' + 2) a with
      | inl ja =>
        cases hb : graftEquiv i (m' + 2) b with
        | inl jb =>
          exact C.htiny_disj (C.e_out.injective.ne fun (h : ja = jb) => hne (by rw [ha, hb, h]))
        | inr lb => exact C.htiny_avoid (C.e_out ja) lb
      | inr la =>
        cases hb : graftEquiv i (m' + 2) b with
        | inl jb => exact (C.htiny_avoid (C.e_out jb) la).symm
        | inr lb =>
          rw [disjoint_left]; intro u hua hub
          exact disjoint_left.mp (pairwise_disjoint_equatorCone hm
            (fun h => hne (by rw [ha, hb, h]))) hua hub)
    (fun _ => subset_univ _) (fun _ => subset_univ _)
    (fun k => by
      simpa only [equatorAlpha, hmin_nm] using
        (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).cone_subset)
    hcone_mid
  choose O₁ hO₁_open hO₁_sub hO₁_cone hO₁_eq using hΦ₁
  exact ⟨Φ₁, O₁, hO₁_open, hO₁_sub, hO₁_cone,
    fun k u hu => by simpa only [Diffeomorph.coe_refl, id_eq] using hO₁_eq k u hu⟩

private theorem exists_splitGraft_step3 {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink} (C : SplitGraftCaps outer i inner) :
    let hn : 2 ≤ n' + 2 := by omega
    let hε_n := equatorRadius_pos hn
    let L_in_comp := compressLink (splitInputsMulti (by omega : 2 ≤ m' + 2) inner)
      (equatorCenter (n' + 2) i) hε_n
    let c_out_s : {j : Fin (n' + 2) // j ≠ i} → Sphere := fun j => C.c_tiny (C.e_out j)
    let c_out_d : {j : Fin (n' + 2) // j ≠ i} → Sphere := fun j => equatorCenter (n' + 2) j.val
    let p_out : {j : Fin (n' + 2) // j ≠ i} → Sphere :=
      fun j => (chooseCompressionParams (outer j.val) (c_out_s j) (C.hε_tiny (C.e_out j)).1).pole
    let lam_out_s : {j : Fin (n' + 2) // j ≠ i} → ℝ :=
      fun j => (chooseCompressionParams (outer j.val) (c_out_s j) (C.hε_tiny (C.e_out j)).1).lam
    let lam_out_d : {j : Fin (n' + 2) // j ≠ i} → ℝ :=
      fun j => (chooseCompressionParams (outer j.val) (c_out_d j) hε_n).lam
    ∃ (Φ₃ : Diffeotopy (𝓡 3) ∞ Sphere) (K₃ : Set Sphere)
      (O₃ : {j : Fin (n' + 2) // j ≠ i} → Set Sphere),
      IsCompact K₃ ∧
      (∀ ⦃u : Sphere⦄, u ∈ K₃ → (u : E4) ∉ Movie.linkSupport L_in_comp) ∧
      (∀ (t : unitInterval) (u : Sphere), u ∉ K₃ → Φ₃ (t, u) = u) ∧
      (∀ j, IsOpen (O₃ j)) ∧
      (∀ j, Subtype.val ⁻¹' ((pushLink (outer j.val) (p_out j) (c_out_s j)
        (chooseCompressionParams (outer j.val) (c_out_s j) (C.hε_tiny (C.e_out j)).1).lam_pos).cone
        ∩ Sphere) ⊆ O₃ j) ∧
      (∀ j (u : Sphere), u ∈ O₃ j → Φ₃.final ((splitGraftStep2 i inner).final u) =
        (capCompressSphereDiffeotopy (p_out j) (c_out_d j) (lam_out_d j)).final
          ((capCompressSphereDiffeotopy (p_out j) (c_out_s j) (lam_out_s j)).final.symm u)) := by
  intro hn hε_n L_in_comp c_out_s c_out_d p_out lam_out_s lam_out_d
  have hm : 2 ≤ m' + 2 := by omega
  let hε_m := equatorRadius_pos hm
  have hmin_n : min (equatorRadius (n' + 2)) 1 = equatorRadius (n' + 2) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  have hmin_m : min (equatorRadius (m' + 2)) 1 = equatorRadius (m' + 2) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  let L_in := splitInputsMulti hm inner
  let P_i := chooseCompressionParams L_in (equatorCenter (n' + 2) i) hε_n
  let Φ₂ := splitGraftStep2 i inner
  let U_in : Set Sphere := {u : Sphere | (u : E4) ∉ Movie.linkSupport L_in_comp}
  have hU_in_open : IsOpen U_in :=
    (L_in_comp.isClosed.preimage continuous_subtypeVal).isOpen_compl
  have hU_in_conn : IsPreconnected U_in := isPreconnected_sphere_diff_linkSupport L_in_comp
  let α_tiny : Fin (n' + 1) → ℝ := fun q => 1 - (C.ε_tiny q) ^ 2 / 2
  obtain ⟨Φ₃, K₃, hK₃_comp, hK₃_U, hΦ₃_fix, hΦ₃⟩ := exists_diffeotopy_capCompress_family
    hU_in_open hU_in_conn Φ₂.final
    (fun u => Φ₂.isOrientationPreservingAt_final (by simp) sphereOrientation3 u)
    (fun j : {j : Fin (n' + 2) // j ≠ i} => outer j.val) p_out c_out_s c_out_d lam_out_s lam_out_d
    (fun j => α_tiny (C.e_out j)) (fun _ => equatorAlpha (n' + 2))
    (fun j => (chooseCompressionParams _ _ _).lam_pos)
    (fun j => (chooseCompressionParams _ _ _).lam_pos)
    (fun j => by
      dsimp only [α_tiny]; nlinarith [(C.hε_tiny (C.e_out j)).1, (C.hε_tiny (C.e_out j)).2])
    (fun j => by
      dsimp only [α_tiny]; nlinarith [(C.hε_tiny (C.e_out j)).1, (C.hε_tiny (C.e_out j)).2])
    (fun _ => by linarith [equatorAlpha_pos (n' + 2)]) (fun _ => equatorAlpha_lt_one hn)
    (fun a b hab => C.htiny_disj (C.e_out.injective.ne hab))
    (fun a b hab => by
      rw [Function.onFun, disjoint_left]; intro u ha hb
      exact disjoint_left.mp (pairwise_disjoint_equatorCone hn (Subtype.val_injective.ne hab))
        ha hb)
    (fun j => by
      rintro _ ⟨u, hu, rfl⟩ hmem
      obtain ⟨z, hz, hzu⟩ := hmem.1
      have hnz : ‖z‖ = 1 := by
        have h := norm_capCompressMap P_i.pole (equatorCenter (n' + 2) i) P_i.lam_pos z
        rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
      let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
      have hcap : Φ₂.final zS = Φ₂.final u :=
        Subtype.ext ((splitGraftStep2_final i inner zS).trans hzu)
      have hzu' : zS = u := Φ₂.final.injective hcap
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      have hu_cone : (u : E4) ∈
          openCone (equatorCenter (m' + 2) l : E4) (equatorAlpha (m' + 2)) := by
        rw [← hzu']
        simpa only [equatorAlpha, hmin_m] using
          compressLink_cone_subset_openCone (inner l) (equatorCenter (m' + 2) l) hε_m hl
      exact disjoint_left.mp (C.htiny_avoid (C.e_out j) l) hu hu_cone)
    (fun j u hu hmem => by
      have hci : (u : E4) ∈ openCone (equatorCenter (n' + 2) i : E4) (equatorAlpha (n' + 2)) := by
        simpa only [equatorAlpha, hmin_n] using
          compressLink_cone_subset_openCone L_in (equatorCenter (n' + 2) i) hε_n hmem.1
      exact disjoint_left.mp (pairwise_disjoint_equatorCone hn j.property) hu hci)
    (fun j => by
      have hmin_t : min (C.ε_tiny (C.e_out j)) 1 = C.ε_tiny (C.e_out j) :=
        min_eq_left (C.hε_tiny (C.e_out j)).2.le
      have hsub := (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
        (C.hε_tiny (C.e_out j)).1).cone_subset
      rw [hmin_t] at hsub; exact hsub)
    (fun j => by
      have hpole := chooseCompressionParams_pole_eq (outer j.val) (c_out_s j) (c_out_d j)
        (C.hε_tiny (C.e_out j)).1 hε_n
      simpa only [equatorAlpha, hmin_n, p_out, hpole] using
        (chooseCompressionParams (outer j.val) (c_out_d j) hε_n).cone_subset)
  choose O₃ hO₃_open hO₃_sub _ hO₃_eq using hΦ₃
  exact ⟨Φ₃, K₃, O₃, hK₃_comp, hK₃_U, hΦ₃_fix, hO₃_open, hO₃_sub, hO₃_eq⟩

private theorem splitGraftGeneral_rev_fwd {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink} (C : SplitGraftCaps outer i inner)
    (Φ₁ Φ₃ : Diffeotopy (𝓡 3) ∞ Sphere) (K₃ : Set Sphere)
    (O₁ : Fin ((n' + 2 - 1) + (m' + 2)) → Set Sphere)
    (O₃ : {j : Fin (n' + 2) // j ≠ i} → Set Sphere)
    (hO₁_sub : ∀ k, Subtype.val ⁻¹'
      ((compressLink (graftLinks outer i inner k) (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
        (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone ∩ Sphere) ⊆ O₁ k)
    (hO₁_eq : ∀ k (u : Sphere), u ∈ O₁ k →
      let L_k := graftLinks outer i inner k
      let c_dst_k := equatorCenter ((n' + 2 - 1) + (m' + 2)) k
      let hε_nm := equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2))
      let p_k := (chooseCompressionParams L_k c_dst_k hε_nm).pole
      Φ₁.final u =
        (capCompressSphereDiffeotopy p_k (C.c_mid_k k) (C.lam_mid_k k)).final
          ((capCompressSphereDiffeotopy p_k c_dst_k
            (chooseCompressionParams L_k c_dst_k hε_nm).lam).final.symm u))
    (hK₃_U : ∀ ⦃u : Sphere⦄, u ∈ K₃ → (u : E4) ∉ Movie.linkSupport
      (compressLink (splitInputsMulti (by omega : 2 ≤ m' + 2) inner)
        (equatorCenter (n' + 2) i) (equatorRadius_pos (by omega : 2 ≤ n' + 2))))
    (hΦ₃_fix : ∀ (t : unitInterval) (u : Sphere), u ∉ K₃ → Φ₃ (t, u) = u)
    (hO₃_sub : ∀ j : {j : Fin (n' + 2) // j ≠ i}, Subtype.val ⁻¹'
      ((pushLink (outer j.val)
        (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).pole
        (C.c_tiny (C.e_out j))
        (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).lam_pos).cone ∩ Sphere) ⊆ O₃ j)
    (hO₃_eq : ∀ (j : {j : Fin (n' + 2) // j ≠ i}) (u : Sphere), u ∈ O₃ j →
      let c_s := C.c_tiny (C.e_out j)
      let c_d := equatorCenter (n' + 2) j.val
      let p := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).pole
      Φ₃.final ((splitGraftStep2 i inner).final u) =
        (capCompressSphereDiffeotopy p c_d
          (chooseCompressionParams (outer j.val) c_d
            (equatorRadius_pos (by omega : 2 ≤ n' + 2))).lam).final
          ((capCompressSphereDiffeotopy p c_s
            (chooseCompressionParams (outer j.val) c_s
              (C.hε_tiny (C.e_out j)).1).lam).final.symm u))
    (k : Fin ((n' + 2 - 1) + (m' + 2))) (u : Sphere)
    (hu : (u : E4) ∈ (compressLink (graftLinks outer i inner k)
      (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
      (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone) :
    (((Φ₁.trans ((splitGraftStep2 i inner).trans Φ₃)).final u) : E4) ∈
      (splitInputs (Function.update outer i (splitInputs inner))).cone := by
  have hn : 2 ≤ n' + 2 := by omega
  have hm : 2 ≤ m' + 2 := by omega
  have hnm : 2 ≤ (n' + 2 - 1) + (m' + 2) := by omega
  let hε_n := equatorRadius_pos hn
  let hε_m := equatorRadius_pos hm
  let hε_nm := equatorRadius_pos hnm
  let Φ₂ := splitGraftStep2 i inner
  let Ψ_rev := Φ₁.trans (Φ₂.trans Φ₃)
  have hΨ_final : ∀ v : Sphere, Ψ_rev.final v = Φ₃.final (Φ₂.final (Φ₁.final v)) := fun v => by
    simp only [Ψ_rev, Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
  let L_k := graftLinks outer i inner
  let c_dst_k := fun a => equatorCenter ((n' + 2 - 1) + (m' + 2)) a
  let p_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).pole
  let lam_dst_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).lam
  let L_in := splitInputsMulti hm inner
  let P_i := chooseCompressionParams L_in (equatorCenter (n' + 2) i) hε_n
  have h1 := hO₁_eq k u (hO₁_sub k ⟨hu, u.property⟩)
  change Φ₁.final u =
    (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final
      ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm u) at h1
  obtain ⟨z, hzL, hzu⟩ := hu
  have hnz : ‖z‖ = 1 := by
    have h := norm_capCompressMap (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos z
    rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
  let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
  have hcap : (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final zS = u :=
    Subtype.ext ((capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos zS).trans hzu)
  have hΦ₁_u : Φ₁.final u =
      (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final zS := by
    simpa only [← hcap, Diffeomorph.symm_apply_apply] using h1
  cases hk : graftEquiv i (m' + 2) k with
  | inl j =>
    have hLk_eq : L_k k = outer j.val := by simp [L_k, graftLinks, hk]
    let c_s := C.c_tiny (C.e_out j)
    let c_d := equatorCenter (n' + 2) j.val
    let p := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).pole
    let lam_s := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).lam
    have hp_eq : p_k k = p := by dsimp only [p_k, p]; rw [hLk_eq]; rfl
    have hc_eq : C.c_mid_k k = c_s := by simp [SplitGraftCaps.c_mid_k, c_s, hk]
    have hlam_eq : C.lam_mid_k k = lam_s := by simp [SplitGraftCaps.lam_mid_k, lam_s, c_s, hk]
    have hΦ₁_cap : Φ₁.final u = (capCompressSphereDiffeotopy p c_s lam_s).final zS := by
      rw [hΦ₁_u, hp_eq, hc_eq, hlam_eq]
    have hu_mid_cone : (Φ₁.final u : E4) ∈
        (pushLink (outer j.val) p c_s
          (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).lam_pos).cone := by
      rw [hΦ₁_cap, capCompressSphereDiffeotopy_final p c_s
        (chooseCompressionParams _ _ _).lam_pos zS]
      exact ⟨z, hLk_eq ▸ hzL, rfl⟩
    have h3 := hO₃_eq j (Φ₁.final u) (hO₃_sub j ⟨hu_mid_cone, (Φ₁.final u).property⟩)
    change (Ψ_rev.final u : E4) ∈ _
    rw [hΨ_final, h3, hΦ₁_cap, Diffeomorph.symm_apply_apply]
    refine mem_iUnion.mpr ⟨j.val, ?_⟩
    rw [Function.update_of_ne j.property,
      capCompressSphereDiffeotopy_final p c_d (chooseCompressionParams _ _ _).lam_pos zS]
    exact ⟨z, hLk_eq ▸ hzL, rfl⟩
  | inr l =>
    have hLk_eq : L_k k = inner l := by simp [L_k, graftLinks, hk]
    have hΦ₁_in : (Φ₁.final u : E4) ∈ L_in.cone := by
      refine mem_iUnion.mpr ⟨l, ?_⟩
      rw [hΦ₁_u, capCompressSphereDiffeotopy_final (p_k k) (C.c_mid_k k) (C.lam_mid_pos k) zS]
      have hp_eq : p_k k = (chooseCompressionParams (inner l)
          (equatorCenter (m' + 2) l) hε_m).pole := by dsimp only [p_k]; rw [hLk_eq]; rfl
      have hc_eq : C.c_mid_k k = equatorCenter (m' + 2) l := by simp [SplitGraftCaps.c_mid_k, hk]
      have hlam_eq : C.lam_mid_k k = (chooseCompressionParams (inner l)
          (equatorCenter (m' + 2) l) hε_m).lam := by simp [SplitGraftCaps.lam_mid_k, hk]
      rw [hp_eq, hc_eq, hlam_eq]; exact ⟨z, hLk_eq ▸ hzL, rfl⟩
    have hΦ₂_in : (Φ₂.final (Φ₁.final u) : E4) ∈
        (compressLink L_in (equatorCenter (n' + 2) i) hε_n).cone := by
      rw [splitGraftStep2_final]
      exact ⟨(Φ₁.final u : E4), hΦ₁_in, rfl⟩
    have hnotK₃ : Φ₂.final (Φ₁.final u) ∉ K₃ := fun hK =>
      hK₃_U hK ⟨hΦ₂_in, (Φ₂.final (Φ₁.final u)).property⟩
    change (Ψ_rev.final u : E4) ∈ _
    rw [hΨ_final, Diffeotopy.final_apply, hΦ₃_fix 1 _ hnotK₃]
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [Function.update_self]; exact hΦ₂_in

private theorem splitGraftGeneral_rev_cone {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink} (C : SplitGraftCaps outer i inner)
    (Φ₁ Φ₃ : Diffeotopy (𝓡 3) ∞ Sphere) (K₃ : Set Sphere)
    (O₁ : Fin ((n' + 2 - 1) + (m' + 2)) → Set Sphere)
    (O₃ : {j : Fin (n' + 2) // j ≠ i} → Set Sphere)
    (hO₁_sub : ∀ k, Subtype.val ⁻¹'
      ((compressLink (graftLinks outer i inner k) (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
        (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone ∩ Sphere) ⊆ O₁ k)
    (hO₁_eq : ∀ k (u : Sphere), u ∈ O₁ k →
      let L_k := graftLinks outer i inner k
      let c_dst_k := equatorCenter ((n' + 2 - 1) + (m' + 2)) k
      let hε_nm := equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2))
      let p_k := (chooseCompressionParams L_k c_dst_k hε_nm).pole
      Φ₁.final u =
        (capCompressSphereDiffeotopy p_k (C.c_mid_k k) (C.lam_mid_k k)).final
          ((capCompressSphereDiffeotopy p_k c_dst_k
            (chooseCompressionParams L_k c_dst_k hε_nm).lam).final.symm u))
    (hK₃_U : ∀ ⦃u : Sphere⦄, u ∈ K₃ → (u : E4) ∉ Movie.linkSupport
      (compressLink (splitInputsMulti (by omega : 2 ≤ m' + 2) inner)
        (equatorCenter (n' + 2) i) (equatorRadius_pos (by omega : 2 ≤ n' + 2))))
    (hΦ₃_fix : ∀ (t : unitInterval) (u : Sphere), u ∉ K₃ → Φ₃ (t, u) = u)
    (hO₃_sub : ∀ j : {j : Fin (n' + 2) // j ≠ i}, Subtype.val ⁻¹'
      ((pushLink (outer j.val)
        (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).pole
        (C.c_tiny (C.e_out j))
        (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).lam_pos).cone ∩ Sphere) ⊆ O₃ j)
    (hO₃_eq : ∀ (j : {j : Fin (n' + 2) // j ≠ i}) (u : Sphere), u ∈ O₃ j →
      let c_s := C.c_tiny (C.e_out j)
      let c_d := equatorCenter (n' + 2) j.val
      let p := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).pole
      Φ₃.final ((splitGraftStep2 i inner).final u) =
        (capCompressSphereDiffeotopy p c_d
          (chooseCompressionParams (outer j.val) c_d
            (equatorRadius_pos (by omega : 2 ≤ n' + 2))).lam).final
          ((capCompressSphereDiffeotopy p c_s
            (chooseCompressionParams (outer j.val) c_s
              (C.hε_tiny (C.e_out j)).1).lam).final.symm u))
    (u : Sphere) :
    (((Φ₁.trans ((splitGraftStep2 i inner).trans Φ₃)).final u) : E4) ∈
      (splitInputs (Function.update outer i (splitInputs inner))).cone ↔
      (u : E4) ∈ (splitInputs (graftLinks outer i inner)).cone := by
  have hn : 2 ≤ n' + 2 := by omega
  have hm : 2 ≤ m' + 2 := by omega
  have hnm : 2 ≤ (n' + 2 - 1) + (m' + 2) := by omega
  let hε_n := equatorRadius_pos hn
  let hε_m := equatorRadius_pos hm
  let hε_nm := equatorRadius_pos hnm
  let Φ₂ := splitGraftStep2 i inner
  let Ψ_rev := Φ₁.trans (Φ₂.trans Φ₃)
  have hΨ_final : ∀ v : Sphere, Ψ_rev.final v = Φ₃.final (Φ₂.final (Φ₁.final v)) := fun v => by
    simp only [Ψ_rev, Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
  let L_k := graftLinks outer i inner
  let c_dst_k := fun a => equatorCenter ((n' + 2 - 1) + (m' + 2)) a
  let p_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).pole
  let lam_dst_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).lam
  let L_in := splitInputsMulti hm inner
  let P_i := chooseCompressionParams L_in (equatorCenter (n' + 2) i) hε_n
  constructor
  · intro hsrc
    obtain ⟨j, hj⟩ := mem_iUnion.mp hsrc
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      obtain ⟨y, hy_in, hy_eq⟩ := hj
      change capCompressMap P_i.pole (equatorCenter (n' + 2) j) P_i.lam y =
        (Ψ_rev.final u : E4) at hy_eq
      obtain ⟨l, hl⟩ := mem_iUnion.mp hy_in
      obtain ⟨z, hzL, hzy⟩ := hl
      have hny : ‖y‖ = 1 := by
        have h := norm_capCompressMap P_i.pole (equatorCenter (n' + 2) j) P_i.lam_pos y
        rw [hy_eq, norm_eq_of_mem_sphere] at h; exact h.symm
      have hnz : ‖z‖ = 1 := by
        have h := norm_capCompressMap
          (chooseCompressionParams (inner l) (equatorCenter (m' + 2) l) hε_m).pole
          (equatorCenter (m' + 2) l)
          (chooseCompressionParams (inner l) (equatorCenter (m' + 2) l) hε_m).lam_pos z
        rw [hzy, hny] at h; exact h.symm
      let k := (graftEquiv j (m' + 2)).symm (.inr l)
      have hk_eq : graftEquiv j (m' + 2) k = .inr l := Equiv.apply_symm_apply _ _
      have hLk_eq : L_k k = inner l := by simp [L_k, graftLinks, hk_eq]
      let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
      let v : Sphere := (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final zS
      have hv_mem : (v : E4) ∈ (compressLink (L_k k) (c_dst_k k) hε_nm).cone := by
        rw [capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
          (chooseCompressionParams _ _ _).lam_pos zS]
        exact ⟨z, hLk_eq.symm ▸ hzL, rfl⟩
      have hΨ_v : Ψ_rev.final v = Ψ_rev.final u := by
        have h1 := hO₁_eq k v (hO₁_sub k ⟨hv_mem, v.property⟩)
        change Φ₁.final v =
          (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final
            ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm v) at h1
        simp only [v, Diffeomorph.symm_apply_apply] at h1
        have hp_eq : p_k k = (chooseCompressionParams (inner l)
            (equatorCenter (m' + 2) l) hε_m).pole := by dsimp only [p_k]; rw [hLk_eq]; rfl
        have hc_eq : C.c_mid_k k = equatorCenter (m' + 2) l := by
          simp [SplitGraftCaps.c_mid_k, hk_eq]
        have hlam_eq : C.lam_mid_k k = (chooseCompressionParams (inner l)
            (equatorCenter (m' + 2) l) hε_m).lam := by simp [SplitGraftCaps.lam_mid_k, hk_eq]
        have hΦ₁_v : (Φ₁.final v : E4) = y := by
          rw [h1, capCompressSphereDiffeotopy_final (p_k k) (C.c_mid_k k) (C.lam_mid_pos k) zS,
            hp_eq, hc_eq, hlam_eq, hzy]
        have hΦ₂_v : (Φ₂.final (Φ₁.final v) : E4) = (Ψ_rev.final u : E4) := by
          rw [splitGraftStep2_final, hΦ₁_v, hy_eq]
        have hnotK₃ : Φ₂.final (Φ₁.final v) ∉ K₃ := fun hK =>
          hK₃_U hK ⟨by rw [hΦ₂_v]; exact ⟨y, hy_in, hy_eq⟩, (Φ₂.final (Φ₁.final v)).property⟩
        apply Subtype.ext
        rw [hΨ_final, Diffeotopy.final_apply, hΦ₃_fix 1 _ hnotK₃, hΦ₂_v]
      have hvu : v = u := Ψ_rev.final.injective hΨ_v
      exact mem_iUnion.mpr ⟨k, hvu ▸ hv_mem⟩
    · rw [Function.update_of_ne hji] at hj
      obtain ⟨z, hzL, hzu⟩ := hj
      have hnz : ‖z‖ = 1 := by
        have h := norm_capCompressMap
          (chooseCompressionParams (outer j) (equatorCenter (n' + 2) j) hε_n).pole
          (equatorCenter (n' + 2) j)
          (chooseCompressionParams (outer j) (equatorCenter (n' + 2) j) hε_n).lam_pos z
        rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
      let j' : {a : Fin (n' + 2) // a ≠ i} := ⟨j, hji⟩
      let k := (graftEquiv i (m' + 2)).symm (.inl j')
      have hk_eq : graftEquiv i (m' + 2) k = .inl j' := Equiv.apply_symm_apply _ _
      have hLk_eq : L_k k = outer j := by simp [L_k, graftLinks, hk_eq, j']
      let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
      let v : Sphere := (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final zS
      have hv_mem : (v : E4) ∈ (compressLink (L_k k) (c_dst_k k) hε_nm).cone := by
        rw [capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
          (chooseCompressionParams _ _ _).lam_pos zS]
        exact ⟨z, hLk_eq.symm ▸ hzL, rfl⟩
      have hΨ_v : Ψ_rev.final v = Ψ_rev.final u := by
        have h1 := hO₁_eq k v (hO₁_sub k ⟨hv_mem, v.property⟩)
        change Φ₁.final v =
          (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final
            ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm v) at h1
        simp only [v, Diffeomorph.symm_apply_apply] at h1
        let c_s := C.c_tiny (C.e_out j')
        let p := (chooseCompressionParams (outer j'.val) c_s (C.hε_tiny (C.e_out j')).1).pole
        let lam_s := (chooseCompressionParams (outer j'.val) c_s (C.hε_tiny (C.e_out j')).1).lam
        have hp_eq : p_k k = p := by dsimp only [p_k, p, j']; rw [hLk_eq]; rfl
        have hc_eq : C.c_mid_k k = c_s := by simp [SplitGraftCaps.c_mid_k, c_s, hk_eq]
        have hlam_eq : C.lam_mid_k k = lam_s := by
          simp [SplitGraftCaps.lam_mid_k, lam_s, c_s, hk_eq]
        have hΦ₁_v : Φ₁.final v = (capCompressSphereDiffeotopy p c_s lam_s).final zS := by
          rw [h1, hp_eq, hc_eq, hlam_eq]
        have hmid_mem : (Φ₁.final v : E4) ∈
            (pushLink (outer j'.val) p c_s
              (chooseCompressionParams (outer j'.val) c_s
                (C.hε_tiny (C.e_out j')).1).lam_pos).cone := by
          rw [hΦ₁_v, capCompressSphereDiffeotopy_final p c_s
            (chooseCompressionParams _ _ _).lam_pos zS]
          exact ⟨z, hzL, rfl⟩
        have h3 := hO₃_eq j' (Φ₁.final v) (hO₃_sub j' ⟨hmid_mem, (Φ₁.final v).property⟩)
        apply Subtype.ext
        rw [hΨ_final, h3, hΦ₁_v, Diffeomorph.symm_apply_apply,
          capCompressSphereDiffeotopy_final p (equatorCenter (n' + 2) j'.val)
            (chooseCompressionParams _ _ _).lam_pos zS]
        have hp_d : p = (chooseCompressionParams (outer j) (equatorCenter (n' + 2) j) hε_n).pole :=
          rfl
        rw [hp_d]; exact hzu
      have hvu : v = u := Ψ_rev.final.injective hΨ_v
      exact mem_iUnion.mpr ⟨k, hvu ▸ hv_mem⟩
  · intro hdst
    obtain ⟨k, hk⟩ := mem_iUnion.mp hdst
    exact splitGraftGeneral_rev_fwd C Φ₁ Φ₃ K₃ O₁ O₃ hO₁_sub hO₁_eq hK₃_U hΦ₃_fix hO₃_sub hO₃_eq
      k u hk

private theorem splitGraftGeneral_rev_f_inl {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink} (C : SplitGraftCaps outer i inner)
    (Φ₁ Φ₃ : Diffeotopy (𝓡 3) ∞ Sphere)
    (O₁ : Fin ((n' + 2 - 1) + (m' + 2)) → Set Sphere)
    (O₃ : {j : Fin (n' + 2) // j ≠ i} → Set Sphere)
    (hO₁_open : ∀ k, IsOpen (O₁ k))
    (hO₁_sub : ∀ k, Subtype.val ⁻¹'
      ((compressLink (graftLinks outer i inner k) (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
        (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone ∩ Sphere) ⊆ O₁ k)
    (hO₁_cone : ∀ k, ∀ ⦃u : Sphere⦄, u ∈ O₁ k →
      (u : E4) ∈ openCone (equatorCenter ((n' + 2 - 1) + (m' + 2)) k : E4)
        (equatorAlpha ((n' + 2 - 1) + (m' + 2))))
    (hO₁_eq : ∀ k (u : Sphere), u ∈ O₁ k →
      let L_k := graftLinks outer i inner k
      let c_dst_k := equatorCenter ((n' + 2 - 1) + (m' + 2)) k
      let hε_nm := equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2))
      let p_k := (chooseCompressionParams L_k c_dst_k hε_nm).pole
      Φ₁.final u =
        (capCompressSphereDiffeotopy p_k (C.c_mid_k k) (C.lam_mid_k k)).final
          ((capCompressSphereDiffeotopy p_k c_dst_k
            (chooseCompressionParams L_k c_dst_k hε_nm).lam).final.symm u))
    (hO₃_open : ∀ j, IsOpen (O₃ j))
    (hO₃_sub : ∀ j : {j : Fin (n' + 2) // j ≠ i}, Subtype.val ⁻¹'
      ((pushLink (outer j.val)
        (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).pole
        (C.c_tiny (C.e_out j))
        (chooseCompressionParams (outer j.val) (C.c_tiny (C.e_out j))
          (C.hε_tiny (C.e_out j)).1).lam_pos).cone ∩ Sphere) ⊆ O₃ j)
    (hO₃_eq : ∀ (j : {j : Fin (n' + 2) // j ≠ i}) (u : Sphere), u ∈ O₃ j →
      let c_s := C.c_tiny (C.e_out j)
      let c_d := equatorCenter (n' + 2) j.val
      let p := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).pole
      Φ₃.final ((splitGraftStep2 i inner).final u) =
        (capCompressSphereDiffeotopy p c_d
          (chooseCompressionParams (outer j.val) c_d
            (equatorRadius_pos (by omega : 2 ≤ n' + 2))).lam).final
          ((capCompressSphereDiffeotopy p c_s
            (chooseCompressionParams (outer j.val) c_s
              (C.hε_tiny (C.e_out j)).1).lam).final.symm u))
    (u : Sphere) (k : Fin ((n' + 2 - 1) + (m' + 2))) (j : {j : Fin (n' + 2) // j ≠ i})
    (hk : (u : E4) ∈ (compressLink (graftLinks outer i inner k)
      (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
      (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone)
    (hk_eq : graftEquiv i (m' + 2) k = .inl j) :
    ∀ᶠ v in 𝓝 u,
      (splitInputs (Function.update outer i (splitInputs inner))).f
        (((Φ₁.trans ((splitGraftStep2 i inner).trans Φ₃)).final v) : E4) =
      (splitInputs (graftLinks outer i inner)).f (v : E4) := by
  have hn : 2 ≤ n' + 2 := by omega
  have hnm : 2 ≤ (n' + 2 - 1) + (m' + 2) := by omega
  let hε_n := equatorRadius_pos hn
  let hε_nm := equatorRadius_pos hnm
  have hmin_n : min (equatorRadius (n' + 2)) 1 = equatorRadius (n' + 2) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  let Φ₂ := splitGraftStep2 i inner
  let Ψ_rev := Φ₁.trans (Φ₂.trans Φ₃)
  have hΨ_final : ∀ v : Sphere, Ψ_rev.final v = Φ₃.final (Φ₂.final (Φ₁.final v)) := fun v => by
    simp only [Ψ_rev, Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
  let L_k := graftLinks outer i inner
  let c_dst_k := fun a => equatorCenter ((n' + 2 - 1) + (m' + 2)) a
  let p_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).pole
  let lam_dst_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).lam
  let c_s := C.c_tiny (C.e_out j)
  let c_d := equatorCenter (n' + 2) j.val
  let p := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).pole
  let lam_s := (chooseCompressionParams (outer j.val) c_s (C.hε_tiny (C.e_out j)).1).lam
  let lam_d := (chooseCompressionParams (outer j.val) c_d hε_n).lam
  have hLk_eq : L_k k = outer j.val := by simp [L_k, graftLinks, hk_eq]
  have hp_eq : p_k k = p := by dsimp only [p_k, p]; rw [hLk_eq]; rfl
  have hc_eq : C.c_mid_k k = c_s := by simp [SplitGraftCaps.c_mid_k, c_s, hk_eq]
  have hlam_eq : C.lam_mid_k k = lam_s := by simp [SplitGraftCaps.lam_mid_k, lam_s, c_s, hk_eq]
  have huO₁ : u ∈ O₁ k := hO₁_sub k ⟨hk, u.property⟩
  obtain ⟨z, hzL, hzu⟩ := hk
  have hnz : ‖z‖ = 1 := by
    have h := norm_capCompressMap (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos z
    rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
  let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
  have hcap : (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final zS = u :=
    Subtype.ext ((capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos zS).trans hzu)
  have hΦ₁_u : Φ₁.final u = (capCompressSphereDiffeotopy p c_s lam_s).final zS := by
    have h1 := hO₁_eq k u huO₁
    change Φ₁.final u =
      (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final
        ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm u) at h1
    simpa only [← hcap, Diffeomorph.symm_apply_apply, hp_eq, hc_eq, hlam_eq] using h1
  have hu_mid : Φ₁.final u ∈ O₃ j := by
    have hval : (Φ₁.final u : E4) = capCompressMap p c_s lam_s z := by
      rw [hΦ₁_u, capCompressSphereDiffeotopy_final p c_s (chooseCompressionParams _ _ _).lam_pos zS]
    exact hO₃_sub j ⟨⟨z, hLk_eq ▸ hzL, hval.symm⟩, (Φ₁.final u).property⟩
  have hu_src_cone : (Ψ_rev.final u : E4) ∈ openCone (c_d : E4) (equatorAlpha (n' + 2)) := by
    rw [hΨ_final, hO₃_eq j (Φ₁.final u) hu_mid, hΦ₁_u, Diffeomorph.symm_apply_apply,
      capCompressSphereDiffeotopy_final p c_d (chooseCompressionParams _ _ _).lam_pos zS]
    have hp_d : p = (chooseCompressionParams (outer j.val) c_d hε_n).pole := rfl
    rw [hp_d]
    simpa only [equatorAlpha, hmin_n] using
      compressLink_cone_subset_openCone (outer j.val) c_d hε_n ⟨z, hLk_eq ▸ hzL, rfl⟩
  let N : Set Sphere := O₁ k ∩ (Φ₁.final ⁻¹' O₃ j) ∩
    (Ψ_rev.final ⁻¹' {v : Sphere | (v : E4) ∈ openCone (c_d : E4) (equatorAlpha (n' + 2))})
  have hN_open : IsOpen N :=
    ((hO₁_open k).inter ((hO₃_open j).preimage Φ₁.final.continuous)).inter
      (((isOpen_openCone _ _).preimage continuous_subtypeVal).preimage Ψ_rev.final.continuous)
  refine eventually_of_mem (hN_open.mem_nhds ⟨⟨huO₁, hu_mid⟩, hu_src_cone⟩)
    fun v ⟨⟨hv1, hv3⟩, hv_cone⟩ => ?_
  have hv_dst_cone := hO₁_cone k hv1
  let zS' := (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm v
  have hv_z : (v : E4) = capCompressMap (p_k k) (c_dst_k k) (lam_dst_k k) (zS' : E4) :=
    (congrArg Subtype.val ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k)
      (lam_dst_k k)).final.apply_symm_apply v)).symm.trans
      (capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
        (chooseCompressionParams _ _ _).lam_pos zS')
  have hΦ₁_v : Φ₁.final v = (capCompressSphereDiffeotopy p c_s lam_s).final zS' := by
    have h1 := hO₁_eq k v hv1
    change Φ₁.final v =
      (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final zS' at h1
    rw [h1, hp_eq, hc_eq, hlam_eq]
  have hΨ_v : (Ψ_rev.final v : E4) = capCompressMap p c_d lam_d (zS' : E4) := by
    rw [hΨ_final, hO₃_eq j (Φ₁.final v) hv3, hΦ₁_v, Diffeomorph.symm_apply_apply,
      capCompressSphereDiffeotopy_final p c_d (chooseCompressionParams _ _ _).lam_pos zS']
  change equatorPiecewise (fun a =>
      (compressLink (Function.update outer i (splitInputsMulti (by omega : 2 ≤ m' + 2) inner) a)
        (equatorCenter (n' + 2) a) hε_n).f) (Ψ_rev.final v : E4) =
    equatorPiecewise (fun a => (compressLink (L_k a) (c_dst_k a) hε_nm).f) (v : E4)
  rw [equatorPiecewise_of_mem hn _ j.val hv_cone,
    equatorPiecewise_of_mem hnm _ k hv_dst_cone, Function.update_of_ne j.property, hΨ_v, hv_z]
  change (outer j.val).f (capCompressInv p c_d lam_d (capCompressMap p c_d lam_d (zS' : E4))) =
    (L_k k).f (capCompressInv (p_k k) (c_dst_k k) (lam_dst_k k)
      (capCompressMap (p_k k) (c_dst_k k) (lam_dst_k k) (zS' : E4)))
  rw [capCompressInv_capCompressMap p c_d (chooseCompressionParams _ _ _).lam_pos,
    capCompressInv_capCompressMap (p_k k) (c_dst_k k) (chooseCompressionParams _ _ _).lam_pos,
    hLk_eq]

private theorem splitGraftGeneral_rev_f_inr {n' m' : ℕ} {outer : Fin (n' + 2) → FramedLink}
    {i : Fin (n' + 2)} {inner : Fin (m' + 2) → FramedLink} (C : SplitGraftCaps outer i inner)
    (Φ₁ Φ₃ : Diffeotopy (𝓡 3) ∞ Sphere) (K₃ : Set Sphere)
    (O₁ : Fin ((n' + 2 - 1) + (m' + 2)) → Set Sphere)
    (hO₁_open : ∀ k, IsOpen (O₁ k))
    (hO₁_sub : ∀ k, Subtype.val ⁻¹'
      ((compressLink (graftLinks outer i inner k) (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
        (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone ∩ Sphere) ⊆ O₁ k)
    (hO₁_cone : ∀ k, ∀ ⦃u : Sphere⦄, u ∈ O₁ k →
      (u : E4) ∈ openCone (equatorCenter ((n' + 2 - 1) + (m' + 2)) k : E4)
        (equatorAlpha ((n' + 2 - 1) + (m' + 2))))
    (hO₁_eq : ∀ k (u : Sphere), u ∈ O₁ k →
      let L_k := graftLinks outer i inner k
      let c_dst_k := equatorCenter ((n' + 2 - 1) + (m' + 2)) k
      let hε_nm := equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2))
      let p_k := (chooseCompressionParams L_k c_dst_k hε_nm).pole
      Φ₁.final u =
        (capCompressSphereDiffeotopy p_k (C.c_mid_k k) (C.lam_mid_k k)).final
          ((capCompressSphereDiffeotopy p_k c_dst_k
            (chooseCompressionParams L_k c_dst_k hε_nm).lam).final.symm u))
    (hK₃_comp : IsCompact K₃)
    (hK₃_U : ∀ ⦃u : Sphere⦄, u ∈ K₃ → (u : E4) ∉ Movie.linkSupport
      (compressLink (splitInputsMulti (by omega : 2 ≤ m' + 2) inner)
        (equatorCenter (n' + 2) i) (equatorRadius_pos (by omega : 2 ≤ n' + 2))))
    (hΦ₃_fix : ∀ (t : unitInterval) (u : Sphere), u ∉ K₃ → Φ₃ (t, u) = u)
    (u : Sphere) (k : Fin ((n' + 2 - 1) + (m' + 2))) (l : Fin (m' + 2))
    (hk : (u : E4) ∈ (compressLink (graftLinks outer i inner k)
      (equatorCenter ((n' + 2 - 1) + (m' + 2)) k)
      (equatorRadius_pos (by omega : 2 ≤ (n' + 2 - 1) + (m' + 2)))).cone)
    (hk_eq : graftEquiv i (m' + 2) k = .inr l) :
    ∀ᶠ v in 𝓝 u,
      (splitInputs (Function.update outer i (splitInputs inner))).f
        (((Φ₁.trans ((splitGraftStep2 i inner).trans Φ₃)).final v) : E4) =
      (splitInputs (graftLinks outer i inner)).f (v : E4) := by
  have hn : 2 ≤ n' + 2 := by omega
  have hm : 2 ≤ m' + 2 := by omega
  have hnm : 2 ≤ (n' + 2 - 1) + (m' + 2) := by omega
  let hε_n := equatorRadius_pos hn
  let hε_m := equatorRadius_pos hm
  let hε_nm := equatorRadius_pos hnm
  have hmin_n : min (equatorRadius (n' + 2)) 1 = equatorRadius (n' + 2) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  have hmin_m : min (equatorRadius (m' + 2)) 1 = equatorRadius (m' + 2) :=
    min_eq_left ((equatorRadius_le_half _).trans (by norm_num))
  let Φ₂ := splitGraftStep2 i inner
  let Ψ_rev := Φ₁.trans (Φ₂.trans Φ₃)
  have hΨ_final : ∀ v : Sphere, Ψ_rev.final v = Φ₃.final (Φ₂.final (Φ₁.final v)) := fun v => by
    simp only [Ψ_rev, Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
  let L_k := graftLinks outer i inner
  let c_dst_k := fun a => equatorCenter ((n' + 2 - 1) + (m' + 2)) a
  let p_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).pole
  let lam_dst_k := fun a => (chooseCompressionParams (L_k a) (c_dst_k a) hε_nm).lam
  let L_in := splitInputsMulti hm inner
  let P_i := chooseCompressionParams L_in (equatorCenter (n' + 2) i) hε_n
  let P_l := chooseCompressionParams (inner l) (equatorCenter (m' + 2) l) hε_m
  have hΦ₂_final : ∀ w : Sphere,
      (Φ₂.final w : E4) = capCompressMap P_i.pole (equatorCenter (n' + 2) i) P_i.lam (w : E4) :=
    fun w => splitGraftStep2_final i inner w
  have hLk_eq : L_k k = inner l := by simp [L_k, graftLinks, hk_eq]
  have hp_eq : p_k k = P_l.pole := by dsimp only [p_k, P_l]; rw [hLk_eq]; rfl
  have hc_eq : C.c_mid_k k = equatorCenter (m' + 2) l := by simp [SplitGraftCaps.c_mid_k, hk_eq]
  have hlam_eq : C.lam_mid_k k = P_l.lam := by simp [SplitGraftCaps.lam_mid_k, P_l, hk_eq]
  have huO₁ : u ∈ O₁ k := hO₁_sub k ⟨hk, u.property⟩
  obtain ⟨z, hzL, hzu⟩ := hk
  have hnz : ‖z‖ = 1 := by
    have h := norm_capCompressMap (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos z
    rw [hzu, norm_eq_of_mem_sphere] at h; exact h.symm
  let zS : Sphere := ⟨z, mem_sphere_zero_iff_norm.mpr hnz⟩
  have hcap : (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final zS = u :=
    Subtype.ext ((capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos zS).trans hzu)
  have hΦ₁_u_val : (Φ₁.final u : E4) =
      capCompressMap P_l.pole (equatorCenter (m' + 2) l) P_l.lam z := by
    have h1 := hO₁_eq k u huO₁
    change Φ₁.final u =
      (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final
        ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm u) at h1
    rw [show Φ₁.final u =
        (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final zS by
      simpa only [← hcap, Diffeomorph.symm_apply_apply] using h1,
      capCompressSphereDiffeotopy_final (p_k k) (C.c_mid_k k) (C.lam_mid_pos k) zS,
      hp_eq, hc_eq, hlam_eq]
  have hu_mid_cone : (Φ₁.final u : E4) ∈
      openCone (equatorCenter (m' + 2) l : E4) (equatorAlpha (m' + 2)) := by
    rw [hΦ₁_u_val]
    simpa only [equatorAlpha, hmin_m] using
      compressLink_cone_subset_openCone (inner l) (equatorCenter (m' + 2) l) hε_m
        ⟨z, hLk_eq ▸ hzL, rfl⟩
  have hu_in_comp : (Φ₂.final (Φ₁.final u) : E4) ∈
      (compressLink L_in (equatorCenter (n' + 2) i) hε_n).cone := by
    have hΦ₁_in : (Φ₁.final u : E4) ∈ L_in.cone :=
      mem_iUnion.mpr ⟨l, by rw [hΦ₁_u_val]; exact ⟨z, hLk_eq ▸ hzL, rfl⟩⟩
    rw [hΦ₂_final]
    exact ⟨(Φ₁.final u : E4), hΦ₁_in, rfl⟩
  have hu_notK₃ : Φ₂.final (Φ₁.final u) ∉ K₃ := fun hK =>
    hK₃_U hK ⟨hu_in_comp, (Φ₂.final (Φ₁.final u)).property⟩
  have hu_src_cone : (Φ₂.final (Φ₁.final u) : E4) ∈
      openCone (equatorCenter (n' + 2) i : E4) (equatorAlpha (n' + 2)) := by
    simpa only [equatorAlpha, hmin_n] using
      compressLink_cone_subset_openCone L_in (equatorCenter (n' + 2) i) hε_n hu_in_comp
  let N : Set Sphere := O₁ k ∩
    (Φ₁.final ⁻¹' {v : Sphere | (v : E4) ∈
      openCone (equatorCenter (m' + 2) l : E4) (equatorAlpha (m' + 2))}) ∩
    ((Φ₂.final ∘ Φ₁.final) ⁻¹' (K₃ᶜ ∩
      {v : Sphere | (v : E4) ∈
        openCone (equatorCenter (n' + 2) i : E4) (equatorAlpha (n' + 2))}))
  have hN_open : IsOpen N :=
    ((hO₁_open k).inter (((isOpen_openCone _ _).preimage continuous_subtypeVal).preimage
      Φ₁.final.continuous)).inter
      ((hK₃_comp.isClosed.isOpen_compl.inter
        ((isOpen_openCone _ _).preimage continuous_subtypeVal)).preimage
        (Φ₂.final.continuous.comp Φ₁.final.continuous))
  refine eventually_of_mem (hN_open.mem_nhds ⟨⟨huO₁, hu_mid_cone⟩, hu_notK₃, hu_src_cone⟩)
    fun v ⟨⟨hv1, hv_mid⟩, hv_notK₃, hv_src⟩ => ?_
  have hv_dst_cone := hO₁_cone k hv1
  have hΨ_v : Ψ_rev.final v = Φ₂.final (Φ₁.final v) := by
    rw [hΨ_final, Diffeotopy.final_apply]; exact hΦ₃_fix 1 (Φ₂.final (Φ₁.final v)) hv_notK₃
  let zS' := (capCompressSphereDiffeotopy (p_k k) (c_dst_k k) (lam_dst_k k)).final.symm v
  have hv_z : (v : E4) = capCompressMap (p_k k) (c_dst_k k) (lam_dst_k k) (zS' : E4) :=
    (congrArg Subtype.val ((capCompressSphereDiffeotopy (p_k k) (c_dst_k k)
      (lam_dst_k k)).final.apply_symm_apply v)).symm.trans
      (capCompressSphereDiffeotopy_final (p_k k) (c_dst_k k)
        (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos zS')
  have hΦ₁_v : (Φ₁.final v : E4) =
      capCompressMap P_l.pole (equatorCenter (m' + 2) l) P_l.lam (zS' : E4) := by
    have h1 := hO₁_eq k v hv1
    change Φ₁.final v =
      (capCompressSphereDiffeotopy (p_k k) (C.c_mid_k k) (C.lam_mid_k k)).final zS' at h1
    rw [h1, capCompressSphereDiffeotopy_final (p_k k) (C.c_mid_k k)
      (C.lam_mid_pos k) zS', hp_eq, hc_eq, hlam_eq]
  change equatorPiecewise (fun a => (compressLink (Function.update outer i L_in a)
      (equatorCenter (n' + 2) a) hε_n).f) (Ψ_rev.final v : E4) =
    equatorPiecewise (fun a => (compressLink (L_k a) (c_dst_k a) hε_nm).f) (v : E4)
  have hv_src' : (Φ₂.final (Φ₁.final v) : E4) ∈
      openCone (equatorCenter (n' + 2) i : E4) (equatorAlpha (n' + 2)) := hv_src
  rw [hΨ_v, equatorPiecewise_of_mem hn _ i hv_src',
    equatorPiecewise_of_mem hnm _ k hv_dst_cone, Function.update_self, hΦ₂_final]
  change L_in.f (capCompressInv P_i.pole (equatorCenter (n' + 2) i) P_i.lam
      (capCompressMap P_i.pole (equatorCenter (n' + 2) i) P_i.lam (Φ₁.final v : E4))) =
    (L_k k).f (capCompressInv (p_k k) (c_dst_k k) (lam_dst_k k) (v : E4))
  rw [capCompressInv_capCompressMap P_i.pole (equatorCenter (n' + 2) i) P_i.lam_pos, hv_z,
    capCompressInv_capCompressMap (p_k k) (c_dst_k k)
      (chooseCompressionParams (L_k k) (c_dst_k k) hε_nm).lam_pos]
  change equatorPiecewise (fun a => (compressLink (inner a)
      (equatorCenter (m' + 2) a) hε_m).f) (Φ₁.final v : E4) = (L_k k).f (zS' : E4)
  rw [equatorPiecewise_of_mem hm _ l hv_mid, hΦ₁_v]
  change (inner l).f (capCompressInv P_l.pole (equatorCenter (m' + 2) l) P_l.lam
      (capCompressMap P_l.pole (equatorCenter (m' + 2) l) P_l.lam (zS' : E4))) =
    (L_k k).f (zS' : E4)
  rw [capCompressInv_capCompressMap P_l.pole (equatorCenter (m' + 2) l) P_l.lam_pos, hLk_eq]

private theorem exists_splitGraftSphereDiffeotopy_general {n' m' : ℕ}
    (outer : Fin (n' + 2) → FramedLink) (i : Fin (n' + 2)) (inner : Fin (m' + 2) → FramedLink) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ Sphere,
      (∀ u : Sphere, (Φ.final u : E4) ∈ (splitInputs (graftLinks outer i inner)).cone ↔
        (u : E4) ∈ (splitInputs (Function.update outer i (splitInputs inner))).cone) ∧
      (∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹'
        ((splitInputs (Function.update outer i (splitInputs inner))).cone ∩ Sphere) : Set Sphere),
        (splitInputs (graftLinks outer i inner)).f (Φ.final u : E4) =
          (splitInputs (Function.update outer i (splitInputs inner))).f (u : E4)) := by
  let L_src := splitInputs (Function.update outer i (splitInputs inner))
  let L_dst := splitInputs (graftLinks outer i inner)
  have hm : 2 ≤ m' + 2 := by omega
  let e_out : {j : Fin (n' + 2) // j ≠ i} ≃ Fin (n' + 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
  obtain ⟨c_tiny, ε_tiny, hε_tiny, htiny_disj, htiny_avoid⟩ :=
    exists_disjoint_caps_avoiding_equator (n' + 1) hm
  let C : SplitGraftCaps outer i inner :=
    ⟨e_out, c_tiny, ε_tiny, hε_tiny, htiny_disj, htiny_avoid⟩
  obtain ⟨Φ₁, O₁, hO₁_open, hO₁_sub, hO₁_cone, hO₁_eq⟩ := exists_splitGraft_step1 C
  obtain ⟨Φ₃, K₃, O₃, hK₃_comp, hK₃_U, hΦ₃_fix, hO₃_open, hO₃_sub, hO₃_eq⟩ :=
    exists_splitGraft_step3 C
  let Ψ_rev : Diffeotopy (𝓡 3) ∞ Sphere := Φ₁.trans ((splitGraftStep2 i inner).trans Φ₃)
  have hrev_cone : ∀ u : Sphere, (Ψ_rev.final u : E4) ∈ L_src.cone ↔ (u : E4) ∈ L_dst.cone :=
    fun u => splitGraftGeneral_rev_cone C Φ₁ Φ₃ K₃ O₁ O₃ hO₁_sub hO₁_eq hK₃_U hΦ₃_fix hO₃_sub
      hO₃_eq u
  have hrev_f : ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹' (L_dst.cone ∩ Sphere) : Set Sphere),
      L_src.f (Ψ_rev.final u : E4) = L_dst.f (u : E4) := by
    rw [eventually_nhdsSet_iff_forall]
    intro u hu
    obtain ⟨k, hk⟩ := mem_iUnion.mp hu.1
    cases hk_eq : graftEquiv i (m' + 2) k with
    | inl j =>
      exact splitGraftGeneral_rev_f_inl C Φ₁ Φ₃ O₁ O₃ hO₁_open hO₁_sub hO₁_cone hO₁_eq
        hO₃_open hO₃_sub hO₃_eq u k j hk hk_eq
    | inr l =>
      exact splitGraftGeneral_rev_f_inr C Φ₁ Φ₃ K₃ O₁ hO₁_open hO₁_sub hO₁_cone hO₁_eq
        hK₃_comp hK₃_U hΦ₃_fix u k l hk hk_eq
  refine ⟨Ψ_rev.symm, fun u => ?_, ?_⟩
  · have h1 := hrev_cone (Ψ_rev.symm.final u)
    rw [Diffeotopy.final_symm, Ψ_rev.final.apply_symm_apply] at h1
    rw [Diffeotopy.final_symm]
    exact h1.symm
  · rw [eventually_nhdsSet_iff_forall]
    intro u hu
    have hu_dst : Ψ_rev.final.symm u ∈ (Subtype.val ⁻¹' (L_dst.cone ∩ Sphere) : Set Sphere) :=
      ⟨(hrev_cone (Ψ_rev.final.symm u)).mp (by rw [Ψ_rev.final.apply_symm_apply]; exact hu.1),
        (Ψ_rev.final.symm u).property⟩
    have hpull := Ψ_rev.final.symm.continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp hrev_f (Ψ_rev.final.symm u) hu_dst)
    filter_upwards [hpull] with v hv
    rw [Diffeotopy.final_symm]
    rw [Ψ_rev.final.apply_symm_apply] at hv
    exact hv.symm

/-- Existence of a smooth diffeotopy of `S³` carrying the nested split link
`splitInputs (Function.update outer i (splitInputs inner))` to the flattened split link
`splitInputs (graftLinks outer i inner)` for all `n m : ℕ`, `outer`, `i`, and `inner`
(MWW l.1070–1095; F l.207–210, 1294–1302). -/
theorem exists_splitGraftSphereDiffeotopy {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ Sphere,
      (∀ u : Sphere, (Φ.final u : E4) ∈ (splitInputs (graftLinks outer i inner)).cone ↔
        (u : E4) ∈ (splitInputs (Function.update outer i (splitInputs inner))).cone) ∧
      (∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹'
        ((splitInputs (Function.update outer i (splitInputs inner))).cone ∩ Sphere) : Set Sphere),
        (splitInputs (graftLinks outer i inner)).f (Φ.final u : E4) =
          (splitInputs (Function.update outer i (splitInputs inner))).f (u : E4)) := by
  match n with
  | 0 => exact i.elim0
  | 1 =>
    let L_src := splitInputs (Function.update outer i (splitInputs inner))
    let L_dst := splitInputs (graftLinks outer i inner)
    have hEq : L_src = L_dst := by
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      change splitInputs inner = splitInputs (graftLinks outer 0 inner)
      refine splitInputs_congr (Nat.zero_add m).symm inner (graftLinks outer 0 inner) fun k => ?_
      change inner k = (graftEquiv (0 : Fin 1) m (Fin.cast (Nat.zero_add m).symm k)).elim _ inner
      have hk : graftEquiv (0 : Fin 1) m (Fin.cast (Nat.zero_add m).symm k) = .inr k := by
        simp [graftEquiv]
      rw [hk]; rfl
    refine ⟨Diffeotopy.refl (𝓡 3) ∞ Sphere, fun u => by
        change ((Diffeotopy.refl (𝓡 3) ∞ Sphere).final u : E4) ∈ L_dst.cone ↔ (u : E4) ∈ L_src.cone
        rw [Diffeotopy.final_apply, Diffeotopy.refl_apply, ← hEq],
      Eventually.of_forall fun u => by
        change L_dst.f ((Diffeotopy.refl (𝓡 3) ∞ Sphere).final u : E4) = L_src.f (u : E4)
        rw [Diffeotopy.final_apply, Diffeotopy.refl_apply, ← hEq]⟩
  | n' + 2 =>
    match m with
    | 1 =>
      let L_src := splitInputs (Function.update outer i (splitInputs inner))
      let L_dst := splitInputs (graftLinks outer i inner)
      have hEq : L_src = L_dst := by
        refine splitInputs_congr (by omega : n' + 2 = (n' + 2 - 1) + 1)
          (Function.update outer i (splitInputs inner)) (graftLinks outer i inner) fun k => ?_
        change Function.update outer i (inner 0) k =
          (graftEquiv i 1 (Fin.cast (by omega) k)).elim (fun j => outer j.val) inner
        by_cases hlt : k.val < i.val
        · have hne : k ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          rw [Function.update_of_ne hne]
          have hge : graftEquiv i 1 (Fin.cast (by omega) k) = .inl ⟨k, hne⟩ := by
            simp only [graftEquiv, Equiv.coe_fn_mk, Fin.val_cast, hlt, ↓reduceDIte]
          rw [hge]; rfl
        · by_cases heq : k = i
          · subst heq; rw [Function.update_self]
            have hge : graftEquiv k 1 (Fin.cast (by omega) k) = .inr 0 := by
              have h1 : ¬ (k.val < k.val) := lt_irrefl _
              have h2 : k.val < k.val + 1 := Nat.lt_succ_self _
              simp only [graftEquiv, Equiv.coe_fn_mk, Fin.val_cast, h1, h2, ↓reduceDIte,
                Nat.sub_self]; rfl
            rw [hge]; rfl
          · rw [Function.update_of_ne heq]
            have hge : graftEquiv i 1 (Fin.cast (by omega) k) = .inl ⟨k, heq⟩ := by
              have h1 : ¬ (k.val < i.val) := hlt
              have h2 : ¬ (k.val < i.val + 1) := by
                have : k.val ≠ i.val := fun h => heq (Fin.ext h); omega
              simp only [graftEquiv, Equiv.coe_fn_mk, Fin.val_cast, h1, h2, ↓reduceDIte]
              congr 1; apply Subtype.ext; apply Fin.ext; change k.val - 1 + 1 = k.val; omega
            rw [hge]; rfl
      refine ⟨Diffeotopy.refl (𝓡 3) ∞ Sphere, fun u => by
          change ((Diffeotopy.refl (𝓡 3) ∞ Sphere).final u : E4) ∈ L_dst.cone ↔
            (u : E4) ∈ L_src.cone
          rw [Diffeotopy.final_apply, Diffeotopy.refl_apply, ← hEq],
        Eventually.of_forall fun u => by
          change L_dst.f ((Diffeotopy.refl (𝓡 3) ∞ Sphere).final u : E4) = L_src.f (u : E4)
          rw [Diffeotopy.final_apply, Diffeotopy.refl_apply, ← hEq]⟩
    | 0 =>
      match n' with
      | 0 => exact exists_splitGraftSphereDiffeotopy_two_zero outer i inner
      | _ + 1 => exact exists_splitGraftSphereDiffeotopy_ge3_zero outer i inner
    | _ + 2 => exact exists_splitGraftSphereDiffeotopy_general outer i inner

/-- Smooth diffeotopy of `S³` carrying the nested split link
`splitInputs (Function.update outer i (splitInputs inner))` to the flattened split link
`splitInputs (graftLinks outer i inner)` (MWW l.1070–1095; F l.207–210, 1294–1302). -/
def splitGraftSphereDiffeotopy {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) : Diffeotopy (𝓡 3) ∞ Sphere :=
  (exists_splitGraftSphereDiffeotopy outer i inner).choose

theorem splitGraftSphereDiffeotopy_cone {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) (u : Sphere) :
    ((splitGraftSphereDiffeotopy outer i inner).final u : E4) ∈
        (splitInputs (graftLinks outer i inner)).cone ↔
      (u : E4) ∈ (splitInputs (Function.update outer i (splitInputs inner))).cone :=
  (exists_splitGraftSphereDiffeotopy outer i inner).choose_spec.1 u

theorem splitGraftSphereDiffeotopy_f {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    ∀ᶠ u in 𝓝ˢ (Subtype.val ⁻¹'
      ((splitInputs (Function.update outer i (splitInputs inner))).cone ∩ Sphere) : Set Sphere),
      (splitInputs (graftLinks outer i inner)).f
        ((splitGraftSphereDiffeotopy outer i inner).final u : E4) =
      (splitInputs (Function.update outer i (splitInputs inner))).f (u : E4) :=
  (exists_splitGraftSphereDiffeotopy outer i inner).choose_spec.2

/-- Explicit spherical cobordism carrying the nested split link
`splitInputs (Function.update outer i (splitInputs inner))` to the flattened split link
`splitInputs (graftLinks outer i inner)` (MWW l.1070–1095; F l.207–210, 1294–1302). -/
def splitGraftCobordism {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    Movie.SphericalCobordism
      (splitInputs (Function.update outer i (splitInputs inner)))
      (splitInputs (graftLinks outer i inner)) :=
  cobordismOfSphereDiffeotopy (splitGraftSphereDiffeotopy outer i inner)
    (splitGraftSphereDiffeotopy_cone outer i inner)
    (splitGraftSphereDiffeotopy_f outer i inner)
    (r₁ := 15 / 16) (r₂ := 31 / 32) (rcut := 63 / 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GraftingCobordism

end ExoticS4.ClosedDiskMovies

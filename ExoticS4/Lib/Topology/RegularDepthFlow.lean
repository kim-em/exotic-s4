module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorField.Normalized

/-!
# Flow across a compact regular depth band

The flow of a compactly supported vector field equal to the normalized gradient
near the band advances depth at unit speed in either time direction while the
prescribed depth stays in the band.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace ExoticS4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A compact band of regular points of a smooth depth function admits a complete
smooth flow with unit depth derivative on the band. If the starting depth and
the prescribed final depth lie in the band, the entire intervening orbit segment
lies in the band and the flow reaches the prescribed final depth. This gives
the flow for the annular product construction in X l.652–656 and l.864–883. -/
theorem exists_normalizedDepthFlow {depth : M → ℝ} {a b : ℝ}
    (hdepth : ContMDiff I 𝓘(ℝ) ∞ depth)
    (hcompact : IsCompact (depth ⁻¹' Icc a b))
    (hregular : ∀ x ∈ depth ⁻¹' Icc a b, mfderiv I 𝓘(ℝ) depth x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      ∀ x t, depth x ∈ Icc a b → depth x + t ∈ Icc a b → depth (φ t x) = depth x + t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hgrad := (contMDiff_mgradient_infty hdepth).neg_section
  obtain ⟨X, hX, -, -, ⟨U, hU, hband, hXU⟩, K, hK, hzero⟩ :=
    exists_vectorField_eq_inv_smul_of_mvfderiv_lt_zero hdepth hgrad hcompact (fun x hx ↦ by
      rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_lt_zero]
      exact pow_pos (norm_pos_iff.2 fun hz ↦
        hregular x hx (mvfderiv_eq_zero_iff.1 (mgradient_eq_zero_iff.1 hz))) 2)
  have hdown (x : M) (hx : x ∈ U) : mvfderiv I depth x (X x) = -1 := by
    rw [(hXU x hx).2, map_smul, smul_eq_mul, inv_mul_eq_div, div_neg, div_self (hXU x hx).1.ne]
  have hup (x : M) (hx : x ∈ U) : mvfderiv I (-depth) x ((-X) x) = -1 := by
    simp only [mvfderiv_neg, Pi.neg_apply, neg_apply, map_neg, neg_neg]
    exact hdown x hx
  have hX1 := hX.of_le (m := 1) (by simp)
  have hXneg := hX.neg_section
  have hXneg1 := hXneg.of_le (m := 1) (by simp)
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hX1 hK hzero
  have hcompleteNeg := isCompleteVectorField_of_isCompact_of_eq_zero_off hXneg1 hK
    (fun x hx ↦ by simp [hzero x hx])
  let φ := globalFlow (-X) hXneg1 hcompleteNeg
  have hreverse (x : M) (t : ℝ) : φ t x = globalFlow X hX1 hcomplete (-t) x := by
    simpa only [φ, neg_zero, Flow.map_zero_apply] using
      globalFlow_eq_of_isMIntegralCurve hXneg1 hcompleteNeg
        (isMIntegralCurve_globalFlow hX1 hcomplete x).comp_neg t
  refine ⟨φ, contMDiff_globalFlow_uncurry hcompleteNeg le_top hXneg, fun x t hx hxt ↦ ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · have h := apply_globalFlow_eq_sub hXneg1 hcompleteNeg hdepth.continuous.neg hU hup
      (a := -b) (b := -a) (fun y hy₁ hy₂ ↦ by
        simp only [Pi.neg_apply] at hy₁ hy₂
        exact hband ⟨neg_le_neg_iff.mp hy₂, neg_le_neg_iff.mp hy₁⟩)
      ht (x := x) (by
        change -b ≤ -depth x - t
        linarith [hxt.2]) (neg_le_neg hx.1)
    change -depth (φ t x) = -depth x - t at h
    linarith
  · rw [hreverse]
    have h := apply_globalFlow_eq_sub hX1 hcomplete hdepth.continuous hU hdown
      (fun y hy₁ hy₂ ↦ hband ⟨hy₁, hy₂⟩) (x := x) (t := -t)
      (neg_nonneg.mpr ht.le) (by linarith [hxt.1]) hx.2
    linarith

/-- The orbit segment in the annular product construction (X l.652–656 and
l.864–883) stays in the band for either sign of the prescribed time. -/
theorem mapsTo_depthFlow_uIcc {N : Type*} [TopologicalSpace N] {φ : Flow ℝ N}
    {depth : N → ℝ} {a b : ℝ}
    (hφ : ∀ x t, depth x ∈ Icc a b → depth x + t ∈ Icc a b → depth (φ t x) = depth x + t)
    {x : N} {t : ℝ} (hx : depth x ∈ Icc a b) (hxt : depth x + t ∈ Icc a b) :
    MapsTo (fun s ↦ φ s x) (uIcc 0 t) (depth ⁻¹' Icc a b) := by
  intro s hs
  have hxs : depth x + s ∈ Icc a b := by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact ⟨le_add_of_le_of_nonneg hx.1 hs.1, (add_le_add_right hs.2 _).trans hxt.2⟩
    · rw [uIcc_of_ge ht] at hs
      exact ⟨hxt.1.trans (add_le_add_right hs.1 _), (add_le_of_nonpos_right hs.2).trans hx.2⟩
  change depth (φ s x) ∈ Icc a b
  rwa [hφ x s hx hxs]

end ExoticS4

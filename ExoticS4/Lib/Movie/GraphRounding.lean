/-
Relative comparison of bends and roundings represented by graphs (F l.601-605, 709-713).
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.Geometry.Manifold.IntegralCurve.Interval
public import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Ambient interpolation of graph profiles in a common framed chart

A vertical field cut off near the compact track moves the entire graph and fixes
the exterior of a chosen open chart. Its flow fixes the base variables everywhere,
so when the base variables include the framing coordinates the motion preserves
those coordinates on the whole chart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- F l.601-605, 709-713: two smooth profiles that agree off a compact base
can be compared by a vertical ambient diffeotopy relative to the exterior of a
chart containing their straight interpolation. This applies to graph bends
and to comparisons between smooth graph roundings. -/
theorem exists_supportedGraphInterpolation
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A : Set E} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    {U : Set (E × ℝ)} (hU : IsOpen U)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, (x, f x + t * (g x - f x)) ∈ U) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, E × ℝ) ∞ (E × ℝ), ∃ K : Set (E × ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → Φ (t, x) = x) ∧
      (∀ t x, (Φ (t, x)).1 = x.1) ∧
      ∀ t : unitInterval, ∀ x, Φ (t, (x, f x)) = (x, f x + (t : ℝ) * (g x - f x)) := by
  let track := fun p : ℝ × E => (p.2, f p.2 + p.1 * (g p.2 - f p.2))
  have htrackC : Continuous track := continuous_snd.prodMk ((hf.continuous.comp continuous_snd).add
    (continuous_fst.mul ((hg.continuous.sub hf.continuous).comp continuous_snd)))
  let T := track '' (Icc 0 1 ×ˢ A)
  have hT : IsCompact T := (isCompact_Icc.prod hA).image htrackC
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact htrack t ht x hx
  obtain ⟨β, hβ, hone, hK, hKU, -⟩ :=
    hT.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E × ℝ) hU hTU
  let v : (p : E × ℝ) → TangentSpace 𝓘(ℝ, E × ℝ) p :=
    fun p => β p • (0, g p.1 - f p.1)
  have hv : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ).tangent ∞
      (fun p => (⟨p, v p⟩ : TangentBundle 𝓘(ℝ, E × ℝ) (E × ℝ))) :=
    fun x => contMDiffAt_vectorSpace_iff_contDiffAt.2
      ((hβ.contDiff.smul (contDiff_const.prodMk ((hg.sub hf).comp contDiff_fst))).contDiffAt)
  have hv₁ := hv.of_le (m := 1) (by simp)
  have hout (x : E × ℝ) (hx : x ∉ tsupport β) : v x = 0 := by
    change β x • ((0, g x.1 - f x.1) : E × ℝ) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hv₁ hK hout
  let φ := globalFlow v hv₁ hcomplete
  let Φ := globalFlowDiffeotopy (n := ⊤) (by simp) hv hcomplete 1
  have hΦ (t : unitInterval) (x : E × ℝ) : Φ (t, x) = φ t x := by
    rw [globalFlowDiffeotopy_apply, globalFlow_apply, one_mul]
  have hbase (t : unitInterval) (x : E × ℝ) : (Φ (t, x)).1 = x.1 := by
    have hproj (p : E × ℝ) : mvfderiv 𝓘(ℝ, E × ℝ) Prod.fst p (v p) = 0 := by
      rw [mvfderiv_eq_fderiv_apply, fderiv_fst]
      exact (smul_zero (β p) : β p • (0 : E) = 0)
    have hcurve : IsMIntegralCurveOn (fun s => φ s x) v univ :=
      (isMIntegralCurve_globalFlow hv₁ hcomplete x).isMIntegralCurveOn univ
    have hp : (φ t x).1 = (φ 0 x).1 := by
      simpa only [smul_zero, add_zero] using
        IsMIntegralCurveOn.apply_eq_add_smul_of_mvfderiv_apply_eq
          (g := Prod.fst) (c := (0 : E)) (γ := fun s => φ s x) (v := v)
          hcurve isPreconnected_univ
          (fun _ _ => (ContinuousLinearMap.fst ℝ E ℝ).contMDiff.mdifferentiableAt one_ne_zero)
          (fun s _ => hproj (φ s x)) (mem_univ (0 : ℝ)) (mem_univ (t : ℝ))
    exact (congrArg Prod.fst (hΦ t x)).trans (by simpa only [Flow.map_zero_apply] using hp)
  have hgraphs (t : unitInterval) (x : E) :
      Φ (t, (x, f x)) = (x, f x + (t : ℝ) * (g x - f x)) := by
    by_cases hx : x ∈ A
    · let γ : ℝ → E × ℝ := fun s => (x, f x + s * (g x - f x))
      have hγ : IsMIntegralCurveOn γ v (Icc 0 1) := by
        apply isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
        intro s hs
        have hβγ : β (γ s) = 1 :=
          (subset_of_mem_nhdsSet hone) (show γ s ∈ T from ⟨(s, x), ⟨hs, hx⟩, rfl⟩)
        have hd : HasDerivAt γ (0, g x - f x) s := by
          simpa only [γ, Pi.add_apply, id_eq, zero_add, one_mul] using
            HasDerivAt.prodMk (hasDerivAt_const s x)
              ((hasDerivAt_const s (f x)).add ((hasDerivAt_id s).mul_const (g x - f x)))
        have hvγ : v (γ s) = (0, g x - f x) := by
          change β (γ s) • ((0, g x - f x) : E × ℝ) = _
          rw [hβγ, one_smul]
        change HasDerivWithinAt γ (v (γ s)) (Icc 0 1) s
        exact hvγ.symm ▸ hd.hasDerivWithinAt
      have hz : γ 0 = φ 0 (x, f x) := by simp only [γ, zero_mul, add_zero, Flow.map_zero_apply]
      exact (hΦ t (x, f x)).trans
        ((hγ.eqOn_of_isPreconnected
          ((isMIntegralCurve_globalFlow hv₁ hcomplete (x, f x)).isMIntegralCurveOn _)
          (convex_Icc 0 1).isPreconnected (left_mem_Icc.mpr zero_le_one)
          (fun _ _ => hv₁ _) hz t.property).symm)
    · have hx' := heq hx
      have hvx : v (x, f x) = 0 := by
        change β (x, f x) • ((0, g x - f x) : E × ℝ) = 0
        rw [← hx', sub_self]
        exact smul_zero _
      simpa only [hx', sub_self, mul_zero, add_zero] using
        globalFlowDiffeotopy_apply_of_eq_zero (by simp) hv hcomplete 1 hvx t
  exact ⟨Φ, tsupport β, hK, hKU, fun t x hx =>
    globalFlowDiffeotopy_apply_of_eq_zero (by simp) hv hcomplete 1 (hout x hx) t,
    hbase, hgraphs⟩

omit [FiniteDimensional ℝ E] in
/-- F l.601-605, 709-713: preserving the base variables in an ambient
diffeotopy also preserves the order of points on each vertical fiber. -/
theorem strictMono_graphFiber (Φ : Diffeotopy 𝓘(ℝ, E × ℝ) ∞ (E × ℝ))
    (hbase : ∀ t x, (Φ (t, x)).1 = x.1) (t : unitInterval) (x : E) :
    StrictMono (fun s : ℝ => (Φ (t, (x, s))).2) := by
  intro a b hab
  let d : unitInterval → ℝ := fun s => (Φ (s, (x, b))).2 - (Φ (s, (x, a))).2
  have hcont : Continuous d := ((Φ.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).snd).sub
      ((Φ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).snd)
  by_contra! hle
  have hzero : 0 ∈ range d :=
    (isPreconnected_range hcont).Icc_subset (mem_range_self t) (mem_range_self 0)
      ⟨sub_nonpos.mpr hle, by simpa only [d, Φ.apply_zero, sub_nonneg] using hab.le⟩
  obtain ⟨s, hs⟩ := hzero
  have hEq : Φ.timeSlice s (x, b) = Φ.timeSlice s (x, a) := by
    rw [Diffeotopy.timeSlice_apply, Diffeotopy.timeSlice_apply]
    exact Prod.ext ((hbase s (x, b)).trans (hbase s (x, a)).symm) (sub_eq_zero.mp hs)
  exact hab.ne (congrArg Prod.snd ((Φ.timeSlice s).injective hEq)).symm

omit [FiniteDimensional ℝ E] in
/-- F l.601-605, 709-713: a graph comparison transports both closed sides of
the cut as well as the common graph. -/
theorem graphSides_of_ambientInterpolation
    (Φ : Diffeotopy 𝓘(ℝ, E × ℝ) ∞ (E × ℝ)) (f g : E → ℝ)
    (hbase : ∀ t x, (Φ (t, x)).1 = x.1)
    (hgraphs : ∀ x, Φ.final (x, f x) = (x, g x))
    (p : E × ℝ) :
    (g (Φ.final p).1 ≤ (Φ.final p).2 ↔ f p.1 ≤ p.2) ∧
    ((Φ.final p).2 ≤ g (Φ.final p).1 ↔ p.2 ≤ f p.1) := by
  have hmono := strictMono_graphFiber Φ hbase 1 p.1
  have hread : (Φ (1, (p.1, f p.1))).2 = g p.1 :=
    by simpa only [Diffeotopy.final_apply] using congrArg Prod.snd (hgraphs p.1)
  rw [Diffeotopy.final_apply, hbase 1 p, ← hread]
  exact ⟨hmono.le_iff_le, hmono.le_iff_le⟩

omit [FiniteDimensional ℝ E] in
/-- F l.601-605: subdivision through an intermediate graph gives the same two
closed-side tests as a direct bend. Both comparisons use the full ambient map
and retain the base variables, including any framing coordinates. -/
theorem graphSides_refinement (Φ Ψ Θ : Diffeotopy 𝓘(ℝ, E × ℝ) ∞ (E × ℝ))
    (f m g : E → ℝ)
    (hΦ : ∀ t p, (Φ (t, p)).1 = p.1) (hΨ : ∀ t p, (Ψ (t, p)).1 = p.1)
    (hΘ : ∀ t p, (Θ (t, p)).1 = p.1)
    (hf : ∀ x, Φ.final (x, f x) = (x, m x))
    (hm : ∀ x, Ψ.final (x, m x) = (x, g x))
    (hg : ∀ x, Θ.final (x, f x) = (x, g x)) (p : E × ℝ) :
    let q := (Φ.trans Ψ).final p
    let q' := Θ.final p
    (g q.1 ≤ q.2 ↔ g q'.1 ≤ q'.2) ∧ (q.2 ≤ g q.1 ↔ q'.2 ≤ g q'.1) := by
  have hbase (t : unitInterval) (z : E × ℝ) : (Φ.trans Ψ (t, z)).1 = z.1 := by
    rw [Diffeotopy.trans_apply, hΨ, hΦ]
  have hgraph (x : E) : (Φ.trans Ψ).final (x, f x) = (x, g x) := by
    rw [Diffeotopy.final_trans]
    change Ψ.final (Φ.final (x, f x)) = _
    rw [hf, hm]
  exact let h := graphSides_of_ambientInterpolation (Φ.trans Ψ) f g hbase hgraph p
    let h' := graphSides_of_ambientInterpolation Θ f g hΘ hg p
    ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

/-- F l.709-713: a smooth graph profile replacing the standard two-ray
corner. The supplemental term is supported in the rounding interval. -/
def roundedCornerProfile (ε : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2))

/-- F l.709-713: a positive rounding width gives a smooth profile through the
corner, including at the origin of the old rays. -/
theorem contDiff_roundedCornerProfile {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (roundedCornerProfile ε) := by
  have harg : ContDiff ℝ ∞ (fun x : ℝ => 1 - x ^ 2 / ε ^ 2) :=
    contDiff_const.sub ((contDiff_id.pow 2).div_const _)
  have hrad : ContDiff ℝ ∞ (fun x : ℝ =>
      x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2)) :=
    (contDiff_id.pow 2).add (contDiff_const.mul (Real.smoothTransition.contDiff.comp harg))
  apply hrad.sqrt
  intro x
  by_cases hx : x = 0
  · subst x
    simpa only [Function.comp_apply, id_eq, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
      Real.smoothTransition.one_of_one_le le_rfl, mul_one, zero_add] using
      (pow_ne_zero 2 hε.ne' : ε ^ 2 ≠ 0)
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg (sq_nonneg ε) (Real.smoothTransition.nonneg _))).ne'

/-- F l.709-713: the rounded profile matches the original rays outside the
rounding interval, including its endpoints. -/
theorem roundedCornerProfile_eq_abs {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    roundedCornerProfile ε x = |x| := by
  have hsq : ε ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hε.le hx 2
  have hcut : 1 - x ^ 2 / ε ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa only [one_mul] using hsq))
  rw [roundedCornerProfile, Real.smoothTransition.zero_of_nonpos hcut, mul_zero, add_zero,
    Real.sqrt_sq_eq_abs]

/-- F l.709-713: two positive rounding widths of the standard rays give
ambient isotopic rounded profiles. The isotopy is compactly supported and
retains the framing coordinate everywhere. It realizes the new profile over
a full normal neighborhood of a sheet with framing coordinate zero. -/
theorem exists_standardCornerComparison {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, (E × ℝ) × ℝ) ∞ ((E × ℝ) × ℝ),
      ∃ K : Set ((E × ℝ) × ℝ), IsCompact K ∧
        (∀ t p, p ∉ K → Φ (t, p) = p) ∧
        (∀ t p, (Φ (t, p)).1 = p.1) ∧
        ∀ p : E × ℝ, ‖p.1‖ ≤ 1 →
          Φ.final (p, roundedCornerProfile ε p.2) = (p, roundedCornerProfile δ p.2) := by
  let β : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : E × ℝ → ℝ := fun p => roundedCornerProfile ε p.2
  let g : E × ℝ → ℝ := fun p => f p + β p.1 * (roundedCornerProfile δ p.2 - f p)
  have hf : ContDiff ℝ ∞ f := (contDiff_roundedCornerProfile hε).comp contDiff_snd
  have hg : ContDiff ℝ ∞ g := hf.add ((β.contDiff.comp contDiff_fst).mul
    (((contDiff_roundedCornerProfile hδ).comp contDiff_snd).sub hf))
  let m := max ε δ
  let A := closedBall (0 : E) 2 ×ˢ Icc (-m) m
  have hA : IsCompact A := (isCompact_closedBall _ _).prod isCompact_Icc
  have heq : EqOn f g Aᶜ := by
    intro p hp
    by_cases hn : p.1 ∈ closedBall (0 : E) 2
    · have ho : p.2 ∉ Icc (-m) m := fun hp' => hp ⟨hn, hp'⟩
      have ha : m ≤ |p.2| := le_of_not_ge fun h => ho (abs_le.mp h)
      change roundedCornerProfile ε p.2 = roundedCornerProfile ε p.2 +
        β p.1 * (roundedCornerProfile δ p.2 - roundedCornerProfile ε p.2)
      rw [roundedCornerProfile_eq_abs hε ((le_max_left ε δ).trans ha),
        roundedCornerProfile_eq_abs hδ ((le_max_right ε δ).trans ha), sub_self,
        mul_zero, add_zero]
    · have hβ : β p.1 = 0 := β.zero_of_le_dist (le_of_lt (not_le.mp hn))
      change f p = f p + β p.1 * _
      rw [hβ, zero_mul, add_zero]
  obtain ⟨Φ, K, hK, _, hfix, hbase, hgraph⟩ := exists_supportedGraphInterpolation f g hf hg
    hA heq isOpen_univ (fun _ _ _ _ => mem_univ _)
  refine ⟨Φ, K, hK, hfix, hbase, fun p hp => ?_⟩
  have hb : β p.1 = 1 := β.one_of_mem_closedBall (by simpa [β, mem_closedBall, dist_zero_right])
  have hgp : g p = roundedCornerProfile δ p.2 := by
    change f p + β p.1 * (roundedCornerProfile δ p.2 - f p) = _
    rw [hb, one_mul, add_comm (f p), sub_add_cancel]
  rw [Diffeotopy.final_apply]
  change Φ (1, (p, f p)) = _
  rw [hgraph, Set.Icc.coe_one, one_mul, add_comm (f p), sub_add_cancel, hgp]

end ExoticS4.Movie

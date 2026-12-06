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

import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve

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

section Product

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]

local notation "J" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

/-- F l.601–605, 709–713: confine a vertical translation to an open set
containing the track of a compact set of initial points. All base coordinates
and all fibers with zero displacement are fixed. -/
theorem exists_supportedProductFiberTranslation
    (d : M → ℝ) (hd : ContMDiff I 𝓘(ℝ, ℝ) ∞ d) {A : Set (M × ℝ)} (hA : IsCompact A)
    {U : Set (M × ℝ)} (hU : IsOpen U)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ A, (p.1, p.2 + t * d p.1) ∈ U) :
    ∃ Φ : Diffeotopy J ∞ (M × ℝ), ∃ K : Set (M × ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → Φ (t, x) = x) ∧
      (∀ t x, (Φ (t, x)).1 = x.1) ∧
      (∀ t x, d x.1 = 0 → Φ (t, x) = x) ∧
      ∀ t : unitInterval, ∀ p ∈ A, Φ (t, p) = (p.1, p.2 + (t : ℝ) * d p.1) := by
  let track := fun p : ℝ × (M × ℝ) => (p.2.1, p.2.2 + p.1 * d p.2.1)
  have htrackC : Continuous track := continuous_snd.fst.prodMk (continuous_snd.snd.add
    (continuous_fst.mul (hd.continuous.comp continuous_snd.fst)))
  let T := track '' (Icc 0 1 ×ˢ A)
  have hT : IsCompact T := (isCompact_Icc.prod hA).image htrackC
  have hTU : T ⊆ U := fun _ ⟨⟨t, x⟩, ⟨ht, hx⟩, he⟩ => he ▸ htrack t ht x hx
  obtain ⟨β, hβ, hone, hK, hKU, -⟩ := hT.exists_contMDiff_one_nhds_tsupport_subset J hU hTU
  let vertical (p : M × ℝ) := β p * d p.1
  let v : (p : M × ℝ) → TangentSpace J p := fun p => ((0 : E), vertical p)
  have hscalar : ContMDiff J 𝓘(ℝ, ℝ) ∞ vertical :=
    hβ.mul (hd.comp contMDiff_fst)
  have hfiber : ContMDiff J 𝓘(ℝ, ℝ).tangent ∞ (fun p : M × ℝ =>
      (⟨p.2, vertical p⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    have hpair : ContMDiff J 𝓘(ℝ, ℝ).tangent ∞ (fun p : M × ℝ => (p.2, vertical p)) :=
      contMDiff_snd.prodMk hscalar
    rw [chartedSpaceSelf_prod] at hpair
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair
  have hv : ContMDiff J (J).tangent ∞ (fun p => (⟨p, v p⟩ : TangentBundle J (M × ℝ))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst |>.prodMk hfiber)
  have hv₁ := hv.of_le (m := 1) (by simp)
  have hout (p : M × ℝ) (hp : p ∉ tsupport β) : v p = 0 :=
    Prod.ext rfl (by
      change β p * d p.1 = (0 : ℝ)
      rw [image_eq_zero_of_notMem_tsupport hp, zero_mul])
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hv₁ hK hout
  let φ := globalFlow v hv₁ hcomplete
  let Φ := globalFlowDiffeotopy (n := ⊤) (by simp) hv hcomplete 1
  have hΦ (t : unitInterval) (x : M × ℝ) : Φ (t, x) = φ t x := by
    rw [globalFlowDiffeotopy_apply, globalFlow_apply, one_mul]
  have hbase (t : unitInterval) (x : M × ℝ) : (Φ (t, x)).1 = x.1 := by
    have hcurve := isMIntegralCurve_globalFlow hv₁ hcomplete x
    have hdiff : MDifferentiable 𝓘(ℝ, ℝ) I (fun s => (φ s x).1) :=
      fun s => (hcurve s).fst_curve.mdifferentiableAt
    have hconst := hdiff.apply_eq_of_mfderiv_eq_zero (fun s => by
      have he := (hcurve s).fst_curve.mfderiv
      change mfderiv 𝓘(ℝ, ℝ) I (Prod.fst ∘ fun t => φ t x) s = 0
      rw [he]
      change (1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace I (φ s x).1) = 0
      exact ContinuousLinearMap.smulRight_zero _) (t : ℝ) 0
    exact (congrArg Prod.fst (hΦ t x)).trans (by simpa only [Flow.map_zero_apply] using hconst)
  have hfixed (t : unitInterval) (p : M × ℝ) (hp : d p.1 = 0) : Φ (t, p) = p := by
    have hvp : v p = 0 := Prod.ext rfl (show β p * d p.1 = 0 by rw [hp, mul_zero])
    exact globalFlowDiffeotopy_apply_of_eq_zero (by simp) hv hcomplete 1 hvp t
  refine ⟨Φ, tsupport β, hK, hKU, (fun t x hx =>
    globalFlowDiffeotopy_apply_of_eq_zero (by simp) hv hcomplete 1 (hout x hx) t),
    hbase, hfixed, ?_⟩
  intro t p hp
  let γ : ℝ → M × ℝ := fun s => (p.1, p.2 + s * d p.1)
  have hγ : IsMIntegralCurveOn γ v (Icc 0 1) := by
    intro s hs
    have hβγ : β (γ s) = 1 :=
      (subset_of_mem_nhdsSet hone) (show γ s ∈ T from ⟨(s, p), ⟨hs, hp⟩, rfl⟩)
    have hderiv : HasDerivAt (fun t => p.2 + t * d p.1) (d p.1) s := by
      simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using!
        (hasDerivAt_const s p.2).add ((hasDerivAt_id s).mul_const (d p.1))
    refine HasMFDerivWithinAt.prodMk_curve (v := v (γ s)) ?_ ?_
    · rw [show (v (γ s)).1 = (0 : TangentSpace I p.1) from rfl,
        ContinuousLinearMap.smulRight_zero]
      exact (hasMFDerivAt_const p.1 s).hasMFDerivWithinAt
    · have he : (v (γ s)).2 = d p.1 := by
        change β (γ s) * d p.1 = _
        rw [hβγ, one_mul]
      rw [he]
      exact hderiv.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have hz : γ 0 = φ 0 p := by simp only [γ, zero_mul, add_zero, Flow.map_zero_apply]
  exact (hΦ t p).trans
    ((hγ.eqOn_of_isPreconnected
      ((isMIntegralCurve_globalFlow hv₁ hcomplete p).isMIntegralCurveOn _)
      (convex_Icc 0 1).isPreconnected (left_mem_Icc.mpr zero_le_one)
      (fun _ _ => hv₁ _) hz t.property).symm)

/-- F l.601–605, 709–713: interpolate graph profiles over an arbitrary smooth
base. A compactly supported vertical field follows the whole track and
keeps each base point fixed, including in overlapping base charts. -/
theorem exists_supportedProductGraphInterpolation
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {A : Set M} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    {U : Set (M × ℝ)} (hU : IsOpen U)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, (x, f x + t * (g x - f x)) ∈ U) :
    ∃ Φ : Diffeotopy J ∞ (M × ℝ), ∃ K : Set (M × ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → Φ (t, x) = x) ∧
      (∀ t x, (Φ (t, x)).1 = x.1) ∧
      ∀ t : unitInterval, ∀ x, Φ (t, (x, f x)) = (x, f x + (t : ℝ) * (g x - f x)) := by
  have hcompact : IsCompact ((fun x : M => (x, f x)) '' A) :=
    hA.image (continuous_id.prodMk hf.continuous)
  obtain ⟨Φ, K, hK, hKU, hout, hbase, hfixed, hmove⟩ :=
    exists_supportedProductFiberTranslation (fun x => g x - f x) (hg.sub hf) hcompact hU
      (fun t ht _ ⟨x, hx, hxp⟩ => hxp ▸ htrack t ht x hx)
  refine ⟨Φ, K, hK, hKU, hout, hbase, fun t x => ?_⟩
  by_cases hx : x ∈ A
  · exact hmove t (x, f x) ⟨x, hx, rfl⟩
  · have hd : g x - f x = 0 := sub_eq_zero.mpr (heq hx).symm
    simpa only [hd, mul_zero, add_zero] using hfixed t (x, f x) hd

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- F l.601-605, 709-713: preserving the base variables in an ambient
diffeotopy also preserves the order of points on each vertical fiber. -/
theorem strictMono_productGraphFiber (Φ : Diffeotopy J ∞ (M × ℝ))
    (hbase : ∀ t x, (Φ (t, x)).1 = x.1) (t : unitInterval) (x : M) :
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

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- F l.601-605, 709-713: a graph comparison transports both closed sides of
the cut as well as the common graph. -/
theorem productGraphSides_of_ambientInterpolation
    (Φ : Diffeotopy J ∞ (M × ℝ)) (f g : M → ℝ)
    (hbase : ∀ t x, (Φ (t, x)).1 = x.1)
    (hgraphs : ∀ x, Φ.final (x, f x) = (x, g x))
    (p : M × ℝ) :
    (g (Φ.final p).1 ≤ (Φ.final p).2 ↔ f p.1 ≤ p.2) ∧
    ((Φ.final p).2 ≤ g (Φ.final p).1 ↔ p.2 ≤ f p.1) := by
  have hmono := strictMono_productGraphFiber Φ hbase 1 p.1
  have hread : (Φ (1, (p.1, f p.1))).2 = g p.1 :=
    by simpa only [Diffeotopy.final_apply] using congrArg Prod.snd (hgraphs p.1)
  rw [Diffeotopy.final_apply, hbase 1 p, ← hread]
  exact ⟨hmono.le_iff_le, hmono.le_iff_le⟩

end Product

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
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact exists_supportedProductGraphInterpolation f g hf.contMDiff hg.contMDiff hA heq hU htrack

omit [FiniteDimensional ℝ E] in
/-- F l.601-605, 709-713: preserving the base variables in an ambient
diffeotopy also preserves the order of points on each vertical fiber. -/
theorem strictMono_graphFiber (Φ : Diffeotopy 𝓘(ℝ, E × ℝ) ∞ (E × ℝ))
    (hbase : ∀ t x, (Φ (t, x)).1 = x.1) (t : unitInterval) (x : E) :
    StrictMono (fun s : ℝ => (Φ (t, (x, s))).2) := by
  revert Φ
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact fun Φ hbase => strictMono_productGraphFiber (I := 𝓘(ℝ, E)) Φ hbase t x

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
  revert Φ
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  intro Φ hbase hgraphs
  exact productGraphSides_of_ambientInterpolation Φ f g hbase hgraphs p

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

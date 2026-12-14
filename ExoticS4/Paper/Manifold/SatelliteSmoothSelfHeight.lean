import ExoticS4.Paper.Manifold.SatelliteSmoothRadialAffineOuter
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# A smooth height profile through the self cuffs

Paper X §2.2, lines 648–655, specifies the self annuli in the genus-two
marking. Its knot-bar construction in §2.4 chooses the strand meridians as
the self circles (lines 867–874). The smooth height used here regularizes
the absolute value in the native self-band height.

Given a positive smoothing width `δ` and a positive radius `R`, the height
is strictly decreasing, is a smooth local diffeomorphism, and is a
homeomorphism from the closed unit band onto its endpoint interval.
The height is `1 / 2` at zero and, given `0 ≤ δ` and `δ ≤ |t|`, agrees
at `t` with the native height formula.
-/

open Set
open scoped ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SmoothSelfHeight

open SmoothRadialModel
open private transitionTerm from ExoticS4.Paper.Manifold.SatelliteSmoothRadialAffineOuter

/-- The absolute value smoothed at scale `δ` for the self-band height
(X §2.2, 648–655 and §2.4, 867–874). -/
def regularizedAbs (δ t : ℝ) : ℝ := 2 * cutoffMax δ t 0 - t

private theorem regularizedAbs_eq_sqrt (δ t : ℝ) :
    regularizedAbs δ t = √(t ^ 2 + transitionTerm δ t) := by
  simp only [regularizedAbs, cutoffMax, add_zero, sub_zero]
  ring

private theorem radicand_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 < t ^ 2 + transitionTerm δ t := by
  by_cases ht : t = 0
  · simpa [ht, transitionTerm, Real.smoothTransition.one] using pow_pos hδ 2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht)
      (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

/-- Given `0 ≤ δ` and `δ ≤ |t|`, the smoothed absolute value equals `|t|`
(X §2.2, 648–655 and §2.4, 867–874). -/
theorem regularizedAbs_eq_abs {δ t : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ |t|) :
    regularizedAbs δ t = |t| := by
  have hg : δ ≤ |t - (0 : ℝ)| := by simpa using h
  rw [regularizedAbs, cutoffMax_eq_max hδ hg]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, abs_of_nonpos ht]
    ring
  · rw [max_eq_left ht, abs_of_nonneg ht]
    ring

@[simp]
theorem regularizedAbs_zero {δ : ℝ} (hδ : 0 ≤ δ) : regularizedAbs δ 0 = δ := by
  rw [regularizedAbs_eq_sqrt]
  simp [transitionTerm, Real.smoothTransition.one, Real.sqrt_sq_eq_abs, abs_of_nonneg hδ]

private theorem regularizedAbs_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 < regularizedAbs δ t := by
  rw [regularizedAbs_eq_sqrt]
  exact Real.sqrt_pos_of_pos (radicand_pos hδ t)

theorem regularizedAbs_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (regularizedAbs δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let g : ℝ → ℝ × ℝ × ℝ := fun x ↦ (δ, x, 0)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hc := (contDiffAt_cutoffMax (p := g t) hδ.ne').comp t hg.contDiffAt
  exact (contDiffAt_const.mul hc).sub contDiffAt_id

private theorem hasDerivAt_regularizedAbs {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (regularizedAbs δ)
      (t * (1 - deriv Real.smoothTransition (1 - t ^ 2 / δ ^ 2)) / regularizedAbs δ t) t := by
  let x := 1 - t ^ 2 / δ ^ 2
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).pow 2 using 1
    · rfl
    · simp
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / δ ^ 2) (-(2 * t / δ ^ 2)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hpow.div_const (δ ^ 2)) using 1
    rw [zero_sub]
  have hs₀ : DifferentiableAt ℝ Real.smoothTransition x :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x
  have hs := hs₀.hasDerivAt.comp t hd
  have hrad : HasDerivAt (fun z : ℝ ↦ z ^ 2 + transitionTerm δ z)
      (2 * t * (1 - deriv Real.smoothTransition x)) t := by
    convert hpow.add (hs.const_mul (δ ^ 2)) using 1
    · rfl
    · field_simp [hδ.ne']
      ring
  have hr := radicand_pos hδ t
  simp_rw [regularizedAbs_eq_sqrt]
  convert hrad.sqrt hr.ne' using 1
  · exact funext (regularizedAbs_eq_sqrt δ)
  · dsimp only [x]
    field_simp [(Real.sqrt_pos_of_pos hr).ne']

/-- Given a positive smoothing width, the derivative of the regularized absolute value
satisfies the inequality used for strict decrease of the height
(X §2.2, 648–655 and §2.4, 867–874). -/
theorem regularizedAbs_sub_mul_deriv_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ regularizedAbs δ t - t * deriv (regularizedAbs δ) t := by
  let a := regularizedAbs δ t
  let x := 1 - t ^ 2 / δ ^ 2
  let d := deriv Real.smoothTransition x
  have ha : 0 < a := regularizedAbs_pos hδ t
  have ha₂ : a ^ 2 = t ^ 2 + transitionTerm δ t := by
    rw [show a = √(t ^ 2 + transitionTerm δ t) from regularizedAbs_eq_sqrt δ t,
      Real.sq_sqrt (radicand_pos hδ t).le]
  have hd : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
  rw [(hasDerivAt_regularizedAbs hδ t).deriv]
  change 0 ≤ a - t * (t * (1 - d) / a)
  apply (mul_nonneg_iff_of_pos_right ha).mp
  calc
    0 ≤ δ ^ 2 * Real.smoothTransition x + t ^ 2 * d :=
      add_nonneg (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))
        (mul_nonneg (sq_nonneg _) hd)
    _ = (a - t * (t * (1 - d) / a)) * a := by
      rw [sub_mul, mul_assoc t, div_mul_cancel₀ _ ha.ne', ← sq, ha₂]
      unfold transitionTerm
      ring

/-- Signed height with the regularized absolute value in the denominator
(X §2.2, 648–655 and §2.4, 867–874). -/
def height (δ R t : ℝ) : ℝ :=
  1 / 2 - 16 * R * (t / (1 + (3 + 4 * R) * regularizedAbs δ t))

/-- Given `0 ≤ δ` and `δ ≤ |t|`, the signed height agrees with the native height formula
(X §2.2, 648–655 and §2.4, 867–874). -/
theorem height_eq_native {δ R t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ |t|) :
    height δ R t = 1 / 2 - 16 * R * t / (1 + (3 + 4 * R) * |t|) := by
  rw [height, regularizedAbs_eq_abs hδ ht, mul_div_assoc]

@[simp]
theorem height_zero (δ R : ℝ) : height δ R 0 = 1 / 2 := by simp [height]

private theorem denominator_pos {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (t : ℝ) :
    0 < 1 + (3 + 4 * R) * regularizedAbs δ t := by
  have h := mul_pos (show 0 < 3 + 4 * R by linarith) (regularizedAbs_pos hδ t)
  linarith

theorem height_contDiff {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ContDiff ℝ ∞ (height δ R) := by
  have hdenom : ContDiff ℝ ∞ (fun t ↦ 1 + (3 + 4 * R) * regularizedAbs δ t) :=
    contDiff_const.add (contDiff_const.mul (regularizedAbs_contDiff hδ))
  exact contDiff_const.sub (contDiff_const.mul
    (contDiff_id.div hdenom fun t ↦ (denominator_pos hδ hR t).ne'))

theorem deriv_height_neg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (t : ℝ) :
    deriv (height δ R) t < 0 := by
  let A := 3 + 4 * R
  let f := regularizedAbs δ
  let D := 1 + A * f t
  let d := deriv f t
  have hD : 0 < D := denominator_pos hδ hR t
  have hf : HasDerivAt f d t :=
    ((regularizedAbs_contDiff hδ).differentiable (by simp) t).hasDerivAt
  have hdenom : HasDerivAt (fun x ↦ 1 + A * f x) (A * d) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add (hf.const_mul A) using 1
    rw [zero_add]
  have hratio : HasDerivAt (fun x ↦ x / (1 + A * f x)) ((D - t * (A * d)) / D ^ 2) t := by
    convert (hasDerivAt_id t).div hdenom hD.ne' using 1
    · rfl
    · simp only [one_mul, id_eq, D]
  have hheight : HasDerivAt (height δ R) (0 - (16 * R) * ((D - t * (A * d)) / D ^ 2)) t :=
    (hasDerivAt_const t (1 / 2 : ℝ)).sub (hratio.const_mul (16 * R))
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have htop : 0 < D - t * (A * d) := by
    calc
      0 < 1 + A * (f t - t * d) := by
        linarith [mul_nonneg hA (regularizedAbs_sub_mul_deriv_nonneg hδ t)]
      _ = _ := by dsimp only [D]; ring
  rw [hheight.deriv, zero_sub]
  exact neg_neg_of_pos (mul_pos (by linarith) (div_pos htop (sq_pos_of_pos hD)))

theorem height_strictAnti {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    StrictAnti (height δ R) :=
  strictAnti_of_deriv_neg (deriv_height_neg hδ hR)

/-- Given a positive smoothing width and radius, the signed height is a smooth local
diffeomorphism (X §2.2, 648–655 and §2.4, 867–874). -/
theorem height_localDiffeomorph {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (height δ R) := by
  intro t
  let d := deriv (height δ R) t
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d (deriv_height_neg hδ hR t).ne)
  have hd := ((height_contDiff hδ hR).differentiable (by simp) t).hasDerivAt.hasFDerivAt
  apply TauCeti.isLocalDiffeomorphAt_of_fderiv_eq (height_contDiff hδ hR).contDiffOn isOpen_univ
    (mem_univ t) (by simp) (e := e)
  rw [hd.fderiv]
  ext
  simp [d, e]

/-- Given a positive smoothing width and radius, the signed height identifies the closed
unit band with the interval between the endpoint heights
(X §2.2, 648–655 and §2.4, 867–874). -/
def heightHomeomorph {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    Icc (-1 : ℝ) 1 ≃ₜ Icc (height δ R 1) (height δ R (-1)) := by
  let f (t : Icc (-1 : ℝ) 1) : Icc (height δ R 1) (height δ R (-1)) :=
    ⟨height δ R t, (height_strictAnti hδ hR).antitone t.property.2,
      (height_strictAnti hδ hR).antitone t.property.1⟩
  have hi : Function.Injective f := fun _ _ h ↦
    Subtype.ext ((height_strictAnti hδ hR).injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (a := (-1 : ℝ)) (b := 1)
      (by norm_num) (height_contDiff hδ hR).continuous.continuousOn y.property
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
    (((height_contDiff hδ hR).continuous.comp continuous_subtypeVal).subtype_mk _)

@[simp]
theorem heightHomeomorph_apply {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (t : Icc (-1 : ℝ) 1) : (heightHomeomorph hδ hR t : ℝ) = height δ R t := rfl

end SmoothSelfHeight
end ExoticS4.KnotBar.Satellite.MarkedSatellite

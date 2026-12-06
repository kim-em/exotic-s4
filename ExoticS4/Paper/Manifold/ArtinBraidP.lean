/-
The second planar Artin comparison for paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.ArtinComparison

/-!
# The second planar Artin comparison `σ₁(p) ≃ p q p⁻¹`

Paper X l.734–739, the second relation of (2.4). Under the positive half-twist `halfTwist 1`,
the circle of `artinP` around `-1` is negated to the counterclockwise circle around `1` starting
at its bottom point `1 - i/8`, while the straight upper-half-plane tail from `3i` to `-1 + i/8`
is carried through the second, third, and fourth quadrants to `1 - i/8` without crossing the
ray `[-1, ∞)`. Comparing pieces inside the star-convex slit planes `ℂ ∖ [-1, ∞)` and
`ℂ ∖ ((-∞, -1] ∪ [1, ∞))` via `fibA_homotopic_of_starConvex` proves `σ₁(p) ≃ p q p⁻¹` in the
marked bundle fiber, hence `p · b ≃ b · (p q p⁻¹)` in `BundleSpace` and `OSpace`.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-! ### Star-convex slit planes in the punctured fiber -/

/-- The complex plane cut along the right real ray `[b, ∞)`. -/
def fiberLeftSlit (b : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re < b}

/-- The complex plane cut along the left real ray `(-∞, a]`. -/
def fiberRightSlit (a : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ a < z.re}

/-- The complex plane cut along both real rays `(-∞, a]` and `[b, ∞)`. -/
def fiberDoubleSlit (a b : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ (a < z.re ∧ z.re < b)}

/-- `ℂ ∖ [b, ∞)` is star-convex at `b - 1`. -/
theorem starConvex_fiberLeftSlit (b : ℝ) :
    StarConvex ℝ ((b - 1 : ℝ) : ℂ) (fiberLeftSlit b) := by
  rintro z hz u v hu hv huv
  simp only [fiberLeftSlit, mem_ofPred_eq, Complex.add_im, Complex.add_re,
    Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hz ⊢
  by_cases hv0 : v = 0
  · subst hv0
    have hu1 : u = 1 := by linarith
    subst hu1
    exact .inr (by linarith)
  · rcases hz with hzim | hzre
    · exact .inl (mul_ne_zero hv0 hzim)
    · have hpt : (b - 1 : ℝ) ∈ Iio b := by simp
      exact .inr (by simpa only [smul_eq_mul, mem_Iio] using
        (convex_Iio b) hpt hzre hu hv huv)

/-- `ℂ ∖ (-∞, a]` is star-convex at `a + 1`. -/
theorem starConvex_fiberRightSlit (a : ℝ) :
    StarConvex ℝ ((a + 1 : ℝ) : ℂ) (fiberRightSlit a) := by
  rintro z hz u v hu hv huv
  simp only [fiberRightSlit, mem_ofPred_eq, Complex.add_im, Complex.add_re,
    Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hz ⊢
  by_cases hv0 : v = 0
  · subst hv0
    have hu1 : u = 1 := by linarith
    subst hu1
    exact .inr (by linarith)
  · rcases hz with hzim | hzre
    · exact .inl (mul_ne_zero hv0 hzim)
    · have hpt : (a + 1 : ℝ) ∈ Ioi a := by simp
      exact .inr (by simpa only [smul_eq_mul, mem_Ioi] using
        (convex_Ioi a) hpt hzre hu hv huv)

/-- `ℂ ∖ ((-∞, a] ∪ [b, ∞))` is star-convex at the midpoint `(a + b) / 2` when `a < b`. -/
theorem starConvex_fiberDoubleSlit {a b : ℝ} (hab : a < b) :
    StarConvex ℝ (((a + b) / 2 : ℝ) : ℂ) (fiberDoubleSlit a b) := by
  rintro z hz u v hu hv huv
  simp only [fiberDoubleSlit, mem_ofPred_eq, Complex.add_im, Complex.add_re,
    Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hz ⊢
  by_cases hv0 : v = 0
  · subst hv0
    have hu1 : u = 1 := by linarith
    subst hu1
    exact .inr ⟨by linarith, by linarith⟩
  · rcases hz with hzim | ⟨hza, hzb⟩
    · exact .inl (mul_ne_zero hv0 hzim)
    · have hmid : ((a + b) / 2 : ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
      exact .inr (by simpa only [smul_eq_mul, mem_Ioo] using
        (convex_Ioo a b) hmid ⟨hza, hzb⟩ hu hv huv)

/-- Cutting `[-1, ∞)` removes all three punctures `{-1, 1, 3}`. -/
theorem fiberLeftSlit_neg_one_notMem (z : ℂ) (hz : z ∈ fiberLeftSlit (-1)) :
    z ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [fiberLeftSlit] at hz

/-- Cutting `(-∞, 3]` removes all three punctures `{-1, 1, 3}`. -/
theorem fiberRightSlit_three_notMem (z : ℂ) (hz : z ∈ fiberRightSlit 3) :
    z ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [fiberRightSlit] at hz

/-- Cutting `(-∞, -1] ∪ [1, ∞)` removes all three punctures `{-1, 1, 3}`. -/
theorem fiberDoubleSlit_neg_one_one_notMem (z : ℂ) (hz : z ∈ fiberDoubleSlit (-1) 1) :
    z ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [fiberDoubleSlit] at hz

/-- Cutting `(-∞, 1] ∪ [3, ∞)` removes all three punctures `{-1, 1, 3}`. -/
theorem fiberDoubleSlit_one_three_notMem (z : ℂ) (hz : z ∈ fiberDoubleSlit 1 3) :
    z ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [fiberDoubleSlit] at hz

/-! ### Concatenation, reversal, and star-convex homotopies for `fibA` -/

/-- Fiber paths in the first chart preserve concatenation pointwise. -/
theorem fibA_trans {a b c : ℂ} (u : Path a b) (v : Path b c)
    (hu : ∀ s, u s ∉ punctures) (hv : ∀ s, v s ∉ punctures) {w : ℂ} (hw : w ∈ baseA) :
    fibA (u.trans v) (path_trans_mem (S := puncturesᶜ) u v hu hv) hw =
      (fibA u hu hw).trans (fibA v hv hw) := by
  ext t
  change ptA ((u.trans v) t, w) = ((fibA u hu hw).trans (fibA v hv hw)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- Fiber paths in the first chart preserve reversal pointwise. -/
theorem fibA_symm {a b : ℂ} (u : Path a b) (hu : ∀ s, u s ∉ punctures)
    {w : ℂ} (hw : w ∈ baseA) :
    fibA u.symm (fun s ↦ hu (unitInterval.symm s)) hw = (fibA u hu hw).symm := by
  ext t
  rfl

/-- Fiber paths in the first chart commute with `basedLoop`. -/
theorem fibA_basedLoop {a b : ℂ} (τ : Path a b) (γ : Path b b)
    (hτ : ∀ s, τ s ∉ punctures) (hγ : ∀ s, γ s ∉ punctures) {w : ℂ} (hw : w ∈ baseA) :
    fibA (basedLoop τ γ) (basedLoop_mem (S := puncturesᶜ) τ γ hτ hγ) hw =
      basedLoop (fibA τ hτ hw) (fibA γ hγ hw) := by
  ext t
  change ptA (basedLoop τ γ t, w) =
    (((fibA τ hτ hw).trans (fibA γ hγ hw)).trans (fibA τ hτ hw).symm) t
  simp only [basedLoop, Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

/-- Wrapper for `fibA_homotopic_of_starConvex` accepting arbitrary puncture-avoidance proofs. -/
theorem fibA_homotopic_in {S : Set ℂ} {c : ℂ} (hS : StarConvex ℝ c S)
    (hSp : ∀ f ∈ S, f ∉ punctures) {f f' : ℂ} (γ γ' : Path f f')
    (hγ : ∀ s, γ s ∉ punctures) (hγ' : ∀ s, γ' s ∉ punctures)
    (h : ∀ s, γ s ∈ S) (h' : ∀ s, γ' s ∈ S) {w : ℂ} (hw : w ∈ baseA) :
    (fibA γ hγ hw).Homotopic (fibA γ' hγ' hw) :=
  fibA_homotopic_of_starConvex hS hSp γ γ' h h' hw

/-! ### Meridian semicircles -/

/-- The bottom point of the radius-`1/8` circle around a real puncture `c`. -/
noncomputable def meridianBottom (c : ℝ) : ℂ := (c : ℂ) - Complex.I / 8

/-- The left semicircle of the radius-`1/8` meridian around `c`, from top to bottom. -/
noncomputable def meridianLeft (c : ℝ) : Path (meridianTop c) (meridianBottom c) where
  toFun t := (c : ℂ) + (Complex.I / 8) *
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [meridianTop]
  target' := by simp [meridianBottom, sub_eq_add_neg]

/-- The right semicircle of the radius-`1/8` meridian around `c`, from bottom to top. -/
noncomputable def meridianRight (c : ℝ) : Path (meridianBottom c) (meridianTop c) where
  toFun t := (c : ℂ) - (Complex.I / 8) *
    Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [meridianBottom]
  target' := by simp [meridianTop]

theorem meridianLeft_radius (c : ℝ) (t : I) : ‖meridianLeft c t - (c : ℂ)‖ = 1 / 8 := by
  simp [meridianLeft, Complex.norm_exp]

theorem meridianRight_radius (c : ℝ) (t : I) : ‖meridianRight c t - (c : ℂ)‖ = 1 / 8 := by
  simp [meridianRight, Complex.norm_exp]

theorem meridianLeft_re_le (c : ℝ) (t : I) : (meridianLeft c t).re ≤ c := by
  simp only [meridianLeft, Path.coe_mk_mk, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.I_re, Complex.I_im, zero_div, zero_mul, zero_sub,
    Complex.exp_ofReal_mul_I_im]
  have hsin : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
  linarith

theorem meridianRight_eq (c : ℝ) (t : I) :
    meridianRight c t = (2 : ℂ) * (c : ℂ) - meridianLeft c t := by
  dsimp [meridianRight, meridianLeft]
  ring

theorem meridianRight_re_ge (c : ℝ) (t : I) : c ≤ (meridianRight c t).re := by
  rw [meridianRight_eq, Complex.sub_re]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  linarith [meridianLeft_re_le c t]

/-- On the real axis, a radius-`1/8` point with `Re z ≤ c` lies at `c - 1/8`. -/
theorem re_eq_sub_of_left_radius {c : ℝ} {z : ℂ} (hr : ‖z - (c : ℂ)‖ = 1 / 8)
    (hle : z.re ≤ c) (him : z.im = 0) : z.re = c - 1 / 8 := by
  have hnorm := (Complex.abs_re_eq_norm (z := z - (c : ℂ))).2 (by simpa using him)
  simp only [Complex.sub_re, Complex.ofReal_re, hr, abs_of_nonpos (sub_nonpos.mpr hle)] at hnorm
  linarith

/-- On the real axis, a radius-`1/8` point with `c ≤ Re z` lies at `c + 1/8`. -/
theorem re_eq_add_of_right_radius {c : ℝ} {z : ℂ} (hr : ‖z - (c : ℂ)‖ = 1 / 8)
    (hge : c ≤ z.re) (him : z.im = 0) : z.re = c + 1 / 8 := by
  have hnorm := (Complex.abs_re_eq_norm (z := z - (c : ℂ))).2 (by simpa using him)
  simp only [Complex.sub_re, Complex.ofReal_re, hr, abs_of_nonneg (sub_nonneg.mpr hge)] at hnorm
  linarith

theorem meridianLeft_notMem {c : ℝ} (hc : c = -1 ∨ c = 1 ∨ c = 3) (t : I) :
    meridianLeft c t ∉ punctures := by
  have h := meridianLeft_radius c t
  rcases hc with rfl | rfl | rfl <;> rintro (h0 | h0 | h0) <;>
    try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0] at h

theorem meridianRight_notMem {c : ℝ} (hc : c = -1 ∨ c = 1 ∨ c = 3) (t : I) :
    meridianRight c t ∉ punctures := by
  have h := meridianRight_radius c t
  rcases hc with rfl | rfl | rfl <;> rintro (h0 | h0 | h0) <;>
    try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0] at h

/-- Shifting an imaginary exponential by `-π i` negates it. -/
private theorem exp_sub_pi_mul_I (x : ℝ) :
    Complex.exp (((x - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((x : ℝ) : ℂ) * Complex.I) := by
  have h : (((x - Real.pi : ℝ) : ℂ) * Complex.I) =
      (((x : ℝ) : ℂ) * Complex.I) + (-(Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- Every meridian circle is the exact concatenation of its left and right semicircles. -/
theorem meridianCircle_eq_trans (c : ℝ) :
    meridianCircle c = (meridianLeft c).trans (meridianRight c) := by
  ext t
  simp only [meridianCircle, Path.coe_mk_mk, Path.trans_apply, meridianLeft, meridianRight]
  split_ifs with ht
  · rw [show Real.pi * (2 * (t : ℝ)) = 2 * Real.pi * (t : ℝ) by ring]
  · have hexp : Complex.exp (((Real.pi * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [show Real.pi * (2 * (t : ℝ) - 1) = 2 * Real.pi * (t : ℝ) - Real.pi by ring]
      exact exp_sub_pi_mul_I (2 * Real.pi * (t : ℝ))
    rw [hexp]
    push_cast
    ring

/-! ### Action of `halfTwist 1` on `artinP` -/

/-- The circle of `p` around `-1` lies inside the rigid-rotation disc of `halfTwist`. -/
theorem meridianCircleP_innerB (t : I) :
    Complex.normSq (meridianCircle (-1) t - 0) ≤ (3 / 2 : ℝ) ^ 2 := by
  have h := meridianCircle_norm_le (-1) 0 t
  norm_num at h
  rw [sub_zero, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (meridianCircle (-1) t)]

/-- On the circle of `p`, `halfTwist 1` is negation. -/
theorem halfTwist_meridianCircleP (t : I) :
    halfTwist 1 (meridianCircle (-1) t) = -meridianCircle (-1) t := by
  rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt (meridianCircleP_innerB t)]
  simp only [one_mul, Complex.exp_pi_mul_I]
  ring

/-- `halfTwist 1` sends the top of the `p` circle to the bottom of the `q` circle. -/
theorem halfTwist_meridianTopP : halfTwist 1 (meridianTop (-1)) = meridianBottom 1 := by
  rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt
    (by norm_num [meridianTop, Complex.normSq_apply])]
  simp only [one_mul, Complex.exp_pi_mul_I, meridianTop, meridianBottom]
  push_cast
  ring

/-- The half-twisted tail of `p`, running from `fiberBase` to `meridianBottom 1`. -/
noncomputable def halfTwistedTailP : Path fiberBase (meridianBottom 1) :=
  ((meridianTail (-1)).map (continuous_halfTwist 1)).cast
    (halfTwist_fiberBase 1).symm halfTwist_meridianTopP.symm

@[simp]
theorem halfTwistedTailP_apply (t : I) :
    halfTwistedTailP t = halfTwist 1 (meridianTail (-1) t) := rfl

theorem halfTwistedTailP_notMem (t : I) : halfTwistedTailP t ∉ punctures :=
  halfTwist_notMem (.inl rfl) (meridianTail_notMem (-1) t)

/-- Under `halfTwist 1`, `artinP` becomes `meridianRight 1 · meridianLeft 1` based by
`halfTwistedTailP`. -/
theorem mapPath_halfTwist_artinP :
    mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) artinP =
      basedLoop halfTwistedTailP ((meridianRight 1).trans (meridianLeft 1)) := by
  ext t
  change halfTwist 1 (artinP t) =
    (((halfTwistedTailP.trans ((meridianRight 1).trans (meridianLeft 1))).trans
      halfTwistedTailP.symm) t)
  simp only [artinP, artinMeridian, basedLoop, Path.trans_apply, Path.symm_apply,
    Function.comp_apply, halfTwistedTailP_apply]
  split_ifs with h1 h2 h3
  · rfl
  · rw [halfTwist_meridianCircleP]
    simp only [meridianCircle, meridianRight, Path.coe_mk_mk]
    rw [show Real.pi * (2 * (2 * (2 * (t : ℝ)) - 1)) =
      2 * Real.pi * (2 * (2 * (t : ℝ)) - 1) by ring]
    push_cast
    ring
  · rw [halfTwist_meridianCircleP]
    simp only [meridianCircle, meridianLeft, Path.coe_mk_mk]
    set u : ℝ := 2 * (2 * (t : ℝ)) - 1
    have hexp : Complex.exp (((Real.pi * (2 * u - 1) : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      rw [show Real.pi * (2 * u - 1) = 2 * Real.pi * u - Real.pi by ring]
      exact exp_sub_pi_mul_I (2 * Real.pi * u)
    rw [hexp]
    push_cast
    ring
  · rfl

/-! ### Slit-plane memberships for the pieces of `σ₁(p)` and `p q p⁻¹` -/

/-- Bounds on `profile r₀ r₁`: `smoothTransition` stays in `[0, 1]`. -/
theorem profile_nonneg (r₀ r₁ s : ℝ) : 0 ≤ profile r₀ r₁ s :=
  Real.smoothTransition.nonneg _

theorem profile_le_one (r₀ r₁ s : ℝ) : profile r₀ r₁ s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The half-twisted tail of `p` never crosses the cut `[-1, ∞)`. -/
theorem halfTwistedTailP_mem_leftSlit (s : I) :
    halfTwistedTailP s ∈ fiberLeftSlit (-1) := by
  set z := meridianTail (-1) s
  set w := halfTwist 1 z
  change w ∈ fiberLeftSlit (-1)
  by_cases him : w.im = 0
  · right
    have hz_im : 0 < z.im := meridianTail_im_pos (-1) s
    have hz_re : z.re ≤ 0 := by
      dsimp only [z, meridianTail]
      rw [segment_re]
      norm_num [fiberBase, meridianTop]
      linarith [s.property.1]
    have hr2 : (3 / 2 : ℝ) ^ 2 < Complex.normSq (z - 0) := by
      by_contra hle
      have hle' : Complex.normSq (z - 0) ≤ (3 / 2 : ℝ) ^ 2 := not_lt.mp hle
      have hw : w = -z := by
        dsimp [w]
        rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt hle']
        simp only [one_mul, Complex.exp_pi_mul_I]
        ring
      have : w.im < 0 := by
        rw [hw, Complex.neg_im]
        linarith
      linarith
    have hnorm : Complex.normSq (w - 0) = Complex.normSq (z - 0) :=
      normSq_twist_sub 0 (1 * Real.pi) twistProfile z
    rw [sub_zero, Complex.normSq_apply, him, mul_zero, add_zero] at hnorm
    set ϕ : ℝ := 1 * Real.pi * twistProfile (Complex.normSq (z - 0))
    have hprof0 : 0 ≤ twistProfile (Complex.normSq (z - 0)) :=
      profile_nonneg (3 / 2) 2 _
    have hprof1 : twistProfile (Complex.normSq (z - 0)) ≤ 1 :=
      profile_le_one (3 / 2) 2 _
    have hϕ0 : 0 ≤ ϕ := by
      dsimp only [ϕ]
      nlinarith [Real.pi_pos]
    have hϕpi : ϕ ≤ Real.pi := by
      dsimp only [ϕ]
      nlinarith [Real.pi_pos]
    have hsin : 0 ≤ Real.sin ϕ := Real.sin_nonneg_of_nonneg_of_le_pi hϕ0 hϕpi
    have hw_eq : w = z * Complex.exp ((ϕ : ℂ) * Complex.I) := by
      simp [w, halfTwist, twist, ϕ]
    have hw_im : z.re * Real.sin ϕ + z.im * Real.cos ϕ = 0 := by
      have := congrArg Complex.im hw_eq
      rw [him, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
      linarith
    have hcos : 0 ≤ Real.cos ϕ := by
      have : 0 ≤ z.im * Real.cos ϕ := by nlinarith
      exact nonneg_of_mul_nonneg_right this hz_im
    have hw_re : w.re ≤ 0 := by
      have := congrArg Complex.re hw_eq
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
      nlinarith
    nlinarith
  · exact .inl him

/-- The bottom segment between `-1 - i/8` and `1 - i/8` stays strictly in the lower half-plane. -/
noncomputable def bottomBridgePQ : Path (meridianBottom (-1)) (meridianBottom 1) :=
  Path.segment (meridianBottom (-1)) (meridianBottom 1)

theorem bottomBridgePQ_im_neg (t : I) : (bottomBridgePQ t).im < 0 := by
  rw [bottomBridgePQ, segment_im]
  norm_num [meridianBottom]

theorem bottomBridgePQ_notMem (t : I) : bottomBridgePQ t ∉ punctures := by
  have h := bottomBridgePQ_im_neg t
  rintro (h0 | h0 | h0) <;> try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0] at h

theorem meridianLeftP_mem_leftSlit (t : I) : meridianLeft (-1) t ∈ fiberLeftSlit (-1) := by
  by_cases him : (meridianLeft (-1) t).im = 0
  · have hre := re_eq_sub_of_left_radius (meridianLeft_radius (-1) t)
      (meridianLeft_re_le (-1) t) him
    exact .inr (by linarith)
  · exact .inl him

theorem meridianRightP_mem_doubleSlit (t : I) :
    meridianRight (-1) t ∈ fiberDoubleSlit (-1) 1 := by
  by_cases him : (meridianRight (-1) t).im = 0
  · have hre := re_eq_add_of_right_radius (meridianRight_radius (-1) t)
      (meridianRight_re_ge (-1) t) him
    exact .inr ⟨by linarith, by linarith⟩
  · exact .inl him

theorem meridianLeftQ_mem_doubleSlit (t : I) :
    meridianLeft 1 t ∈ fiberDoubleSlit (-1) 1 := by
  by_cases him : (meridianLeft 1 t).im = 0
  · have hre := re_eq_sub_of_left_radius (meridianLeft_radius 1 t)
      (meridianLeft_re_le 1 t) him
    exact .inr ⟨by linarith, by linarith⟩
  · exact .inl him

/-! ### Bundle homotopies and the second relation of (2.4) -/

/-- In `ℂ ∖ [-1, ∞)`, the half-twisted tail of `p` is homotopic to going down the `p` tail,
around the left semicircle of `p`, and across `bottomBridgePQ`. -/
theorem halfTwistedTailP_homotopic_bridge :
    (fibA halfTwistedTailP halfTwistedTailP_notMem wUL_mem).Homotopic
      (((fibA (meridianTail (-1)) (meridianTail_notMem (-1)) wUL_mem).trans
        (fibA (meridianLeft (-1)) (meridianLeft_notMem (.inl rfl)) wUL_mem)).trans
        (fibA bottomBridgePQ bottomBridgePQ_notMem wUL_mem)) := by
  rw [← fibA_trans, ← fibA_trans]
  refine fibA_homotopic_in (starConvex_fiberLeftSlit (-1)) fiberLeftSlit_neg_one_notMem
    _ _ _ _ halfTwistedTailP_mem_leftSlit ?_ wUL_mem
  exact path_trans_mem _ _
    (path_trans_mem _ _ (fun s ↦ .inl (meridianTail_im_pos (-1) s).ne') meridianLeftP_mem_leftSlit)
    (fun s ↦ .inl (bottomBridgePQ_im_neg s).ne)

/-- In `ℂ ∖ ((-∞, -1] ∪ [1, ∞))`, `bottomBridgePQ` is homotopic to completing the right
semicircle of `p`, returning to `3i`, descending the `q` tail, and traversing the left
semicircle of `q`. -/
theorem bottomBridgePQ_homotopic_middle :
    (fibA bottomBridgePQ bottomBridgePQ_notMem wUL_mem).Homotopic
      ((((fibA (meridianRight (-1)) (meridianRight_notMem (.inl rfl)) wUL_mem).trans
        (fibA (meridianTail (-1)) (meridianTail_notMem (-1)) wUL_mem).symm).trans
        (fibA (meridianTail 1) (meridianTail_notMem 1) wUL_mem)).trans
        (fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem)) := by
  erw [← fibA_symm, ← fibA_trans, ← fibA_trans, ← fibA_trans]
  refine fibA_homotopic_in (starConvex_fiberDoubleSlit (a := -1) (b := 1) (by norm_num))
    fiberDoubleSlit_neg_one_one_notMem _ _ _ _ (fun s ↦ .inl (bottomBridgePQ_im_neg s).ne)
    ?_ wUL_mem
  refine path_trans_mem _ _ (path_trans_mem _ _ (path_trans_mem _ _
    meridianRightP_mem_doubleSlit ?_) ?_) meridianLeftQ_mem_doubleSlit
  · exact fun s ↦ .inl (meridianTail_im_pos (-1) (unitInterval.symm s)).ne'
  · exact fun s ↦ .inl (meridianTail_im_pos 1 s).ne'

/-- Unfolding `bundleMeridian` into its tail and two semicircles in `BundleSpace`. -/
theorem bundleMeridian_eq_semicircles (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    bundleMeridian c hc =
      basedLoop (fibA (meridianTail c) (meridianTail_notMem c) wUL_mem)
        ((fibA (meridianLeft c) (meridianLeft_notMem hc) wUL_mem).trans
          (fibA (meridianRight c) (meridianRight_notMem hc) wUL_mem)) := by
  rw [bundleMeridian_eq_basedLoop]
  congr 1
  simp_rw [meridianCircle_eq_trans c]
  exact fibA_trans (meridianLeft c) (meridianRight c) (meridianLeft_notMem hc)
    (meridianRight_notMem hc) wUL_mem

/-- Expressing the half-twisted `p` loop in `BundleSpace` as a `basedLoop` at `meridianBottom 1`. -/
theorem fiberLoop_halfTwist_artinP_eq :
    fiberLoop
      (mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) artinP)
      (fun s ↦ halfTwist_notMem (.inl rfl) (artinMeridian_notMem (.inl rfl) s)) =
    basedLoop (fibA halfTwistedTailP halfTwistedTailP_notMem wUL_mem)
      ((fibA (meridianRight 1) (meridianRight_notMem (.inr (.inl rfl))) wUL_mem).trans
        (fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem)) := by
  dsimp only [fiberLoop]
  simp_rw [mapPath_halfTwist_artinP]
  rw [fibA_basedLoop halfTwistedTailP ((meridianRight 1).trans (meridianLeft 1))
    halfTwistedTailP_notMem
    (path_trans_mem (S := puncturesᶜ) _ _ (meridianRight_notMem (.inr (.inl rfl)))
      (meridianLeft_notMem (.inr (.inl rfl)))) wUL_mem, fibA_trans]

/-- Cancellation of an outgoing path followed by its inverse in `Path.Homotopic.Quotient`. -/
theorem quotient_trans_symm_cancel {X : Type*} [TopologicalSpace X] {x z w : X}
    (τ : Path x z) (v : Path.Homotopic.Quotient x w) :
    (Path.Homotopic.Quotient.mk τ).trans
      ((Path.Homotopic.Quotient.mk τ).symm.trans v) = v := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- Changing the basing tail by an endpoint-fixed homotopy preserves the based loop up to
homotopy. -/
theorem basedLoop_homotopic_tail {X : Type*} [TopologicalSpace X] {a b : X}
    {τ₁ τ₂ : Path a b} (hτ : τ₁.Homotopic τ₂) (u : Path b b) :
    (basedLoop τ₁ u).Homotopic (basedLoop τ₂ u) :=
  (hτ.hcomp (Path.Homotopic.refl u)).hcomp hτ.symm₂

/-- Auxiliary path-homotopy reassociation for `basedLoop (P · T_q · L_q) (R_q · L_q)`. -/
private theorem basedLoop_braid_p_reassoc {X : Type*} [TopologicalSpace X] {x tq bq : X}
    (P : Path x x) (Tq : Path x tq) (Lq : Path tq bq) (Rq : Path bq tq) :
    (basedLoop ((P.trans Tq).trans Lq) (Rq.trans Lq)).Homotopic
      ((P.trans (basedLoop Tq (Lq.trans Rq))).trans P.symm) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    quotient_trans_symm_cancel]

/-- **The second planar Artin comparison `σ₁(p) ≃ p q p⁻¹`** in the marked bundle fiber
(paper X l.734–739). -/
theorem artinP_halfTwist_homotopic :
    (fiberLoop
      (mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) artinP)
      (fun s ↦ halfTwist_notMem (.inl rfl) (artinMeridian_notMem (.inl rfl) s))).Homotopic
      ((bundleP.trans bundleQ).trans bundleP.symm) := by
  let P₀ : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, wUL)) :=
    basedLoop (fibA (meridianTail (-1)) (meridianTail_notMem (-1)) wUL_mem)
      ((fibA (meridianLeft (-1)) (meridianLeft_notMem (.inl rfl)) wUL_mem).trans
        (fibA (meridianRight (-1)) (meridianRight_notMem (.inl rfl)) wUL_mem))
  let Q₀ : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, wUL)) :=
    basedLoop (fibA (meridianTail 1) (meridianTail_notMem 1) wUL_mem)
      ((fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem).trans
        (fibA (meridianRight 1) (meridianRight_notMem (.inr (.inl rfl))) wUL_mem))
  have hP : bundleP = P₀ := bundleMeridian_eq_semicircles (-1) (.inl rfl)
  have hQ : bundleQ = Q₀ := bundleMeridian_eq_semicircles 1 (.inr (.inl rfl))
  have hTail : (fibA halfTwistedTailP halfTwistedTailP_notMem wUL_mem).Homotopic
      ((P₀.trans (fibA (meridianTail 1) (meridianTail_notMem 1) wUL_mem)).trans
        (fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem)) := by
    rw [← Path.Homotopic.Quotient.eq]
    have h1 := Path.Homotopic.Quotient.eq.2 halfTwistedTailP_homotopic_bridge
    have h2 := Path.Homotopic.Quotient.eq.2 bottomBridgePQ_homotopic_middle
    rw [h1]
    simp only [P₀, basedLoop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at h2 ⊢
    rw [h2]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  have hMain : (basedLoop (fibA halfTwistedTailP halfTwistedTailP_notMem wUL_mem)
      ((fibA (meridianRight 1) (meridianRight_notMem (.inr (.inl rfl))) wUL_mem).trans
        (fibA (meridianLeft 1) (meridianLeft_notMem (.inr (.inl rfl))) wUL_mem))).Homotopic
      ((P₀.trans Q₀).trans P₀.symm) :=
    (basedLoop_homotopic_tail hTail _).trans (basedLoop_braid_p_reassoc P₀ _ _ _)
  change (fiberLoop _ _).Homotopic ((bundleP.trans bundleQ).trans bundleP.symm)
  rw [fiberLoop_halfTwist_artinP_eq, hP, hQ]
  exact hMain

/-- The second relation of (2.4), `p · b ≃ b · (p q p⁻¹)`, for the explicit marked loops of
`BundleSpace` (paper X l.738–739). -/
theorem bundleP_trans_loopB_homotopic :
    (bundleP.trans loopB).Homotopic (loopB.trans ((bundleP.trans bundleQ).trans bundleP.symm)) := by
  exact (loopB_conj artinP (artinMeridian_notMem (.inl rfl))).trans
    ((Path.Homotopic.refl loopB).hcomp artinP_halfTwist_homotopic)

/-- The second braid relation persists after the corner filling (paper X l.738–743). -/
theorem bundleP_trans_loopB_homotopic_inO :
    ((bundleP.map bundleInclusion.continuous).trans
      (loopB.map bundleInclusion.continuous)).Homotopic
    ((loopB.map bundleInclusion.continuous).trans
      (((bundleP.map bundleInclusion.continuous).trans
        (bundleQ.map bundleInclusion.continuous)).trans
        (bundleP.map bundleInclusion.continuous).symm)) := by
  simpa only [Path.map_trans, Path.map_symm] using
    bundleP_trans_loopB_homotopic.map bundleInclusion

/-- The second field of `Pi1.BundleRel` holds unconditionally on the explicit marked loops
of `OSpace`, in the paper's path-order convention (paper X l.738–739). -/
theorem ospace_braid_p :
    (pathClass (loopB.map bundleInclusion.continuous))⁻¹ *
      pathClass (bundleP.map bundleInclusion.continuous) *
      pathClass (loopB.map bundleInclusion.continuous) =
      pathClass (bundleP.map bundleInclusion.continuous) *
        pathClass (bundleQ.map bundleInclusion.continuous) *
        (pathClass (bundleP.map bundleInclusion.continuous))⁻¹ := by
  simpa only [pathClass_trans, pathClass_symm, mul_assoc] using
    pathClass_conj bundleP_trans_loopB_homotopic_inO

end ExoticS4.KnotBar

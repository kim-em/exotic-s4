/-
Artin meridians in the punctured fiber of paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.TransportLoops

/-!
# Explicit fiber meridians

Paper X l.734–740 uses counterclockwise meridians of the three holes, with their tails
approached from above. The holes in `BundleSpace` are at `-1`, `1`, and `3`. We use radius
`1/8` and straight tails from `fiberBase = 3i` to the tops of these circles.
These definitions do not assert the Artin action; those path comparisons are additional
geometric obligations.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-- The top of the circle of radius `1/8` about a real puncture. -/
noncomputable def meridianTop (c : ℝ) : ℂ := (c : ℂ) + Complex.I / 8

/-- A counterclockwise circle of radius `1/8`, starting at its top. -/
noncomputable def meridianCircle (c : ℝ) : Path (meridianTop c) (meridianTop c) where
  toFun t := (c : ℂ) + (Complex.I / 8) *
    Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [meridianTop]
  target' := by simp [meridianTop, Complex.exp_two_pi_mul_I]

/-- The radius is constant, so these small circles miss every puncture. -/
theorem meridianCircle_radius (c : ℝ) (t : I) :
    ‖meridianCircle c t - (c : ℂ)‖ = 1 / 8 := by
  simp [meridianCircle, Complex.norm_exp]

/-- The meridian circles avoid all three punctures. -/
theorem meridianCircle_notMem {c : ℝ} (hc : c = -1 ∨ c = 1 ∨ c = 3) (t : I) :
    meridianCircle c t ∉ punctures := by
  have h := meridianCircle_radius c t
  rcases hc with rfl | rfl | rfl <;> rintro (h0 | h0 | h0) <;>
    try simp only [mem_singleton_iff] at h0
  all_goals norm_num [h0] at h

/-- Straight basing tail, lying in the upper half-plane. -/
noncomputable def meridianTail (c : ℝ) : Path fiberBase (meridianTop c) :=
  Path.segment fiberBase (meridianTop c)

/-- The tails stay strictly above the real punctures. -/
theorem meridianTail_im_pos (c : ℝ) (t : I) : 0 < (meridianTail c t).im := by
  rw [meridianTail, segment_im]
  norm_num [fiberBase, meridianTop] at ⊢
  linarith [t.property.2]

/-- Every point strictly above the real axis avoids the punctures. -/
theorem notMem_punctures_of_im_pos {f : ℂ} (hf : 0 < f.im) : f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num at hf

/-- The straight tails miss the punctures. -/
theorem meridianTail_notMem (c : ℝ) (t : I) : meridianTail c t ∉ punctures :=
  notMem_punctures_of_im_pos (meridianTail_im_pos c t)

/-- An explicit counterclockwise meridian with its straight Artin tail. -/
noncomputable def artinMeridian (c : ℝ) : Path fiberBase fiberBase :=
  basedLoop (meridianTail c) (meridianCircle c)

/-- The explicit meridians are paths in the punctured fiber. -/
theorem artinMeridian_notMem {c : ℝ} (hc : c = -1 ∨ c = 1 ∨ c = 3) (t : I) :
    artinMeridian c t ∉ punctures :=
  basedLoop_mem (S := puncturesᶜ) _ _ (meridianTail_notMem c) (meridianCircle_notMem hc) t

/-- The fiber meridian `p` at the hole `-1` (X l.734–739). -/
noncomputable def artinP : Path fiberBase fiberBase := artinMeridian (-1)

/-- The fiber meridian `q` at the hole `1` (X l.734–740). -/
noncomputable def artinQ : Path fiberBase fiberBase := artinMeridian 1

/-- The fiber meridian `y` at the hole `3` (X l.734–740). -/
noncomputable def artinY : Path fiberBase fiberBase := artinMeridian 3

/-- A useful upper bound for the circles relative to another real center. -/
theorem meridianCircle_norm_le (c d : ℝ) (t : I) :
    ‖meridianCircle c t - (d : ℂ)‖ ≤ 1 / 8 + ‖(c : ℂ) - (d : ℂ)‖ := by
  simpa only [dist_eq_norm, meridianCircle_radius] using
    dist_triangle (meridianCircle c t) (c : ℂ) (d : ℂ)

/-- The reverse triangle bound keeps the circles outside the other rotating disc. -/
theorem meridianCircle_norm_ge (c d : ℝ) (t : I) :
    ‖(c : ℂ) - (d : ℂ)‖ ≤ 1 / 8 + ‖meridianCircle c t - (d : ℂ)‖ := by
  simpa only [dist_eq_norm, norm_sub_rev (c : ℂ) (meridianCircle c t),
    meridianCircle_radius] using dist_triangle (c : ℂ) (meridianCircle c t) (d : ℂ)

/-- The small `y` circle lies inside the disc where the full twist is the identity. -/
theorem meridianCircleY_inner (t : I) :
    Complex.normSq (meridianCircle 3 t - 2) ≤ (3 / 2 : ℝ) ^ 2 := by
  have h := meridianCircle_norm_le 3 2 t
  norm_num at h
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (meridianCircle 3 t - 2)]

/-- The straight tail of `y` is outside the half-twist disc at `B`. -/
theorem meridianTailY_outerB (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (meridianTail 3 t - 0) := by
  simp only [sub_zero, Complex.normSq_apply, meridianTail, segment_re, segment_im]
  norm_num [fiberBase, meridianTop]
  nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]

/-- A circle stays outside a radius-two disc when the centers are at least `17/8` apart. -/
theorem meridianCircle_outer (c d : ℝ)
    (hcd : (17 / 8 : ℝ) ≤ ‖(c : ℂ) - (d : ℂ)‖) (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (meridianCircle c t - (d : ℂ)) := by
  have h := meridianCircle_norm_ge c d t
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (meridianCircle c t - (d : ℂ))]

/-- The straight tail of `p` stays outside the full-twist disc at `C`. -/
theorem meridianTailP_outerC (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (meridianTail (-1) t - 2) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, sub_zero, meridianTail, segment_re, segment_im]
  norm_num [fiberBase, meridianTop]
  nlinarith [sq_nonneg (3 - (t : ℝ) * (23 / 8)), t.property.1]

/-- The entire `y` meridian, including its tail, is fixed by the half-twist. -/
theorem artinY_halfTwist (t : I) : halfTwist 1 (artinY t) = artinY t :=
  basedLoop_mem (S := {f | halfTwist 1 f = f}) _ _
    (fun s ↦ halfTwist_of_outer 1 (meridianTailY_outerB s))
    (fun s ↦ halfTwist_of_outer 1 (meridianCircle_outer 3 0 (by norm_num) s)) t

/-- The entire `p` meridian, including its tail, is fixed by the full twist at `C`. -/
theorem artinP_fullTwist (t : I) : fullTwist 1 (artinP t) = artinP t :=
  basedLoop_mem (S := {f | fullTwist 1 f = f}) _ _
    (fun s ↦ fullTwist_of_outer 1 (meridianTailP_outerC s))
    (fun s ↦ fullTwist_of_outer 1 (meridianCircle_outer (-1) 2 (by norm_num) s)) t

end ExoticS4.KnotBar

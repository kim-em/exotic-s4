/-
Smooth radial coordinates for opening the product-bar puncture.
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth opening of a circular hole

A smooth increasing change of radius sends the exterior of a closed disk to
the complement of its center, with the identity near the edge of the polar
chart. We use it on each sheet of the rounded product bar (X l.624–632).
-/

public section

open Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private def radiusCutoff (a b r : ℝ) : ℝ :=
  a * Real.smoothTransition ((b - r) / (b - a))

/-- Collapse radius `a` to zero and fix every radius at least `b`. -/
def collapseRadius (a b r : ℝ) : ℝ :=
  r - radiusCutoff a b r

theorem collapseRadius_at_inner {a b : ℝ} (hab : a < b) : collapseRadius a b a = 0 := by
  simp [collapseRadius, radiusCutoff, sub_ne_zero.mpr hab.ne']

theorem collapseRadius_at_outer {a b r : ℝ} (hab : a < b) (hr : b ≤ r) :
    collapseRadius a b r = r := by
  simp [collapseRadius, radiusCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hab.le))]

private theorem radiusCutoff_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Antitone (radiusCutoff a b) := fun _ _ h ↦
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h b) (sub_nonneg.mpr hab.le))) ha

theorem collapseRadius_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictMono (collapseRadius a b) := fun _ _ h ↦
  show _ - _ < _ - _ from by linarith [radiusCutoff_antitone ha hab h.le]

private theorem radiusCutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (radiusCutoff a b) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const (b - a)))

theorem collapseRadius_contDiff (a b : ℝ) : ContDiff ℝ ∞ (collapseRadius a b) :=
  contDiff_id.sub (radiusCutoff_contDiff a b)

private theorem collapseRadius_deriv_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (r : ℝ) :
    0 < deriv (collapseRadius a b) r :=
  (show 0 < 1 - deriv (radiusCutoff a b) r by
    linarith [(radiusCutoff_antitone ha hab).deriv_nonpos (x := r)]).trans_eq
      (((hasDerivAt_id r).sub
        ((radiusCutoff_contDiff a b).differentiable (by simp) r).hasDerivAt).deriv.symm)

private theorem collapseRadius_surjective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Function.Surjective (collapseRadius a b) := fun r ↦ by
  exact (intermediate_value_Icc (le_trans (min_le_left r b) (le_max_left r b))
    (collapseRadius_contDiff a b).continuous.continuousOn
    (show r ∈ Icc (collapseRadius a b (min r b)) (collapseRadius a b (max r b)) from
      ⟨(sub_le_self _ (mul_nonneg ha (Real.smoothTransition.nonneg _))).trans
        (min_le_left _ _), (le_max_left _ _).trans_eq
        (collapseRadius_at_outer hab (le_max_right _ _)).symm⟩)).imp
    (fun _ h ↦ h.2)

/-- The increasing radius change and its inverse are both smooth. -/
def collapseRadiusDiffeomorph {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  IsLocalDiffeomorph.diffeomorphOfBijective
    (TauCeti.isLocalDiffeomorph_of_hasMFDerivAt_smulRight
    (collapseRadius_contDiff a b).contMDiff (by simp) (Module.finrank_self ℝ)
    (fun r ↦ (collapseRadius_deriv_pos ha hab r).ne')
    (fun r ↦ ((collapseRadius_contDiff a b).differentiable (by simp) r :
      DifferentiableAt ℝ (collapseRadius a b) r).hasDerivAt.hasFDerivAt.hasMFDerivAt))
    ⟨(collapseRadius_strictMono ha hab).injective,
      collapseRadius_surjective ha hab⟩

@[simp] theorem collapseRadiusDiffeomorph_apply {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (r : ℝ) :
    collapseRadiusDiffeomorph ha hab r = collapseRadius a b r := by rfl

end

end ExoticS4.KnotBar.ProductBar

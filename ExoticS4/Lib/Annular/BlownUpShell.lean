module

public import ExoticS4.Paper.Manifold.ProductBarSmoothRadius
import all ExoticS4.Paper.Manifold.ProductBarSmoothRadius
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Opening the boundary of a genuine input

In polar coordinates on the real blowup, radius zero still carries its sphere of
directions. Move the inner boundary of a shell from `a` to `d` while fixing the
outer wall at `b`. The result interpolates between collar extension and transport
by a diffeomorphism in the aritywise fiber comparison of F l.385–398.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.BlownUpShell

open ExoticS4.KnotBar.ProductBar Set
open scoped Manifold ContDiff

/-- Radial coordinate of the transported tangle, with its angle retained separately.
Here `d = a` gives the original exterior and `d = 0` reaches the blowup boundary. -/
def moveRadius (a b d r : ℝ) : ℝ :=
  r - (a - d) * Real.smoothTransition ((b - r) / (b - a))

/-- Translation of the doubled radial coordinate. -/
def translate (d : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun x := x + d
  invFun x := x - d
  left_inv := fun _ ↦ add_sub_cancel_right _ _
  right_inv := fun _ ↦ sub_add_cancel _ _
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := (contDiff_id.sub (contDiff_const (c := d))).contMDiff

/-- A diffeomorphism on the doubled radius line, including at the final blowup
boundary. The angular factor of the shell map is the identity (F l.388–393). -/
def radiusDiffeomorph {a b d : ℝ} (hd : d ≤ a) (hab : a < b) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  (((translate d).symm.trans
    (collapseRadiusDiffeomorph (sub_nonneg.mpr hd) (sub_lt_sub_right hab d))).trans (translate d))

theorem radiusDiffeomorph_apply {a b d : ℝ} (hd : d ≤ a) (hab : a < b) (r : ℝ) :
    radiusDiffeomorph hd hab r = moveRadius a b d r := by
  change collapseRadius (a - d) (b - d) (r - d) + d = _
  simp only [collapseRadius, radiusCutoff, moveRadius, sub_sub_sub_cancel_right]
  abel

/-- The profile depends smoothly on the chart walls and the remaining radius, also
when the remaining radius vanishes (F l.388–393). -/
theorem contDiffAt_moveRadius {a b d r : ℝ} (hab : a < b) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ ↦ moveRadius p.1 p.2.1 p.2.2.1 p.2.2.2)
      (a, b, d, r) := by
  unfold moveRadius
  fun_prop (disch := exact sub_ne_zero.mpr hab.ne')

@[simp] theorem moveRadius_start (a b r : ℝ) : moveRadius a b a r = r := by simp [moveRadius]

theorem moveRadius_inner {a b : ℝ} (hab : a < b) (d : ℝ) :
    moveRadius a b d a = d := by simp [moveRadius, sub_ne_zero.mpr hab.ne']

theorem moveRadius_outer {a b r : ℝ} (hab : a < b) (hr : b ≤ r) (d : ℝ) :
    moveRadius a b d r = r := by
  simp [moveRadius, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hab.le))]

theorem strictMono_moveRadius {a b d : ℝ} (hd : d ≤ a) (hab : a < b) :
    StrictMono (moveRadius a b d) := fun _ _ h ↦ by
  rw [← radiusDiffeomorph_apply hd hab, ← radiusDiffeomorph_apply hd hab]
  exact add_lt_add_left
    (collapseRadius_strictMono (sub_nonneg.mpr hd) (sub_lt_sub_right hab d)
      (sub_lt_sub_right h d)) d

/-- A jointly continuous increasing radial deformation of a closed shell
induces a homeomorphism of the total space even when the inner wall reaches
zero (F 388–398). -/
def shellHomeomorphOfProfile {a L : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hmono : ∀ d ≤ a, StrictMono (f d)) (ha : ∀ d, f d a = d) (hL : ∀ d, f d L = L) :
    Icc 0 a × Icc a L ≃ₜ {p : ℝ × ℝ // p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc p.1 L} :=
  let F (p : Icc 0 a × Icc a L) :
      {q : ℝ × ℝ // q.1 ∈ Icc 0 a ∧ q.2 ∈ Icc q.1 L} :=
    let m := (hmono p.1 p.1.property.2).monotone
    ⟨(p.1, f p.1 p.2), p.1.property,
      (ha _).symm.le.trans (m p.2.property.1), (m p.2.property.2).trans (hL _).le⟩
  have hc : Continuous F :=
    let h₁ := continuous_subtypeVal.comp (continuous_fst (X := Icc 0 a) (Y := Icc a L))
    let h₂ := continuous_subtypeVal.comp (continuous_snd (X := Icc 0 a) (Y := Icc a L))
    (h₁.prodMk (hf.comp (h₁.prodMk h₂))).subtype_mk _
  have hi : Function.Injective F := fun ⟨d, r⟩ ⟨e, s⟩ h ↦ by
    obtain rfl : d = e := Subtype.ext (congrArg (fun z ↦ z.val.1) h)
    exact Prod.ext rfl (Subtype.ext ((hmono d d.property.2).injective
      (congrArg (fun z ↦ z.val.2) h)))
  have hs : Function.Surjective F := fun ⟨⟨d, x⟩, hd, hx⟩ ↦ by
    have hcont : Continuous (f d) := hf.comp (continuous_const.prodMk continuous_id)
    have himage := hcont.image_Icc_of_strictMono (a := a) (b := L) (hmono d hd.2)
    have hmem : x ∈ f d '' Icc a L := by
      simpa only [himage, ha, hL] using hx
    exact hmem.elim fun r ⟨hr, he⟩ ↦ ⟨(⟨d, hd⟩, ⟨r, hr⟩), Subtype.ext (Prod.ext rfl he)⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi, hs⟩) hc

/-- All intermediate shells over the remaining radius, including the zero face
(F 388–398). The directions are a separate factor and remain unchanged. -/
def shellHomeomorph {a b : ℝ} (hab : a < b) :
    Icc 0 a × Icc a b ≃ₜ {p : ℝ × ℝ // p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc p.1 b} :=
  shellHomeomorphOfProfile (moveRadius a b) (by unfold moveRadius; fun_prop)
    (fun _ hd => strictMono_moveRadius hd hab) (moveRadius_inner hab) (moveRadius_outer hab le_rfl)

end ExoticS4.Annular.BlownUpShell

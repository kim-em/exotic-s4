import ExoticS4.Lib.Gluing.CutGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The regular cut from a signed collar

A middle collar carries the common height of the two banks. A smooth
saturation extends it by the appropriate constant on each bank, preserving
the zero level and its derivative (X l.457–462, 711–715).
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

private def cutSaturation (t : ℝ) : ℝ :=
  t + (1 - t) * Real.smoothTransition (4 * t - 1) - (1 + t) * Real.smoothTransition (-4 * t - 1)

private theorem cutSaturation_smooth : ContDiff ℝ ∞ cutSaturation := by
  unfold cutSaturation
  fun_prop

private theorem cutSaturation_near_zero {t : ℝ} (ht₁ : -(1 / 4 : ℝ) < t) (ht₂ : t < 1 / 4) :
    cutSaturation t = t := by
  rw [cutSaturation, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : -4 * t - 1 ≤ 0)]
  ring

private theorem cutSaturation_one {t : ℝ} (ht : 1 / 2 ≤ t) : cutSaturation t = 1 := by
  rw [cutSaturation, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1),
    Real.smoothTransition.zero_of_nonpos (by linarith : -4 * t - 1 ≤ 0)]
  ring

private theorem cutSaturation_neg (t : ℝ) : cutSaturation (-t) = -cutSaturation t := by
  unfold cutSaturation
  rw [show 4 * -t - 1 = -4 * t - 1 by ring, show -4 * -t - 1 = 4 * t - 1 by ring]
  ring

private theorem cutSaturation_neg_one {t : ℝ} (ht : t ≤ -(1 / 2 : ℝ)) : cutSaturation t = -1 := by
  have h := cutSaturation_one (t := -t) (by linarith)
  rw [cutSaturation_neg] at h
  linarith

private theorem cutSaturation_pos {t : ℝ} (ht : 0 < t) : 0 < cutSaturation t := by
  rw [cutSaturation, Real.smoothTransition.zero_of_nonpos (by linarith : -4 * t - 1 ≤ 0)]
  let β := Real.smoothTransition (4 * t - 1)
  have hβ₀ : 0 ≤ β := Real.smoothTransition.nonneg _
  have hβ₁ : β ≤ 1 := Real.smoothTransition.le_one _
  rcases eq_or_lt_of_le hβ₀ with h | h
  · change 0 < t + (1 - t) * β - (1 + t) * 0
    rw [← h]
    simpa
  · have h' : 0 ≤ t * (1 - β) := mul_nonneg ht.le (sub_nonneg.mpr hβ₁)
    change 0 < t + (1 - t) * β - (1 + t) * 0
    linarith

private theorem cutSaturation_neg_of_neg {t : ℝ} (ht : t < 0) : cutSaturation t < 0 := by
  have hp := cutSaturation_pos (neg_pos.mpr ht)
  rw [cutSaturation_neg] at hp
  exact neg_pos.mp hp

private theorem cutSaturation_zero_iff (t : ℝ) : cutSaturation t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    rcases lt_trichotomy t 0 with h | h | h
    · exact False.elim ((cutSaturation_neg_of_neg h).ne ht)
    · exact h
    · exact False.elim ((cutSaturation_pos h).ne' ht)
  · rintro rfl
    exact cutSaturation_near_zero (by norm_num) (by norm_num)

/-- Open collar and bank charts for the signed separating height. The overlap
inequalities specify where the collar height has already reached each bank
(X l.457–462, 711–715). -/
structure SignedCutCollar (X : ClosedSmooth4) where
  /-- The open collar chart containing the entire intended cut. -/
  middle : TopologicalSpace.Opens X
  /-- The open region on the negative side, beyond the central collar. -/
  negativeBank : TopologicalSpace.Opens X
  /-- The open region on the positive side, beyond the central collar. -/
  positiveBank : TopologicalSpace.Opens X
  cover : ∀ x : X, x ∈ middle ∨ x ∈ negativeBank ∨ x ∈ positiveBank
  disjoint_banks : Disjoint (negativeBank : Set X) positiveBank
  /-- The signed coordinate on the collar, with zero level at the cut. -/
  height : X → ℝ
  smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ height middle
  negative_overlap : ∀ x ∈ middle, x ∈ negativeBank → height x ≤ -(1 / 2 : ℝ)
  positive_overlap : ∀ x ∈ middle, x ∈ positiveBank → 1 / 2 ≤ height x
  regular : ∀ x ∈ middle, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0
  nonempty : ∃ x ∈ middle, height x = 0

namespace SignedCutCollar

variable {X : ClosedSmooth4} (C : SignedCutCollar X)

private def pastedHeight (x : X) : ℝ := by
  classical
  exact if x ∈ C.middle then cutSaturation (C.height x) else if x ∈ C.negativeBank then -1 else 1

private theorem pastedHeight_middle {x : X} (hx : x ∈ C.middle) :
    C.pastedHeight x = cutSaturation (C.height x) := by simp [pastedHeight,hx]

private theorem pastedHeight_negative {x : X} (hx : x ∈ C.negativeBank) : C.pastedHeight x = -1 := by
  by_cases hm : x ∈ C.middle
  · rw [C.pastedHeight_middle hm, cutSaturation_neg_one (C.negative_overlap x hm hx)]
  · simp [pastedHeight, hm, hx]

private theorem pastedHeight_positive {x : X} (hx : x ∈ C.positiveBank) : C.pastedHeight x = 1 := by
  by_cases hm : x ∈ C.middle
  · rw [C.pastedHeight_middle hm, cutSaturation_one (C.positive_overlap x hm hx)]
  · have hn : x ∉ C.negativeBank := fun hn ↦ Set.disjoint_left.mp C.disjoint_banks hn hx
    simp [pastedHeight, hm, hn]

private theorem pastedHeight_zero_iff (x : X) : C.pastedHeight x = 0 ↔ x ∈ C.middle ∧ C.height x = 0 := by
  by_cases hx : x ∈ C.middle
  · rw [C.pastedHeight_middle hx, cutSaturation_zero_iff]
    simp only [hx,true_and]
  · simp [pastedHeight,hx]
    split_ifs <;> norm_num

private theorem pastedHeight_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ C.pastedHeight := by
  intro x
  rcases C.cover x with hm | hn | hp
  · exact ((cutSaturation_smooth.contMDiff.comp_contMDiffOn C.smooth).congr
      (fun _ h ↦ C.pastedHeight_middle h)).contMDiffAt (C.middle.isOpen.mem_nhds hm)
  · exact (contMDiffOn_const.congr fun _ h ↦ C.pastedHeight_negative h).contMDiffAt
      (C.negativeBank.isOpen.mem_nhds hn)
  · exact (contMDiffOn_const.congr fun _ h ↦ C.pastedHeight_positive h).contMDiffAt
      (C.positiveBank.isOpen.mem_nhds hp)

/-- The signed collar gives a regular cut. The height equals the original
collar height near the zero level (X l.457–462, 711–715). -/
def cut : Cut X where
  f := C.pastedHeight
  smooth := C.pastedHeight_smooth
  regular := by
    intro x hx
    obtain ⟨hm,hz⟩ := (C.pastedHeight_zero_iff x).mp hx
    have hcont := C.smooth.continuousOn.continuousAt (C.middle.isOpen.mem_nhds hm)
    have hloc : C.pastedHeight =ᶠ[𝓝 x] C.height := by
      filter_upwards [C.middle.isOpen.mem_nhds hm,
        hcont.eventually (Ioo_mem_nhds (show -(1 / 4 : ℝ) < C.height x by rw [hz]; norm_num)
          (show C.height x < 1 / 4 by rw [hz]; norm_num))] with y hy hv
      exact (C.pastedHeight_middle hy).trans (cutSaturation_near_zero hv.1 hv.2)
    rw [hloc.mfderiv_eq]
    exact C.regular x hm hz
  nonempty := by
    obtain ⟨x,hx,hz⟩ := C.nonempty
    exact ⟨x,(C.pastedHeight_zero_iff x).mpr ⟨hx,hz⟩⟩

/-- The cut face is exactly the collar's zero level. -/
theorem cut_face (x : X) : x ∈ C.cut.Face ↔ x ∈ C.middle ∧ C.height x = 0 :=
  C.pastedHeight_zero_iff x

/-- The negative bank lies strictly on the negative side of the cut. -/
theorem cut_neg {x : X} (hx : x ∈ C.negativeBank) : C.cut.f x < 0 := by
  change C.pastedHeight x < 0
  rw [C.pastedHeight_negative hx]
  norm_num

/-- The positive bank lies strictly on the positive side of the cut. -/
theorem cut_pos {x : X} (hx : x ∈ C.positiveBank) : 0 < C.cut.f x := by
  change 0 < C.pastedHeight x
  rw [C.pastedHeight_positive hx]
  norm_num

end SignedCutCollar

end ExoticS4.KnotBar

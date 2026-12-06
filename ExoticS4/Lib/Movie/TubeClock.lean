/-
Height clocks whose range stays inside a selected tube window (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.ExactSpatialExtension
import Mathlib.Analysis.Convex.Basic

@[expose] public noncomputable section

namespace ExoticS4.Movie.SlabClock

open Set Filter Function
open scoped Manifold ContDiff Topology

/-- F l.587–598: the stationary clock stays in one compact subwindow of the
padded tube and equals actual height near the CLOSED band, including its ends.
Its compact support also stays inside that same selected subwindow. -/
theorem exists_near_band_with_range {l a b r : ℝ} (hla : l < a) (hab : a ≤ b) (hbr : b < r) :
    ∃ κ : SlabClock a b, κ.window ⊆ Icc l r ∧
      (∀ s, κ.clock s ∈ Icc l r) ∧ (∀ᶠ s in 𝓝ˢ (Icc a b), κ.clock s = s) := by
  obtain ⟨ρ, hnear, hout, hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℝ) (n := ⊤) (s := Icc a b) (t := Icc l r) isClosed_Icc
    (by simpa only [interior_Icc] using
      (show Icc a b ⊆ Ioo l r from fun s hs => ⟨hla.trans_le hs.1, hs.2.trans_lt hbr⟩))
  have hts : tsupport (ρ : ℝ → ℝ) ⊆ Icc l r :=
    (closure_minimal (support_subset_iff'.mpr hout) isClosed_Icc)
  let κ := ofCutoff ρ.contMDiff.contDiff (HasCompactSupport.intro isCompact_Icc hout)
    (fun s hs => hnear.self_of_nhdsSet s hs)
  refine ⟨κ, hts, ?_, hnear.mono (fun s hs => by simp [κ, ofCutoff, hs])⟩
  intro s
  by_cases hs : s ∈ Icc l r
  · exact (convex_Icc l r).add_smul_sub_mem ⟨hla.le, hab.trans hbr.le⟩ hs (hρ s)
  · simpa only [κ, ofCutoff, hout s hs, zero_mul, add_zero] using
      (show a ∈ Icc l r from ⟨hla.le, hab.trans hbr.le⟩)

end ExoticS4.Movie.SlabClock

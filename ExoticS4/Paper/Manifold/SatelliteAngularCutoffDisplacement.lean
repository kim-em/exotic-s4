import ExoticS4.Paper.Manifold.SatelliteRoundedRimAngularCompression

/-!
# Uniform displacement of an angularly compressed lift

On a fixed compact set of angles, a continuous planar lift and its signed-depth
compression become uniformly close as the depth bound shrinks
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open Set

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

open private depth_bound from ExoticS4.Paper.Manifold.SatelliteRoundedRimAngularCompression

private abbrev Plane := ℝ × ℝ

/-- Given a lift continuous on a closed strip with compact angular projection and a positive
tolerance, shrink the strip so that every compression with absolute depth bounded by the
original depth has displacement below the tolerance
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
private theorem exists_angularCompressLift_dist_lt {C : Set ℝ} (hC : IsCompact C)
    {r : ℝ} (hr : 0 < r)
    {T : Plane → Plane} (hT : ContinuousOn T (C ×ˢ Icc (-r) r)) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ r ∧ ∀ (k : Plane → ℝ), ∀ v ∈ C ×ˢ Icc (-δ) δ,
      |k v| ≤ |v.2| → dist (angularCompressLift c k T v) (T v) < ε := by
  obtain ⟨ρ, hρ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((hC.prod isCompact_Icc).uniformContinuousOn_of_continuous hT) (ε / 2) (half_pos hε)
  let δ := min r (min (ρ / 4) (ε / (4 * (|c| + 1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r := min_le_left ..
  have hδρ : δ ≤ ρ / 4 := (min_le_right ..).trans (min_le_left ..)
  have hδε : δ ≤ ε / (4 * (|c| + 1)) := (min_le_right ..).trans (min_le_right ..)
  have hδε' : δ * (4 * (|c| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hδε
  refine ⟨δ, hδ, hδr, ?_⟩
  intro k v hv hk
  have hvδ : |v.2| ≤ δ := abs_le.mpr hv.2
  have hv' : v ∈ C ×ˢ Icc (-r) r := ⟨hv.1, abs_le.mp (hvδ.trans hδr)⟩
  have hk' : (v.1, k v) ∈ C ×ˢ Icc (-r) r := ⟨hv.1, abs_le.mp (hk.trans (hvδ.trans hδr))⟩
  have hdepth : |v.2 - k v| ≤ 2 * δ := calc
    |v.2 - k v| ≤ |v.2| + |k v| := abs_sub ..
    _ ≤ 2 * δ := by linarith
  have hinput : dist (v.1, k v) v < ρ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hρ, ?_⟩
    change dist (k v) v.2 < ρ
    rw [Real.dist_eq, abs_sub_comm]
    exact hdepth.trans_lt (by linarith)
  let w : Plane := (0, c * (v.2 - k v))
  have hw : ‖w‖ ≤ ε / 2 := by
    rw [Prod.norm_def]
    change max ‖(0 : ℝ)‖ ‖c * (v.2 - k v)‖ ≤ ε / 2
    rw [norm_zero, max_le_iff, Real.norm_eq_abs, abs_mul]
    refine ⟨(half_pos hε).le, ?_⟩
    calc
      |c| * |v.2 - k v| ≤ |c| * (2 * δ) := mul_le_mul_of_nonneg_left hdepth (abs_nonneg c)
      _ ≤ ε / 2 := by nlinarith
  calc
    dist (angularCompressLift c k T v) (T v) ≤
        dist (T (v.1, k v) + w) (T (v.1, k v)) + dist (T (v.1, k v)) (T v) :=
      dist_triangle _ _ _
    _ = ‖w‖ + dist (T (v.1, k v)) (T v) := by rw [dist_eq_norm, add_sub_cancel_left]
    _ < ε := by linarith [hclose (v.1, k v) hk' v hv' hinput]

/-- Given a lift continuous on a closed strip with compact angular projection, an angular
cutoff with values in `[0, 1]`, and a positive tolerance, shrink the strip so that the
displacement is below the tolerance for every compression radius
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_angularCompressLift_cutoff_dist_lt {C : Set ℝ} (hC : IsCompact C) {r : ℝ}
    (hr : 0 < r) {T : Plane → Plane} (hT : ContinuousOn T (C ×ˢ Icc (-r) r)) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) (η : ℝ → ℝ) (hη : ∀ x ∈ C, η x ∈ Icc 0 1) :
    ∃ δ > 0, δ ≤ r ∧ ∀ (a : ℝ), ∀ v ∈ C ×ˢ Icc (-δ) δ,
      dist (angularCompressLift c (angularCutoffDepth a η) T v) (T v) < ε := by
  obtain ⟨δ, hδ, hδr, hclose⟩ := exists_angularCompressLift_dist_lt hC hr hT c hε
  refine ⟨δ, hδ, hδr, fun a v hv ↦ hclose _ v hv ?_⟩
  exact depth_bound a v (hη _ hv.1).1 (hη _ hv.1).2

end ExoticS4.KnotBar.SignedDepth

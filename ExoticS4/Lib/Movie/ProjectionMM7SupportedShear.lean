module

public import ExoticS4.Lib.Movie.ProjectionMM7SplitGraph

/-!
# Compactly supported framed changes of lateral coordinate

F lines 596–601. An arbitrary centered smooth lateral shear can be localized
while fixing every base coordinate globally. Subdivide its displacement into
finitely many small steps. A single compact neighborhood supports all steps,
and their entire composite agrees with the shear on a common central germ.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionBranch.MM7.SplitGraph

open Filter Set Metric TauCeti
open scoped ContDiff Manifold Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]

private def repeatMotion (Φ : Diffeotopy 𝓘(ℝ, V × ℝ) ∞ (V × ℝ)) :
    ℕ → Diffeotopy 𝓘(ℝ, V × ℝ) ∞ (V × ℝ)
  | 0 => .refl _ _ _
  | n + 1 => (repeatMotion Φ n).trans Φ

/-- A smooth centered shear of the lateral coordinate agrees throughout its
whole path with a compactly supported ambient diffeotopy on a common germ.
The other coordinates are fixed globally, including on the cutoff annulus. -/
theorem exists_supported_shear {d : V → ℝ} (hd : ContDiff ℝ ∞ d) (h0 : d 0 = 0)
    {U : Set (V × ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, V × ℝ) ∞ (V × ℝ)) (K : Set (V × ℝ)),
      IsCompact K ∧ K ⊆ U ∧ (∀ t z, z ∉ K → Φ (t, z) = z) ∧
      (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z in 𝓝 0, ∀ t : unitInterval,
        Φ (t, z) = (z.1, z.2 + (unitInterval.smoothTransition t : ℝ) * d z.1) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨χ, hχ, _, hone, hc, hs⟩ :=
    (isCompact_singleton (x := (0 : V × ℝ))).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_ball (singleton_subset_iff.mpr (mem_ball_self hr))
  let g (z : V × ℝ) : V × ℝ := (0, χ z * d z.1)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk (hχ.mul (hd.comp contDiff_fst))
  have hgs : tsupport g ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro z hz
    by_contra h
    exact hz (by simp [g, image_eq_zero_of_notMem_tsupport h])
  obtain ⟨ε, hε, hsmall⟩ := HeightGraph.exists_supportedDisplacement hg
    (isCompact_closedBall (0 : V × ℝ) r) isOpen_ball (inter_subset_right.trans (hgs.trans hs))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let N := n + 1
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  let a := (N : ℝ)⁻¹
  have ha : ‖a‖ < ε := by
    rw [Real.norm_of_nonneg (by dsimp [a]; positivity)]
    simpa [a, N, one_div] using hn
  obtain ⟨Ψ, _, _, _, hfix, hstep⟩ := hsmall a ha
  have step (t : unitInterval) (z : V × ℝ) :
      Ψ (t, z) = (z.1, z.2 + (unitInterval.smoothTransition t : ℝ) * a * (χ z * d z.1)) := by
    by_cases hz : z ∈ closedBall 0 r
    · rw [hstep t z hz]
      exact Prod.ext (by simp [g]) (by simp [g])
    · have hx : z ∉ ball 0 r := fun h => hz (ball_subset_closedBall h)
      simp [hfix t z hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  have fixed (j : ℕ) (t : unitInterval) (z : V × ℝ) (hz : z ∉ tsupport χ) :
      repeatMotion Ψ j (t, z) = z := by
    induction j with
    | zero => simp [repeatMotion]
    | succ j ih => simp [repeatMotion, ih, step, image_eq_zero_of_notMem_tsupport hz]
  have base (j : ℕ) (t : unitInterval) (z : V × ℝ) :
      (repeatMotion Ψ j (t, z)).1 = z.1 := by
    induction j with
    | zero => simp [repeatMotion]
    | succ j ih => simpa [repeatMotion, step] using ih
  obtain ⟨R, hR, hcore⟩ := Metric.mem_nhds_iff.mp (hone 0 (mem_singleton 0))
  have near : ∀ᶠ z : V × ℝ in 𝓝 0, ‖z‖ + |d z.1| < R :=
    (continuous_norm.add (hd.continuous.comp continuous_fst).abs).continuousAt.eventually_lt
      continuousAt_const (by simpa [h0] using hR)
  refine ⟨repeatMotion Ψ N, tsupport χ, hc, hs.trans hrU, fixed N, base N, ?_⟩
  filter_upwards [near] with z hz t
  let τ : ℝ := unitInterval.smoothTransition t
  have iter (j : ℕ) (hj : j ≤ N) :
      repeatMotion Ψ j (t, z) = (z.1, z.2 + (j : ℝ) * a * τ * d z.1) := by
    induction j with
    | zero => simp [repeatMotion]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hj1 : (j : ℝ) * a ≤ 1 := by
        dsimp [a]
        apply (mul_inv_le_iff₀ hN).mpr
        simpa only [one_mul, Nat.cast_le] using hj'
      have hja : (0 : ℝ) ≤ j * a := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hN.le)
      have hj0 := mul_nonneg hja (show 0 ≤ τ from (unitInterval.smoothTransition t).prop.1)
      have hjτ : (j : ℝ) * a * τ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (unitInterval.smoothTransition t).prop.2 hja).trans
          (by simpa using hj1)
      let w : V × ℝ := (z.1, z.2 + (j : ℝ) * a * τ * d z.1)
      have hw : χ w = 1 := by
        apply hcore
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        refine ⟨lt_of_le_of_lt (norm_fst_le z) (by linarith [abs_nonneg (d z.1)]), ?_⟩
        calc
          ‖w.2‖ ≤ ‖z.2‖ + |(j : ℝ) * a * τ| * |d z.1| := by
            simpa only [w, Real.norm_eq_abs, abs_mul] using
              norm_add_le z.2 ((j : ℝ) * a * τ * d z.1)
          _ ≤ ‖z‖ + |d z.1| := by
            rw [abs_of_nonneg hj0]
            exact add_le_add (norm_snd_le z) (mul_le_of_le_one_left (abs_nonneg _) hjτ)
          _ < R := hz
      rw [repeatMotion, Diffeotopy.trans_apply, ih hj', step]
      simp only [w] at hw
      rw [hw]
      push_cast
      congr 1
      ring
  simpa [a, hN.ne', τ] using iter N le_rfl

/-- Coordinates held fixed by the ambient shear, in order: (outer time,
movie height), (second planar coordinate, signed depth). -/
abbrev Axes := (ℝ × ℝ) × (ℝ × ℝ)

/-- Reassemble the four physical ambient coordinates from the fixed axes
and the moving lateral coordinate. -/
def ambient (z : Axes × ℝ) : HeightGraph.Ambient :=
  ((z.2, z.1.2.1, z.1.1.2), z.1.2.2)

/-- The supported comparison on a split chart fixes the actual movie height,
outer parameter, second planar coordinate and depth globally. It agrees with
the entire framed shear on one common germ for all deformation times. -/
theorem exists_supported_framed_shear {A B : Base → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0) {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {U : Set (Axes × ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, Axes × ℝ) ∞ (Axes × ℝ)) (K : Set (Axes × ℝ)),
      IsCompact K ∧ K ⊆ U ∧ (∀ t z, z ∉ K → Φ (t, z) = z) ∧
      (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z in 𝓝 0,
        (∀ t : unitInterval, ambient (Φ (t, z)) =
          shear (unitInterval.smoothTransition t) A B h z.1.1.1 (ambient z)) ∧
        HeightGraph.normal (fun p => h (p.1, p.2 ^ 2)) z.1.1.1 (ambient (Φ.final z)) =
          normal A B z.1.1.1 (ambient z) := by
  let d (p : Axes) := (p.1.2 - h (p.1.1, p.2.2 ^ 2)) * p.2.2 -
    lateral A B p.1.1 p.1.2 p.2.2
  have hd : ContDiff ℝ ∞ d := by dsimp [d, lateral]; fun_prop
  have hd0 : d 0 = 0 := by
    simpa [d, lateral] using (show A (0, 0, 0) = 0 from hA0)
  obtain ⟨Φ, K, hc, hKU, hfix, haxes, hnear⟩ := exists_supported_shear hd hd0 hU
  refine ⟨Φ, K, hc, hKU, hfix, haxes, hnear.mono fun z hz => ?_⟩
  have he (t : unitInterval) : ambient (Φ (t, z)) =
      shear (unitInterval.smoothTransition t) A B h z.1.1.1 (ambient z) := by rw [hz]; rfl
  exact ⟨he, by simp only [Diffeotopy.final_apply, he, unitInterval.smoothTransition_one,
    Set.Icc.coe_one, shear_normal]⟩

end ExoticS4.Movie.ProjectionBranch.MM7.SplitGraph

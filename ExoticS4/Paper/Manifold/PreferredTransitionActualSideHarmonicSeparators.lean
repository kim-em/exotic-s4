import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuliAssembly
import ExoticS4.Paper.Manifold.PreferredTransitionHarmonicSeparator

/-! # Harmonic separators on the two actual side annuli -/

open Function InnerProductSpace Metric Set Topology TauCeti

namespace ExoticS4.KnotBar.Satellite

open private multiplyDepth rescaleDepth rescaleDepth_zero rescaleDepth_strictMono
  exists_rescaleDepth_eq signedBufferCoordinates signedBufferCoordinates_isOpenEmbedding
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuliAssembly

private theorem exists_signed_buffer_openEmbedding {L R orientation s : ℝ}
    (hR : 0 < R) (hRL : R < L) (hs : s = 1 ∨ s = -1)
    (horientation : orientation = 1 ∨ orientation = -1)
    {E : preferredTransitionCuffBuffer L → Circle × ℝ}
    (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hneg : ∀ q : preferredTransitionCuffBuffer L, q.val.2 < 0 → orientation * (E q).2 < 0)
    (hpos : ∀ q : preferredTransitionCuffBuffer L, 0 < q.val.2 → 0 < orientation * (E q).2) :
    ∃ (J : Circle × ℝ → Circle × ℝ) (a : ℝ), IsOpenEmbedding J ∧ 0 < a ∧
      (∀ w, J (w, 0) = (w, 0)) ∧ (∀ q, 0 < (J q).2 ↔ 0 < q.2) ∧
      ∀ w : Circle, J (w, a) =
        let p := preferredTransitionCuffCoordinates E (w, s * R)
        (p.1, (s * orientation) * p.2) := by
  let C := preferredTransitionCuffCoordinates E
  let hL := hR.trans hRL
  let signedOrientation := s * orientation
  have hs₂ : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsignedNe : signedOrientation ≠ 0 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num [signedOrientation]
  let D := multiplyDepth signedOrientation hsignedNe
  let S := signedBufferCoordinates hL hs
  let J := D ∘ E ∘ S
  have hJ := D.isOpenEmbedding.comp (hE.comp (signedBufferCoordinates_isOpenEmbedding hL hs))
  have hzero (w : Circle) : J (w, 0) = (w, 0) := by
    have hS : (S (w, 0)).val = (w, 0) := by
      change (w, s * rescaleDepth L 0) = (w, 0)
      rw [rescaleDepth_zero, mul_zero]
    have hEw : E (S (w, 0)) = (w, 0) := by
      have h₀ : |(0 : ℝ)| < L := by simpa only [abs_zero] using hL
      rw [show S (w, 0) = ⟨(w, 0), h₀⟩ from Subtype.ext hS, hE₀]
    change D (E (S (w, 0))) = (w, 0)
    rw [hEw]
    exact Prod.ext rfl (mul_zero signedOrientation)
  have horient (q : preferredTransitionCuffBuffer L) :
      0 < signedOrientation * (E q).2 ↔ 0 < s * q.val.2 := by
    rcases lt_trichotomy q.val.2 0 with hq | hq | hq
    · have h := hneg q hq
      rcases hs with rfl | rfl <;> simp [signedOrientation, hq.not_gt, h.not_gt, hq, h]
    · have hEq : E q = (q.val.1, 0) := by
        have h₀ : |(0 : ℝ)| < L := by simpa only [abs_zero] using hL
        have he : q = ⟨(q.val.1, 0), h₀⟩ := Subtype.ext (Prod.ext rfl hq)
        exact (congrArg E he).trans (hE₀ _ _)
      simp [hq, hEq]
    · have h := hpos q hq
      rcases hs with rfl | rfl <;> simp [signedOrientation, not_lt_of_gt hq, not_lt_of_gt h, hq, h]
  have hJpos (q : Circle × ℝ) : 0 < (J q).2 ↔ 0 < q.2 := by
    change 0 < signedOrientation * (E (S q)).2 ↔ 0 < q.2
    rw [horient]
    change 0 < s * (s * rescaleDepth L q.2) ↔ _
    rw [← mul_assoc, hs₂, one_mul]
    simpa only [rescaleDepth_zero] using
      (show rescaleDepth L 0 < rescaleDepth L q.2 ↔ (0 : ℝ) < q.2 from
        (rescaleDepth_strictMono hL).lt_iff_lt)
  obtain ⟨a, ha, hRa⟩ := exists_rescaleDepth_eq hR hRL
  have hJout (w : Circle) : J (w, a) = D (C (w, s * R)) := by
    change D (E (S (w, a))) = D (C (w, s * R))
    have hS : (S (w, a)).val = (w, s * R) := Prod.ext rfl (by
      change s * rescaleDepth L a = s * R
      rw [hRa])
    rw [← hS]
    exact congrArg D (preferredTransitionCuffCoordinates_val E (S (w, a))).symm
  exact ⟨J, a, hJ, ha, hzero, hJpos, hJout⟩

/-- Given `0 < R < L` and an open embedding `E` of `preferredTransitionCuffBuffer L` fixing the
zero-depth circle, there exist a sign `orientation ∈ {1, -1}` and `d > 0` such that on each side,
in positively oriented exponential polar coordinates, there is a harmonic function on the open
planar annulus extending continuously to its closure with value zero on the outer level image,
value one on the latitude circle of radius `exp d`, and values in `(0, 1)` throughout the open
annulus (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualSideHarmonicSeparators {L R : ℝ}
    (hR : 0 < R) (hRL : R < L) {E : preferredTransitionCuffBuffer L → Circle × ℝ}
    (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0)) :
    let P := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ P '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ P '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let C := range (fun w : Circle ↦
          let p := P (w, s * R)
          Real.exp ((s * orientation) * p.2) • (p.1 : ℂ))
        let r := Real.exp d
        let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
        ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (filledHull C \ ball (0 : ℂ) r) ∧
          EqOn u (fun _ ↦ 0) C ∧ EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) ∧ MapsTo u Ω (Ioo 0 1) := by
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, houterLower, houterUpper, hneg, hpos⟩ :=
    exists_preferredTransition_actualSideLatitudes hR hRL hE hE₀
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦ ?_⟩
  obtain ⟨J, a, hJ, ha, hzero, hJpos, hJout⟩ :=
    exists_signed_buffer_openEmbedding hR hRL hs horientation hE hE₀ hneg hpos
  have hdout (w : Circle) : d < (J (w, a)).2 := by
    rw [hJout]
    rcases hs with rfl | rfl
    · simpa only [one_mul] using houterUpper w
    · simpa only [neg_one_mul, neg_mul, one_mul, neg_neg] using neg_lt_neg (houterLower w)
  have hcurve : (fun w : Circle ↦ Real.exp (J (w, a)).2 • ((J (w, a)).1 : ℂ)) =
      (fun w : Circle ↦
        let p := preferredTransitionCuffCoordinates E (w, s * R)
        Real.exp ((s * orientation) * p.2) • (p.1 : ℂ)) := by
    funext w
    rw [hJout]
  simpa only [hcurve] using exists_preferredTransition_harmonicSeparator hJ hzero hJpos ha hdout

end ExoticS4.KnotBar.Satellite

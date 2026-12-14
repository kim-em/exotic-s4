import ExoticS4.Paper.Manifold.SatelliteCentralCylinderInnerLevelGraphs
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionCuffBuffer

/-!
# Horizontal latitudes in the preferred cuff buffer

The open buffer coordinates fixing the depth-zero circle send the two source
halves to opposite target depth half-cylinders. Compactness gives horizontal
latitudes between depth zero and the respective actual outer levels
(X, §2.2, lines 652–656; §2.4, lines 864–883).
-/

open Function Set Topology

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

private theorem preferredTransitionCuffCoordinates_isOpenEmbedding_onBand {L a b : ℝ}
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hsub : OpenBand a b ⊆ preferredTransitionCuffBuffer L) :
    IsOpenEmbedding (fun q : OpenBand a b ↦ preferredTransitionCuffCoordinates E q.val) := by
  let j (q : OpenBand a b) : preferredTransitionCuffBuffer L := ⟨q.val, hsub q.property⟩
  have hj : IsOpenEmbedding j :=
    (preferredTransitionCuffBuffer L).isOpen.isOpenEmbedding_subtypeVal.of_comp j
      ((isOpen_Ioo.preimage continuous_snd).isOpenEmbedding_subtypeVal :
        IsOpenEmbedding (Subtype.val : OpenBand a b → Cylinder))
  have he : (fun q : OpenBand a b ↦ preferredTransitionCuffCoordinates E q.val) = E ∘ j :=
    funext fun q ↦ preferredTransitionCuffCoordinates_val E (j q)
  rw [he]
  exact hE.comp hj

/-- Given `0 < L` and an open embedding `E` of `preferredTransitionCuffBuffer L` into
`Circle × ℝ` fixing the depth-zero circle pointwise, the target depths on the two open source
halves have opposite signs, with the upper source half positive after multiplying by a single
sign (Paper X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem preferredTransitionCuffBuffer_sides_have_opposite_depths {L : ℝ} (hL : 0 < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ q : preferredTransitionCuffBuffer L, q.val.2 < 0 → σ * (E q).2 < 0) ∧
      (∀ q : preferredTransitionCuffBuffer L, 0 < q.val.2 → 0 < σ * (E q).2) := by
  have hC := preferredTransitionCuffCoordinates_isOpenEmbedding_onBand
    (a := -L) (b := L) hE (fun _ hq ↦ abs_lt.mpr hq)
  have hzero (w : Circle) : preferredTransitionCuffCoordinates E (w, 0) = (w, 0) := by
    have h₀ : |(0 : ℝ)| < L := by simpa only [abs_zero] using hL
    exact (preferredTransitionCuffCoordinates_val E ⟨(w, 0), h₀⟩).trans (hE₀ w h₀)
  rcases SignedDepth.centralCylinder_sides_have_opposite_depths hL hC hzero with h | h
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · intro q hq
      simpa only [one_mul, preferredTransitionCuffCoordinates_val] using
        h.1 q.val ⟨(abs_lt.mp q.property).1, hq⟩
    · intro q hq
      simpa only [one_mul, preferredTransitionCuffCoordinates_val] using
        h.2 q.val ⟨hq, (abs_lt.mp q.property).2⟩
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · intro q hq
      simpa only [neg_one_mul, neg_lt_zero, preferredTransitionCuffCoordinates_val] using
        h.1 q.val ⟨(abs_lt.mp q.property).1, hq⟩
    · intro q hq
      simpa only [neg_one_mul, neg_pos, preferredTransitionCuffCoordinates_val] using
        h.2 q.val ⟨hq, (abs_lt.mp q.property).2⟩

/-- Given `0 < R < L` and an open embedding `E` of `preferredTransitionCuffBuffer L` into
`Circle × ℝ` fixing the depth-zero circle pointwise, there exist an orientation sign `σ ∈ {1, -1}`
and `δ > 0` such that the horizontal latitudes at `σ * (-δ)` and `σ * δ` lie in the images of the
open bands `(-R, 0)` and `(0, R)`, strictly separate depth zero from the corresponding outer
levels in oriented target depth, and keep opposite oriented depth signs on the two open source
halves (Paper X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualSideLatitudes {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0)) :
    let C := preferredTransitionCuffCoordinates E
    ∃ σ δ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      (∀ w : Circle, (w, σ * (-δ)) ∈ C '' OpenBand (-R) 0) ∧
      (∀ w : Circle, (w, σ * δ) ∈ C '' OpenBand 0 R) ∧
      (∀ w : Circle, σ * (C (w, -R)).2 < -δ) ∧
      (∀ w : Circle, δ < σ * (C (w, R)).2) ∧
      (∀ q : preferredTransitionCuffBuffer L, q.val.2 < 0 → σ * (E q).2 < 0) ∧
      (∀ q : preferredTransitionCuffBuffer L, 0 < q.val.2 → 0 < σ * (E q).2) := by
  let C := preferredTransitionCuffCoordinates E
  have hL := hR.trans hRL
  obtain ⟨σ, hσ, hneg, hpos⟩ := preferredTransitionCuffBuffer_sides_have_opposite_depths hL hE hE₀
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hsub : OpenBand (-R) R ⊆ preferredTransitionCuffBuffer L :=
    fun _ hq ↦ (abs_lt.mpr hq).trans hRL
  have hC := preferredTransitionCuffCoordinates_isOpenEmbedding_onBand hE hsub
  let V := range (fun q : OpenBand (-R) R ↦ C q.val)
  have hz : |(0 : ℝ)| < L := by simpa only [abs_zero] using hL
  have hcenter (w : Circle) : C (w, 0) = (w, 0) :=
    (preferredTransitionCuffCoordinates_val E ⟨(w, 0), hz⟩).trans (hE₀ w hz)
  have hzero : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨w, t⟩ ⟨_, ht⟩
    obtain rfl : t = 0 := mem_singleton_iff.mp ht
    exact ⟨⟨(w, 0), ⟨neg_lt_zero.mpr hR, hR⟩⟩, hcenter w⟩
  obtain ⟨U, J, _, hJ, hU, h0J, hUJ⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hC.isOpen_range hzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ (0 : ℝ) (h0J (by simp))
  have hRmem : |R| < L := (abs_of_pos hR).symm ▸ hRL
  have hnRmem : |-R| < L := (abs_neg R).symm ▸ hRmem
  let upper (w : Circle) : preferredTransitionCuffBuffer L := ⟨(w, R), hRmem⟩
  let lower (w : Circle) : preferredTransitionCuffBuffer L := ⟨(w, -R), hnRmem⟩
  have hupper : Continuous upper := (continuous_id.prodMk continuous_const).subtype_mk _
  have hlower : Continuous lower := (continuous_id.prodMk continuous_const).subtype_mk _
  let d (w : Circle) := min (-(σ * (E (lower w)).2)) (σ * (E (upper w)).2)
  have hd : Continuous d :=
    (continuous_const.mul (continuous_snd.comp (hE.continuous.comp hlower))).neg.min
      (continuous_const.mul (continuous_snd.comp (hE.continuous.comp hupper)))
  have hdpos (w : Circle) : 0 < d w := lt_min
    (neg_pos.mpr (hneg (lower w) (neg_lt_zero.mpr hR))) (hpos (upper w) hR)
  obtain ⟨w₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty (α := Circle)) hd.continuousOn
  let δ := min (ε / 2) (d w₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (hdpos w₀))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδd (w : Circle) : δ < d w :=
    ((min_le_right _ _).trans_lt (half_lt_self (hdpos w₀))).trans_le (hmin (mem_univ w))
  have hstrip (w : Circle) {t : ℝ} (ht : |t| < ε) : (w, t) ∈ V := by
    refine hUJ ⟨hU (mem_univ w), hball ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hdepth {q : OpenBand (-R) R} {w : Circle} {t : ℝ} (hq : C q.val = (w, σ * t)) :
      σ * (E ⟨q.val, hsub q.property⟩).2 = t := by
    have hq' := congrArg Prod.snd hq
    change (C q.val).2 = σ * t at hq'
    rw [show C q.val = E ⟨q.val, hsub q.property⟩ from
      preferredTransitionCuffCoordinates_val E ⟨q.val, hsub q.property⟩] at hq'
    rw [hq', ← mul_assoc, hσsq, one_mul]
  have hdepth₀ (q : OpenBand (-R) R) (hq : q.val.2 = 0) :
      σ * (E ⟨q.val, hsub q.property⟩).2 = 0 := by
    rw [← show C q.val = E ⟨q.val, hsub q.property⟩ from
      preferredTransitionCuffCoordinates_val E ⟨q.val, hsub q.property⟩]
    rw [show q.val = (q.val.1, 0) from Prod.ext rfl hq, hcenter, mul_zero]
  refine ⟨σ, δ, hσ, hδ, ?_, ?_, ?_, ?_, hneg, hpos⟩
  · intro w
    have ht : |σ * (-δ)| < ε := by
      rwa [abs_mul, hσabs, one_mul, abs_neg, abs_of_pos hδ]
    obtain ⟨q, hq⟩ := hstrip w ht
    have hqd := hdepth hq
    refine ⟨q.val, ⟨q.property.1, ?_⟩, hq⟩
    rcases lt_trichotomy q.val.2 0 with h | h | h
    · exact h
    · exact ((neg_ne_zero.mpr hδ.ne') (hqd.symm.trans (hdepth₀ q h))).elim
    · exact ((neg_lt_zero.mpr hδ).not_gt (hqd ▸ hpos ⟨q.val, hsub q.property⟩ h)).elim
  · intro w
    have ht : |σ * δ| < ε := by rwa [abs_mul, hσabs, one_mul, abs_of_pos hδ]
    obtain ⟨q, hq⟩ := hstrip w ht
    have hqd := hdepth hq
    refine ⟨q.val, ⟨?_, q.property.2⟩, hq⟩
    rcases lt_trichotomy q.val.2 0 with h | h | h
    · exact (hδ.not_gt (hqd ▸ hneg ⟨q.val, hsub q.property⟩ h)).elim
    · exact (hδ.ne' (hqd.symm.trans (hdepth₀ q h))).elim
    · exact h
  · intro w
    change σ * (C (lower w).val).2 < -δ
    rw [show C (lower w).val = E (lower w) from preferredTransitionCuffCoordinates_val E (lower w)]
    exact lt_neg.mp ((hδd w).trans_le (min_le_left _ _))
  · intro w
    change δ < σ * (C (upper w).val).2
    rw [show C (upper w).val = E (upper w) from preferredTransitionCuffCoordinates_val E (upper w)]
    exact (hδd w).trans_le (min_le_right _ _)

end ExoticS4.KnotBar.Satellite

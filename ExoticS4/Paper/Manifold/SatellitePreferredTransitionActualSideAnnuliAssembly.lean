import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideLatitudes
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuli
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Compact annuli between actual levels and horizontal latitudes

Normalize the source depth and the target depth separately on each side of the
preferred cuff. The planar annulus theorem then gives a closed annulus with
both endpoint parametrizations prescribed in the original target cylinder
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ

private def multiplyDepth (s : ℝ) (hs : s ≠ 0) : Cylinder ≃ₜ Cylinder :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ s hs)

private def rescaleDepth (L t : ℝ) : ℝ := L * (orderIsoIooNegOneOne ℝ t).val

private theorem rescaleDepth_zero (L : ℝ) : rescaleDepth L 0 = 0 := by
  simp [rescaleDepth, orderIsoIooNegOneOne]

private theorem rescaleDepth_strictMono {L : ℝ} (hL : 0 < L) :
    StrictMono (rescaleDepth L) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono h) hL

private theorem abs_rescaleDepth_lt {L : ℝ} (hL : 0 < L) (t : ℝ) :
    |rescaleDepth L t| < L := by
  rw [rescaleDepth, abs_mul, abs_of_pos hL]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (abs_lt.mpr (orderIsoIooNegOneOne ℝ t).property) hL

private theorem exists_rescaleDepth_eq {L R : ℝ} (hR : 0 < R) (hRL : R < L) :
    ∃ a : ℝ, 0 < a ∧ rescaleDepth L a = R := by
  have hL := hR.trans hRL
  let r : Ioo (-1 : ℝ) 1 :=
    ⟨R / L, (neg_lt_zero.mpr zero_lt_one).trans (div_pos hR hL), (div_lt_one hL).mpr hRL⟩
  obtain ⟨a, ha⟩ := (orderIsoIooNegOneOne ℝ).surjective r
  have hRa : rescaleDepth L a = R := by
    rw [rescaleDepth, ha]
    change L * (R / L) = R
    field_simp
  refine ⟨a, ?_, hRa⟩
  exact (rescaleDepth_strictMono hL).lt_iff_lt.mp (by rwa [rescaleDepth_zero, hRa])

private def signedBufferCoordinates {L s : ℝ} (hL : 0 < L) (hs : s = 1 ∨ s = -1)
    (q : Cylinder) : preferredTransitionCuffBuffer L :=
  ⟨(q.1, s * rescaleDepth L q.2), by
    change |s * rescaleDepth L q.2| < L
    rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul]
    exact abs_rescaleDepth_lt hL q.2⟩

private theorem signedBufferCoordinates_isOpenEmbedding {L s : ℝ} (hL : 0 < L)
    (hs : s = 1 ∨ s = -1) : IsOpenEmbedding (signedBufferCoordinates hL hs) := by
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let p := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hp := p.isOpenEmbedding
  have hi := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
  have h := (Homeomorph.refl Circle).isOpenEmbedding.prodMap (hi.comp hp)
  apply (preferredTransitionCuffBuffer L).isOpen.isOpenEmbedding_subtypeVal.of_comp
  convert (multiplyDepth s hs₀).isOpenEmbedding.comp
    ((multiplyDepth L hL.ne').isOpenEmbedding.comp (h : IsOpenEmbedding
      (Prod.map (id : Circle → Circle) (Subtype.val ∘ p)))) using 1
  rfl

private theorem exists_signed_actualSideAnnulus {L R d orientation s : ℝ}
    (hR : 0 < R) (hRL : R < L) (hd : 0 < d) (hs : s = 1 ∨ s = -1)
    (horientation : orientation = 1 ∨ orientation = -1)
    {E : preferredTransitionCuffBuffer L → Cylinder}
    (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hneg : ∀ q : preferredTransitionCuffBuffer L, q.val.2 < 0 → orientation * (E q).2 < 0)
    (hpos : ∀ q : preferredTransitionCuffBuffer L, 0 < q.val.2 → 0 < orientation * (E q).2)
    (houter : ∀ w : Circle,
      d < (s * orientation) * (preferredTransitionCuffCoordinates E (w, s * R)).2) :
    ∃ K : Set Cylinder, IsCompact K ∧
      K ⊆ E '' {q : preferredTransitionCuffBuffer L | s * q.val.2 ∈ Ioc 0 R} ∧
      (∀ q ∈ K, d ≤ (s * orientation) * q.2) ∧
      ∃ F : (Circle × I) ≃ₜ K,
        (∀ w, (F (w, 0)).val = preferredTransitionCuffCoordinates E (w, s * R)) ∧
        (∀ w, (F (w, 1)).val = (w, (s * orientation) * d)) := by
  let C := preferredTransitionCuffCoordinates E
  let hL := hR.trans hRL
  let signedOrientation := s * orientation
  have hs₂ : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsignedSquare : signedOrientation * signedOrientation = 1 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num [signedOrientation]
  have hsignedNe : signedOrientation ≠ 0 := by
    intro he
    rw [he, zero_mul] at hsignedSquare
    exact zero_ne_one hsignedSquare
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
  have hJpos (q : Cylinder) : 0 < (J q).2 ↔ 0 < q.2 := by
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
  have hdout (w : Circle) : d < (J (w, a)).2 := by
    rw [hJout]
    exact houter w
  obtain ⟨A, hA, hAsub, hAdepth, F, hF₀, hF₁⟩ :=
    exists_preferredTransition_actualSideAnnulus J hJ hzero hJpos ha hd hdout
  have hDD (q : Cylinder) : D (D q) = q :=
    Prod.ext rfl (by
      change signedOrientation * (signedOrientation * q.2) = q.2
      rw [← mul_assoc, hsignedSquare, one_mul])
  let A' := D '' A
  let G := F.trans (D.image A)
  refine ⟨A', hA.image D.continuous, ?_, ?_, G, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hAsub hy
    refine ⟨S q, ?_, ?_⟩
    · change s * (s * rescaleDepth L q.2) ∈ Ioc 0 R
      rw [← mul_assoc, hs₂, one_mul, ← rescaleDepth_zero L, ← hRa]
      exact ⟨(rescaleDepth_strictMono hL) hq.2.1, (rescaleDepth_strictMono hL).monotone hq.2.2⟩
    · exact (hDD (E (S q))).symm
  · rintro _ ⟨y, hy, rfl⟩
    change d ≤ signedOrientation * (signedOrientation * y.2)
    rw [← mul_assoc, hsignedSquare, one_mul]
    exact hAdepth y hy
  · intro w
    change D (F (w, 0)).val = _
    rw [hF₀, hJout, hDD]
  · intro w
    change D (F (w, 1)).val = _
    rw [hF₁]
    rfl

/-- Given `0 < R < L` and an open embedding `E` of `preferredTransitionCuffBuffer L` into
`Circle × ℝ` fixing the depth-zero circle pointwise, there exist an orientation sign and `d > 0`
such that the opposite horizontal latitudes and the two actual outer levels bound compact
topological annuli in the corresponding images of the truncated source collar. The annular
homeomorphisms realize the actual outer parametrizations at time zero and the standard latitude
parametrizations at time one, while uniform target depth bounds keep both annuli away from depth
zero and on opposite sides of it (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualSideAnnuli {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0)) :
    let C := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ C '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ C '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ K : Set Cylinder, IsCompact K ∧
          K ⊆ E '' {q : preferredTransitionCuffBuffer L | s * q.val.2 ∈ Ioc 0 R} ∧
          (∀ q ∈ K, d ≤ (s * orientation) * q.2) ∧
          ∃ F : (Circle × I) ≃ₜ K,
            (∀ w, (F (w, 0)).val = C (w, s * R)) ∧
            (∀ w, (F (w, 1)).val = (w, (s * orientation) * d)) := by
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, houterLower, houterUpper, hneg, hpos⟩ :=
    exists_preferredTransition_actualSideLatitudes hR hRL hE hE₀
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦
    exists_signed_actualSideAnnulus hR hRL hd hs horientation hE hE₀ hneg hpos (fun w ↦ ?_)⟩
  rcases hs with rfl | rfl
  · simpa only [one_mul] using houterUpper w
  · simpa only [neg_one_mul, neg_mul, one_mul, neg_neg] using neg_lt_neg (houterLower w)

end ExoticS4.KnotBar.Satellite

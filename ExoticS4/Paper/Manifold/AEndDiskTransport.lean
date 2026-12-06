/-
Transport prescribed disjoint disk germs through the A-end comparison.
-/
module

public import ExoticS4.Paper.Manifold.AEndFiberFlow

/-!
# Exact transport of the puncture disks

A uniform radius is obtained from the compact parameter rectangle and the
noncollision theorem. The velocity on each disk is the sum of its center
velocity and its angular velocity. The cutoffs have disjoint supports at each
parameter and vanish outside a fixed compact region (X l.492–495).
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff BigOperators

namespace ExoticS4.KnotBar

private theorem aEndTrackHomotopy_clamp (s t : ℝ) (j : Fin 3) :
    aEndTrackHomotopy (min (max s 0) 1) t j = aEndTrackHomotopy s t j := by
  by_cases hs : s ≤ 0
  · simp [max_eq_right hs, aEndTrackHomotopy_of_nonpos hs, aEndTrackHomotopy_of_nonpos le_rfl]
  by_cases hs' : 1 ≤ s
  · simp [max_eq_left (le_of_not_ge hs), min_eq_right hs',
      aEndTrackHomotopy_of_one_le hs', aEndTrackHomotopy_of_one_le le_rfl]
  rw [max_eq_left (le_of_not_ge hs), min_eq_left (le_of_not_ge hs')]

/-- The three center families have uniformly disjoint disks and stay in a
fixed bounded disk throughout the comparison (X l.492–495). -/
theorem exists_aEndDiskBounds :
    ∃ ε R : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 4 < R ∧
      (∀ s t, t ∈ Icc (-1 : ℝ) 2 → ∀ i j, i ≠ j →
        4 * ε ≤ dist (aEndTrackHomotopy s t i) (aEndTrackHomotopy s t j)) ∧
      (∀ s t, t ∈ Icc (-1 : ℝ) 2 → ∀ i, ‖aEndTrackHomotopy s t i - 1‖ ≤ R) := by
  let A := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hnonempty : A.Nonempty := ⟨(0, 0), by norm_num [A]⟩
  let gap (p : ℝ × ℝ) (i j : Fin 3) :=
    dist (aEndTrackHomotopy p.1 p.2 i) (aEndTrackHomotopy p.1 p.2 j)
  have hgap (p : ℝ × ℝ) {i j : Fin 3} (hij : i ≠ j) : 0 < gap p i j :=
    dist_pos.mpr (fun h => hij (aEndTrackHomotopy_injective p.1 p.2 h))
  let least (p : ℝ × ℝ) := min (gap p 0 1) (min (gap p 0 2) (gap p 1 2))
  have hleast : Continuous least := by
    have hc (i j : Fin 3) : Continuous (fun p => gap p i j) :=
      (contDiff_aEndTrackHomotopy i).continuous.dist (contDiff_aEndTrackHomotopy j).continuous
    exact (hc 0 1).min ((hc 0 2).min (hc 1 2))
  obtain ⟨p, _, hpmin⟩ := hA.exists_isMinOn hnonempty hleast.continuousOn
  have hp : 0 < least p := lt_min (hgap p (by decide))
    (lt_min (hgap p (by decide)) (hgap p (by decide)))
  let ε := min (least p / 4) (1 / 8)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  let radius (p : ℝ × ℝ) := ∑ j : Fin 3, ‖aEndTrackHomotopy p.1 p.2 j - 1‖
  have hradius : Continuous radius :=
    continuous_finsetSum _ (fun j _ =>
      ((contDiff_aEndTrackHomotopy j).continuous.sub continuous_const).norm)
  obtain ⟨q, _, hqmax⟩ := hA.exists_isMaxOn hnonempty hradius.continuousOn
  refine ⟨ε, 5 + radius q, hε, min_le_right _ _, ?_, ?_, ?_⟩
  · unfold radius
    have hq : 0 ≤ ∑ j : Fin 3, ‖aEndTrackHomotopy q.1 q.2 j - 1‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · intro s t ht i j hij
    let u := min (max s 0) 1
    have hu : (u, t) ∈ A := ⟨⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ht⟩
    rw [← aEndTrackHomotopy_clamp s t i, ← aEndTrackHomotopy_clamp s t j]
    change 4 * ε ≤ gap (u, t) i j
    have h₀ : 4 * ε ≤ least (u, t) := by
      have hp' : least p ≤ least (u, t) := hpmin hu
      have hε' : ε ≤ least p / 4 := min_le_left _ _
      linarith
    have h₁ : least (u, t) ≤ gap (u, t) 0 1 := min_le_left _ _
    have h₂ : least (u, t) ≤ gap (u, t) 0 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h₃ : least (u, t) ≤ gap (u, t) 1 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsym (i j : Fin 3) : gap (u, t) i j = gap (u, t) j i := dist_comm _ _
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h₀.trans h₁
    · exact h₀.trans h₂
    · exact h₀.trans (hsym 0 1 ▸ h₁)
    · exact h₀.trans h₃
    · exact h₀.trans (hsym 0 2 ▸ h₂)
    · exact h₀.trans (hsym 1 2 ▸ h₃)
  · intro s t ht i
    let u := min (max s 0) 1
    have hu : (u, t) ∈ A := ⟨⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ht⟩
    rw [← aEndTrackHomotopy_clamp s t i]
    have hle : ‖aEndTrackHomotopy u t i - 1‖ ≤ radius (u, t) :=
      Finset.single_le_sum (fun j _ => norm_nonneg (aEndTrackHomotopy u t j - 1))
        (Finset.mem_univ i)
    linarith [hle.trans (hqmax hu)]

/-- Use the actual lifted rotations at the middle disk. The two exchanged tags
need a marked center transport only, so their frames can follow the rigid turn
throughout (X l.492–495). -/
def aEndDiskAngle (s t : ℝ) (j : Fin 3) : ℝ :=
  aEndAngle t + if j = 1 then
    Real.smoothTransition s * (aEndMiddleAngle t - aEndAngle t) else 0

@[fun_prop]
theorem contDiff_aEndDiskAngle (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => aEndDiskAngle p.1 p.2 j) := by
  by_cases h : j = 1
  · simp only [aEndDiskAngle, h, ite_true]
    fun_prop
  · simp only [aEndDiskAngle, h, ite_false, add_zero]
    fun_prop

/-- A point in a prescribed disk, with its relative coordinate rotated by
the prescribed angle (X l.492–495). -/
def aEndDiskPoint (s t : ℝ) (j : Fin 3) (d : ℂ) : ℂ :=
  aEndTrackHomotopy s t j + d * Complex.exp ((aEndDiskAngle s t j : ℂ) * Complex.I)


private theorem contDiff_diskPoint (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => aEndDiskPoint p.1 p.2.1 j p.2.2) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => (p.1, p.2.1)) := by fun_prop
  have hcenter := (contDiff_aEndTrackHomotopy j).comp hp
  have hangle := (contDiff_aEndDiskAngle j).comp hp
  have hrot := (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
    ((Complex.ofRealCLM.contDiff.comp hangle).mul (contDiff_const (c := Complex.I)))
  exact hcenter.add ((contDiff_snd.comp contDiff_snd).mul hrot)

private def diskVelocity (s t : ℝ) (j : Fin 3) (d : ℂ) : ℂ :=
  fderiv ℝ (fun p : ℝ × (ℝ × ℂ) => aEndDiskPoint p.1 p.2.1 j p.2.2) (s, (t, d)) (1, 0)

private theorem contDiff_diskVelocity (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => diskVelocity p.1 p.2.1 j p.2.2) :=
  ((contDiff_diskPoint j).fderiv_right (by simp)).clm_apply contDiff_const

private theorem hasDerivAt_diskPoint (s t : ℝ) (j : Fin 3) (d : ℂ) :
    HasDerivAt (fun u => aEndDiskPoint u t j d) (diskVelocity s t j d) s := by
  have hinner : HasDerivAt (fun u : ℝ => (u, (t, d))) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (t, d))
  exact (((contDiff_diskPoint j).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hinner

private def diskOffset (s t : ℝ) (j : Fin 3) (z : ℂ) : ℂ :=
  (z - aEndTrackHomotopy s t j) * Complex.exp (-((aEndDiskAngle s t j : ℂ) * Complex.I))

private theorem contDiff_diskOffset (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => diskOffset p.1 p.2.1 j p.2.2) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => (p.1, p.2.1)) := by fun_prop
  have hcenter := (contDiff_aEndTrackHomotopy j).comp hp
  have hangle := (contDiff_aEndDiskAngle j).comp hp
  have hrot := (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
    ((Complex.ofRealCLM.contDiff.comp hangle).mul (contDiff_const (c := Complex.I))).neg
  exact ((contDiff_snd.comp contDiff_snd).sub hcenter).mul hrot

private theorem diskOffset_diskPoint (s t : ℝ) (j : Fin 3) (d : ℂ) :
    diskOffset s t j (aEndDiskPoint s t j d) = d := by
  unfold diskOffset aEndDiskPoint
  rw [add_sub_cancel_left, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private theorem norm_diskPoint_sub (s t : ℝ) (j : Fin 3) (d : ℂ) :
    ‖aEndDiskPoint s t j d - aEndTrackHomotopy s t j‖ = ‖d‖ := by
  rw [aEndDiskPoint, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private def finiteDiskField (ε s t : ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition (t + 1) * Real.smoothTransition (2 - t) : ℝ) •
    ∑ j : Fin 3,
      profile ε (2 * ε) (Complex.normSq (z - aEndTrackHomotopy s t j)) •
        diskVelocity s t j (diskOffset s t j z)

private theorem contDiff_finiteDiskField (ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => finiteDiskField ε p.1 p.2.1 p.2.2) := by
  have hcoeff : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) =>
      Real.smoothTransition (p.2.1 + 1) * Real.smoothTransition (2 - p.2.1)) := by
    fun_prop
  have hterm (j : Fin 3) : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) =>
      profile ε (2 * ε) (Complex.normSq (p.2.2 - aEndTrackHomotopy p.1 p.2.1 j)) •
        diskVelocity p.1 p.2.1 j (diskOffset p.1 p.2.1 j p.2.2)) := by
    have hp : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => (p.1, p.2.1)) := by fun_prop
    have hcenter := (contDiff_aEndTrackHomotopy j).comp hp
    have hshift := (contDiff_snd.comp contDiff_snd).sub hcenter
    have hnorm : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
      change ContDiff ℝ ∞ (fun z : ℂ => Complex.reCLM z * Complex.reCLM z +
        Complex.imCLM z * Complex.imCLM z)
      fun_prop
    exact ((contDiff_profile ε (2 * ε)).comp (hnorm.comp hshift)).smul
      ((contDiff_diskVelocity j).comp
        (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_diskOffset j))))
  exact hcoeff.smul (ContDiff.sum (fun j _ => hterm j))

private theorem finiteDiskField_outside {ε R : ℝ} (hε : 0 < ε)
    (hbound : ∀ s t, t ∈ Icc (-1 : ℝ) 2 → ∀ i, ‖aEndTrackHomotopy s t i - 1‖ ≤ R)
    (s t : ℝ) (z : ℂ) (hz : (t, z) ∉ Icc (-1 : ℝ) 2 ×ˢ Metric.closedBall 1 (R + 2 * ε)) :
    finiteDiskField ε s t z = 0 := by
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · have hz' : R + 2 * ε < ‖z - 1‖ := by
      apply lt_of_not_ge
      intro h
      exact hz ⟨ht, by simpa [Metric.mem_closedBall, dist_eq_norm] using h⟩
    have hcut (j : Fin 3) : profile ε (2 * ε)
        (Complex.normSq (z - aEndTrackHomotopy s t j)) = 0 := by
      apply profile_of_ge (by nlinarith)
      rw [Complex.normSq_eq_norm_sq]
      have h := norm_sub_norm_le (z - 1) (aEndTrackHomotopy s t j - 1)
      rw [sub_sub_sub_cancel_right] at h
      have : 2 * ε ≤ ‖z - aEndTrackHomotopy s t j‖ := by
        linarith [hbound s t ht j]
      gcongr
    simp [finiteDiskField, hcut]
  · rcases lt_or_gt_of_ne (show t ≠ -1 by intro h; subst t; exact ht (by norm_num)) with h | h
    · simp [finiteDiskField, Real.smoothTransition.zero_of_nonpos (show t + 1 ≤ 0 by linarith)]
    · have h' : 2 < t := lt_of_not_ge fun ht' => ht ⟨h.le, ht'⟩
      simp [finiteDiskField, Real.smoothTransition.zero_of_nonpos (show 2 - t ≤ 0 by linarith)]

private theorem finiteDiskField_on_disk {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ s t, t ∈ Icc (-1 : ℝ) 2 → ∀ i j, i ≠ j →
        4 * ε ≤ dist (aEndTrackHomotopy s t i) (aEndTrackHomotopy s t j))
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) {d : ℂ} (hd : ‖d‖ ≤ ε) :
    finiteDiskField ε s t (aEndDiskPoint s t j d) = diskVelocity s t j d := by
  have hε₂ : ε ^ 2 < (2 * ε) ^ 2 := by nlinarith
  have hown : profile ε (2 * ε)
      (Complex.normSq (aEndDiskPoint s t j d - aEndTrackHomotopy s t j)) = 1 := by
    apply profile_of_le hε₂
    rw [Complex.normSq_eq_norm_sq, norm_diskPoint_sub]
    gcongr
  have hother (k : Fin 3) (hk : k ≠ j) : profile ε (2 * ε)
      (Complex.normSq (aEndDiskPoint s t j d - aEndTrackHomotopy s t k)) = 0 := by
    apply profile_of_ge hε₂
    rw [Complex.normSq_eq_norm_sq]
    have h := dist_triangle (aEndTrackHomotopy s t j) (aEndDiskPoint s t j d)
      (aEndTrackHomotopy s t k)
    rw [dist_comm (aEndTrackHomotopy s t j) (aEndDiskPoint s t j d),
      dist_eq_norm (aEndDiskPoint s t j d) (aEndTrackHomotopy s t j), norm_diskPoint_sub,
      dist_eq_norm (aEndDiskPoint s t j d) (aEndTrackHomotopy s t k)] at h
    have : 2 * ε ≤ ‖aEndDiskPoint s t j d - aEndTrackHomotopy s t k‖ := by
      linarith [hsep s t ⟨by linarith [ht.1], by linarith [ht.2]⟩ j k hk.symm]
    gcongr
  unfold finiteDiskField
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one, one_smul]
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [hother k hk, zero_smul])
    (fun hj => (hj (Finset.mem_univ _)).elim), hown, one_smul, diskOffset_diskPoint]

/-- Transport the finite disk germs exactly for every intermediate comparison
parameter. The flow is stationary near infinity and at the original braid
time zero (X l.492–495). -/
theorem exists_aEndFiniteDiskTransport :
    ∃ L : AEndPlaneMotion (ℝ × ℝ), ∃ ε R : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 4 < R ∧
      (∀ t z, L.atTime (0, t) z = z) ∧
      (∀ s z, L.atTime (s, 0) z = z) ∧
      (∀ s t z, R < ‖z - 1‖ → L.atTime (s, t) z = z) ∧
      (∀ s t, t ∈ Icc (0 : ℝ) 1 → ∀ j d, ‖d‖ ≤ ε →
        ‖aEndDiskPoint s t j d - 1‖ ≤ R) ∧
      (∀ s t, t ∈ Icc (0 : ℝ) 1 → ∀ j d, ‖d‖ ≤ ε →
        L.atTime (s, t) (aEndDiskPoint 0 t j d) = aEndDiskPoint s t j d) := by
  obtain ⟨ε, R, hε, hε', hR, hsep, hbound⟩ := exists_aEndDiskBounds
  obtain ⟨L, hL₀, hLfix, hLflow⟩ :=
    exists_aEndFiberFlow (contDiff_finiteDiskField ε)
      (isCompact_Icc.prod (isCompact_closedBall (1 : ℂ) (R + 2 * ε)))
      (finiteDiskField_outside hε hbound)
  refine ⟨L, ε, R + 2 * ε, hε, hε', by linarith, hL₀, ?_, ?_, ?_, ?_⟩
  · intro s z
    apply hLfix
    intro u
    have hstat (j : Fin 3) (d : ℂ) :
        (fun v : ℝ => aEndDiskPoint v 0 j d) = fun _ => aEndRigidTrack 0 j + d := by
      funext v
      simp [aEndDiskPoint, aEndTrackHomotopy_of_outside (.inl le_rfl),
        aEndDiskAngle, aEndAngle, aEndMiddleAngle,
        Real.smoothTransition.zero_of_nonpos (show (-2 : ℝ) ≤ 0 by norm_num)]
    have hvel (j : Fin 3) (d : ℂ) : diskVelocity u 0 j d = 0 := by
      have h := hasDerivAt_diskPoint u 0 j d
      rw [hstat j d] at h
      exact h.unique (hasDerivAt_const _ _)
    simp [finiteDiskField, hvel]
  · intro s t z hz
    exact hLfix s t z fun u => finiteDiskField_outside hε hbound u t z
      (fun hp => hz.not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2))
  · intro s t ht j d hd
    have h := norm_sub_norm_le (aEndDiskPoint s t j d - 1) (aEndTrackHomotopy s t j - 1)
    rw [sub_sub_sub_cancel_right, norm_diskPoint_sub] at h
    linarith [hbound s t ⟨by linarith [ht.1], by linarith [ht.2]⟩ j]
  · intro s t ht j d hd
    apply hLflow (γ := fun u => aEndDiskPoint u t j d) (l := min s 0 - 1) (r := max s 0 + 1)
    · exact ⟨by linarith [min_le_right s 0], by linarith [le_max_right s 0]⟩
    · exact ⟨by linarith [min_le_left s 0], by linarith [le_max_left s 0]⟩
    · intro u _
      rw [finiteDiskField_on_disk hε hsep u ht j hd]
      exact hasDerivAt_diskPoint u t j d

end ExoticS4.KnotBar

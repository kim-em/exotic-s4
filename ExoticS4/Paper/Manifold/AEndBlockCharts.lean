/-
Smooth slit-block charts for the A-end model.
-/
module

public import ExoticS4.Paper.Manifold.AEndSectorMaps

/-!
# Coordinates on each original slit block

The ambient coordinate changes preserve the base. Their inverses are the
sector maps proven compatible in `AEndSectorMaps`. The two branches in each
slit block occupy disjoint open base domains (X l.473–504).
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- A smooth change of fiber coordinates over an open base region, followed
by translation to the marked middle puncture and division by the base root
(X l.492–504). -/
def aEndAmbientChart (U : TopologicalSpace.Opens ℂ) (F : AEndPlaneMotion ℝ)
    (τ : ℂ → ℝ) (r : ℂ → ℂ) (hτ : ContDiffOn ℝ ∞ τ U) (hr : ContDiffOn ℝ ∞ r U)
    (hn : ∀ w ∈ U, r w ≠ 0) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (((F.atTime (τ p.2)).symm p.1 - 1) / r p.2, p.2)
  invFun p := (F.atTime (τ p.2) (1 + p.1 * r p.2), p.2)
  source := {p | p.2 ∈ U}
  target := {p | p.2 ∈ U}
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p hp := by
    refine Prod.ext ?_ ?_
    swap
    · rfl
    change F.atTime (τ p.2) (1 + (((F.atTime (τ p.2)).symm p.1 - 1) / r p.2) * r p.2) = p.1
    have h : 1 + ((F.atTime (τ p.2)).symm p.1 - 1) = (F.atTime (τ p.2)).symm p.1 := by
      ring
    rw [div_mul_cancel₀ _ (hn p.2 hp), h, Diffeomorph.apply_symm_apply]
  right_inv' p hp := by
    refine Prod.ext ?_ ?_
    swap
    · rfl
    change ((F.atTime (τ p.2)).symm (F.atTime (τ p.2) (1 + p.1 * r p.2)) - 1) / r p.2 = p.1
    rw [Diffeomorph.symm_apply_apply, add_sub_cancel_left, mul_div_cancel_right₀ _ (hn p.2 hp)]
  open_source := U.isOpen.preimage continuous_snd
  open_target := U.isOpen.preimage continuous_snd
  continuousOn_toFun := by
    have ht := hτ.continuousOn.comp (continuous_snd.continuousOn (s := {p : ℂ × ℂ | p.2 ∈ U}))
      (fun _ hp => hp)
    have hd := F.smooth_symm.continuous.comp_continuousOn (ht.prodMk continuous_fst.continuousOn)
    have hr' := hr.continuousOn.comp (continuous_snd.continuousOn (s := {p : ℂ × ℂ | p.2 ∈ U}))
      (fun _ hp => hp)
    exact ((hd.sub continuous_const.continuousOn).div hr' (fun p hp => hn p.2 hp)).prodMk
      continuous_snd.continuousOn
  continuousOn_invFun := by
    have ht := hτ.continuousOn.comp (continuous_snd.continuousOn (s := {p : ℂ × ℂ | p.2 ∈ U}))
      (fun _ hp => hp)
    have hr' := hr.continuousOn.comp (continuous_snd.continuousOn (s := {p : ℂ × ℂ | p.2 ∈ U}))
      (fun _ hp => hp)
    exact (F.smooth.continuous.comp_continuousOn (ht.prodMk
      (continuous_const.continuousOn.add (continuous_fst.continuousOn.mul hr')))).prodMk
      continuous_snd.continuousOn

/-- Both directions of the sector coordinate change are jointly smooth. -/
theorem aEndAmbientChart_smooth (U : TopologicalSpace.Opens ℂ) (F : AEndPlaneMotion ℝ)
    (τ : ℂ → ℝ) (r : ℂ → ℂ) (hτ : ContDiffOn ℝ ∞ τ U) (hr : ContDiffOn ℝ ∞ r U)
    (hn : ∀ w ∈ U, r w ≠ 0) :
    let e := aEndAmbientChart U F τ r hτ hr hn
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have ht := hτ.comp (contDiff_snd.contDiffOn (s := {p : ℂ × ℂ | p.2 ∈ U})) (fun _ hp => hp)
  have hr' := hr.comp (contDiff_snd.contDiffOn (s := {p : ℂ × ℂ | p.2 ∈ U})) (fun _ hp => hp)
  have hd := F.smooth_symm.comp_contDiffOn (ht.prodMk contDiff_fst.contDiffOn)
  refine ⟨?_,
    (F.smooth.comp_contDiffOn (ht.prodMk
      (contDiff_const.contDiffOn.add (contDiff_fst.contDiffOn.mul hr')))).prodMk
      contDiff_snd.contDiffOn⟩
  change ContDiffOn ℝ ∞ (fun p : ℂ × ℂ =>
    (((F.atTime (τ p.2)).symm p.1 - 1) / r p.2, p.2)) {p | p.2 ∈ U}
  simpa only [div_eq_mul_inv, Function.comp_apply, Pi.inv_apply] using
    (((hd.sub contDiff_const.contDiffOn).mul (hr'.inv (fun p hp => hn p.2 hp))).prodMk
      contDiff_snd.contDiffOn)

/-- The lower, upper, left and right open sectors in the actual slit blocks. -/
def aEndLower : TopologicalSpace.Opens ℂ :=
  ⟨{w | 1 < ‖w‖ ∧ w.im < 0}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt Complex.continuous_im continuous_const)⟩

/-- The upper A-end domain of the first slit block. -/
def aEndUpper : TopologicalSpace.Opens ℂ :=
  ⟨{w | 1 < ‖w‖ ∧ 0 < w.im}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const Complex.continuous_im)⟩

/-- The left A-end domain of the second slit block. -/
def aEndLeft : TopologicalSpace.Opens ℂ :=
  ⟨{w | 1 < ‖w‖ ∧ w ∈ baseB ∧ w.re < 1 / 2}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_baseB.inter (isOpen_lt Complex.continuous_re continuous_const))⟩

/-- The right A-end domain of the second slit block. -/
def aEndRight : TopologicalSpace.Opens ℂ :=
  ⟨{w | 1 < ‖w‖ ∧ w ∈ baseB ∧ 1 / 2 < w.re}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_baseB.inter (isOpen_lt continuous_const Complex.continuous_re))⟩

/-- Sector maps use constant twist families before or after the A-end
correction (X l.473–495). -/
def aEndConstantTwist (c : ℂ) (θ : ℝ) : AEndPlaneMotion ℝ :=
  AEndPlaneMotion.radial c (fun _ => θ) twistProfile contDiff_const (contDiff_profile _ _)

theorem aEndConstantTwist_apply (c : ℂ) (θ s : ℝ) (z : ℂ) :
    (aEndConstantTwist c θ).atTime s z = twist c θ twistProfile z := rfl

/-- The positive right half-twist used to restore the original puncture labels. -/
def aEndRightTwist : AEndPlaneMotion ℝ := aEndConstantTwist 2 Real.pi

/-- The inverse full twist used after the clockwise lower-right crossing. -/
def aEndInverseFull : AEndPlaneMotion ℝ := aEndConstantTwist 2 (-(2 * Real.pi))

/-- The inverse half-twist used after the clockwise lower-left crossing. -/
def aEndInverseHalf : AEndPlaneMotion ℝ := aEndConstantTwist 0 (-Real.pi)

/-- The lower first sector reads the inverse full twist; both left sides after
crossing the lower-left overlap read the clockwise return (X l.473–495). -/
def aEndLowerMotion (K : AEndFramedIsotopy) : AEndPlaneMotion ℝ :=
  (K.motion.trans aEndRightTwist).trans aEndInverseFull

/-- The corrected fiber motion after both lower crossings. -/
def aEndLeftMotion (K : AEndFramedIsotopy) : AEndPlaneMotion ℝ :=
  (aEndLowerMotion K).trans aEndInverseHalf

theorem aEndLowerMotion_apply (K : AEndFramedIsotopy) (s : ℝ) (z : ℂ) :
    (aEndLowerMotion K).atTime s z =
      fullTwist (-1) (rightHalfTwist (K.motion.atTime s z)) := by
  simp only [aEndLowerMotion, aEndRightTwist, aEndInverseFull, aEndConstantTwist_apply,
    AEndPlaneMotion.trans_apply, fullTwist, rightHalfTwist,
    neg_one_mul]

theorem aEndLeftMotion_apply (K : AEndFramedIsotopy) (s : ℝ) (z : ℂ) :
    (aEndLeftMotion K).atTime s z = aEndReturn (rightHalfTwist (K.motion.atTime s z)) := by
  simp only [aEndLeftMotion, AEndPlaneMotion.trans_apply, aEndLowerMotion_apply,
    aEndInverseHalf, aEndConstantTwist_apply, aEndReturn,
    halfTwist, neg_one_mul]

theorem aEndLeft_mem_slit {w : ℂ} (hw : w ∈ aEndLeft) : w ∈ halfTurnSlitB := by
  apply Complex.mem_slitPlane_iff.mpr
  rcases hw.2.1.2 with hi | hneg | hpos
  · exact .inr (by simpa using hi)
  · exact .inl (by simpa using hneg)
  · exact False.elim (by linarith [hw.2.2])

theorem aEndRight_mem_slit {w : ℂ} (hw : w ∈ aEndRight) : w ∈ halfTurnSlitA :=
  Complex.mem_slitPlane_iff.mpr (.inl (by linarith [hw.2.2]))

/-- The common left-root coordinate change on any suitable base subregion. -/
def aEndLeftCoordinates (U : TopologicalSpace.Opens ℂ) (F : AEndPlaneMotion ℝ)
    (hU : (U : Set ℂ) ⊆ halfTurnSlitB) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  aEndAmbientChart U F aEndClock aEndLeftRoot
    (fun _ hw => (contDiffAt_aEndClock (hU hw)).contDiffWithinAt)
    (contDiffOn_halfTurnRootB.neg.mono hU)
    (fun w hw => neg_ne_zero.mpr (halfTurnRootB_ne_zero w (hU hw)))

theorem aEndLeftCoordinates_smooth (U : TopologicalSpace.Opens ℂ) (F : AEndPlaneMotion ℝ)
    (hU : (U : Set ℂ) ⊆ halfTurnSlitB) :
    ContDiffOn ℝ ∞ (aEndLeftCoordinates U F hU) (aEndLeftCoordinates U F hU).source ∧
    ContDiffOn ℝ ∞ (aEndLeftCoordinates U F hU).symm (aEndLeftCoordinates U F hU).target :=
  aEndAmbientChart_smooth _ _ _ _ _ _ _

/-- The right second component uses the principal root and only the fixed
conjugating twist (X l.473–495). -/
def aEndRightCoordinates : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  aEndAmbientChart aEndRight aEndRightTwist (fun _ => 0) Complex.sqrt
    contDiff_const.contDiffOn
    (fun _ hw => (contDiffAt_halfTurnRoot (aEndRight_mem_slit hw)).contDiffWithinAt)
    (fun _ hw => halfTurnRoot_ne_zero (Complex.slitPlane_ne_zero (aEndRight_mem_slit hw)))

theorem aEndRightCoordinates_smooth :
    ContDiffOn ℝ ∞ aEndRightCoordinates aEndRightCoordinates.source ∧
    ContDiffOn ℝ ∞ aEndRightCoordinates.symm aEndRightCoordinates.target :=
  aEndAmbientChart_smooth _ _ _ _ _ _ _


theorem aEndLower_mem_slit {w : ℂ} (hw : w ∈ aEndLower) : w ∈ halfTurnSlitB :=
  Complex.mem_slitPlane_iff.mpr (.inr (neg_ne_zero.mpr hw.2.ne))

theorem aEndUpper_mem_slit {w : ℂ} (hw : w ∈ aEndUpper) : w ∈ halfTurnSlitB :=
  Complex.mem_slitPlane_iff.mpr (.inr (neg_ne_zero.mpr hw.2.ne'))

/-- Coordinate changes on the first slit block's lower open domain. -/
def aEndLowerCoordinates (K : AEndFramedIsotopy) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  aEndLeftCoordinates aEndLower (aEndLowerMotion K) fun _ => aEndLower_mem_slit

/-- Coordinate changes on the first slit block's upper open domain. -/
def aEndUpperCoordinates (K : AEndFramedIsotopy) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  aEndLeftCoordinates aEndUpper (aEndLeftMotion K) fun _ => aEndUpper_mem_slit

/-- Coordinate changes on the second slit block's left open domain. -/
def aEndSecondLeftCoordinates (K : AEndFramedIsotopy) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  aEndLeftCoordinates aEndLeft (aEndLeftMotion K) fun _ => aEndLeft_mem_slit

/-- The two open domains covering the first block's A-end coordinates. -/
def aEndFirstCoordinates (K : AEndFramedIsotopy) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := by
  classical
  have h : Disjoint (aEndLowerCoordinates K).source (aEndUpperCoordinates K).source :=
    Set.disjoint_left.mpr fun _ ha hb => (show ¬ _ from (lt_asymm ha.2)) hb.2
  exact (aEndLowerCoordinates K).disjointUnion (aEndUpperCoordinates K) h h

/-- The two open domains covering the second block's A-end coordinates. -/
def aEndSecondCoordinates (K : AEndFramedIsotopy) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := by
  classical
  have h : Disjoint (aEndSecondLeftCoordinates K).source aEndRightCoordinates.source :=
    Set.disjoint_left.mpr fun _ ha hb => (show ¬ _ from (lt_asymm ha.2.2)) hb.2.2
  exact (aEndSecondLeftCoordinates K).disjointUnion aEndRightCoordinates h h

/-- The range before excluding the punctures is exactly the A-end portion
of the first base block. -/
theorem aEndFirstCoordinates_target (K : AEndFramedIsotopy) (p : ℂ × ℂ) :
    p ∈ (aEndFirstCoordinates K).target ↔ 1 < ‖p.2‖ ∧ p.2 ∈ baseA := by
  change p.2 ∈ aEndLower ∨ p.2 ∈ aEndUpper ↔ _
  constructor
  · rintro (h | h)
    · exact ⟨h.1, .inl h.2.ne⟩
    · exact ⟨h.1, .inl h.2.ne'⟩
  · rintro ⟨h, him | hre⟩
    · exact (lt_or_gt_of_ne him).imp (fun hl => ⟨h, hl⟩) (fun hu => ⟨h, hu⟩)
    · by_cases him : p.2.im = 0
      · have he : p.2 = (p.2.re : ℂ) := Complex.ext rfl (by simpa using him)
        have hn : ‖p.2‖ = p.2.re := calc
          ‖p.2‖ = ‖(p.2.re : ℂ)‖ := congrArg norm he
          _ = p.2.re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre.1.le]
        exact (h.not_ge (hn.symm ▸ hre.2.le)).elim
      · exact (lt_or_gt_of_ne him).imp (fun hl => ⟨h, hl⟩) (fun hu => ⟨h, hu⟩)

/-- The analogous range before excluding the punctures on the second block. -/
theorem aEndSecondCoordinates_target (K : AEndFramedIsotopy) (p : ℂ × ℂ) :
    p ∈ (aEndSecondCoordinates K).target ↔ 1 < ‖p.2‖ ∧ p.2 ∈ baseB := by
  change p.2 ∈ aEndLeft ∨ p.2 ∈ aEndRight ↔ _
  constructor
  · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
  · rintro ⟨h, hb⟩
    exact (lt_or_gt_of_ne hb.1).imp (fun hl => ⟨h, hb, hl⟩) (fun hu => ⟨h, hb, hu⟩)

/-- Read the base-preserving inverse of the first block coordinates. -/
theorem aEndFirstCoordinates_symm (K : AEndFramedIsotopy) {p : ℂ × ℂ}
    (hp : p ∈ (aEndFirstCoordinates K).target) :
    (aEndFirstCoordinates K).symm p =
      (aEndFirstSector K p.2 (1 + p.1 * aEndLeftRoot p.2), p.2) := by
  classical
  change p.2 ∈ aEndLower ∨ p.2 ∈ aEndUpper at hp
  change (if p.2 ∈ aEndLower then (aEndLowerCoordinates K).symm p
    else (aEndUpperCoordinates K).symm p) = _
  rcases hp with h | h
  · rw [ite_eq_left h]
    change ((aEndLowerMotion K).atTime (aEndClock p.2) (1 + p.1 * aEndLeftRoot p.2), p.2) = _
    rw [aEndLowerMotion_apply]
    simp only [aEndFirstSector, h.2, ite_true]
  · rw [ite_eq_right (fun h' => h'.2.not_gt h.2)]
    change ((aEndLeftMotion K).atTime (aEndClock p.2) (1 + p.1 * aEndLeftRoot p.2), p.2) = _
    rw [aEndLeftMotion_apply]
    simp only [aEndFirstSector, h.2.not_gt, ite_false]

/-- Read the base-preserving inverse of the second block coordinates. -/
theorem aEndSecondCoordinates_symm (K : AEndFramedIsotopy) {p : ℂ × ℂ}
    (hp : p ∈ (aEndSecondCoordinates K).target) :
    (aEndSecondCoordinates K).symm p =
      (aEndSecondSector K p.2 (1 + p.1 * aEndSecondRoot p.2), p.2) := by
  classical
  change p.2 ∈ aEndLeft ∨ p.2 ∈ aEndRight at hp
  change (if p.2 ∈ aEndLeft then (aEndSecondLeftCoordinates K).symm p
    else aEndRightCoordinates.symm p) = _
  rcases hp with h | h
  · rw [ite_eq_left h]
    change ((aEndLeftMotion K).atTime (aEndClock p.2) (1 + p.1 * aEndLeftRoot p.2), p.2) = _
    rw [aEndLeftMotion_apply]
    simp only [aEndSecondSector, aEndSecondRoot, h.2.2, ite_true]
  · rw [ite_eq_right (fun h' => h'.2.2.not_gt h.2.2)]
    change (aEndRightTwist.atTime 0 (1 + p.1 * Complex.sqrt p.2), p.2) = _
    simp only [aEndRightTwist, aEndConstantTwist_apply, aEndSecondSector, aEndSecondRoot,
      h.2.2.not_gt, ite_false, rightHalfTwist]

private theorem aEnd_disjointUnion_smooth
    (e f : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    [∀ x, Decidable (x ∈ e.source)] [∀ x, Decidable (x ∈ e.target)]
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target)
    (he : ContDiffOn ℝ ∞ e e.source) (hf : ContDiffOn ℝ ∞ f f.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) (hf' : ContDiffOn ℝ ∞ f.symm f.target) :
    ContDiffOn ℝ ∞ (e.disjointUnion f hs ht) (e.disjointUnion f hs ht).source ∧
    ContDiffOn ℝ ∞ (e.disjointUnion f hs ht).symm (e.disjointUnion f hs ht).target := by
  constructor
  · change ContDiffOn ℝ ∞ (Set.piecewise e.source e f) (e.source ∪ f.source)
    rw [contDiffOn_union_iff_of_isOpen e.open_source f.open_source]
    exact ⟨he.congr (fun _ hx => ite_eq_left hx),
      hf.congr (fun _ hx => ite_eq_right (fun hx' => Set.disjoint_left.mp hs hx' hx))⟩
  · change ContDiffOn ℝ ∞ (Set.piecewise e.target e.symm f.symm) (e.target ∪ f.target)
    rw [contDiffOn_union_iff_of_isOpen e.open_target f.open_target]
    exact ⟨he'.congr (fun _ hx => ite_eq_left hx),
      hf'.congr (fun _ hx => ite_eq_right (fun hx' => Set.disjoint_left.mp ht hx' hx))⟩

theorem aEndFirstCoordinates_smooth (K : AEndFramedIsotopy) :
    ContDiffOn ℝ ∞ (aEndFirstCoordinates K) (aEndFirstCoordinates K).source ∧
    ContDiffOn ℝ ∞ (aEndFirstCoordinates K).symm (aEndFirstCoordinates K).target := by
  classical
  unfold aEndFirstCoordinates
  exact aEnd_disjointUnion_smooth _ _ _ _
    (aEndLeftCoordinates_smooth aEndLower (aEndLowerMotion K) (fun _ => aEndLower_mem_slit)).1
    (aEndLeftCoordinates_smooth aEndUpper (aEndLeftMotion K) (fun _ => aEndUpper_mem_slit)).1
    (aEndLeftCoordinates_smooth aEndLower (aEndLowerMotion K) (fun _ => aEndLower_mem_slit)).2
    (aEndLeftCoordinates_smooth aEndUpper (aEndLeftMotion K) (fun _ => aEndUpper_mem_slit)).2

theorem aEndSecondCoordinates_smooth (K : AEndFramedIsotopy) :
    ContDiffOn ℝ ∞ (aEndSecondCoordinates K) (aEndSecondCoordinates K).source ∧
    ContDiffOn ℝ ∞ (aEndSecondCoordinates K).symm (aEndSecondCoordinates K).target := by
  classical
  unfold aEndSecondCoordinates
  exact aEnd_disjointUnion_smooth _ _ _ _
    (aEndLeftCoordinates_smooth aEndLeft (aEndLeftMotion K) (fun _ => aEndLeft_mem_slit)).1
    aEndRightCoordinates_smooth.1
    (aEndLeftCoordinates_smooth aEndLeft (aEndLeftMotion K) (fun _ => aEndLeft_mem_slit)).2
    aEndRightCoordinates_smooth.2

end ExoticS4.KnotBar

import ExoticS4.Paper.Manifold.AEndSections
import ExoticS4.Paper.Manifold.TableOneHomology

/-!
# The actual A-end midpoint sections in singular homology

The slope tracks lie on the two circles at their original radii in each
stationary collar. Addition of the two integral exponents is realized by
path concatenation on that torus and persists after inclusion in the
filled core (X l.525–535, 587–593).
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private def exponentLoop (a : ℤ) : Path (1 : Circle) 1 :=
  (fixedHoleExponentLoop a).cast (one_zpow a).symm (one_zpow a).symm

private theorem degree_exponentLoop (a : ℤ) : Circle.degree (exponentLoop a) = a :=
  (Circle.degree_congr _ (fixedHoleExponentLoop a) (fun _ ↦ rfl)).trans
    (degree_fixedHoleExponentLoop a)

private theorem exponentLoop_add_homotopic (a b : ℤ) :
    ((exponentLoop a).trans (exponentLoop b)).Homotopic
      (exponentLoop (a + b)) := by
  let f := Circle.fundamentalGroupMulEquiv (1 : Circle)
  apply Path.Homotopic.Quotient.eq.mp
  have h : f (FundamentalGroup.fromPath
      (.mk ((exponentLoop a).trans (exponentLoop b)))) =
      f (FundamentalGroup.fromPath (.mk (exponentLoop (a + b)))) := by
    rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
      Circle.degree_trans, degree_exponentLoop, degree_exponentLoop,
      degree_exponentLoop]
  exact congrArg FundamentalGroup.toPath (f.injective h)

private def slopeTorusLoop (a b : ℤ) : Path ((1, 1) : Circle × Circle) (1, 1) :=
  (exponentLoop a).prod (exponentLoop b)

private theorem slopeTorusLoop_add (a b c d : ℤ) :
    ((slopeTorusLoop a b).trans (slopeTorusLoop c d)).Homotopic
      (slopeTorusLoop (a + c) (b + d)) := by
  unfold slopeTorusLoop
  rw [Path.trans_prod_eq_prod_trans]
  exact homotopic_prod (exponentLoop_add_homotopic a c) (exponentLoop_add_homotopic b d)

private def fixedRadiusTorus (p : fixedHoleSlotBlock) : C(Circle × Circle, fixedHoleSlotBlock) :=
  ⟨fun u ↦ ⟨((u.1 : ℂ) * p.val.1, (u.2 : ℂ) * p.val.2),
    by
      change (0 < ‖(u.1 : ℂ) * p.val.1‖ ∧ ‖(u.1 : ℂ) * p.val.1‖ < 1 / 5) ∧
        (0 < ‖(u.2 : ℂ) * p.val.2‖ ∧ ‖(u.2 : ℂ) * p.val.2‖ < 1)
      have hp := p.property
      change (0 < ‖p.val.1‖ ∧ ‖p.val.1‖ < 1 / 5) ∧ (0 < ‖p.val.2‖ ∧ ‖p.val.2‖ < 1) at hp
      simpa only [norm_mul, Circle.norm_coe, one_mul] using hp⟩, by fun_prop⟩

private theorem fixedRadiusTorus_one (p : fixedHoleSlotBlock) :
    fixedRadiusTorus p (1, 1) = p := by
  apply Subtype.ext
  change ((1 : ℂ) * p.val.1, (1 : ℂ) * p.val.2) = p.val
  simp

private theorem fixedRadiusTorus_map (p : fixedHoleSlotBlock) (a b : ℤ) :
    ((slopeTorusLoop a b).map (fixedRadiusTorus p).continuous).cast
        (fixedRadiusTorus_one p).symm (fixedRadiusTorus_one p).symm =
      fixedHoleSlopeLoop a b p := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (((Circle.expLoop t ^ a : Circle) : ℂ) * p.val.1,
    ((Circle.expLoop t ^ b : Circle) : ℂ) * p.val.2) =
    (((Circle.expLoop t : ℂ) ^ a) * p.val.1, ((Circle.expLoop t : ℂ) ^ b) * p.val.2)
  rw [Circle.coe_zpow, Circle.coe_zpow]

/-- In the actual stationary slot, concatenating two slope tracks adds the
two integral exponents (X l.525–535). -/
theorem fixedHoleSlopeLoop_add (p : fixedHoleSlotBlock) (a b c d : ℤ) :
    ((fixedHoleSlopeLoop a b p).trans (fixedHoleSlopeLoop c d p)).Homotopic
      (fixedHoleSlopeLoop (a + c) (b + d) p) := by
  have h := (slopeTorusLoop_add a b c d).map (fixedRadiusTorus p)
  rw [Path.map_trans] at h
  have hc := h.pathCast (fixedRadiusTorus_one p).symm (fixedRadiusTorus_one p).symm
  rwa [Path.cast_trans _ _ (hb := (fixedRadiusTorus_one p).symm),
    fixedRadiusTorus_map, fixedRadiusTorus_map, fixedRadiusTorus_map] at hc

private def slotIntoCore (E : OpenPartialHomeomorph OSpace (ℂ × ℂ))
    (h : (fixedHoleSlotBlock : Set (ℂ × ℂ)) ⊆ E.target) : C(fixedHoleSlotBlock, OSpace) :=
  ⟨fun p ↦ E.symm p,
    E.continuousOn_symm.comp_continuous continuous_subtypeVal (fun p ↦ h p.property)⟩

private def slopeClass (f : C(fixedHoleSlotBlock, OSpace)) (p : fixedHoleSlotBlock)
    (τ : Path oBase (f p)) (a b : ℤ) : OSpaceH1 :=
  oLoopClass (basedLoop τ ((fixedHoleSlopeLoop a b p).map f.continuous))

private theorem slopeClass_add (f : C(fixedHoleSlotBlock, OSpace)) (p : fixedHoleSlotBlock)
    (τ : Path oBase (f p)) (a b c d : ℤ) :
    slopeClass f p τ (a + c) (b + d) = slopeClass f p τ a b + slopeClass f p τ c d := by
  let v := (fixedHoleSlopeLoop a b p).map f.continuous
  let w := (fixedHoleSlopeLoop c d p).map f.continuous
  let u := (fixedHoleSlopeLoop (a + c) (b + d) p).map f.continuous
  have hs : (v.trans w).Homotopic u := by
    rw [← Path.map_trans]
    exact (fixedHoleSlopeLoop_add p a b c d).map f
  have hh : (basedLoop τ u).Homotopic ((basedLoop τ v).trans (basedLoop τ w)) :=
    (basedLoop_homotopic τ hs.symm).trans (basedLoop_trans τ v w).symm
  have hclass := congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq hh)
  change oLoopClass (basedLoop τ u) = oLoopClass ((basedLoop τ v).trans (basedLoop τ w)) at hclass
  exact hclass.trans (oLoopClass_trans _ _)

private theorem slopeClass_midpoint (f : C(fixedHoleSlotBlock, OSpace)) (p : fixedHoleSlotBlock)
    (τ : Path oBase (f p)) :
    (2 : ℤ) • slopeClass f p τ 1 1 = slopeClass f p τ 1 0 + slopeClass f p τ 1 2 := by
  rw [two_zsmul, ← slopeClass_add, ← slopeClass_add]
  rfl

/-- In the `1|3` stationary slot the `(1,1)` track is the homological half-sum
of the `(1,0)` and `(1,2)` tracks, with the same basing (X l.525–530). -/
theorem slotOneThree_midpoint (p : fixedHoleSlotBlock)
    (τ : Path oBase (slotOneThreeChart.symm p)) :
    (2 : ℤ) • oLoopClass (basedLoop τ (slotOneThreeLoop 1 1 p)) =
      oLoopClass (basedLoop τ (slotOneThreeLoop 1 0 p)) +
        oLoopClass (basedLoop τ (slotOneThreeLoop 1 2 p)) :=
  slopeClass_midpoint (slotIntoCore slotOneThreeChart fixedHoleSlotBlock_target_one) p τ

/-- In the `2|3` stationary slot the same midpoint formula uses the reciprocal
fiber and base coordinates (X l.525–530). -/
theorem slotTwoThree_midpoint (p : fixedHoleSlotBlock)
    (τ : Path oBase (slotTwoThreeChart.symm p)) :
    (2 : ℤ) • oLoopClass (basedLoop τ (slotTwoThreeLoop 1 1 p)) =
      oLoopClass (basedLoop τ (slotTwoThreeLoop 1 0 p)) +
        oLoopClass (basedLoop τ (slotTwoThreeLoop 1 2 p)) :=
  slopeClass_midpoint (slotIntoCore slotTwoThreeChart fixedHoleSlotBlock_target_two) p τ

end ExoticS4.KnotBar

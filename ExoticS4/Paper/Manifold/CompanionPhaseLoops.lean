import ExoticS4.Paper.Manifold.CompanionGeometricPresentation
import ExoticS4.Paper.Manifold.CompanionTransverseProduct
import ExoticS4.Paper.Manifold.TransportLoops

/-!
# Transverse phase turns on the two native companion sides

At constant transverse radius above or below the splitting torus, the
angular coordinate of the marked transverse cylinder can make a full turn.
The paths into those circles use the same physical central basepoint.
-/

open CategoryTheory Limits Multiplicative Set Topology TauCeti
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

private abbrev Radius := Ioo (0 : ℝ) 1
private abbrev startPhase : Circle := -1

private def phaseSphere (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius) : CompanionSphere :=
  companionTransverseChart p hp (1, v, r)

private theorem phaseSphere_coordinates (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius) :
    companionComplexCoordinates (phaseSphere p hp v r) =
      ((r : ℝ) • (v⁻¹ : Circle).val,
        √(1 - (r : ℝ) ^ 2) • (v ^ (-(p / 2 : ℕ) : ℤ) : Circle).val) := by
  simpa [phaseSphere] using companionTransverseChart_coordinates p hp 1 (v, r)

private theorem phaseSphere_norm_fst (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius) :
    ‖(companionComplexCoordinates (phaseSphere p hp v r)).1‖ = (r : ℝ) := by
  rw [phaseSphere_coordinates]
  simp [abs_of_pos r.property.1]

private theorem phaseSphere_norm_snd (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius) :
    ‖(companionComplexCoordinates (phaseSphere p hp v r)).2‖ = √(1 - (r : ℝ) ^ 2) := by
  rw [phaseSphere_coordinates]
  simp [Real.sqrt_nonneg]

private theorem phaseSphere_norm_snd_pos (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius) :
    0 < ‖(companionComplexCoordinates (phaseSphere p hp v r)).2‖ := by
  rw [phaseSphere_norm_snd]
  exact Real.sqrt_pos.2 (by nlinarith [r.property.1, r.property.2])

private theorem phaseSphere_avoids (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) : phaseSphere p hp v r ∉ range (companionKnot p hp) := by
  intro hk
  have he := (companionTransverseChart_mem_knot_iff p hp 1 (v, r)).mp hk
  exact h.elim (fun hv ↦ hv (congrArg Prod.fst he)) (fun hr ↦ hr (congrArg Prod.snd he))

private def phasePoint (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) : CompanionComplement p hp :=
  ⟨phaseSphere p hp v r, phaseSphere_avoids p hp v r h⟩

private theorem cliffordRadius_sq : (cliffordRadius : ℝ) ^ 2 = 1 / 2 := by
  change ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem phasePoint_firstSide (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) (hr : cliffordRadius.val ≤ r.val) :
    phasePoint p hp v r h ∈ companionFirstSide p hp := by
  change ‖(companionComplexCoordinates (phaseSphere p hp v r)).2‖ ≤
    ‖(companionComplexCoordinates (phaseSphere p hp v r)).1‖
  rw [phaseSphere_norm_fst, phaseSphere_norm_snd]
  have hs : (√(1 - r.val ^ 2)) ^ 2 = 1 - r.val ^ 2 :=
    Real.sq_sqrt (by nlinarith [r.property.1, r.property.2])
  by_contra! hlt
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg r.property.1.le cliffordRadius.property.1.le),
    mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg r.property.1 (Real.sqrt_nonneg (1 - r.val ^ 2))),
    cliffordRadius_sq]

private theorem phasePoint_secondSide (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) (hr : r.val ≤ cliffordRadius.val) :
    phasePoint p hp v r h ∈ companionSecondSide p hp := by
  change ‖(companionComplexCoordinates (phaseSphere p hp v r)).1‖ ≤
    ‖(companionComplexCoordinates (phaseSphere p hp v r)).2‖
  rw [phaseSphere_norm_fst, phaseSphere_norm_snd]
  have hs : (√(1 - r.val ^ 2)) ^ 2 = 1 - r.val ^ 2 :=
    Real.sq_sqrt (by nlinarith [r.property.1, r.property.2])
  by_contra! hlt
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg cliffordRadius.property.1.le r.property.1.le),
    mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg r.property.1 (Real.sqrt_nonneg (1 - r.val ^ 2))),
    cliffordRadius_sq]

private def phaseFirst (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) (hr : cliffordRadius.val ≤ r.val) : companionFirstSide p hp :=
  ⟨phasePoint p hp v r h, phasePoint_firstSide p hp v r h hr⟩

private def phaseSecond (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) (hr : r.val ≤ cliffordRadius.val) : companionSecondSide p hp :=
  ⟨phasePoint p hp v r h, phasePoint_secondSide p hp v r h hr⟩

private theorem phaseFirst_axis (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) (hr : cliffordRadius.val ≤ r.val) :
    companionFirstSideAxis p hp (phaseFirst p hp v r h hr) = v⁻¹ := by
  apply Circle.ext
  change ‖(companionComplexCoordinates (phaseSphere p hp v r)).1‖⁻¹ •
    (companionComplexCoordinates (phaseSphere p hp v r)).1 = _
  rw [phaseSphere_norm_fst, phaseSphere_coordinates]
  exact inv_smul_smul₀ r.property.1.ne' _

private theorem phaseSecond_axis (p : ℕ) (hp : Odd p) (v : Circle) (r : Radius)
    (h : v ≠ 1 ∨ r ≠ cliffordRadius) (hr : r.val ≤ cliffordRadius.val) :
    companionSecondSideAxis p hp (phaseSecond p hp v r h hr) = v ^ (-(p / 2 : ℕ) : ℤ) := by
  apply Circle.ext
  change ‖(companionComplexCoordinates (phaseSphere p hp v r)).2‖⁻¹ •
    (companionComplexCoordinates (phaseSphere p hp v r)).2 = _
  rw [phaseSphere_norm_snd, phaseSphere_coordinates]
  exact inv_smul_smul₀ (Real.sqrt_pos.2 (by nlinarith [r.property.1, r.property.2])).ne' _

private def radialInterpolation (r : Radius) (t : I) : Radius :=
  ⟨(1 - (t : ℝ)) * cliffordRadius.val + t.val * r.val, by
    exact (convex_Ioo (0 : ℝ) 1) cliffordRadius.property r.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

private theorem radialInterpolation_zero (r : Radius) : radialInterpolation r 0 = cliffordRadius :=
  Subtype.ext (by simp [radialInterpolation])

private theorem radialInterpolation_one (r : Radius) : radialInterpolation r 1 = r :=
  Subtype.ext (by simp [radialInterpolation])

private theorem radialInterpolation_ge (r : Radius) (t : I) (hr : cliffordRadius.val ≤ r.val) :
    cliffordRadius.val ≤ (radialInterpolation r t).val := by
  change cliffordRadius.val ≤ (1 - (t : ℝ)) * cliffordRadius.val + t.val * r.val
  nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hr)]

private theorem radialInterpolation_le (r : Radius) (t : I) (hr : r.val ≤ cliffordRadius.val) :
    (radialInterpolation r t).val ≤ cliffordRadius.val := by
  change (1 - (t : ℝ)) * cliffordRadius.val + t.val * r.val ≤ cliffordRadius.val
  nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hr)]

private theorem phaseSphere_radialInterpolation_continuous (p : ℕ) (hp : Odd p) (r : Radius) :
    Continuous (fun t ↦ phaseSphere p hp startPhase (radialInterpolation r t)) := by
  apply continuous_subtypeVal.comp ((companionTransverseChart p hp).continuous.comp _)
  apply Continuous.prodMk continuous_const (Continuous.prodMk continuous_const _)
  apply Continuous.subtype_mk
  change Continuous fun t : I ↦ (1 - (t : ℝ)) * cliffordRadius.val + t.val * r.val
  fun_prop

private theorem phaseSphere_turn_continuous (p : ℕ) (hp : Odd p) (r : Radius) :
    Continuous (fun z : Circle ↦ phaseSphere p hp (z * startPhase) r) :=
  continuous_subtypeVal.comp ((companionTransverseChart p hp).continuous.comp
    (continuous_const.prodMk ((continuous_id.mul continuous_const).prodMk continuous_const)))


private theorem startPhase_ne : (startPhase : Circle) ≠ 1 :=
  Circle.neg_ne_self 1

private def highPhaseIn (p : ℕ) (hp : Odd p) (r : Radius) (hr : cliffordRadius.val < r.val) :
    C(Circle, ↥(ClosedPatches.neighborhood (companionSecondSide p hp) (companionOverlapPatch p hp))) :=
  ⟨fun z ↦ companionFirstOpenSideEquiv p hp
    (phaseFirst p hp (z * startPhase) r (Or.inr (fun h ↦ hr.ne' (congrArg Subtype.val h))) hr.le),
    (companionFirstOpenSideEquiv p hp).continuous.comp
      (((phaseSphere_turn_continuous p hp r).subtype_mk _).subtype_mk _)⟩

private def lowPhaseIn (p : ℕ) (hp : Odd p) (r : Radius) (hr : r.val < cliffordRadius.val) :
    C(Circle, ↥(ClosedPatches.neighborhood (companionFirstSide p hp) (companionOverlapPatch p hp))) :=
  ⟨fun z ↦ companionSecondOpenSideEquiv p hp
    (phaseSecond p hp (z * startPhase) r (Or.inr (fun h ↦ hr.ne (congrArg Subtype.val h))) hr.le),
    (companionSecondOpenSideEquiv p hp).continuous.comp
      (((phaseSphere_turn_continuous p hp r).subtype_mk _).subtype_mk _)⟩

private theorem base_eq_phasePoint (p : ℕ) (hp : Odd p) :
    base p hp = phasePoint p hp startPhase cliffordRadius (Or.inl startPhase_ne) := by
  apply Subtype.ext
  change (markedFiber p hp 1 : CompanionSphere) = phaseSphere p hp startPhase cliffordRadius
  rw [markedFiber_apply, ← companionTransverseChart_annulus]
  rfl

private def highAccess (p : ℕ) (hp : Odd p) (r : Radius) (hr : cliffordRadius.val < r.val) :
    Path (firstOpenBase p hp) (highPhaseIn p hp r hr 1) where
  toContinuousMap :=
    ⟨fun t ↦ companionFirstOpenSideEquiv p hp
      (phaseFirst p hp startPhase (radialInterpolation r t) (Or.inl startPhase_ne)
        (radialInterpolation_ge r t hr.le)),
      (companionFirstOpenSideEquiv p hp).continuous.comp
        (((phaseSphere_radialInterpolation_continuous p hp r).subtype_mk _).subtype_mk _)⟩
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    change phaseSphere p hp startPhase (radialInterpolation r 0) = (base p hp : CompanionSphere)
    rw [radialInterpolation_zero, base_eq_phasePoint]
    rfl
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    change phaseSphere p hp startPhase (radialInterpolation r 1) = phaseSphere p hp (1 * startPhase) r
    rw [radialInterpolation_one, one_mul]

private def lowAccess (p : ℕ) (hp : Odd p) (r : Radius) (hr : r.val < cliffordRadius.val) :
    Path (secondOpenBase p hp) (lowPhaseIn p hp r hr 1) where
  toContinuousMap :=
    ⟨fun t ↦ companionSecondOpenSideEquiv p hp
      (phaseSecond p hp startPhase (radialInterpolation r t) (Or.inl startPhase_ne)
        (radialInterpolation_le r t hr.le)),
      (companionSecondOpenSideEquiv p hp).continuous.comp
        (((phaseSphere_radialInterpolation_continuous p hp r).subtype_mk _).subtype_mk _)⟩
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    change phaseSphere p hp startPhase (radialInterpolation r 0) = (base p hp : CompanionSphere)
    rw [radialInterpolation_zero, base_eq_phasePoint]
    rfl
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    change phaseSphere p hp startPhase (radialInterpolation r 1) = phaseSphere p hp (1 * startPhase) r
    rw [radialInterpolation_one, one_mul]

private def highOpenLoop (p : ℕ) (hp : Odd p) (r : Radius) (hr : cliffordRadius.val < r.val) :
    Path (firstOpenBase p hp) (firstOpenBase p hp) :=
  KnotBar.basedLoop (highAccess p hp r hr) (Circle.expLoop.map (highPhaseIn p hp r hr).continuous)

private def lowOpenLoop (p : ℕ) (hp : Odd p) (r : Radius) (hr : r.val < cliffordRadius.val) :
    Path (secondOpenBase p hp) (secondOpenBase p hp) :=
  KnotBar.basedLoop (lowAccess p hp r hr) (Circle.expLoop.map (lowPhaseIn p hp r hr).continuous)

/-- A positive angular turn at a radius in the first side, based from the marked central fiber. -/
def highPhaseLoop (p : ℕ) (hp : Odd p) (r : Radius) (hr : cliffordRadius.val < r.val) :
    Path (base p hp) (base p hp) :=
  (highOpenLoop p hp r hr).map continuous_subtypeVal

/-- A positive angular turn at a radius in the second side, based from the same marked fiber. -/
def lowPhaseLoop (p : ℕ) (hp : Odd p) (r : Radius) (hr : r.val < cliffordRadius.val) :
    Path (base p hp) (base p hp) :=
  (lowOpenLoop p hp r hr).map continuous_subtypeVal

private theorem degree_basedLoop_map {X : Type} [TopologicalSpace X] {x y : X}
    (f : C(X,Circle)) (a : Path x y) (q : Path y y) :
    Circle.degree ((KnotBar.basedLoop a q).map f.continuous) =
      Circle.degree (q.map f.continuous) := by
  rw [KnotBar.basedLoop, Path.map_trans, Path.map_trans, ← Path.map_symm]
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rw [← Circle.angleChange_eq_degree_mul, ← Circle.angleChange_eq_degree_mul,
    Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_symm]
  ring

private theorem mapOfEq_loop_degree {X : Type} [TopologicalSpace X] {x : X} {y : Circle}
    (f : C(X,Circle)) (h : f x = y) (q : Path x x) :
    Circle.fundamentalGroupMulEquiv y
        (FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) =
      ofAdd (Circle.degree (q.map f.continuous)) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl]
  exact (congrArg (Circle.fundamentalGroupMulEquiv (f x))
    (FundamentalGroup.map_fromPath f x q)).trans
      (Circle.fundamentalGroupMulEquiv_fromPath (q.map f.continuous))

private theorem highPhaseIn_axis (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : cliffordRadius.val < r.val) (z : Circle) :
    firstAxisNormalized p hp (highPhaseIn p hp r hr z) = z ^ (-1 : ℤ) := by
  change firstAxisNormalized p hp (companionFirstOpenSideEquiv p hp
    (phaseFirst p hp (z * startPhase) r _ hr.le)) = _
  rw [firstAxisNormalized_on_closed, phaseFirst_axis]
  change (z * startPhase)⁻¹ * startPhase = _
  simp

private theorem lowPhaseIn_axis (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : r.val < cliffordRadius.val) (z : Circle) :
    secondAxisNormalized p hp (lowPhaseIn p hp r hr z) = z ^ (-(p / 2 : ℕ) : ℤ) := by
  change secondAxisNormalized p hp (companionSecondOpenSideEquiv p hp
    (phaseSecond p hp (z * startPhase) r _ hr.le)) = _
  rw [secondAxisNormalized_on_closed, phaseSecond_axis, mul_zpow]
  exact mul_inv_cancel_right _ _


private theorem degree_phaseTurn {X : Type} [TopologicalSpace X] (g : C(Circle,X)) (f : C(X,Circle))
    (n : ℤ) (h : ∀ z, f (g z) = z ^ n) :
    Circle.degree ((Circle.expLoop.map g.continuous).map f.continuous) = n := by
  rw [Circle.degree_congr _ (Circle.expLoop.map (continuous_zpow n)) fun t ↦ h (Circle.expLoop t),
    Circle.degree_map_zpow, Circle.degree_expLoop, mul_one]

/-- The upper angular turn winds in the negative first axis direction. -/
theorem groupEquiv_highPhaseLoop (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : cliffordRadius.val < r.val) :
    groupEquiv p hp (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (highPhaseLoop p hp r hr))) =
      (companionB p)⁻¹ := by
  have hm := FundamentalGroup.map_fromPath (ContinuousMap.subtypeVal _) (firstOpenBase p hp)
    (highOpenLoop p hp r hr)
  refine (congrArg (groupEquiv p hp) hm).symm.trans ?_
  rw [groupEquiv_firstOpen_map, firstOpenGroup_apply, mapOfEq_loop_degree]
  have h : Circle.degree ((highOpenLoop p hp r hr).map (firstAxisNormalized p hp).continuous) = -1 :=
    (degree_basedLoop_map (firstAxisNormalized p hp).toFun _ _).trans
      (degree_phaseTurn (highPhaseIn p hp r hr) (firstAxisNormalized p hp).toFun
        (-1) (highPhaseIn_axis p hp r hr))
  rw [h]
  rfl

/-- The lower angular turn winds negatively along the second axis with the Bézout coefficient. -/
theorem groupEquiv_lowPhaseLoop (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : r.val < cliffordRadius.val) :
    groupEquiv p hp (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lowPhaseLoop p hp r hr))) =
      (companionAxis p ^ (p / 2))⁻¹ := by
  have hm := FundamentalGroup.map_fromPath (ContinuousMap.subtypeVal _) (secondOpenBase p hp)
    (lowOpenLoop p hp r hr)
  refine (congrArg (groupEquiv p hp) hm).symm.trans ?_
  rw [groupEquiv_secondOpen_map, secondOpenGroup_apply, mapOfEq_loop_degree]
  have h : Circle.degree ((lowOpenLoop p hp r hr).map (secondAxisNormalized p hp).continuous) =
      -(p / 2 : ℕ) :=
    (degree_basedLoop_map (secondAxisNormalized p hp).toFun _ _).trans
      (degree_phaseTurn (lowPhaseIn p hp r hr) (secondAxisNormalized p hp).toFun
        (-(p / 2 : ℕ) : ℤ) (lowPhaseIn_axis p hp r hr))
  rw [h]
  change companionAxis p ^ (-(p / 2 : ℕ) : ℤ) = _
  rw [zpow_neg, zpow_natCast]

/-- The based transverse contour compares a low turn with the reversed high turn. -/
def transverseContour (p : ℕ) (hp : Odd p) (lo hi : Radius)
    (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val) :
    Path (base p hp) (base p hp) :=
  (lowPhaseLoop p hp lo hlo).trans (highPhaseLoop p hp hi hhi).symm

/-- The contour in the physical transverse cylinder reads the Bézout word of (3.1). -/
theorem groupEquiv_transverseContour (p : ℕ) (hp : Odd p) (lo hi : Radius)
    (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val) :
    groupEquiv p hp (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (transverseContour p hp lo hi hlo hhi))) =
      companionMeridian p := by
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (transverseContour p hp lo hi hlo hhi)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (highPhaseLoop p hp hi hhi)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lowPhaseLoop p hp lo hlo)) := rfl
  rw [he, map_mul, map_inv, groupEquiv_highPhaseLoop, groupEquiv_lowPhaseLoop, inv_inv,
    companionMeridian, show p / 2 = (p - 1) / 2 by obtain ⟨m, rfl⟩ := hp; omega]


/-- The angular circle at a radius different from the Clifford radius, starting at phase −1. -/
def transverseAngularMap (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    C(Circle, CompanionComplement p hp) :=
  ⟨fun z ↦ phasePoint p hp (z * startPhase) r (Or.inr hr),
    (phaseSphere_turn_continuous p hp r).subtype_mk _⟩

theorem transverseAngularMap_apply (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius)
    (z : Circle) : (transverseAngularMap p hp r hr z : CompanionSphere) =
      (companionTransverseChart p hp (1, z * (-1 : Circle), r) : CompanionSphere) :=
  rfl

/-- Radial access to an angular turn, at the common phase −1. -/
def transverseRadialAccess (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    Path (base p hp) (transverseAngularMap p hp r hr 1) where
  toContinuousMap :=
    ⟨fun t ↦ phasePoint p hp startPhase (radialInterpolation r t) (Or.inl startPhase_ne),
      (phaseSphere_radialInterpolation_continuous p hp r).subtype_mk _⟩
  source' := by
    apply Subtype.ext
    change phaseSphere p hp startPhase (radialInterpolation r 0) = (base p hp : CompanionSphere)
    rw [radialInterpolation_zero, base_eq_phasePoint]
    rfl
  target' := by
    apply Subtype.ext
    change phaseSphere p hp startPhase (radialInterpolation r 1) = phaseSphere p hp (1 * startPhase) r
    rw [radialInterpolation_one, one_mul]

theorem transverseRadialAccess_apply (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius)
    (t : I) : (transverseRadialAccess p hp r hr t : CompanionSphere) =
      (companionTransverseChart p hp (1, (-1 : Circle), radialInterpolation r t) : CompanionSphere) :=
  rfl

theorem highPhaseLoop_eq_basedAngular (p : ℕ) (hp : Odd p) (r : Radius)
    (h : cliffordRadius.val < r.val) :
    highPhaseLoop p hp r h =
      KnotBar.basedLoop (transverseRadialAccess p hp r (fun e ↦ h.ne' (congrArg Subtype.val e)))
        (Circle.expLoop.map (transverseAngularMap p hp r (fun e ↦ h.ne' (congrArg Subtype.val e))).continuous) := by
  let hr : r ≠ cliffordRadius := fun e ↦ h.ne' (congrArg Subtype.val e)
  have he : (highAccess p hp r h).map continuous_subtypeVal = transverseRadialAccess p hp r hr :=
    Path.ext (funext fun _ ↦ rfl)
  have ht : ((Circle.expLoop.map (highPhaseIn p hp r h).continuous).map continuous_subtypeVal) =
      Circle.expLoop.map (transverseAngularMap p hp r hr).continuous := Path.ext (funext fun _ ↦ rfl)
  unfold highPhaseLoop highOpenLoop KnotBar.basedLoop
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, he, ht]
  rfl

theorem lowPhaseLoop_eq_basedAngular (p : ℕ) (hp : Odd p) (r : Radius)
    (h : r.val < cliffordRadius.val) :
    lowPhaseLoop p hp r h =
      KnotBar.basedLoop (transverseRadialAccess p hp r (fun e ↦ h.ne (congrArg Subtype.val e)))
        (Circle.expLoop.map (transverseAngularMap p hp r (fun e ↦ h.ne (congrArg Subtype.val e))).continuous) := by
  let hr : r ≠ cliffordRadius := fun e ↦ h.ne (congrArg Subtype.val e)
  have he : (lowAccess p hp r h).map continuous_subtypeVal = transverseRadialAccess p hp r hr :=
    Path.ext (funext fun _ ↦ rfl)
  have ht : ((Circle.expLoop.map (lowPhaseIn p hp r h).continuous).map continuous_subtypeVal) =
      Circle.expLoop.map (transverseAngularMap p hp r hr).continuous := Path.ext (funext fun _ ↦ rfl)
  unfold lowPhaseLoop lowOpenLoop KnotBar.basedLoop
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, he, ht]
  rfl

end ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

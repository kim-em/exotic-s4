import ExoticS4.Paper.Manifold.SatelliteNearbyTransverseCollarGraphs

/-!
# Degree one of angular maps at signed cylinder levels

A continuous comparison fixing the central circle gives a homotopy from
the identity to each angular map on a signed strip. If a level has a
smooth local angular inverse everywhere, the degree-one lift has positive
derivative and descends to an exact circle diffeomorphism
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev Line := 𝓘(ℝ)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

/-- The angular coordinate of a continuous cylinder comparison at a
specified level of its source strip (X, lines 652–656 and 864–883). -/
def cylinderLevelAngularMap {S : Set ℝ} {C : Cylinder → Cylinder}
    (hC : ContinuousOn C (Prod.snd ⁻¹' S)) {t : ℝ} (ht : t ∈ S) : C(Circle, Circle) :=
  ⟨fun w ↦ (C (w, t)).1, hC.fst.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ht)⟩

/-- Given a continuous cylinder map fixing the central circle pointwise on a
convex depth interval containing zero, its angular map at each level is
homotopic to the identity.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem cylinderLevelAngularMap_homotopic_id {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S)
    {C : Cylinder → Cylinder} (hC : ContinuousOn C (Prod.snd ⁻¹' S))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0)) {t : ℝ} (ht : t ∈ S) :
    (cylinderLevelAngularMap hC ht).Homotopic (ContinuousMap.id Circle) := by
  let Q (q : I × Circle) : Cylinder := (q.2, (q.1 : ℝ) * t)
  have hc : Continuous Q := continuous_snd.prodMk
    ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)
  have hQ (q : I × Circle) : Q q ∈ Prod.snd ⁻¹' S :=
    hS.smul_mem_of_zero_mem h0 ht q.1.property
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun q ↦ (C (Q q)).1
    continuous_toFun := hC.fst.comp_continuous hc hQ
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro w
    change (C (w, 0 * t)).1 = w
    rw [zero_mul, hcenter]
  · intro w
    change (C (w, 1 * t)).1 = (C (w, t)).1
    rw [one_mul]

/-- Given a continuous cylinder map fixing the central circle pointwise on a
convex depth interval containing zero, each angular level map has degree one.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem cylinderLevelAngularMap_degree_one {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S)
    {C : Cylinder → Cylinder} (hC : ContinuousOn C (Prod.snd ⁻¹' S))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0)) {t : ℝ} (ht : t ∈ S) :
    (cylinderLevelAngularMap hC ht).circleDegree = 1 :=
  (cylinderLevelAngularMap_homotopic_id hS h0 hC hcenter ht).circleDegree_eq.trans
    ContinuousMap.circleDegree_id

/-- Given a degree-one smooth local circle diffeomorphism, construct a smooth
real lift with unit deck translation and strictly positive derivative.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_positive_angularLift_of_degree_one_localDiffeomorph (f : C(Circle, Circle))
    (hdeg : f.circleDegree = 1) (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, F (x + 1) = F x + 1) ∧
      (∀ x, 0 < deriv F x) ∧ ∀ x, unitAngle (F x) = f (unitAngle x) := by
  obtain ⟨L, hL, heq⟩ := Circle.exists_lift_continuousMap f
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let F : ℝ → ℝ := fun x ↦ L (c * x) / c
  have hF : Continuous F := (hL.comp (continuous_const.mul continuous_id)).div_const c
  have hphase (x : ℝ) : unitAngle (F x) = f (unitAngle x) := by
    change Circle.exp (c * (L (c * x) / c)) = f (Circle.exp (c * x))
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
    exact heq (c * x)
  have hcomp : unitAngle ∘ F = f ∘ unitAngle := funext hphase
  have hloc : IsLocalDiffeomorph Line Line ∞ F := fun x ↦
    (hcomp.symm ▸ ((unitAngle_local x).comp (hg := hf (unitAngle x)))).of_comp_left
      (unitAngle_local (F x)) (hF.continuousAt)
  have hs : ContDiff ℝ ∞ F := hloc.contMDiff.contDiff
  have hdeck (x : ℝ) : F (x + 1) = F x + 1 := by
    have h := Circle.lift_add_two_pi_of_circleDegree_eq_one hdeg hL heq (c * x)
    change L (c * x + c) = L (c * x) + c at h
    change L (c * (x + 1)) / c = L (c * x) / c + 1
    rw [mul_add, mul_one, h, add_div, div_self hc.ne']
  have hn (x : ℝ) : deriv F x ≠ 0 := by
    have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hinj : Function.Injective (mfderiv Line Line F x) := by
      rw [← (hloc x).mfderivToContinuousLinearEquiv_coe hn0]
      exact ((hloc x).mfderivToContinuousLinearEquiv hn0).injective
    rw [mfderiv_eq_fderiv] at hinj
    intro hz
    have hzero : (fderiv ℝ F x) (1 : ℝ) = (fderiv ℝ F x) 0 := by
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, hz]
      simp
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj hzero)
  obtain ⟨y, _, hy⟩ := exists_deriv_eq_slope F zero_lt_one hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
  have hF1 : F 1 = F 0 + 1 := by simpa only [zero_add] using hdeck 0
  have hy' : 0 < deriv F y := by
    rw [hy, hF1]
    ring_nf
    exact zero_lt_one
  have hpos (x : ℝ) : 0 < deriv F x :=
    (isPreconnected_univ (X := ℝ)).lt_of_ne (hs.continuous_deriv (by simp)).continuousOn
      (fun z _ ↦ hn z) ⟨y, mem_univ y, hy'⟩ (mem_univ x)
  exact ⟨F, hs, hdeck, hpos, hphase⟩

/-- Given a degree-one smooth local circle diffeomorphism, identify it with the
exact underlying map of a degree-one smooth circle diffeomorphism.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_circleDiffeomorph_of_degree_one_localDiffeomorph (f : C(Circle, Circle))
    (hdeg : f.circleDegree = 1) (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f) :
    ∃ e : CircleDiff, e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧ ∀ w, e w = f w := by
  obtain ⟨F, hs, hdeck, hpos, hphase⟩ :=
    exists_positive_angularLift_of_degree_one_localDiffeomorph f hdeg hf
  let E := transverseCollarPhaseDiffeomorph hs hpos hdeck
  obtain ⟨e, he, hexact⟩ := exists_degreeOneCircleDiffeomorph_of_angularLift E hdeck
  refine ⟨e, he, fun w ↦ ?_⟩
  obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
  have hw : unitAngle p.1 = w := congrArg Prod.fst hp
  rw [← hw]
  exact (hexact p.1).trans (hphase p.1)

/-- Given a continuous cylinder map fixing the central circle on a convex depth
interval containing zero, and smooth local angular inverses at a selected
level, construct the exact degree-one angular diffeomorphism at that level.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_cylinderLevelAngularDiffeomorph {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S)
    {C : Cylinder → Cylinder} (hC : ContinuousOn C (Prod.snd ⁻¹' S))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0)) {t : ℝ} (ht : t ∈ S)
    (hlocal : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (fun w : Circle ↦ (C (w, t)).1)) :
    ∃ e : CircleDiff, e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧
      ∀ w, e w = (C (w, t)).1 :=
  exists_circleDiffeomorph_of_degree_one_localDiffeomorph _
    (cylinderLevelAngularMap_degree_one hS h0 hC hcenter ht) hlocal

end ExoticS4.KnotBar.SignedDepth

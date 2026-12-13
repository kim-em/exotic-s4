import ExoticS4.Paper.Manifold.SatelliteSmoothGraphAnnulus

/-!
# Smooth depth graphs of transverse collar curves

A smooth positively parametrized angular lift is a global real
diffeomorphism. Its inverse expresses the periodic depth as a function of angle.
Two disjoint graphs have consistent depth order.
-/

open TauCeti Function Set Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

open private surjective_of_continuous_deck
  from ExoticS4.Paper.Manifold.SatelliteSmoothGraphAnnulus

private abbrev Line := 𝓘(ℝ)

/-- Given a positive smooth unit-equivariant angular lift, construct its
smooth inverse on the whole real angle line.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def transverseCollarPhaseDiffeomorph {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ x, 0 < deriv F x) (hdeck : ∀ x, F (x + 1) = F x + 1) :
    ℝ ≃ₘ⟮Line, Line⟯ ℝ := by
  have hloc : IsLocalDiffeomorph Line Line ∞ F := by
    intro x
    apply isLocalDiffeomorphAt_of_injective_mfderiv hF.contMDiff.contMDiffOn isOpen_univ
      (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) _ rfl
    rw [mfderiv_eq_fderiv]
    change Injective (fderiv ℝ F x : ℝ → ℝ)
    intro u v huv
    change (fderiv ℝ F x) u = (fderiv ℝ F x) v at huv
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at huv
    exact mul_right_cancel₀ (hd x).ne' huv
  exact hloc.diffeomorphOfBijective
    ⟨(strictMono_of_deriv_pos hd).injective, surjective_of_continuous_deck hF.continuous hdeck⟩

/-- Given a positive smooth unit-equivariant angular lift, its associated
diffeomorphism has exactly the specified forward phase.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem transverseCollarPhaseDiffeomorph_apply {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ x, 0 < deriv F x) (hdeck : ∀ x, F (x + 1) = F x + 1) (x : ℝ) :
    transverseCollarPhaseDiffeomorph hF hd hdeck x = F x := rfl

/-- The depth graph of the original immersed curve, expressed in its angular
coordinate (X l.652–656, 864–883). -/
def transverseCollarGraph {F : ℝ → ℝ} (G : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hd : ∀ x, 0 < deriv F x) (hdeck : ∀ x, F (x + 1) = F x + 1) : ℝ → ℝ :=
  G ∘ (transverseCollarPhaseDiffeomorph hF hd hdeck).symm

/-- Given a positive smooth unit-equivariant angular lift and smooth periodic
depth data, the curve has the same point set in graph coordinates, with
its original winding and depth parametrization retained.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem transverseCollarGraph_properties {F G : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hd : ∀ x, 0 < deriv F x)
    (hdeck : ∀ x, F (x + 1) = F x + 1) (hp : Periodic G 1) :
    let A := transverseCollarGraph G hF hd hdeck
    ContDiff ℝ ∞ A ∧ Periodic A 1 ∧ (∀ x, A (F x) = G x) ∧
      range (fun x ↦ cylinderProjection (F x, G x)) =
        range (fun y ↦ cylinderProjection (y, A y)) := by
  let e := transverseCollarPhaseDiffeomorph hF hd hdeck
  let A := transverseCollarGraph G hF hd hdeck
  have hAF (x : ℝ) : A (F x) = G x := congrArg G (e.symm_apply_apply x)
  refine ⟨hG.comp e.symm.contMDiff.contDiff, ?_, hAF, ?_⟩
  · intro y
    change A (y + 1) = A y
    obtain ⟨x, hx⟩ := e.surjective y
    change F x = y at hx
    rw [← hx, ← hdeck, hAF, hAF]
    exact hp x
  · change range (fun x ↦ cylinderProjection (F x, G x)) =
      range (fun y ↦ cylinderProjection (y, A y))
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨F x, ?_⟩
      change cylinderProjection (F x, A (F x)) = cylinderProjection (F x, G x)
      rw [hAF]
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := e.surjective y
      change F x = y at hx
      refine ⟨x, ?_⟩
      change cylinderProjection (F x, G x) = cylinderProjection (y, A y)
      rw [← hAF x, hx]

/-- Given smooth transverse loops with positive unit-equivariant angular lifts,
periodic depths, disjoint images and one ordered equal-angle pair, construct
smooth periodic depth graphs in that order at every angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_ordered_transverseCollarGraphs {F₀ F₁ G₀ G₁ : ℝ → ℝ}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (hG₀ : ContDiff ℝ ∞ G₀) (hG₁ : ContDiff ℝ ∞ G₁)
    (hd₀ : ∀ x, 0 < deriv F₀ x) (hd₁ : ∀ x, 0 < deriv F₁ x)
    (he₀ : ∀ x, F₀ (x + 1) = F₀ x + 1) (he₁ : ∀ x, F₁ (x + 1) = F₁ x + 1)
    (hp₀ : Periodic G₀ 1) (hp₁ : Periodic G₁ 1)
    (hdis : Disjoint (range (fun x ↦ cylinderProjection (F₀ x, G₀ x)))
      (range (fun x ↦ cylinderProjection (F₁ x, G₁ x))))
    (horder : ∃ x y, F₀ x = F₁ y ∧ G₀ x < G₁ y) :
    ∃ (A B : ℝ → ℝ), ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ Periodic A 1 ∧ Periodic B 1 ∧
      (∀ z, A z < B z) ∧ (∀ x, A (F₀ x) = G₀ x) ∧ (∀ y, B (F₁ y) = G₁ y) := by
  let A := transverseCollarGraph G₀ hF₀ hd₀ he₀
  let B := transverseCollarGraph G₁ hF₁ hd₁ he₁
  obtain ⟨hA, ha, hAg, hAr⟩ := transverseCollarGraph_properties hF₀ hG₀ hd₀ he₀ hp₀
  obtain ⟨hB, hb, hBg, hBr⟩ := transverseCollarGraph_properties hF₁ hG₁ hd₁ he₁ hp₁
  change ContDiff ℝ ∞ A at hA
  change ContDiff ℝ ∞ B at hB
  change ∀ x, A (F₀ x) = G₀ x at hAg
  change ∀ x, B (F₁ x) = G₁ x at hBg
  have hneq (z : ℝ) : A z ≠ B z := by
    rw [hAr, hBr] at hdis
    intro h
    apply (Set.disjoint_left.mp hdis) (mem_range_self z)
    exact ⟨z, congrArg (fun t ↦ cylinderProjection (z, t)) h.symm⟩
  obtain ⟨x, y, hxy, hlt⟩ := horder
  have hstart : A (F₀ x) < B (F₀ x) := by rw [hAg, hxy, hBg]; exact hlt
  refine ⟨A, B, hA, hB, ha, hb, fun z ↦ ?_, hAg, hBg⟩
  by_contra! h
  let Δ := fun u ↦ B u - A u
  have hlo : Δ z ≤ 0 := sub_nonpos.mpr h
  have hhi : 0 < Δ (F₀ x) := sub_pos.mpr hstart
  have hc : Continuous Δ := hB.continuous.sub hA.continuous
  have hzero : (0 : ℝ) ∈ uIcc (Δ z) (Δ (F₀ x)) := by
    rw [uIcc_of_le (hlo.trans hhi.le)]
    exact ⟨hlo, hhi.le⟩
  obtain ⟨w, _, hw⟩ := intermediate_value_uIcc hc.continuousOn hzero
  exact (hneq w) ((sub_eq_zero.mp hw).symm)

end ExoticS4.KnotBar.SignedDepth

import ExoticS4.Paper.Manifold.SatelliteCentralCylinderCollarLift
import ExoticS4.Paper.Manifold.SatelliteRelativeSmoothGraphAnnulusFilling
import ExoticS4.Paper.Manifold.SatelliteSmoothAngularLift
import ExoticS4.Paper.Manifold.SatelliteTransverseCollarGraphs

/-!
# Relative annulus filling from transverse cylinder collars

The central phase of each collar parametrizes its depth as a graph on
the actual circle. In the graph-normalized cylinder the depth derivative
is the transverse depth derivative divided by the positive gap between
the graphs. This gives regular real lifts for the prescribed collars
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder

open private translateDepthOne from ExoticS4.Paper.Manifold.SatelliteRelativeTwoBoundaryCollarSplice

/-- The depth along the original central collar curve at physical angle w
(X, lines 652–656 and 864–883). -/
def transverseCenterDepth (C : Cylinder → Cylinder) (e : CircleDiff) (w : Circle) : ℝ :=
  (C (e.symm w, 0)).2

/-- Signed depth relative to the graph G at the actual output angle of the
collar (X, lines 652–656 and 864–883). -/
def collarRelativeDepth (G : Circle → ℝ) (C : Cylinder → Cylinder) (w : Circle) (t : ℝ) : ℝ :=
  (C (w, t)).2 - G (C (w, t)).1

private theorem centerHeight_smooth {C : Cylinder → Cylinder}
    (hC : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0)) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun w : Circle ↦ (C (w, 0)).2) := by
  have hline : ContMDiff (𝓡 1) CylinderModel ∞ (fun w : Circle ↦ (w, (0 : ℝ))) :=
    contMDiff_id.prodMk contMDiff_const
  apply contMDiffOn_univ.mp
  intro w _
  exact ((hC w).contMDiffAt.comp w hline.contMDiffAt).snd.contMDiffWithinAt

private theorem transverseCenterDepth_smooth {C : Cylinder → Cylinder} (e : CircleDiff)
    (hC : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0)) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (transverseCenterDepth C e) :=
  (centerHeight_smooth hC).comp e.symm.contMDiff

private theorem degreeOneLift_centerDepth {C : Cylinder → Cylinder} {e : CircleDiff}
    (he : ∀ w : Circle, (C (w, 0)).1 = e w) {f g : ℝ → ℝ}
    (heq : ∀ x, cylinderProjection (f x, g x) = C (unitAngle x, 0))
    (x : ℝ) : transverseCenterDepth C e (unitAngle (f x)) = g x := by
  have hx := congrArg Prod.fst (heq x)
  change unitAngle (f x) = (C (unitAngle x, 0)).1 at hx
  rw [hx, he, transverseCenterDepth, e.symm_apply_apply]
  exact (congrArg Prod.snd (heq x)).symm

private theorem unitAngle_surjective : Surjective unitAngle := by
  intro w
  obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
  exact ⟨p.1, congrArg Prod.fst hp⟩

private theorem exists_ordered_center_graph_lifts {C₀ C₁ : Cylinder → Cylinder}
    {e₀ e₁ : CircleDiff}
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w) :
    ∃ (A B f₀ f₁ : ℝ → ℝ),
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ (∀ x, A x < B x) ∧
      ContDiff ℝ ∞ f₀ ∧ ContDiff ℝ ∞ f₁ ∧
      (∀ x, 0 < deriv f₀ x) ∧ (∀ x, 0 < deriv f₁ x) ∧
      (∀ x, f₀ (x + 1) = f₀ x + 1) ∧ (∀ x, f₁ (x + 1) = f₁ x + 1) ∧
      Periodic A 1 ∧ Periodic B 1 ∧
      (∀ x, A x = transverseCenterDepth C₀ e₀ (unitAngle x)) ∧
      (∀ x, B x = transverseCenterDepth C₁ e₁ (unitAngle x)) ∧
      (∀ x, cylinderProjection (f₀ x, A (f₀ x)) = C₀ (unitAngle x, 0)) ∧
      (∀ x, cylinderProjection (f₁ x, B (f₁ x)) = C₁ (unitAngle x, 0)) := by
  obtain ⟨f₀, g₀, hf₀, hg₀, hdeck₀, hdf₀, hpg₀, heq₀⟩ :=
    exists_smooth_transverse_collar_lift e₀ hdeg₀ (centerHeight_smooth hC₀)
  obtain ⟨f₁, g₁, hf₁, hg₁, hdeck₁, hdf₁, hpg₁, heq₁⟩ :=
    exists_smooth_transverse_collar_lift e₁ hdeg₁ (centerHeight_smooth hC₁)
  have hc₀ (x : ℝ) : cylinderProjection (f₀ x, g₀ x) = C₀ (unitAngle x, 0) :=
    (heq₀ x).trans (Prod.ext (he₀ _).symm rfl)
  have hc₁ (x : ℝ) : cylinderProjection (f₁ x, g₁ x) = C₁ (unitAngle x, 0) :=
    (heq₁ x).trans (Prod.ext (he₁ _).symm rfl)
  have hdis' : Disjoint (range (fun x ↦ cylinderProjection (f₀ x, g₀ x)))
      (range (fun x ↦ cylinderProjection (f₁ x, g₁ x))) := by
    refine hdis.mono ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨unitAngle x, (hc₀ x).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨unitAngle x, (hc₁ x).symm⟩
  let E₀ := transverseCollarPhaseDiffeomorph hf₀ hdf₀ hdeck₀
  let E₁ := transverseCollarPhaseDiffeomorph hf₁ hdf₁ hdeck₁
  have horder' : ∃ x y, f₀ x = f₁ y ∧ g₀ x < g₁ y := by
    obtain ⟨w, hw⟩ := horder
    obtain ⟨z, hz⟩ := unitAngle_surjective w
    obtain ⟨x, hx⟩ := E₀.surjective z
    obtain ⟨y, hy⟩ := E₁.surjective z
    change f₀ x = z at hx
    change f₁ y = z at hy
    refine ⟨x, y, hx.trans hy.symm, ?_⟩
    rw [← degreeOneLift_centerDepth he₀ hc₀ x, ← degreeOneLift_centerDepth he₁ hc₁ y,
      hx, hy, hz]
    exact hw
  obtain ⟨A, B, hA, hB, hAp, hBp, hAB, hAg, hBg⟩ :=
    exists_ordered_transverseCollarGraphs hf₀ hf₁ hg₀ hg₁ hdf₀ hdf₁
      hdeck₀ hdeck₁ hpg₀ hpg₁ hdis' horder'
  refine ⟨A, B, f₀, f₁, hA, hB, hAB, hf₀, hf₁, hdf₀, hdf₁, hdeck₀, hdeck₁, hAp, hBp,
    ?_, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := E₀.surjective z
    change f₀ x = z at hx
    rw [← hx, hAg, degreeOneLift_centerDepth he₀ hc₀]
  · intro z
    obtain ⟨x, hx⟩ := E₁.surjective z
    change f₁ x = z at hx
    rw [← hx, hBg, degreeOneLift_centerDepth he₁ hc₁]
  · rw [hAg, hc₀]
  · rw [hBg, hc₁]

private theorem derivative_along_collar {C : Cylinder → Cylinder}
    (w : Circle) (hC : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0))
    {P : Cylinder → ℝ} (hP : ContMDiff CylinderModel 𝓘(ℝ) ∞ P) :
    DifferentiableAt ℝ (fun t : ℝ ↦ P (C (w, t))) 0 := by
  have hline : ContMDiff 𝓘(ℝ) CylinderModel ∞ (fun t : ℝ ↦ (w, t)) :=
    contMDiff_const.prodMk contMDiff_id
  have h := hP.contMDiffAt.comp 0 (hC.contMDiffAt.comp 0 hline.contMDiffAt)
  exact h.contDiffAt.differentiableAt (by simp)

private theorem quotient_transverse_deriv_pos
    {C : Cylinder → Cylinder} {P Q G : Circle → ℝ} (w : Circle)
    (hC : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0))
    (hP : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ P) (hQ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ Q)
    (hG : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ G) (hPQ : ∀ u, P u < Q u)
    (hzero : collarRelativeDepth G C w 0 = 0)
    (hpos : 0 < deriv (collarRelativeDepth G C w) 0) :
    0 < deriv (fun t ↦ collarRelativeDepth G C w t / (Q (C (w, t)).1 - P (C (w, t)).1)) 0 := by
  let g (t : ℝ) := Q (C (w, t)).1 - P (C (w, t)).1
  have hg : 0 < g 0 := sub_pos.mpr (hPQ _)
  have hdg : DifferentiableAt ℝ g 0 :=
    derivative_along_collar w hC ((hQ.sub hP).comp contMDiff_fst)
  have hdn : DifferentiableAt ℝ (collarRelativeDepth G C w) 0 :=
    derivative_along_collar w hC (contMDiff_snd.sub (hG.comp contMDiff_fst))
  have hd := hdn.hasDerivAt.div hdg.hasDerivAt hg.ne'
  change 0 < deriv (collarRelativeDepth G C w / g) 0
  rw [hd.deriv, hzero, zero_mul, sub_zero]
  exact div_pos (mul_pos hpos hg) (pow_pos hg _)

/-- Given two smooth local cylinder collars with disjoint ordered degree-one
central angular graphs and positive transverse derivatives, normalize the
centers to depths zero and one and construct exact regular lifts on
short strips.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_regularLift_transverseCollarNormalization
    {C₀ C₁ : Cylinder → Cylinder} (e₀ e₁ : CircleDiff)
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w)
    (hpos₀ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₀ e₀) C₀ w) 0)
    (hpos₁ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₁ e₁) C₁ w) 0)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    ∃ (N : CylinderDiff) (r₀ r₁ : ℝ) (L U : ℝ × ℝ → ℝ × ℝ),
      0 < r₀ ∧ r₀ < R₀ ∧ 0 < r₁ ∧ r₁ < R₁ ∧
      RegularLift (Ioo (-r₀) r₀) L ∧ RegularLift (Ioo (-r₁) r₁) U ∧
      (∀ w : Circle, N (w, 0) = C₀ (w, 0) ∧ N (w, 1) = C₁ (w, 0)) ∧
      EqOn (N ∘ cylinderDescent L) C₀ (Prod.snd ⁻¹' Ioo (-r₀) r₀) ∧
      (∀ q : Cylinder, q.2 - 1 ∈ Ioo (-r₁) r₁ →
        N (upperBoundaryDescent U q) = C₁ (q.1, q.2 - 1)) ∧
      N '' (Prod.snd ⁻¹' Icc (0 : ℝ) 1) =
        {q | q.2 ∈ Icc (transverseCenterDepth C₀ e₀ q.1) (transverseCenterDepth C₁ e₁ q.1)} := by
  let P := transverseCenterDepth C₀ e₀
  let Q := transverseCenterDepth C₁ e₁
  have hP := transverseCenterDepth_smooth e₀ hC₀
  have hQ := transverseCenterDepth_smooth e₁ hC₁
  obtain ⟨A, B, f₀, f₁, hA, hB, hAB, hf₀, hf₁, hdf₀, hdf₁, hdeck₀, hdeck₁, hAp, hBp,
    hAP, hBQ, hloop₀, hloop₁⟩ :=
    exists_ordered_center_graph_lifts hC₀ hC₁ he₀ he₁ hdeg₀ hdeg₁ hdis horder
  have hPQ (w : Circle) : P w < Q w := by
    obtain ⟨x, rfl⟩ := unitAngle_surjective w
    change transverseCenterDepth C₀ e₀ (unitAngle x) < transverseCenterDepth C₁ e₁ (unitAngle x)
    rw [← hAP, ← hBQ]
    exact hAB x
  let N := graphCollarCylinderDiffeomorph hA hB hAB hf₀ hf₁ hdf₀ hdf₁ hdeck₀ hdeck₁ hAp hBp
  let K₀ := N.symm ∘ C₀
  let K₁ := (translateDepthOne.symm : Cylinder → Cylinder) ∘ N.symm ∘ C₁
  have heN₀ (x : ℝ) : N (cylinderProjection (x, 0)) = C₀ (unitAngle x, 0) := by
    have h := (graphCollarCylinderDiffeomorph_exterior hA hB hAB hf₀ hf₁ hdf₀ hdf₁
      hdeck₀ hdeck₁ hAp hBp x 0).1 le_rfl
    have he : N (cylinderProjection (x, 0)) = cylinderProjection (f₀ x, A (f₀ x)) := by
      simpa only [N, zero_mul, add_zero] using h
    exact he.trans (hloop₀ x)
  have heN₁ (x : ℝ) : N (cylinderProjection (x, 1)) = C₁ (unitAngle x, 0) := by
    have h := (graphCollarCylinderDiffeomorph_exterior hA hB hAB hf₀ hf₁ hdf₀ hdf₁
      hdeck₀ hdeck₁ hAp hBp x 1).2 le_rfl
    have he : N (cylinderProjection (x, 1)) = cylinderProjection (f₁ x, B (f₁ x)) := by
      simpa only [N, one_mul, add_sub_cancel] using h
    exact he.trans (hloop₁ x)
  have hK₀center (w : Circle) : K₀ (w, 0) = (w, 0) := by
    obtain ⟨x, rfl⟩ := unitAngle_surjective w
    change N.symm (C₀ (unitAngle x, 0)) = cylinderProjection (x, 0)
    rw [← heN₀, N.symm_apply_apply]
  have hK₁center (w : Circle) : K₁ (w, 0) = (w, 0) := by
    obtain ⟨x, rfl⟩ := unitAngle_surjective w
    change translateDepthOne.symm (N.symm (C₁ (unitAngle x, 0))) = (unitAngle x, 0)
    rw [← heN₁, N.symm_apply_apply]
    change (unitAngle x, (1 : ℝ) - 1) = _
    rw [sub_self]
  have hK₀ (w : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K₀ (w, 0) :=
    (hC₀ w).comp (hg := N.symm.isLocalDiffeomorph (C₀ (w, 0)))
  have hK₁ (w : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K₁ (w, 0) :=
    ((hC₁ w).comp (hg := N.symm.isLocalDiffeomorph (C₁ (w, 0)))).comp
      (hg := translateDepthOne.symm.isLocalDiffeomorph (N.symm (C₁ (w, 0))))
  have hdepth (q : Cylinder) :
      (N.symm q).2 = (q.2 - P q.1) / (Q q.1 - P q.1) := by
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    have h := graphCollarCylinderDiffeomorph_symm_projection hA hB hAB hf₀ hf₁ hdf₀ hdf₁
      hdeck₀ hdeck₁ hAp hBp p
    have h' := congrArg Prod.snd h
    change (N.symm (cylinderProjection p)).2 = (p.2 - A p.1) / (B p.1 - A p.1) at h'
    rw [h', hAP, hBQ]
    rfl
  have hKd₀ (w : Circle) : 0 < deriv (fun t : ℝ ↦ (K₀ (w, t)).2) 0 := by
    have he (t : ℝ) : (K₀ (w, t)).2 = collarRelativeDepth P C₀ w t /
        (Q (C₀ (w, t)).1 - P (C₀ (w, t)).1) := hdepth _
    rw [funext he]
    apply quotient_transverse_deriv_pos w (hC₀ w) hP hQ hP hPQ _ (hpos₀ w)
    simp [collarRelativeDepth, transverseCenterDepth, he₀ w]
  have hKd₁ (w : Circle) : 0 < deriv (fun t : ℝ ↦ (K₁ (w, t)).2) 0 := by
    have he (t : ℝ) : (K₁ (w, t)).2 = collarRelativeDepth Q C₁ w t /
        (Q (C₁ (w, t)).1 - P (C₁ (w, t)).1) := by
      change (N.symm (C₁ (w, t))).2 - 1 = _
      rw [hdepth]
      unfold collarRelativeDepth
      have hn := (sub_pos.mpr (hPQ (C₁ (w, t)).1)).ne'
      field_simp
      ring
    rw [funext he]
    apply quotient_transverse_deriv_pos w (hC₁ w) hP hQ hQ hPQ _ (hpos₁ w)
    simp [collarRelativeDepth, transverseCenterDepth, he₁ w]
  obtain ⟨r₀, hr₀, hr₀R, hL, hLeq⟩ :=
    exists_regularLift_of_centralCylinderCollar hK₀ hK₀center hKd₀ hR₀
  obtain ⟨r₁, hr₁, hr₁R, hU, hUeq⟩ :=
    exists_regularLift_of_centralCylinderCollar hK₁ hK₁center hKd₁ hR₁
  refine ⟨N, r₀, r₁, _, _, hr₀, hr₀R, hr₁, hr₁R, hL, hU, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨x, rfl⟩ := unitAngle_surjective w
    exact ⟨heN₀ x, heN₁ x⟩
  · intro q hq
    exact (congrArg N (hLeq hq)).trans (N.apply_symm_apply _)
  · intro q hq
    let p : Cylinder := (q.1, q.2 - 1)
    change N (translateDepthOne (cylinderDescent (centralCylinderCollarLift K₁) p)) = C₁ p
    rw [hUeq hq]
    change N (translateDepthOne (translateDepthOne.symm (N.symm (C₁ p)))) = C₁ p
    rw [translateDepthOne.apply_symm_apply, N.apply_symm_apply]
  · have himage := graphCollarCylinderDiffeomorph_image_band hA hB hAB hf₀ hf₁ hdf₀ hdf₁
      hdeck₀ hdeck₁ hAp hBp
    change N '' (Prod.snd ⁻¹' Icc (0 : ℝ) 1) = _ at himage
    rw [himage]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p.2 ∈ Icc (A p.1) (B p.1) at hp
      change p.2 ∈ Icc (transverseCenterDepth C₀ e₀ (unitAngle p.1))
        (transverseCenterDepth C₁ e₁ (unitAngle p.1))
      rwa [← hAP, ← hBQ]
    · intro hq
      obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
      refine ⟨p, ?_, rfl⟩
      change p.2 ∈ Icc (A p.1) (B p.1)
      rw [hAP, hBQ]
      exact hq

/-- Given two smooth local cylinder collars with degree-one central angular
parametrizations, disjoint ordered center curves and positive transverse
derivatives, construct a relative smooth filling. It agrees exactly with
both exterior formulas, fixes the prescribed center parametrizations and
maps the closed band bijectively onto the physical graph annulus.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_smooth_annulus_from_transverse_collars
    {C₀ C₁ : Cylinder → Cylinder} (e₀ e₁ : CircleDiff)
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w)
    (hpos₀ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₀ e₀) C₀ w) 0)
    (hpos₁ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₁ e₁) C₁ w) 0)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    ∃ (F : Cylinder → Cylinder) (N : CylinderDiff) (a₀ a₁ d₀ d₁ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 2 * a₀ < d₀ ∧ 2 * a₁ < d₁ ∧
      d₀ < min R₀ (1 / 4) ∧ d₁ < min R₁ (1 / 4) ∧
      (∀ q : Cylinder, q.2 ∈ Ioo (-d₀) (1 + d₁) →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ F q) ∧
      (∀ q : Cylinder, -d₀ < q.2 → q.2 ≤ -(2 * a₀) → F q = C₀ q) ∧
      (∀ q : Cylinder, 1 + 2 * a₁ ≤ q.2 → q.2 < 1 + d₁ → F q = C₁ (q.1, q.2 - 1)) ∧
      (∀ q : Cylinder, 2 * a₀ ≤ q.2 → q.2 ≤ 1 - 2 * a₁ → F q = N q) ∧
      (∀ w : Circle, F (w, 0) = C₀ (w, 0) ∧ F (w, 1) = C₁ (w, 0)) ∧
      BijOn F (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
        {q | q.2 ∈ Icc (transverseCenterDepth C₀ e₀ q.1) (transverseCenterDepth C₁ e₁ q.1)} := by
  obtain ⟨N, r₀, r₁, L, U, hr₀, _, hr₁, _, hL, hU, hN, hLeq, hUeq, hImage⟩ :=
    exists_regularLift_transverseCollarNormalization e₀ e₁ hC₀ hC₁ he₀ he₁ hdeg₀ hdeg₁
      hdis horder hpos₀ hpos₁ hR₀ hR₁
  obtain ⟨D, a₀, a₁, d₀, d₁, ha₀, ha₁, hd₀, hd₁, hdR₀, hdR₁, hs₀, hs₁, hloc,
      hleft, hright, hmid, hcenter, _⟩ :=
    exists_two_boundary_cylinder_splice_embedded isOpen_Ioo isOpen_Ioo
      ⟨neg_lt_zero.mpr hr₀, hr₀⟩ ⟨neg_lt_zero.mpr hr₁, hr₁⟩ hL hU hR₀ hR₁
  let F : Cylinder → Cylinder := N ∘ D
  refine ⟨F, N, a₀, a₁, d₀, d₁, ha₀, ha₁, hd₀, hd₁, hdR₀, hdR₁,
    fun q hq ↦ (hloc q hq).comp (hg := N.isLocalDiffeomorph (D q)), ?_, ?_, ?_, ?_, ?_⟩
  · intro q hlo hhi
    have hq : q.2 ∈ Ioo (-r₀) r₀ := hs₀ ⟨hlo, by linarith⟩
    exact (congrArg N (hleft q hlo hhi)).trans (hLeq hq)
  · intro q hlo hhi
    have hq : q.2 - 1 ∈ Ioo (-r₁) r₁ := hs₁ ⟨by linarith, by linarith⟩
    exact (congrArg N (hright q hlo hhi)).trans (hUeq q hq)
  · intro q hlo hhi
    exact congrArg N (hmid q hlo hhi)
  · intro w
    exact ⟨(congrArg N (hcenter w).1).trans (hN w).1,
      (congrArg N (hcenter w).2).trans (hN w).2⟩
  · let K : Set Cylinder := Prod.snd ⁻¹' Icc (0 : ℝ) 1
    have hloc' : IsLocalDiffeomorphOn CylinderModel CylinderModel ∞ D K := fun q ↦ hloc q.val
      ⟨by linarith [q.property.1], by linarith [q.property.2]⟩
    have hD := cylinder_bijOn_closedBand_of_fix_boundary hloc' hcenter
    have hbij : BijOn F K (N '' K) := N.injective.injOn.bijOn_image.comp hD
    rwa [hImage] at hbij

end ExoticS4.KnotBar.SignedDepth

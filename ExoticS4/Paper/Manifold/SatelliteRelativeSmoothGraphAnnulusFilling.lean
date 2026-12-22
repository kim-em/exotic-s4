import ExoticS4.Paper.Manifold.SatelliteCylinderClosedBand
import ExoticS4.Paper.Manifold.SatelliteGlobalGraphCollar
import ExoticS4.Paper.Manifold.SatelliteRelativeTwoBoundaryCollarSplice

/-!
# Relative filling between two smooth depth graphs

Normalize the two prescribed collars by the global graph diffeomorphism,
splice the normalized lifts, and restore the physical depth and angle.
This preserves the original formulas on both exterior subbands and the
prescribed marked graph loops (X, lines 652–656 and 864–883).
-/

open TauCeti Set Manifold Function Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev LiftPlane := ℝ × ℝ

/-- Given two regular normalized collar lifts, two smooth strictly ordered
periodic depth graphs, and smooth unit-equivariant angular lifts with positive
derivatives, construct a relative smooth local diffeomorphism of an extended
cylinder band. It preserves both exterior formulas and marked boundary
loops, equals the graph normalization in the middle, and embeds an expanded
closed band whose endpoints lie strictly in the exterior agreement subbands.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_relative_smooth_graph_annulus_filling_embedded
    {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (hAp : Periodic A 1) (hBp : Periodic B 1)
    {S₀ S₁ : Set ℝ} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : LiftPlane → LiftPlane} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    let N := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
    ∃ (F : Cylinder → Cylinder) (a₀ a₁ d₀ d₁ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 2 * a₀ < d₀ ∧ 2 * a₁ < d₁ ∧
      d₀ < min R₀ (1 / 4) ∧ d₁ < min R₁ (1 / 4) ∧
      Ioo (-d₀) d₀ ⊆ S₀ ∧ Ioo (-d₁) d₁ ⊆ S₁ ∧
      (∀ q : Cylinder, q.2 ∈ Ioo (-d₀) (1 + d₁) →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ F q) ∧
      (∀ q : Cylinder, -d₀ < q.2 → q.2 ≤ -(2 * a₀) → F q = N (cylinderDescent L q)) ∧
      (∀ q : Cylinder, 1 + 2 * a₁ ≤ q.2 → q.2 < 1 + d₁ → F q = N (upperBoundaryDescent U q)) ∧
      (∀ q : Cylinder, 2 * a₀ ≤ q.2 → q.2 ≤ 1 - 2 * a₁ → F q = N q) ∧
      (∀ x : ℝ, F (cylinderProjection (x, 0)) = cylinderProjection (f₀ x, A (f₀ x)) ∧
        F (cylinderProjection (x, 1)) = cylinderProjection (f₁ x, B (f₁ x))) ∧
      ∃ r₀ r₁ : ℝ, 2 * a₀ < r₀ ∧ r₀ < d₀ ∧ 2 * a₁ < r₁ ∧ r₁ < d₁ ∧
        IsClosedEmbedding
          (fun q : ((Prod.snd : Cylinder → ℝ) ⁻¹' Icc (-r₀) (1 + r₁) : Set Cylinder) ↦ F q.val) ∧
        IsOpenEmbedding
          (fun q : (⟨(Prod.snd : Cylinder → ℝ) ⁻¹' Ioo (-r₀) (1 + r₁),
            isOpen_Ioo.preimage continuous_snd⟩ : Opens Cylinder) ↦ F q.val) ∧
        (∀ w : Circle, F =ᶠ[𝓝 (w, -r₀)] fun q ↦ N (cylinderDescent L q)) ∧
        (∀ w : Circle, F =ᶠ[𝓝 (w, 1 + r₁)] fun q ↦ N (upperBoundaryDescent U q)) := by
  let N := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
  obtain ⟨D, a₀, a₁, d₀, d₁, ha₀, ha₁, hwidth₀, hwidth₁, hdR₀, hdR₁, hs₀, hs₁,
    hloc, hleft, hright, hmiddle, hcenter, r₀, r₁, hr₀, hr₀d, hr₁, hr₁d, hclosed, hopen⟩ :=
    exists_two_boundary_cylinder_splice_embedded hS₀ hS₁ hz₀ hz₁ hL hU hR₀ hR₁
  refine ⟨N ∘ D, a₀, a₁, d₀, d₁, ha₀, ha₁, hwidth₀, hwidth₁, hdR₀, hdR₁, hs₀, hs₁,
    fun q hq ↦ (hloc q hq).comp (hg := N.isLocalDiffeomorph (D q)),
    fun q hlo hhi ↦ congrArg N (hleft q hlo hhi),
    fun q hlo hhi ↦ congrArg N (hright q hlo hhi),
    fun q hlo hhi ↦ congrArg N (hmiddle q hlo hhi), ?_, ?_⟩
  · intro x
    let w := Circle.exp (2 * Real.pi * x)
    obtain ⟨hc₀, hc₁⟩ := hcenter w
    constructor
    · have h := (graphCollarCylinderDiffeomorph_exterior hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁
        hAp hBp x 0).1 le_rfl
      change N (D (w, 0)) = _
      rw [hc₀]
      change N (cylinderProjection (x, 0)) = _
      simpa only [N, zero_mul, add_zero] using h
    · have h := (graphCollarCylinderDiffeomorph_exterior hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁
        hAp hBp x 1).2 le_rfl
      change N (D (w, 1)) = _
      rw [hc₁]
      change N (cylinderProjection (x, 1)) = _
      simpa only [N, one_mul, add_sub_cancel] using h
  · refine ⟨r₀, r₁, hr₀, hr₀d, hr₁, hr₁d, N.toHomeomorph.isClosedEmbedding.comp hclosed,
      N.toHomeomorph.isOpenEmbedding.comp hopen, ?_, ?_⟩
    · intro w
      have hl : ∀ᶠ q : Cylinder in 𝓝 (w, -r₀), -d₀ < q.2 :=
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds (neg_lt_neg hr₀d))
      have hu : ∀ᶠ q : Cylinder in 𝓝 (w, -r₀), q.2 < -(2 * a₀) :=
        continuous_snd.continuousAt.eventually (Iio_mem_nhds (neg_lt_neg hr₀))
      filter_upwards [hl, hu] with q hql hqu
      exact congrArg N (hleft q hql hqu.le)
    · intro w
      have hl : ∀ᶠ q : Cylinder in 𝓝 (w, 1 + r₁), 1 + 2 * a₁ < q.2 :=
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds (show 1 + 2 * a₁ < 1 + r₁ by linarith))
      have hu : ∀ᶠ q : Cylinder in 𝓝 (w, 1 + r₁), q.2 < 1 + d₁ :=
        continuous_snd.continuousAt.eventually (Iio_mem_nhds (show 1 + r₁ < 1 + d₁ by linarith))
      filter_upwards [hl, hu] with q hql hqu
      exact congrArg N (hright q hql.le hqu)

/-- Given two regular normalized collar lifts, two smooth strictly ordered
periodic depth graphs, and smooth unit-equivariant angular lifts with positive
derivatives, construct a relative smooth local diffeomorphism of an extended
cylinder band preserving both exterior formulas, marked boundary loops
and the middle graph normalization.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_relative_smooth_graph_annulus_filling
    {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (hAp : Periodic A 1) (hBp : Periodic B 1)
    {S₀ S₁ : Set ℝ} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : LiftPlane → LiftPlane} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    let N := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
    ∃ (F : Cylinder → Cylinder) (a₀ a₁ d₀ d₁ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 2 * a₀ < d₀ ∧ 2 * a₁ < d₁ ∧
      d₀ < min R₀ (1 / 4) ∧ d₁ < min R₁ (1 / 4) ∧
      Ioo (-d₀) d₀ ⊆ S₀ ∧ Ioo (-d₁) d₁ ⊆ S₁ ∧
      (∀ q : Cylinder, q.2 ∈ Ioo (-d₀) (1 + d₁) →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ F q) ∧
      (∀ q : Cylinder, -d₀ < q.2 → q.2 ≤ -(2 * a₀) → F q = N (cylinderDescent L q)) ∧
      (∀ q : Cylinder, 1 + 2 * a₁ ≤ q.2 → q.2 < 1 + d₁ → F q = N (upperBoundaryDescent U q)) ∧
      (∀ q : Cylinder, 2 * a₀ ≤ q.2 → q.2 ≤ 1 - 2 * a₁ → F q = N q) ∧
      (∀ x : ℝ, F (cylinderProjection (x, 0)) = cylinderProjection (f₀ x, A (f₀ x)) ∧
        F (cylinderProjection (x, 1)) = cylinderProjection (f₁ x, B (f₁ x))) := by
  obtain ⟨F, a₀, a₁, d₀, d₁, ha₀, ha₁, hw₀, hw₁, hdR₀, hdR₁, hs₀, hs₁,
    hloc, hleft, hright, hmiddle, hcenter, _⟩ :=
    exists_relative_smooth_graph_annulus_filling_embedded hA hB hAB h₀ h₁ hd₀ hd₁
      hf₀ hf₁ hAp hBp hS₀ hS₁ hz₀ hz₁ hL hU hR₀ hR₁
  exact ⟨F, a₀, a₁, d₀, d₁, ha₀, ha₁, hw₀, hw₁, hdR₀, hdR₁, hs₀, hs₁,
    hloc, hleft, hright, hmiddle, hcenter⟩

/-- Given smooth ordered periodic graphs, positive unit-equivariant angular
lifts and a smooth local diffeomorphism on the closed normalized band with
the prescribed boundary graph loops, that map is a bijection onto the
physical graph annulus.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem relative_smooth_graph_annulus_filling_bijOn
    {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (hAp : Periodic A 1) (hBp : Periodic B 1)
    {F : Cylinder → Cylinder}
    (hF : IsLocalDiffeomorphOn CylinderModel CylinderModel ∞ F (Prod.snd ⁻¹' Icc (0 : ℝ) 1))
    (hloop : ∀ x : ℝ, F (cylinderProjection (x, 0)) = cylinderProjection (f₀ x, A (f₀ x)) ∧
        F (cylinderProjection (x, 1)) = cylinderProjection (f₁ x, B (f₁ x))) :
    BijOn F (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
      (cylinderProjection '' {q | q.2 ∈ Icc (A q.1) (B q.1)}) := by
  let N := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
  let D := N.symm ∘ F
  let K : Set Cylinder := Prod.snd ⁻¹' Icc (0 : ℝ) 1
  have hD : IsLocalDiffeomorphOn CylinderModel CylinderModel ∞ D K :=
    fun q ↦ (hF q).comp (hg := N.symm.isLocalDiffeomorph (F q.val))
  have he (x : ℝ) : F (cylinderProjection (x, 0)) = N (cylinderProjection (x, 0)) ∧
      F (cylinderProjection (x, 1)) = N (cylinderProjection (x, 1)) := by
    have hl := (graphCollarCylinderDiffeomorph_exterior hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁
      hAp hBp x 0).1 le_rfl
    have hu := (graphCollarCylinderDiffeomorph_exterior hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁
      hAp hBp x 1).2 le_rfl
    exact ⟨(hloop x).1.trans (by simpa only [N, zero_mul, add_zero] using hl.symm),
      (hloop x).2.trans (by simpa only [N, one_mul, add_sub_cancel] using hu.symm)⟩
  have hboundary (w : Circle) : D (w, 0) = (w, 0) ∧ D (w, 1) = (w, 1) := by
    obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
    have hw := congrArg Prod.fst hp
    have h₀' : cylinderProjection (p.1, 0) = (w, 0) := Prod.ext hw rfl
    have h₁' : cylinderProjection (p.1, 1) = (w, 1) := Prod.ext hw rfl
    obtain ⟨hl, hu⟩ := he p.1
    rw [h₀'] at hl
    rw [h₁'] at hu
    exact ⟨(congrArg N.symm hl).trans (N.symm_apply_apply _),
      (congrArg N.symm hu).trans (N.symm_apply_apply _)⟩
  have hb : BijOn D K K := cylinder_bijOn_closedBand_of_fix_boundary hD hboundary
  have hN : BijOn N K (N '' K) := N.injective.injOn.bijOn_image
  have hND : N ∘ D = F := funext fun q ↦ N.apply_symm_apply (F q)
  have hc := hN.comp hb
  rw [hND, show N '' K = cylinderProjection '' {q | q.2 ∈ Icc (A q.1) (B q.1)} from
    graphCollarCylinderDiffeomorph_image_band hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp] at hc
  exact hc

end ExoticS4.KnotBar.SignedDepth

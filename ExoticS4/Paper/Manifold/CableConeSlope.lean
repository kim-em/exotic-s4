import ExoticS4.Paper.Manifold.CableTaper

/-!
# Exceptional slope transport for the tapered cable

The phase of the multiplier has degree zero near the cone. The taper preserves
the transverse angle and the orbit, so the actual weighted transition reads the
exceptional slopes in the same integer coordinates as the local solid-torus
model (X l.619–623, 646–647).
-/

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def coneMark : LeftOrbit := ⟨0, by
  change ‖(0 : ℂ)‖ < (3 / 2 : ℝ) ^ 2 ∧ (0 : ℂ) ≠ 1
  norm_num⟩

private def factorDirection : C(LeftOrbit, Circle) :=
  ⟨fun z ↦ PantsShear.circlePhase (endExchange.factor z) (endExchange.factor_ne_zero z),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous endExchange.factor.continuous
      endExchange.factor_ne_zero).subtype_mk _⟩

/-- The cone component of the phase chart that avoids the opposite factor phase. -/
def conePhaseRegion : TopologicalSpace.Opens LeftOrbit :=
  ⟨{z | factorDirection z ≠ -factorDirection coneMark},
    isOpen_ne_fun factorDirection.continuous continuous_const⟩

private theorem coneMark_mem : coneMark ∈ conePhaseRegion := by
  change factorDirection coneMark ≠ -factorDirection coneMark
  intro h
  have hz := congrArg (fun u : Circle ↦ (u : ℂ)) h
  rw [Circle.coe_neg] at hz
  have hz' : (2 : ℂ) * (factorDirection coneMark : ℂ) = 0 := by
    linear_combination hz
  exact (factorDirection coneMark).coe_ne_zero
    ((mul_eq_zero.mp hz').resolve_left (by norm_num))

private theorem factor_degree_zero {a : LeftOrbit} (γ : Path a a)
    (hγ : ∀ t, γ t ∈ conePhaseRegion) :
    Circle.degree (γ.map factorDirection.continuous) = 0 := by
  rw [← Circle.degree_refl (factorDirection coneMark)]
  exact Circle.degree_eq_of_forall_ne_neg _ _ (fun t ↦ hγ t)

/-- Near the exceptional axis the actual base exchange preserves the winding
about the cone, for any loop. The complementary two ordinary ends use the
angle reversal in centered coordinates (X l.620–622, 646–647). -/
theorem endExchange_cone_degree {a : LeftOrbit} (γ : Path a a)
    (hγ : ∀ t, γ t ∈ conePhaseRegion) {u v : Circle} (μ : Path u u) (ν : Path v v)
    (hμ : ∀ t, (μ t : ℂ) = PantsShear.phase (γ t).val)
    (hν : ∀ t, (ν t : ℂ) = PantsShear.phase (endExchange.base (γ t)).val) :
    Circle.degree ν = Circle.degree μ := by
  have h : Circle.degree ν = Circle.degree (μ.mul (γ.map factorDirection.continuous)) := by
    apply Circle.degree_congr
    intro t
    apply Circle.ext
    change (ν t : ℂ) = (↑(μ t * factorDirection (γ t)) : ℂ)
    rw [hν, Circle.coe_mul, hμ, endExchange.base_eq, PantsShear.phase_mul]
    rfl
  rw [h, Circle.degree_mul, factor_degree_zero γ hγ, add_zero]

/-- The actual exceptional axis belongs to the open region where the factor
contributes no turn. -/
theorem zero_mem_conePhaseRegion (a : LeftOrbit) (ha : a.val = 0) :
    a ∈ conePhaseRegion := by
  have he : a = coneMark := Subtype.ext ha
  exact he ▸ coneMark_mem

/-- The B transverse turn subtracts the B base phase. The C annular
phase adds the multiplier, which has degree zero at the exceptional end
(X l.619–623, 646–647). -/
theorem taperedOverlap_phases (q : seamSixSet) :
    let p := (taperedOverlapDiffeomorph q).val
    PantsShear.phase p.1 = PantsShear.phase q.val.1 / PantsShear.phase q.val.2 ∧
    PantsShear.phase p.2 = PantsShear.phase q.val.2 *
      (factorDirection (leftOrbitMap (seamSixProduct q).1) : ℂ) := by
  let l := (seamSixProduct q).1
  let p := matchedLeftParameters (seamSixProduct q)
  change PantsShear.phase (taperedProduct p).val.1 = _ ∧
    PantsShear.phase (taperedProduct p).val.2 = _
  constructor
  · rw [taperedProduct_transverse_phase]
    change PantsShear.phase ((endExchange.sectionHomeomorph l).val.1) = _
    rw [endExchange.sectionHomeomorph_phase, seamSixProduct_first_phase]
  · rw [taperedProduct_second_phase]
    change ((endExchange.sectionHomeomorph l).val.2 : ℂ) = _
    rw [endExchange.sectionHomeomorph_second_phase, seamSixProduct_second_phase]
    rfl

/-- On the cone side, the tapered comparison acts on any two phase winding
numbers by `(a,b) ↦ (a-b,b)`. In particular this tests the meridian and
both marked slopes by taking `(1,0)`, `(1,1)`, and `(1,2)`
(X l.619–623, 646–647). -/
theorem taperedOverlap_cone_winding {q : seamSixSet} (γ : Path q q)
    (hγ : ∀ t, leftOrbitMap (seamSixProduct (γ t)).1 ∈ conePhaseRegion)
    {u v u' v' : Circle} (α : Path u u) (β : Path v v) (α' : Path u' u') (β' : Path v' v')
    (hα : ∀ t, (α t : ℂ) = PantsShear.phase (γ t).val.1)
    (hβ : ∀ t, (β t : ℂ) = PantsShear.phase (γ t).val.2)
    (hα' : ∀ t, (α' t : ℂ) = PantsShear.phase (taperedOverlapDiffeomorph (γ t)).val.1)
    (hβ' : ∀ t, (β' t : ℂ) = PantsShear.phase (taperedOverlapDiffeomorph (γ t)).val.2) :
    Circle.degree α' = Circle.degree α - Circle.degree β ∧
    Circle.degree β' = Circle.degree β := by
  let η := (γ.map (seamSixProduct.continuous.fst)).map leftOrbitMap.continuous
  have hη : ∀ t, η t ∈ conePhaseRegion := hγ
  constructor
  · have he : Circle.degree α' = Circle.degree (α.mul β.inv) := by
      apply Circle.degree_congr
      intro t
      apply Circle.ext
      change (α' t : ℂ) = ((α t * (β t)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_mul, Circle.coe_inv, ← div_eq_mul_inv, hα, hβ, hα']
      exact (taperedOverlap_phases (γ t)).1
    rw [he, Circle.degree_mul, Circle.degree_inv, sub_eq_add_neg]
  · have he : Circle.degree β' = Circle.degree (β.mul (η.map factorDirection.continuous)) := by
      apply Circle.degree_congr
      intro t
      apply Circle.ext
      change (β' t : ℂ) = ((β t * factorDirection (η t) : Circle) : ℂ)
      rw [Circle.coe_mul, hβ, hβ']
      exact (taperedOverlap_phases (γ t)).2
    rw [he, Circle.degree_mul, factor_degree_zero η hη, add_zero]

private theorem conePhaseRegion_small :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : LeftOrbit, ‖z.val‖ < ε → z ∈ conePhaseRegion := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp conePhaseRegion.isOpen coneMark coneMark_mem
  refine ⟨ε, hε, fun z hz ↦ hsub ?_⟩
  change dist z.val (0 : ℂ) < ε
  rwa [dist_zero_right]

private def includeSixCore (q : seamSixCoreBlock) : seamSixSet :=
  ⟨q.val, seamSixCoreBlock_subset q.property⟩

private theorem continuous_includeSixCore : Continuous includeSixCore :=
  continuous_subtypeVal.subtype_mk _

private def sourceSlope (a b : ℤ) (q : seamSixCoreBlock) :=
  (seamSixSlopeLoop a b q).map continuous_includeSixCore

private theorem phaseSlopeFirst (a b : ℤ) (q : seamSixCoreBlock) (hq : q.val.1 ≠ 0) (t : I) :
    PantsShear.phase (sourceSlope a b q t).val.1 =
      (seamSixExponentLoop a t : ℂ) * PantsShear.phase q.val.1 := by
  change PantsShear.phase (seamSixSlopeLoop a b q t).val.1 = _
  have h := (div_eq_iff hq).mp (seamSixSlopeLoop_first a b q hq t)
  rw [h, PantsShear.phase_mul]
  simp [PantsShear.phase]

private theorem phaseSlopeSecond (a b : ℤ) (q : seamSixCoreBlock) (t : I) :
    PantsShear.phase (sourceSlope a b q t).val.2 =
      (seamSixExponentLoop b t : ℂ) * PantsShear.phase q.val.2 := by
  change PantsShear.phase (seamSixSlopeLoop a b q t).val.2 = _
  have h := (div_eq_iff (baseEndAnnulus_zero_avoids q.property.1).1).mp
    (seamSixSlopeLoop_second a b q t)
  rw [h, PantsShear.phase_mul]
  simp [PantsShear.phase]

/-- The actual marked core loops in a sufficiently small punctured B collar
read with the exponents `(a-b,b)` in the tapered C chart. In particular the
regular fiber `(1,2)`, section 10 `(1,1)`, and meridian `(1,0)` read as
`(-1,2)`, `(0,1)`, and `(1,0)` (X l.621–623, 646–647). -/
theorem taperedExceptional_marked_winding :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : seamSixCoreBlock) (a b : ℤ),
      q.val.1 ≠ 0 → ‖seamSixOrbit q.val‖ < ε →
      ∃ (u v : Circle) (μ : Path u u) (ν : Path v v),
        (∀ t, let p := (taperedOverlapDiffeomorph (sourceSlope a b q t)).val
          (μ t : ℂ) = PantsShear.phase p.1 ∧ (ν t : ℂ) = PantsShear.phase p.2) ∧
        Circle.degree μ = a - b ∧ Circle.degree ν = b := by
  obtain ⟨ε, hε, hsmall⟩ := conePhaseRegion_small
  refine ⟨ε, hε, ?_⟩
  intro q a b hq hεq
  let γ := sourceSlope a b q
  have hγ (t : I) : leftOrbitMap (seamSixProduct (γ t)).1 ∈ conePhaseRegion := by
    apply hsmall
    change ‖sectionOrbit (seamSixProduct (γ t)).1.val‖ < ε
    rw [seamSixProduct_orbit]
    change ‖seamSixOrbit (seamSixSlope a b (Circle.expLoop t) q.val)‖ < ε
    simpa only [seamSixOrbit, seamSixSlope, norm_div, norm_pow, norm_mul, norm_zpow,
      Circle.norm_coe, one_zpow, one_mul] using hεq
  let α := (seamSixExponentLoop a).mul (Path.refl (PantsShear.circlePhase q.val.1 hq))
  let β := (seamSixExponentLoop b).mul
    (Path.refl (PantsShear.circlePhase q.val.2 (baseEndAnnulus_zero_avoids q.property.1).1))
  have hα (t : I) : (α t : ℂ) = PantsShear.phase (γ t).val.1 :=
    (phaseSlopeFirst a b q hq t).symm
  have hβ (t : I) : (β t : ℂ) = PantsShear.phase (γ t).val.2 :=
    (phaseSlopeSecond a b q t).symm
  let e := taperedOverlapDiffeomorph.toHomeomorph
  let ρ := γ.map (continuous_subtypeVal.comp e.continuous)
  have hρ₁ (t : I) : (ρ t).1 ≠ 0 := by
    intro h
    have he := (taperedOverlap_phases (γ t)).1
    change PantsShear.phase (ρ t).1 = _ at he
    rw [h, ← hα, ← hβ, PantsShear.phase, norm_zero, Complex.ofReal_zero, div_zero] at he
    exact (div_ne_zero (α t).coe_ne_zero (β t).coe_ne_zero) he.symm
  have hρ₂ (t : I) : (ρ t).2 ≠ 0 := by
    intro h
    have he := (taperedOverlap_phases (γ t)).2
    change PantsShear.phase (ρ t).2 = _ at he
    rw [h, ← hβ, PantsShear.phase, norm_zero, Complex.ofReal_zero, div_zero] at he
    exact (mul_ne_zero (β t).coe_ne_zero (factorDirection _).coe_ne_zero) he.symm
  let μ := PantsShear.phaseLoop (ρ.map continuous_fst) hρ₁
  let ν := PantsShear.phaseLoop (ρ.map continuous_snd) hρ₂
  have h := taperedOverlap_cone_winding γ hγ α β μ ν hα hβ (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨_, _, μ, ν, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  simpa only [α, β, Circle.degree_mul, Circle.degree_refl, add_zero,
    degree_seamSixExponentLoop] using h

end

end ExoticS4.KnotBar.CableBar

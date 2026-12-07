import ExoticS4.Paper.Manifold.CableTaper

/-!
# Ordinary-cuff winding in the tapered match

The orbit annulus interchanges its two ordinary ends. On those ends the
transverse phase is a fibre coordinate and survives both normalizations.
This reads the two ordinary match maps in the angular coordinates of
X l.605, 615–623, 637–647.
-/

set_option autoImplicit false

open Set Metric Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- The centered angular coordinate on the B orbit annulus. -/
def bCuffDirection : C(LeftOrbit, Circle) :=
  ⟨fun z ↦ (TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates (leftOrbitDisk z))).1,
    (TauCeti.Complex.UnitDisc.puncturedPolar.continuous.comp
      (bOrbitCoordinates.continuous.comp leftOrbitDisk.continuous)).fst⟩

/-- The centered angular coordinate on the C orbit annulus. -/
def cCuffDirection : C(RightOrbit, Circle) :=
  ⟨fun z ↦ (TauCeti.Complex.UnitDisc.puncturedPolar (cOrbitCoordinates (rightOrbitDisk z))).1,
    (TauCeti.Complex.UnitDisc.puncturedPolar.continuous.comp
      (cOrbitCoordinates.continuous.comp rightOrbitDisk.continuous)).fst⟩

/-- The angular component is inverted at both ordinary ends (X l.605, 619–623). -/
theorem endExchange_cuffDirection (z : LeftOrbit) :
    cCuffDirection (endExchange.base z) = (bCuffDirection z)⁻¹ :=
  congrArg Prod.fst (swappedOrbitDisks_polar _)

private theorem centeredPhase (z : ↥(ball (0 : ℂ) 1 \ {0})) :
    ((TauCeti.Complex.UnitDisc.puncturedPolar z).1 : ℂ) = PantsShear.phase z.val := by
  rw [TauCeti.Complex.UnitDisc.puncturedPolar_apply_fst, Complex.real_smul, Complex.ofReal_inv,
    PantsShear.phase, div_eq_mul_inv, mul_comm]

/-- Centering the B disk at its ordinary puncture preserves its angular winding. -/
theorem bCuffDirection_degree {z : LeftOrbit} (γ : Path z z) {u : Circle} (μ : Path u u)
    (hμ : ∀ t, (μ t : ℂ) = PantsShear.phase ((γ t).val - 1)) :
    Circle.degree (γ.map bCuffDirection.continuous) = Circle.degree μ := by
  apply Circle.degree_eq_of_forall_ne_neg
  intro t ht
  let x := leftOrbitDisk (γ t)
  have hx : x.val - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using x.property.2)
  have hw : ‖(16 / 81 : ℂ) * x.val‖ < 1 := by
    rw [norm_mul, norm_div]
    have hn := mem_ball_zero_iff.mp x.property.1
    norm_num [Complex.norm_ofNat]
    linarith
  have he : (bOrbitCoordinates x).val =
      (x.val - 1) * (4 / 9 : ℂ) / (1 - (16 / 81 : ℂ) * x.val) := by
    rw [bOrbitCoordinates_val, mul_comm (4 / 9 : ℂ)]
  have h := congrArg (fun u : Circle ↦ (u : ℂ)) ht
  change ((TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates x)).1 : ℂ) =
    ((-(μ t) : Circle) : ℂ) at h
  rw [centeredPhase, he, Circle.coe_neg, hμ] at h
  exact phase_mul_div_ne_neg hx (by norm_num [Complex.div_re]) (positive_factor_re hw) h

/-- Centering the C disk at its ordinary puncture preserves its angular winding. -/
theorem cCuffDirection_degree {z : RightOrbit} (γ : Path z z) {u : Circle} (μ : Path u u)
    (hμ : ∀ t, (μ t : ℂ) = PantsShear.phase ((γ t).val - 2)) :
    Circle.degree μ = Circle.degree (γ.map cCuffDirection.continuous) := by
  apply Circle.degree_eq_of_forall_ne_neg
  intro t ht
  let x := rightOrbitDisk (γ t)
  let w := cOrbitCoordinates x
  have hw : w.val ≠ 0 := by simpa using w.property.2
  have hn : ‖-((2 / 3 : ℂ) * w.val)‖ < 1 := by
    rw [norm_neg, norm_mul, norm_div]
    have h := mem_ball_zero_iff.mp w.property.1
    norm_num [Complex.norm_ofNat]
    linarith
  have hd := positive_factor_re hn
  rw [sub_neg_eq_add] at hd
  have hd₀ : 1 + (2 / 3 : ℂ) * w.val ≠ 0 := fun h ↦ by simp [h] at hd
  have he : x.val - 2 = w.val * (5 / 6 : ℂ) / (1 + (2 / 3 : ℂ) * w.val) := by
    rw [← show (cOrbitCoordinates.symm w).val = x.val from
      congrArg Subtype.val (cOrbitCoordinates.symm_apply_apply x), cOrbitCoordinates_symm_val]
    apply (eq_div_iff hd₀).mpr
    rw [sub_mul, div_mul_cancel₀ _ hd₀]
    ring
  have h := congrArg (fun u : Circle ↦ (u : ℂ)) ht
  change (μ t : ℂ) = (↑(-(TauCeti.Complex.UnitDisc.puncturedPolar w).1) : ℂ) at h
  rw [hμ, Circle.coe_neg, centeredPhase] at h
  change PantsShear.phase (x.val - 2) = -PantsShear.phase w.val at h
  rw [he] at h
  exact phase_mul_div_ne_neg hw (by norm_num [Complex.div_re]) hd h

/-- In the ordinary torus coordinates the taper reverses the centered orbit
angle and preserves the transverse phase (X l.605, 619–623). -/
theorem taperedOrdinary_phases (p : LeftSection × LeftBand) :
    let q := (taperedProduct (matchedLeftParameters p)).val
    cCuffDirection ⟨seamSevenOrbitValue q, (taperedProduct (matchedLeftParameters p)).property.2⟩ =
        (bCuffDirection (leftOrbitMap p.1))⁻¹ ∧
      PantsShear.phase q.1 = PantsShear.phase p.1.val.1 := by
  have he : (matchedLeftParameters p).1 = sectionEndExchange p.1 := rfl
  constructor
  · have ho : (⟨seamSevenOrbitValue (taperedProduct (matchedLeftParameters p)).val,
        (taperedProduct (matchedLeftParameters p)).property.2⟩ : RightOrbit) =
        endExchange.base (leftOrbitMap p.1) :=
      (Subtype.ext (taperedProduct_orbit _)).trans
        ((congrArg rightOrbitMap he).trans (sectionEndExchange_orbit p.1))
    rw [ho, endExchange_cuffDirection]
  · rw [taperedProduct_transverse_phase, he]
    exact endExchange.sectionHomeomorph_phase p.1

/-- Both ordinary torus winding pairs obey `(d,h) ↦ (-d,h)` in the centered
angular and transverse coordinates of the actual tapered comparison. -/
theorem taperedOrdinary_winding {p : LeftSection × LeftBand} (γ : Path p p)
    {u v : Circle} (α : Path u u) (α' : Path v v)
    (hα : ∀ t, (α t : ℂ) = PantsShear.phase (γ t).1.val.1)
    (hα' : ∀ t, (α' t : ℂ) =
      PantsShear.phase (taperedProduct (matchedLeftParameters (γ t))).val.1) :
    let q (t : LeftSection × LeftBand) := cCuffDirection (rightOrbitMap (matchedLeftParameters t).1)
    let a (t : LeftSection × LeftBand) := bCuffDirection (leftOrbitMap t.1)
    Circle.degree (γ.map (show Continuous q from
      cCuffDirection.continuous.comp (rightOrbitMap.continuous.comp matchedLeftParameters.continuous.fst))) =
      -Circle.degree (γ.map (show Continuous a from
        bCuffDirection.continuous.comp (leftOrbitMap.continuous.comp continuous_fst))) ∧
    Circle.degree α' = Circle.degree α := by
  dsimp only
  constructor
  · rw [← Circle.degree_inv]
    apply Circle.degree_congr
    intro t
    change cCuffDirection (rightOrbitMap (sectionEndExchange (γ t).1)) =
      (bCuffDirection (leftOrbitMap (γ t).1))⁻¹
    rw [sectionEndExchange_orbit, endExchange_cuffDirection]
  · apply Circle.degree_congr
    intro t
    apply Circle.ext
    rw [hα', hα, (taperedOrdinary_phases (γ t)).2]

end

end ExoticS4.KnotBar.CableBar

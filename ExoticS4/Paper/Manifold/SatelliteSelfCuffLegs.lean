import ExoticS4.Paper.Manifold.SatelliteSelfCuffBankImages

/-!
# Oriented marked legs on the physical strand walls

Taking the inverse rounded pants chart along a sufficiently small positive
circle about either finite puncture gives a loop in the native inner wall. Its
original meridian argument winds once positively at one and once negatively
at zero. The statement tracks every point of the parametrized loop through
the ambient boundary isotopy (X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube PantsShear

/-- The native angular loop read on an arbitrary closed planar loop in the twice-punctured plane. -/
def bankAngleLoop (b : Bool) (c : ℂ) (hc : c ≠ 0) {z : ℂ} (γ : Path z z) (hz : ∀ t, γ t ∈ PantsShear.pants) :=
  (((Path.refl (markedAngle b (circlePhase c hc))).mul
    (phaseLoop (subOneLoop γ) (fun u ↦ sub_ne_zero.mpr (hz u).2))).mul
      (phaseLoop γ (fun u ↦ (hz u).1)).inv)

/-- Its value is exactly the original embedded meridian angle obtained from the smooth bank inverse. -/
theorem bankAngleLoop_apply (b upper : Bool) (c : ℂ) (hc : c ≠ 0) {z : ℂ} (γ : Path z z)
    (hz : ∀ u, γ u ∈ PantsShear.pants) (u : I) :
    (bankAngleLoop b c hc γ hz u : ℂ) = (bankInverse b upper c (γ u)).1 := by
  let v := c*(1-(γ u)⁻¹)
  have he : v = c*((γ u - 1)/γ u) := by dsimp [v]; field_simp [(hz u).1]
  have h : phase v = phase c * phase (γ u-1) * (phase (γ u))⁻¹ := by
    rw [he, phase_mul, phase_div, div_eq_mul_inv, mul_assoc]
  cases b
  · exact h.symm
  · change -(phase c) * phase (γ u-1) * (phase (γ u))⁻¹ = -v / (‖v‖:ℂ)
    change v/(‖v‖:ℂ) = _ at h
    rw [neg_div, h]
    ring

/-- The physical angular winding is the winding about one minus the winding about zero. -/
theorem bankAngleLoop_degree (b : Bool) (c : ℂ) (hc : c ≠ 0) {z : ℂ} (γ : Path z z)
    (hz : ∀ u, γ u ∈ PantsShear.pants) :
    Circle.degree (bankAngleLoop b c hc γ hz) =
      Circle.degree (phaseLoop (subOneLoop γ) (fun u ↦ sub_ne_zero.mpr (hz u).2)) -
      Circle.degree (phaseLoop γ (fun u ↦ (hz u).1)) := by
  simp only [bankAngleLoop, Circle.degree_mul, Circle.degree_inv, Circle.degree_refl, zero_add, sub_eq_add_neg]

private theorem circularDegree (b upper : Bool) (c : ℂ) (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (hr' : r < bankDiskRadius upper c) :
    Circle.degree (bankAngleLoop b c hc (circleLoop (bankPuncture upper) r)
      (fun u ↦ (circleLoop_bankImage upper hc hr hr' u).1)) = if upper then -1 else 1 := by
  have hsmall := hr'.trans (bankDiskRadius_bounds upper hc).2
  rw [bankAngleLoop_degree, degree_phaseLoop_subOne_circle]
  cases upper
  · change Circle.degree (phaseLoop (circleLoop (1-1) r) _) - Circle.degree (phaseLoop (circleLoop 1 r) _) = 1
    rw [degree_phaseLoop_inside hr (by simpa using hr), degree_phaseLoop_outside hr (by simpa using hsmall)]
    norm_num
  · change Circle.degree (phaseLoop (circleLoop (0-1) r) _) - Circle.degree (phaseLoop (circleLoop 0 r) _) = -1
    rw [degree_phaseLoop_center hr, degree_phaseLoop_outside hr (by simpa using hsmall)]
    norm_num
  · have H := hr'.trans (bankDiskRadius_bounds upper hc).2
    cases upper <;> simp [bankPuncture, abs_of_pos hr] <;> linarith

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The positive finite leg in the actual rounded chart runs once around its own physical meridian,
with reversed angular winding on the upper (zero-puncture) bank and positive winding on the lower. -/
theorem exists_orientedSelfLeg (s : I) (b upper : Bool) {r : ℝ} (hr : 0 < r)
    (hr' : r < bankDiskRadius upper (bankScale p hp n b)) :
    ∃ (a : Circle) (γ : Path a a), Circle.degree γ = (if upper then -1 else 1) ∧
      ∀ u : I, ∃ t : InnerHeight, onBank upper t ∧
        (roundedChart p hp n s b).symm (circleLoop (bankPuncture upper) r u) =
          selfCollar p hp n b (γ u,t) := by
  let c := bankScale p hp n b
  have hc : c ≠ 0 := bankScale_ne_zero p hp n b
  let δ := circleLoop (bankPuncture upper) r
  have hm (u : I) : δ u ∈ bankImage upper c := circleLoop_bankImage upper hc hr hr' u
  let γ := bankAngleLoop b c hc δ (fun u ↦ (hm u).1)
  refine ⟨_, γ, circularDegree b upper c hc hr hr', ?_⟩
  intro u
  obtain ⟨w, t, ht, he, hs⟩ := chart_symm_bankImage p hp n s b upper (hm u)
  have hw : γ u = w := Circle.ext ((bankAngleLoop_apply b upper c hc δ (fun v ↦ (hm v).1) u).trans (congrArg Prod.fst he))
  exact ⟨t, ht, hw.symm ▸ hs⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

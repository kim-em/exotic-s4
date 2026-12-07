import ExoticS4.Paper.Manifold.CableCNodeMark
import ExoticS4.Paper.Manifold.FiberMeridians

/-!
# The B ordinary meridian in the tapered match

The section at `6:0` is the positive fibre meridian over a fixed point of
the B base circle. Its centered orbit angle goes around once and its
normalized transverse angle has degree zero (X l.535–539, 605, 619–623).
-/

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private abbrev bBase : ℂ := meridianTop 0

private theorem bBase_annulus : bBase ∈ baseEndAnnulus 0 := by
  change 0 < ‖bBase - 0‖ ∧ ‖bBase - 0‖ < 1 / 4
  norm_num [meridianTop, norm_div]

private def bPPoint (t : I) : seamSixSet := by
  let f := meridianCircle (-1) t
  have hfn : ‖f‖ < 3 / 2 := by
    have h := meridianCircle_norm_le (-1) 0 t
    norm_num at h
    change ‖meridianCircle (-1) t‖ < 3 / 2
    linarith
  have hw := (baseEndAnnulus_zero_avoids bBase_annulus).1
  have hff : f ∉ punctures := meridianCircle_notMem (.inl rfl) t
  have hfs : f ^ 2 ≠ 1 := by
    intro h
    rcases (sq_eq_one_iff.mp h) with h | h
    · exact hff (by simp [h, punctures])
    · exact hff (by simp [h, punctures])
  refine ⟨(f * Complex.sqrt bBase, bBase), bBase_annulus, ?_, ?_⟩
  · change (f * Complex.sqrt bBase) ^ 2 ≠ bBase
    rw [mul_pow, halfTurnRoot_sq, ← one_mul bBase]
    exact fun h ↦ hfs (mul_right_cancel₀ hw (by simpa only [one_mul] using h))
  · change ‖f * Complex.sqrt bBase‖ ^ 2 < (3 / 2 : ℝ) ^ 2 * ‖bBase‖
    rw [norm_mul, mul_pow, ← norm_pow (Complex.sqrt bBase), halfTurnRoot_sq]
    exact mul_lt_mul_of_pos_right ((sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hfn)
      (norm_pos_iff.mpr hw)

private theorem bPPoint_raw (t : I) :
    (bPPoint t).val = (meridianCircle (-1) t * Complex.sqrt bBase, bBase) := rfl

private def bPSectionLoop : Path (bPPoint 0) (bPPoint 0) where
  toFun := bPPoint
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun t : I ↦ (meridianCircle (-1) t * Complex.sqrt bBase, bBase))
    exact ((meridianCircle (-1)).continuous.mul continuous_const).prodMk continuous_const
  source' := rfl
  target' := by
    apply Subtype.ext
    rw [bPPoint_raw, bPPoint_raw, (meridianCircle (-1)).target, (meridianCircle (-1)).source]

private def normalizedP : Path (seamSixProduct (bPPoint 0)).1 (seamSixProduct (bPPoint 0)).1 :=
  bPSectionLoop.map seamSixProduct.continuous.fst

private theorem normalizedP_orbit (t : I) :
    sectionOrbit (normalizedP t).val = meridianCircle (-1) t ^ 2 := by
  change sectionOrbit (seamSixProduct (bPPoint t)).1.val = _
  rw [seamSixProduct_orbit, bPPoint_raw, seamSixOrbit, mul_pow, halfTurnRoot_sq]
  exact mul_div_cancel_right₀ _ (baseEndAnnulus_zero_avoids bBase_annulus).1

private theorem pOrbit_nonzero (t : I) : sectionOrbit (normalizedP t).val - 1 ≠ 0 :=
  sub_ne_zero.mpr (normalizedP t).property.2

private def normalizedPShift :
    Path (sectionOrbit (normalizedP 0).val - 1) (sectionOrbit (normalizedP 0).val - 1) :=
  normalizedP.map ((continuous_sectionOrbit.comp continuous_subtypeVal).sub continuous_const)

private def pDirection := PantsShear.phaseLoop normalizedPShift pOrbit_nonzero

private theorem pDirection_degree : Circle.degree pDirection = 1 := by
  let i : Circle := ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩
  let μ := (Path.refl i).mul Circle.expLoop
  rw [← show Circle.degree μ = 1 by simp [μ]]
  apply Circle.degree_eq_of_norm_sub_lt _ _ (z := normalizedPShift)
    (w := fun t ↦ ((1 / 4 : ℝ) : ℂ) * (μ t : ℂ))
  · intro t
    rfl
  · intro t
    exact (PantsShear.phase_pos_mul (by norm_num : (0 : ℝ) < 1 / 4) (μ t)).symm
  · intro t
    have hF := meridianCircle_radius (-1) t
    have he : ((1 / 4 : ℝ) : ℂ) * (μ t : ℂ) = -2 * (meridianCircle (-1) t + 1) := by
      change ((1 / 4 : ℝ) : ℂ) * ((i * Circle.expLoop t : Circle) : ℂ) = _
      rw [Circle.coe_mul]
      change ((1 / 4 : ℝ) : ℂ) * (-Complex.I * (Circle.expLoop t : ℂ)) =
        -2 * ((↑(-1 : ℝ) + (Complex.I / 8) *
          Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) + 1)
      rw [Circle.expLoop_apply, Circle.coe_exp]
      push_cast
      ring
    rw [he]
    change ‖sectionOrbit (normalizedP t).val - 1 - _‖ < _
    rw [normalizedP_orbit, show meridianCircle (-1) t ^ 2 - 1 -
      -2 * (meridianCircle (-1) t + 1) = (meridianCircle (-1) t + 1) ^ 2 by ring,
      norm_pow, norm_mul]
    norm_num at hF ⊢
    rw [hF]
    norm_num

set_option maxHeartbeats 600000 in
-- The statement reads a composite of dependent weighted and polar charts.
/-- The geometric B meridian projects once positively to the ordinary end. -/
theorem bPSectionLoop_ordinary_degree :
    Circle.degree ((normalizedP.map leftOrbitMap.continuous).map
      bCuffDirection.continuous) = 1 := by
  rw [← pDirection_degree]
  exact bCuffDirection_degree (normalizedP.map leftOrbitMap.continuous) pDirection (fun _ ↦ rfl)

private def bScale : ℂ := (Real.sqrt ‖bBase‖ : ℂ) * Complex.sqrt bBase / bBase

private theorem bScale_ne_zero : bScale ≠ 0 := by
  have hw := (baseEndAnnulus_zero_avoids bBase_annulus).1
  have hs : Complex.sqrt bBase ≠ 0 := by
    intro h
    apply hw
    rw [← halfTurnRoot_sq bBase, h]
    norm_num
  exact div_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)).ne') hs) hw

private theorem normalizedP_transverse (t : I) :
    (normalizedP t).val.1 = bScale * meridianCircle (-1) t := by
  change (Real.sqrt ‖(bPPoint t).val.2‖ : ℂ) * (bPPoint t).val.1 / (bPPoint t).val.2 = _
  rw [bPPoint_raw, bScale]
  ring

private theorem pTransverse_nonzero (t : I) : (normalizedP t).val.1 ≠ 0 := by
  rw [normalizedP_transverse]
  apply mul_ne_zero bScale_ne_zero
  intro h
  have hr := meridianCircle_radius (-1) t
  norm_num [h] at hr

private def pPhase := PantsShear.phaseLoop
  (normalizedP.map (continuous_fst.comp continuous_subtypeVal)) pTransverse_nonzero

private theorem pPhase_degree : Circle.degree pPhase = 0 := by
  let φ := PantsShear.circlePhase (-bScale) (neg_ne_zero.mpr bScale_ne_zero)
  rw [← Circle.degree_refl φ]
  apply Circle.degree_eq_of_norm_sub_lt _ _ (z := fun t ↦ (normalizedP t).val.1)
    (w := fun _ ↦ -bScale)
  · intro t
    rfl
  · intro t
    rfl
  · intro t
    rw [normalizedP_transverse, show bScale * meridianCircle (-1) t - -bScale =
      bScale * (meridianCircle (-1) t - (-1)) by ring, norm_mul, norm_neg]
    have h := meridianCircle_radius (-1) t
    push_cast at h
    rw [h]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr bScale_ne_zero) (by norm_num)

/-- The geometric B meridian, transported by the tapered match, has one
negative centered orbit turn and zero transverse turns. This is the target
winding pair in the first ordinary row of Table 2 (X l.605). -/
theorem taperedBPuncture_winding :
    let γ := bPSectionLoop.map seamSixProduct.continuous
    let c : C(LeftSection × LeftBand, Circle) :=
      cCuffDirection.comp (rightOrbitMap.comp
        ⟨fun p ↦ (matchedLeftParameters p).1, matchedLeftParameters.continuous.fst⟩)
    Circle.degree (γ.map c.continuous) = -1 ∧
    ∃ (u : Circle) (θ : Path u u), Circle.degree θ = 0 ∧
      ∀ t, (θ t : ℂ) = PantsShear.phase
        (taperedProduct (matchedLeftParameters (γ t))).val.1 := by
  dsimp only
  have h := taperedOrdinary_winding (bPSectionLoop.map seamSixProduct.continuous) pPhase pPhase
    (fun _ ↦ rfl) (fun t ↦ (taperedOrdinary_phases _).2.symm)
  refine ⟨?_, ⟨_, pPhase, pPhase_degree, fun t ↦ (taperedOrdinary_phases _).2.symm⟩⟩
  exact h.1.trans (congrArg Neg.neg bPSectionLoop_ordinary_degree)

/-- The first ordinary match reads `x₀ ↦ x₅ - x₇` in the two angular
coordinates. The stationary C-node mark has transverse degree one, so its
inverse-fiber correction has exactly the transverse degree of the transported
B meridian (X Table 2 l.605 and (2.2) l.615–617). -/
theorem taperedBPuncture_signed_winding :
    let γ := bPSectionLoop.map seamSixProduct.continuous
    let c : C(LeftSection × LeftBand, Circle) :=
      cCuffDirection.comp (rightOrbitMap.comp
        ⟨fun p ↦ (matchedLeftParameters p).1, matchedLeftParameters.continuous.fst⟩)
    Circle.degree (γ.map c.continuous) =
      Circle.degree (cNodeOrbitLoop.map cCuffDirection.continuous) ∧
    ∃ (u : Circle) (θ : Path u u),
      Circle.degree θ = Circle.degree Circle.expLoop - 1 ∧
      ∀ t, (θ t : ℂ) = PantsShear.phase
        (taperedProduct (matchedLeftParameters (γ t))).val.1 := by
  obtain ⟨he, u, θ, hθ, ht⟩ := taperedBPuncture_winding
  exact ⟨he.trans cFive_winding.1.symm, u, θ, by rw [hθ, Circle.degree_expLoop, sub_self], ht⟩

end

end ExoticS4.KnotBar.CableBar

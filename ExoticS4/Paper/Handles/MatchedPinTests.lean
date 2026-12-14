module

public import ExoticS4.Paper.Handles.MatchedOrderZeroDomain
public import ExoticS4.Paper.Characters.ComplexPinData

/-!
# Ordinary denominators at the generic matching pin

The fixed pin of Proposition 3.2 lies on the signed branch and its specified
Jacobian minor is nonzero (X 1153–1189, 6113–6146).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial ExoticS4.Characters SL2

variable {k : Type} [Field k] [CharZero k] {B : BarGroups}

/-- The two meridian traces and longitude parameters of the pin (X l.6102–6104). -/
def pinActiveData (p : MatchedPinData k B) : ActiveData k :=
  ⟨p.c, p.C, p.h, p.H'⟩

/-- The pin on the signed branch with two prescribed framing coordinates
(X l.6124–6139). -/
def pinCoordinates (p : MatchedPinData k B) (frame03 frame12 : k) : Coordinate → k
  | .inl .a03 => p.x
  | .inl .b03 => p.y
  | .inl .a12 => p.X
  | .inl .b12 => p.Y
  | .inl .a45 => p.X
  | .inl .b45 => p.x
  | .inl .ab45 => (p.Z + p.X * p.x) / 2
  | .inl .frame03 => frame03
  | .inl .frame12 => frame12
  | .inr j => ![p.x, p.y, p.X, p.Y] j ^ 2

variable (p : MatchedPinData k B) (r s : k)

/-- Evaluation of ambient polynomials at the signed pin (X l.6124–6139). -/
abbrev pinEval : MvPolynomial Coordinate k →ₐ[k] k :=
  aeval (pinCoordinates p r s)

private theorem eval_longitude03 : pinEval p r s (longitude03 (pinActiveData p)) = p.x := by
  simp only [longitudeCommutator, handle, map_add, map_sub, map_mul, map_pow, map_ofNat,
    aeval_X, aeval_C, pinCoordinates, pinActiveData]
  linear_combination -p.eqs.first

private theorem eval_longitude12 : pinEval p r s (longitude12 (pinActiveData p)) = p.y := by
  simp only [longitudeCommutator, handle, map_add, map_sub, map_mul, map_pow, map_ofNat,
    aeval_X, aeval_C, pinCoordinates, pinActiveData]
  linear_combination -p.eqs.second

private theorem eval_commutator45 : pinEval p r s commutator45 = p.Y := by
  simp only [freeCommutator, handle, map_add, map_sub, map_mul, map_pow, map_ofNat,
    aeval_X, pinCoordinates]
  linear_combination (1 / 4 : k) * p.eqs.fricke

/-- All nine squared matching equations vanish at the pin (X l.6102–6129). -/
theorem eval_pin_equation (i : Fin 9) : pinEval p r s (equation (pinActiveData p) i) = 0 := by
  have h₀ := eval_longitude03 p r s
  have h₁ := eval_longitude12 p r s
  have h₂ := eval_commutator45 p r s
  simp only [pinEval, aeval_eq_eval, longitude03, longitude12, commutator45, handle] at h₀ h₁ h₂
  fin_cases i <;> simp [equation, squaredReading, signedReading, matchPolygon, polygon,
    handle, pinCoordinates, h₀, h₁, h₂]

/-- The sign sums at the pin are twice the corresponding chosen traces (X l.6113–6129). -/
theorem eval_pin_signSum (i : Fin 5) :
    pinEval p r s (signSum (pinActiveData p) i) = 2 * ![p.Y, p.X, p.x, p.y, p.x] i := by
  have h₀ := eval_longitude03 p r s
  have h₁ := eval_longitude12 p r s
  have h₂ := eval_commutator45 p r s
  simp only [pinEval, aeval_eq_eval] at h₀ h₁ h₂
  fin_cases i <;> simp [signSum, h₀, h₁, h₂, handle, pinCoordinates, two_mul]

/-- The ordinary exterior test is the square of the pivot evaluated in the signed
pin coordinates (X l.6129, 6140–6154). -/
theorem eval_pin_exteriorMinorTest :
    pinEval p r s (exteriorMinorTest (pinActiveData p)) =
      ((2 : k) ^ 5 * p.X * p.x * p.Y * p.y * p.x * p.h * p.H' *
        ((2 * p.y - p.c * p.x) * (2 * p.Y - p.C * p.X) * p.Z)) ^ 2 := by
  have hz : 2 * ((p.Z + p.X * p.x) / 2) - p.X * p.x = p.Z := by ring
  rw [exteriorMinorTest_eq, pivotJacobian_det, map_pow]
  simp only [pivotDet, map_mul, map_pow, map_sub, map_ofNat, eval_longitude03,
    eval_longitude12, eval_commutator45]
  simp only [pinEval, aeval_C, Algebra.algebraMap_self_apply, handle, aeval_X, pinCoordinates,
    pinActiveData, hz]
  ring

/-- The five sign denominators and the specified exterior Jacobian test are nonzero
at the generic complex pin from Proposition 3.2 (X l.1153–1189, 6113–6146). -/
theorem pin_matchingTests_ne_zero {p : MatchedPinData ℂ B}
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (hpivot : (2 * p.y - p.c * p.x) * (2 * p.Y - p.C * p.X) * p.Z ≠ 0)
    (r s : ℂ) :
    (∀ i, pinEval p r s (signSum (pinActiveData p) i) ≠ 0) ∧
      pinEval p r s (exteriorMinorTest (pinActiveData p)) ≠ 0 := by
  have hx : p.x ≠ 0 := (hgen.transcendental 0).ne_zero
  have hy : p.y ≠ 0 := (hgen.transcendental 1).ne_zero
  have hX : p.X ≠ 0 := (hgen.transcendental 2).ne_zero
  have hY : p.Y ≠ 0 := (hgen.transcendental 3).ne_zero
  refine ⟨fun i => ?_, ?_⟩
  · rw [eval_pin_signSum]
    apply mul_ne_zero (by norm_num)
    fin_cases i <;> assumption
  · rw [eval_pin_exteriorMinorTest]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) hX) hx) hY) hy) hx) p.generic.2.1)
      p.generic.2.2.2) hpivot)

/-- Polarization and division recover the chosen signed coordinates from the
actual free pairs of the generic pin (X l.6102–6129). -/
theorem recoverPinExteriorTraces (p : MatchedPinData ℂ B)
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (hC : Transcendental ℚ (p.C ^ 2)) :
    recoverExteriorTraces (2⁻¹ : ℂ) (pinActiveData p)
      (fun i => PairTraceSquares.ofPair (p.ρ i (B.selfA i)) (p.ρ i (B.selfB i))) =
      ⟨p.x, p.y, p.X, p.Y, (p.Z + p.X * p.x) / 2⟩ := by
  let t : SignedHandleTraces ℂ := ⟨p.x, p.y, p.X, p.Y, (p.Z + p.X * p.x) / 2⟩
  have hz : 2 * t.z - t.X * t.x = p.Z := by dsimp only [t]; ring
  have hprod : tr (p.ρ 2 (B.selfA 2 * B.selfB 2)) = t.z := by
    change (p.ρ 2 (B.selfA 2 * B.selfB 2)).val.trace = t.z
    linear_combination -(1 / 2 : ℂ) * p.Z_def
  have ofTraces_congr {a b c x y z : ℂ} (ha : a = x) (hb : b = y) (hc : c = z) :
      PairTraceSquares.ofTraces a b c = PairTraceSquares.ofTraces x y z := by
    rw [ha, hb, hc]
  have hpairs :
      (fun i => PairTraceSquares.ofPair (p.ρ i (B.selfA i)) (p.ρ i (B.selfB i))) =
      exteriorTraceSquares (pinActiveData p) t := by
    funext i
    rw [PairTraceSquares.ofPair_eq_ofTraces, ← map_mul]
    fin_cases i
    · exact ofTraces_congr p.matched.p0.1 p.matched.p1.1 p.tr_c
    · exact ofTraces_congr p.matched.p2.1 p.matched.p3.1 p.tr_C
    · exact ofTraces_congr p.matched.p2.2 p.matched.p0.2.1 hprod
  have hCn : p.C ≠ 0 := fun he => hC.ne_zero (by simp [he])
  have hx : t.x ≠ 0 := (hgen.transcendental 0).ne_zero
  have hX : t.X ≠ 0 := (hgen.transcendental 2).ne_zero
  have hY : t.Y ≠ 0 := (hgen.transcendental 3).ne_zero
  rw [hpairs]
  apply recoverExteriorTraces_exteriorTraceSquares _ (by norm_num)
  · rw [hz]
    exact ⟨p.eqs.first, p.eqs.second, p.eqs.fricke⟩
  · exact isUnit_iff_ne_zero.mpr (mul_ne_zero hY hCn)
  · exact isUnit_iff_ne_zero.mpr (mul_ne_zero hX hx)

/-- The five sign tests and the specified exterior minor may be adjoined to the
ordinary tests at the generic complex pin (X l.6113–6146, 6174–6177). -/
def pinOrderZeroTests (p : MatchedPinData ℂ B) (tests : Set (MvPolynomial Coordinate ℂ)) :
    Set (MvPolynomial Coordinate ℂ) :=
  signedTests (pinActiveData p) (insert (exteriorMinorTest (pinActiveData p)) tests)

/-- Specialization to the pin on the signed ordinary open. Any additional ordinary
test is required to be nonzero at this point (X l.6140–6146, 6174–6177). -/
@[no_expose] def pinOrderZeroPoint (p : MatchedPinData ℂ B)
    (tests : Set (MvPolynomial Coordinate ℂ))
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (hpivot : (2 * p.y - p.c * p.x) * (2 * p.Y - p.C * p.X) * p.Z ≠ 0)
    (r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) (htests : ∀ q ∈ tests, pinEval p r s q ≠ 0) :
    OrderZeroRing (pinActiveData p) (pinOrderZeroTests p tests) →ₐ[ℂ] ℂ :=
  orderZeroLift _ _ (pinEval p r s) (fun d => by
    apply isUnit_iff_ne_zero.mpr
    obtain ⟨hsign, hminor⟩ := pin_matchingTests_ne_zero hgen hpivot r s
    rcases d.property with htest | hframe
    · rcases htest with hd | ⟨i, hi⟩
      · rcases hd with hd | hd
        · rw [hd]
          exact hminor
        · exact htests _ hd
      · rw [← hi]
        exact hsign i
    · rcases hframe with hd | hd
      · simpa [hd, pinEval, handle, pinCoordinates] using hr
      · change d.val = handle .frame12 at hd
        rw [hd]
        simpa [pinEval, handle, pinCoordinates] using hs) (eval_pin_equation p r s)

/-- The order-zero domain input to the matched-arc comparison, using the
generic pin and the specified minor (X l.6113–6146). -/
theorem pinOrderZeroDomain (p : MatchedPinData ℂ B) (tests : Set (MvPolynomial Coordinate ℂ))
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (hC : Transcendental ℚ (p.C ^ 2)) (hfirst : p.h * (4 - p.c ^ 2) ≠ 1)
    (hpivot : (2 * p.y - p.c * p.x) * (2 * p.Y - p.C * p.X) * p.Z ≠ 0)
    (r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) (htests : ∀ q ∈ tests, pinEval p r s q ≠ 0) :
    IsDomain (OrderZeroRing (pinActiveData p) (pinOrderZeroTests p tests)) := by
  have hCn : p.C ≠ 0 := fun he => hC.ne_zero (by simp [he])
  exact orderZeroDomain (pinActiveData p) _ p.generic.2.1 p.generic.2.2.2 p.generic.2.2.1
    hCn hfirst (pinOrderZeroPoint p tests hgen hpivot r s hr hs htests)

end ExoticS4.Handles.MatchedArcs

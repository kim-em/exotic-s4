module

public import ExoticS4.Paper.Handles.MatchedFreePairTraces
public import ExoticS4.Paper.Handles.MatchedPinTests
public import ExoticS4.Paper.Handles.CleavedPolygonAssembly
public import ExoticS4.Paper.VacuumJointFractions
public import ExoticS4.Paper.Characters.ThetaTraces

/-!
# Exterior and cable denominators in the order-zero matching ring

With the active knot representations fixed, the exterior traces on the
link and knot constituents are constants. For the free pairs they are given
by the integral word trace polynomials, and the three remaining exterior
circles use the longitude and Fricke formulas. The cable variables read
the squared traces at polygons zero and two (X l.1998–2024, 6042–6051,
6082–6089, 6102–6139).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial ExoticS4.Characters SL2 ExoticS4.KnotBar.Satellite

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
  (p : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))

private def freePairSquare (v : Fin 3 → MvPolynomial Coordinate ℂ) (w : FreeGroup (Fin 2)) :
    MvPolynomial Coordinate ℂ :=
  aeval v (freePairTracePolynomial w) ^ 2

private theorem pinEval_freePairSquare (r s : ℂ) (v : Fin 3 → MvPolynomial Coordinate ℂ)
    (w : FreeGroup (Fin 2)) :
    pinEval p r s (freePairSquare v w) =
      aeval (pinEval p r s ∘ v) (freePairTracePolynomial w) ^ 2 := by
  rw [freePairSquare, map_pow]
  congr 1
  have h : ((pinEval p r s).restrictScalars ℤ).comp (aeval v) =
      aeval (R := ℤ) (pinEval p r s ∘ v) := by
    ext i : 1
    simp
  exact AlgHom.congr_fun h _

private def constituentSquare (i j : Fin 3)
    (w : (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i j) : MvPolynomial Coordinate ℂ :=
  C (tr (p.ρ i ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl i j w)) ^ 2)

/-- A squared exterior word at fixed active knot holonomies is a polynomial
in the signed handle coordinates. The words and constituent maps are those
of the marked satellite bars (X l.1998–2005, 6082–6089). -/
@[no_expose] def exteriorTracePolynomial : (i : Fin 3) →
    ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i → MvPolynomial Coordinate ℂ
  | ⟨0, _⟩, .piece ⟨0, _⟩ w => freePairSquare ![handle .a03, handle .b03, C p.c] w
  | ⟨1, _⟩, .piece ⟨0, _⟩ w => freePairSquare ![handle .a12, handle .b12, C p.C] w
  | ⟨0, _⟩, .circle => squaredReading (pinActiveData p) 2
  | ⟨1, _⟩, .circle => squaredReading (pinActiveData p) 5
  | ⟨_ + 2, _⟩, .circle => squaredReading (pinActiveData p) 8
  | ⟨_ + 2, _⟩, .piece ⟨0, _⟩ w =>
      freePairSquare ![handle .a45, handle .b45, handle .ab45] w
  | i, .piece j w => constituentSquare p i j w

private theorem pinEval_freePairSquare_of_rep (r s : ℂ)
    (v : Fin 3 → MvPolynomial Coordinate ℂ)
    (ρ : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : pinEval p r s ∘ v =
      ![tr (ρ (FreeGroup.of 0)), tr (ρ (FreeGroup.of 1)),
        tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))])
    (w : FreeGroup (Fin 2)) :
    pinEval p r s (freePairSquare v w) = tr (ρ w) ^ 2 := by
  rw [pinEval_freePairSquare, h, aeval_freePairTracePolynomial_of_rep]

/-- The exterior polynomial specializes to the squared trace of the actual
marked word at the chosen pin (X l.1998–2005, 6102–6129). -/
theorem pinEval_exteriorTracePolynomial (r s : ℂ) (i : Fin 3)
    (w : ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i) :
    pinEval p r s (exteriorTracePolynomial p i w) = tr (p.ρ i w.eval) ^ 2 := by
  obtain ⟨⟨hx, hx', hL⟩, ⟨hy, hM⟩, ⟨hX, hX'⟩, ⟨hY, hW⟩⟩ := p.matched
  have hcircle (i : Fin 9) :
      pinEval p r s (squaredReading (pinActiveData p) i) =
        pinEval p r s (polygon (matchPolygon (Fin.castLE (by decide : 9 ≤ 11) i))) :=
    sub_eq_zero.mp (by simpa only [equation, map_sub] using eval_pin_equation p r s i)
  fin_cases i
  · cases w with
    | piece j w =>
      fin_cases j
      · change FreeGroup (Fin 2) at w
        let ρ := (p.ρ 0).comp (satelliteFreeIncl p₁)
        exact pinEval_freePairSquare_of_rep p r s _ ρ (by
          funext j
          fin_cases j <;>
            simp only [Function.comp_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
              handle, aeval_X, aeval_C, pinCoordinates,
              Algebra.algebraMap_self_apply]
          · exact hx.symm
          · exact hy.symm
          · change p.c = tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))
            exact p.tr_c.symm.trans (congrArg tr (map_mul (p.ρ 0) _ _))) w
      · exact aeval_C _ _
      · exact aeval_C _ _
    | circle =>
      refine (hcircle 2).trans ?_
      rw [show matchPolygon (Fin.castLE (by decide : 9 ≤ 11) 2) = 0 by rfl,
        polygon, aeval_X]
      exact congrArg (· ^ 2) hL.symm
  · cases w with
    | piece j w =>
      fin_cases j
      · change FreeGroup (Fin 2) at w
        let ρ := (p.ρ 1).comp (satelliteFreeIncl p₂)
        exact pinEval_freePairSquare_of_rep p r s _ ρ (by
          funext j
          fin_cases j <;>
            simp only [Function.comp_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
              handle, aeval_X, aeval_C, pinCoordinates,
              Algebra.algebraMap_self_apply]
          · exact hX.symm
          · exact hY.symm
          · change p.C = tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))
            exact p.tr_C.symm.trans (congrArg tr (map_mul (p.ρ 1) _ _))) w
      · exact aeval_C _ _
      · exact aeval_C _ _
    | circle =>
      refine (hcircle 5).trans ?_
      rw [show matchPolygon (Fin.castLE (by decide : 9 ≤ 11) 5) = 1 by rfl,
        polygon, aeval_X]
      exact congrArg (· ^ 2) hM.symm
  · cases w with
    | piece j w =>
      fin_cases j
      · change FreeGroup (Fin 2) at w
        exact pinEval_freePairSquare_of_rep p r s _ (p.ρ 2) (by
          funext j
          fin_cases j <;>
            simp only [Function.comp_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
              handle, aeval_X, pinCoordinates]
          · exact hX'.symm
          · exact hx'.symm
          · change (p.Z + p.X * p.x) / 2 =
              tr (p.ρ 2 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).selfA 2) *
                p.ρ 2 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).selfB 2))
            rw [← map_mul]
            linear_combination (1 / 2 : ℂ) * p.Z_def) w
      · exact aeval_C _ _
      · exact aeval_C _ _
    | circle =>
      refine (hcircle 8).trans ?_
      rw [show matchPolygon (Fin.castLE (by decide : 9 ≤ 11) 8) = 3 by rfl,
        polygon, aeval_X]
      exact congrArg (· ^ 2) hW.symm

private theorem exists_externalWord
    (w : ExternalPinWord (satelliteBarGroups p₁ p₂ hp₁ hp₂)) :
    ∃ u : ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) w.1,
      u.eval = w.2.val ∨ u.eval⁻¹ = w.2.val := by
  rcases w.2.property with ⟨j, u, hu⟩ | h | h
  · exact ⟨.piece j u, Or.inl hu⟩
  · exact ⟨.circle, Or.inl h.symm⟩
  · exact ⟨.circle, Or.inr h.symm⟩

/-- Substitute the marked squared traces for the constant Laurent coefficients,
and zero for the remaining orders (X l.1998–2024, 6082–6089). -/
@[no_expose] def exteriorOrderZero :
    MvPolynomial (ExternalPinWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) × ℤ) ℚ →ₐ[ℚ]
      MvPolynomial Coordinate ℂ :=
  aeval fun (w, n) =>
    if n = 0 then exteriorTracePolynomial p w.1 (exists_externalWord w).choose else 0

/-- At the pin this substitution is the existing one-color denominator test on
the same marked words (X l.1998–2024, 6048–6051). -/
theorem pinEval_exteriorOrderZero (r s : ℂ)
    (f : MvPolynomial (ExternalPinWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) × ℤ) ℚ) :
    pinEval p r s (exteriorOrderZero p f) =
      SweepAlgebra.oneColorPin (fun w => tr (p.ρ w.1 w.2.val) ^ 2) f := by
  have h : ((pinEval p r s).restrictScalars ℚ).comp (exteriorOrderZero p) =
      SweepAlgebra.oneColorPin (fun w => tr (p.ρ w.1 w.2.val) ^ 2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨w, n⟩
    change pinEval p r s (exteriorOrderZero p (X (w, n))) = _
    simp only [exteriorOrderZero, SweepAlgebra.oneColorPin, aeval_X]
    split
    · rw [pinEval_exteriorTracePolynomial]
      rcases (exists_externalWord w).choose_spec with hw | hw
      · rw [hw]
      · refine (show tr (p.ρ w.1 (exists_externalWord w).choose.eval) ^ 2 =
            tr (p.ρ w.1 ((exists_externalWord w).choose.eval⁻¹)) ^ 2 by
          rw [map_inv, tr_inv]).trans ?_
        exact congrArg (fun g => tr (p.ρ w.1 g) ^ 2) hw
    · exact map_zero _
  exact AlgHom.congr_fun h f

/-- The pullbacks of the ordinary one-color exterior tests of X l.1998–2024
and l.6048–6051, with the active knot data held fixed. -/
def pinnedExteriorTests : Set (MvPolynomial Coordinate ℂ) :=
  exteriorOrderZero p '' ↑(SweepAlgebra.oneColorDenominators
    (fun w : ExternalPinWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) =>
      tr (p.ρ w.1 w.2.val) ^ 2))

/-- Each allowed rational exterior denominator has nonzero specialization
in the order-zero matching ring (X l.1998–2024, 6048–6051). -/
theorem pinEval_ne_zero_of_mem_exteriorTests (r s : ℂ) {f : MvPolynomial Coordinate ℂ}
    (hf : f ∈ pinnedExteriorTests p) : pinEval p r s f ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := hf
  rw [pinEval_exteriorOrderZero]
  exact hg.2

/-- Extend the ordinary rational cable denominator polynomials to the pin
field. Their allowed specializations follow from independence of the two
incident polygon coordinates (X l.6042–6047, 6138–6139, 6361–6362). -/
def rationalCableTests : Set (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.map (algebraMap ℚ ℂ) '' {f : MvPolynomial (Fin 2) ℚ | f ≠ 0}

private theorem independent_cableSquares
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y]) :
    AlgebraicIndependent ℚ ![p.x ^ 2, p.X ^ 2] := by
  let e : Fin 3 → Fin 4 := ![0, 2, 1]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e]
  have h := independent_thetaSquares (hgen.comp e he)
  let f : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hf : Function.Injective f := Fin.castLE_injective _
  convert h.comp f hf using 1
  funext i
  fin_cases i <;> rfl

/-- The two cable variables specialize to the squared polygon traces in
their strip order (X l.605, 6088–6089, 6138–6139). -/
theorem pinEval_rename_cableCoordinate (r s : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    pinEval p r s (rename cableCoordinate f) = aeval ![p.x ^ 2, p.X ^ 2] f := by
  rw [aeval_rename]
  have h : pinCoordinates p r s ∘ cableCoordinate = ![p.x ^ 2, p.X ^ 2] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

/-- Every nonzero rational polynomial in the two cable legs is nonzero at
the generic matching pin (X l.6042–6047, 6138–6139). -/
theorem pinEval_ne_zero_of_mem_cableTests
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (r s : ℂ) {f : MvPolynomial (Fin 2) ℂ} (hf : f ∈ rationalCableTests) :
    pinEval p r s (rename cableCoordinate f) ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := hf
  rw [pinEval_rename_cableCoordinate]
  have he :
      aeval ![p.x ^ 2, p.X ^ 2] (g.map (algebraMap ℚ ℂ)) =
        aeval (R := ℚ) ![p.x ^ 2, p.X ^ 2] g := by
    simp only [aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
  rw [he]
  exact (map_ne_zero_iff _ (independent_cableSquares p hgen)).mpr hg


/-- The irreducibility tests for all three free pairs are nonzero at the
generic pin. The tests are polynomials in squared exterior word traces
by polarization, including the trace of the first generator times the
inverse of the second (X l.1195–1199, 6105–6109, 6132–6138). -/
theorem pin_freePairIrreducibilityTests
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y]) (i : Fin 3) :
    let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
    let a := p.ρ i (B.selfA i)
    let b := p.ρ i (B.selfB i)
    (PairTraceSquares.ofPair a b).externalTrace (2⁻¹ : ℂ) 1 - 2 ≠ 0 := by
  let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
  have ht (j : Fin 4) : ![p.x, p.y, p.X, p.Y] j ≠ 2 := by
    intro h
    apply hgen.transcendental j
    rw [h, show (2 : ℂ) = algebraMap ℚ ℂ 2 by norm_num]
    exact isAlgebraic_algebraMap (A := ℂ) (2 : ℚ)
  have ht₀ : p.x ≠ 2 := ht 0
  have ht₁ : p.y ≠ 2 := ht 1
  have ht₃ : p.Y ≠ 2 := ht 3
  dsimp only
  rw [PairTraceSquares.ofPair_eq_ofTraces,
    PairTraceSquares.externalTrace_ofTraces _ _ _ _ _ (by norm_num)]
  fin_cases i
  · change 2 + 1 * (tr (p.ρ 0 (B.selfA 0)) ^ 2 + tr (p.ρ 0 (B.selfB 0)) ^ 2 +
      tr (p.ρ 0 (B.selfA 0) * p.ρ 0 (B.selfB 0)) ^ 2 -
      tr (p.ρ 0 (B.selfA 0)) * tr (p.ρ 0 (B.selfB 0)) *
        tr (p.ρ 0 (B.selfA 0) * p.ρ 0 (B.selfB 0)) - 4) - 2 ≠ 0
    simp only [← map_mul, tr]
    rw [p.matched.p0.1, p.matched.p1.1, p.tr_c]
    intro h
    apply ht₀
    apply sub_eq_zero.mp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linear_combination p.eqs.first + p.h * h
  · change 2 + 1 * (tr (p.ρ 1 (B.selfA 1)) ^ 2 + tr (p.ρ 1 (B.selfB 1)) ^ 2 +
      tr (p.ρ 1 (B.selfA 1) * p.ρ 1 (B.selfB 1)) ^ 2 -
      tr (p.ρ 1 (B.selfA 1)) * tr (p.ρ 1 (B.selfB 1)) *
        tr (p.ρ 1 (B.selfA 1) * p.ρ 1 (B.selfB 1)) - 4) - 2 ≠ 0
    simp only [← map_mul, tr]
    rw [p.matched.p2.1, p.matched.p3.1, p.tr_C]
    intro h
    apply ht₁
    apply sub_eq_zero.mp
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h
    linear_combination p.eqs.second + p.H' * h
  · let a := p.ρ 2 (B.selfA 2)
    let b := p.ρ 2 (B.selfB 2)
    change 2 + 1 * (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr a * tr b * tr (a * b) - 4) -
      2 ≠ 0
    have hW : tr (p.ρ 2 (B.ext 2)) = p.Y := p.matched.p3.2
    have hex : tr (p.ρ 2 (B.ext 2)) = tr (a * b * a⁻¹ * b⁻¹) := by
      dsimp only [a, b]
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      rfl
    have hW' := hex.symm.trans hW
    rw [SL2.trace_commutator] at hW'
    intro h
    apply ht₃
    apply sub_eq_zero.mp
    linear_combination h - hW'

/-- The actual exterior minor test is among the denominators of the chosen
cable-extended matching open (X l.6140–6154, 6174–6177). -/
theorem pinned_exteriorMinor_mem :
    exteriorMinorTest (pinActiveData p) ∈
      ordinary (cableTests rationalCableTests (pinOrderZeroTests p (pinnedExteriorTests p))) := by
  simp [ordinary, cableTests, pinOrderZeroTests, signedTests]

/-- The order-zero integral domain for the matched scalar coefficient of the
cleaved polygon package, with the ordinary exterior and cable tests pulled
back at the same pin (X l.6042–6051, 6102–6146). -/
theorem pinnedOrderZeroDomain
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (hC : Transcendental ℚ (p.C ^ 2)) (hfirst : p.h * (4 - p.c ^ 2) ≠ 1)
    (hpivot : (2 * p.y - p.c * p.x) * (2 * p.Y - p.C * p.X) * p.Z ≠ 0) :
    IsDomain (OrderZeroRing (pinActiveData p)
      (cableTests rationalCableTests (pinOrderZeroTests p (pinnedExteriorTests p)))) := by
  have htests :
      cableTests rationalCableTests (pinOrderZeroTests p (pinnedExteriorTests p)) =
        pinOrderZeroTests p (cableTests rationalCableTests (pinnedExteriorTests p)) := by
    ext f
    simp only [cableTests, pinOrderZeroTests, signedTests, Set.mem_union, Set.mem_insert_iff]
    tauto
  rw [htests]
  refine pinOrderZeroDomain p _ hgen hC hfirst hpivot 1 1 one_ne_zero one_ne_zero ?_
  intro f hf
  rcases hf with hf | ⟨g, hg, rfl⟩
  · exact pinEval_ne_zero_of_mem_exteriorTests p 1 1 hf
  · exact pinEval_ne_zero_of_mem_cableTests p hgen 1 1 hg

/-- The first-jet localized scalar ring at this pin is a domain by the same
all-orders comparison that supplies `PolygonData.afDomain`
(X l.6090–6098, 6164–6177). -/
theorem pinnedFinalRing_isDomain
    (hgen : AlgebraicIndependent ℚ ![p.x, p.y, p.X, p.Y])
    (hC : Transcendental ℚ (p.C ^ 2)) (hfirst : p.h * (4 - p.c ^ 2) ≠ 1)
    (hpivot : (2 * p.y - p.c * p.x) * (2 * p.Y - p.C * p.X) * p.Z ≠ 0) :
    IsDomain (Ring (pinActiveData p)
      (cableTests rationalCableTests (pinOrderZeroTests p (pinnedExteriorTests p))) true) := by
  let domain := pinnedOrderZeroDomain p hgen hC hfirst hpivot
  exact cableRing_true_isDomain _ _ _ (pinned_exteriorMinor_mem p)

end ExoticS4.Handles.MatchedArcs

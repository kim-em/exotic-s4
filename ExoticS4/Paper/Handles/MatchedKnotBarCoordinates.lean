module

public import ExoticS4.Paper.Handles.MatchedFramedCoordinates
public import ExoticS4.Paper.Manifold.SatelliteBarGroups

/-!
# Framed representations of the two satellite knot bars

Fixing the knot-side representation, the relation `ab = μ` determines the
second free generator from the first. The framed matrix coordinates can
therefore be applied to the actual marked satellite presentations
(X l.857–888, 6082–6085, 6132–6136).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open ExoticS4.KnotBar.Satellite Monoid.Coprod Matrix ExoticS4.Characters.SL2
open scoped MatrixGroups

variable {R : Type} [CommRing R] (p : ℕ)
  (σ : SatelliteKnotGroup p →* SL(2, R))

private def extendFreeGenerator (a : SL(2, R)) : SatelliteBarGroup p →* SL(2, R) := by
  let g : FreeGroup (Fin 2) →* SL(2, R) :=
    FreeGroup.lift ![a, a⁻¹ * σ (satelliteMeridian p)]
  let f := Monoid.Coprod.lift g σ
  refine QuotientGroup.lift _ f (Subgroup.normalClosure_le_normal ?_)
  apply Set.singleton_subset_iff.mpr
  change f (inl (FreeGroup.of 0 * FreeGroup.of 1) * (inr (satelliteMeridian p))⁻¹) = 1
  simp [f, g, mul_assoc]

private theorem extendFreeGenerator_a (a : SL(2, R)) :
    extendFreeGenerator p σ a (satelliteSelfA p) = a := by
  simp [extendFreeGenerator, satelliteSelfA]

private theorem extendFreeGenerator_knot (a : SL(2, R)) :
    (extendFreeGenerator p σ a).comp (satelliteKnotIncl p) = σ := by
  apply MonoidHom.ext
  intro w
  change extendFreeGenerator p σ a (QuotientGroup.mk (inr w)) = σ w
  simp [extendFreeGenerator]

private theorem fixedKnot_b {ρ : SatelliteBarGroup p →* SL(2, R)}
    (hρ : ρ.comp (satelliteKnotIncl p) = σ) :
    ρ (satelliteSelfB p) = (ρ (satelliteSelfA p))⁻¹ * σ (satelliteMeridian p) := by
  have h := congrArg ρ (satelliteSelf_mul_eq_meridian p)
  rw [map_mul, ← MonoidHom.comp_apply, hρ] at h
  exact eq_inv_mul_of_mul_eq h

private theorem satelliteBarRep_ext {ρ τ : SatelliteBarGroup p →* SL(2, R)}
    (hK : ρ.comp (satelliteKnotIncl p) = τ.comp (satelliteKnotIncl p))
    (ha : ρ (satelliteSelfA p) = τ (satelliteSelfA p))
    (hb : ρ (satelliteSelfB p) = τ (satelliteSelfB p)) : ρ = τ := by
  apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).mp
  apply Monoid.Coprod.hom_ext
  · apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · exact ha
    · exact hb
  · exact hK

/-- Restriction to the first self circle identifies the representations of
the marked knot bar with the fixed knot-side representation with determinant-one
matrices. The inverse uses the amalgamation relation (X l.867, 6082–6085). -/
@[no_expose] def fixedKnotRepEquiv :
    {ρ : SatelliteBarGroup p →* SL(2, R) // ρ.comp (satelliteKnotIncl p) = σ} ≃ SL(2, R) where
  toFun ρ := ρ.val (satelliteSelfA p)
  invFun a := ⟨extendFreeGenerator p σ a, extendFreeGenerator_knot p σ a⟩
  right_inv := extendFreeGenerator_a p σ
  left_inv := by
    intro ρ
    apply Subtype.ext
    have hK := extendFreeGenerator_knot p σ (ρ.val (satelliteSelfA p))
    have ha := extendFreeGenerator_a p σ (ρ.val (satelliteSelfA p))
    apply satelliteBarRep_ext p (hK.trans ρ.property.symm) ha
    rw [fixedKnot_b p σ hK, fixedKnot_b p σ ρ.property, ha]

/-- The two signed traces and the invertible framing entry give inverse
coordinates on each marked knot bar on the regular diagonal meridian open
(X l.6132–6136). -/
@[no_expose] def framedSatelliteEquiv (q r : R) (hu : IsUnit (q - r)) :
    {ρ : {ρ : SatelliteBarGroup p →* SL(2, R) // ρ.comp (satelliteKnotIncl p) = σ} //
      IsUnit ((ρ.val (satelliteSelfA p)).val 0 1)} ≃ R × R × Rˣ :=
  ((fixedKnotRepEquiv p σ).subtypeEquiv fun _ => Iff.rfl).trans (framedHandleEquiv q r hu)

/-- For a fixed diagonal meridian the second coordinate is the actual
trace of the second self circle (X l.6084–6085, 6132–6134). -/
theorem framedSatelliteEquiv_secondTrace (q r : R) (hqr : q * r = 1) (hu : IsUnit (q - r))
    (hμ : σ (satelliteMeridian p) = diagonalMeridian q r hqr)
    (ρ : {ρ : {ρ : SatelliteBarGroup p →* SL(2, R) // ρ.comp (satelliteKnotIncl p) = σ} //
      IsUnit ((ρ.val (satelliteSelfA p)).val 0 1)}) :
    (framedSatelliteEquiv p σ q r hu ρ).2.1 = (ρ.val.val (satelliteSelfB p)).val.trace := by
  change framedSecondTrace q r (ρ.val.val (satelliteSelfA p)) = _
  rw [framedSecondTrace_eq q r hqr, fixedKnot_b p σ ρ.val.property, hμ]

/-- In a fixed knot representation with longitude `α I + β μ`, the
marked exterior circle has the longitude-commutator polynomial in the
two self traces. Its expression is independent of the framing entry
(X l.1117–1124, 6109–6110, 6124–6126). -/
theorem fixedKnotRep_externalTrace {ρ : SatelliteBarGroup p →* SL(2, R)}
    (hρ : ρ.comp (satelliteKnotIncl p) = σ) (α β : R)
    (hlam : (σ (satelliteLongitude p)).val =
      α • 1 + β • (σ (satelliteMeridian p)).val) :
    let x := tr (ρ (satelliteSelfA p))
    let y := tr (ρ (satelliteSelfB p))
    let c := tr (σ (satelliteMeridian p))
    tr (ρ (satelliteExternal p)) = 2 + β ^ 2 * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4) := by
  have hμ : ρ (satelliteSelfA p) * ρ (satelliteSelfB p) = σ (satelliteMeridian p) := by
    rw [← map_mul, satelliteSelf_mul_eq_meridian, ← MonoidHom.comp_apply, hρ]
  have hlong : ρ (satelliteBarLongitude p) = σ (satelliteLongitude p) :=
    DFunLike.congr_fun hρ _
  have hlong' : (ρ (satelliteBarLongitude p)).val =
      α • 1 + β • ((ρ (satelliteSelfA p)).val * (ρ (satelliteSelfB p)).val) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hμ, hlong]
    exact hlam
  dsimp only
  rw [satelliteExternal, map_mul, map_mul, map_mul, map_inv, map_inv,
    trace_commutator_longitude _ _ _ α β hlong', hμ]

end ExoticS4.Handles.MatchedArcs

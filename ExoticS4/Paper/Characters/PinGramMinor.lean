module

public import ExoticS4.Paper.Characters.HomogeneousPin
public import ExoticS4.Paper.Characters.ExternalPoles
public import ExoticS4.Paper.Characters.AdjointDensity
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Adjoint Gram determinants at the pin

For X 2086–2095 and 2162–2175, choose a finite family of words in a dense
constituent and use their pin values to detect a nonzero Gram determinant at
the Laurent-series point. In the individual test a common denominator is
a power of the local parameter.
-/

@[expose] public section

namespace ExoticS4.Characters

open SweepAlgebra AdjointSL2
open scoped PowerSeries LaurentSeries

/-- A Zariski-dense constituent in the image of the punctured page supplies
nine words with nonzero squared-trace Gram determinant at the pin (X 2087–2094). -/
theorem exists_sqTrace_gram_det_ne_zero {K Γ : Type*} [Field K] [IsAlgClosed K] [Group Γ]
    (h2 : (2 : K) ≠ 0) {G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)}
    (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) K) (lifts : G ≤ ρ.range)
    (dense : ∀ f : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ G, MvPolynomial.eval (AdjointDensity.entryPoint g) f = 0) →
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
        MvPolynomial.eval (AdjointDensity.entryPoint g) f = 0) :
    ∃ w : Fin 9 → Γ,
      (Matrix.of fun i j => (ρ (w i * w j)).val.trace ^ 2 - 1).det ≠ 0 := by
  obtain ⟨v, hv⟩ := AdjointDensity.exists_nine_span_top_of_dense h2 dense
  choose w hw using fun i => show ∃ g : Γ, ρ g = (v i).val from lifts (v i).property
  refine ⟨w, ?_⟩
  simp_rw [map_mul, hw]
  rw [← gramMatrix_adMat (fun i => (v i).val)]
  apply (GramMatrix.gramMatrix_det_ne_zero_iff _ (by decide : 9 = 3 * 3)).mpr
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hv.ge (by simp [Module.finrank_matrix])

variable {W K L : Type*} {F : Type} [Field K] [CharZero K] [Field F] [Field L]

/-- The numerator obtained by clearing a pole bound `d` at one centre
(X 2162–2170). Its degree `n` coefficient is the tested symbol of order
`n - d`. -/
noncomputable def pinNumerator (O : ValuationSubring F) (c : MvPolynomial (W × ℤ) ℚ →+* O)
    (d : ℕ) (w : W) : O⟦X⟧ :=
  PowerSeries.mk fun n => c (MvPolynomial.X (w, (n : ℤ) - d))

/-- The valuation from the homogeneous support prime specializes each integral
numerator to the constant pin value times the common denominator (X 2169–2174). -/
theorem map_pinNumerator (O : ValuationSubring F) (c : MvPolynomial (W × ℤ) ℚ →+* O)
    (pinnedTrace : W → K) (i : IsLocalRing.ResidueField O →+* L) (j : K →+* L)
    (hpin : i.comp ((IsLocalRing.residue O).comp c) = j.comp (oneColorPin pinnedTrace).toRingHom)
    (d : ℕ) (w : W) :
    PowerSeries.map (i.comp (IsLocalRing.residue O)) (pinNumerator O c d w) =
      PowerSeries.C (j (pinnedTrace w)) * PowerSeries.X ^ d := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul_X_pow, pinNumerator, PowerSeries.coeff_mk]
  change (i.comp ((IsLocalRing.residue O).comp c)) (MvPolynomial.X (w, (n : ℤ) - d)) = _
  rw [hpin]
  simp [oneColorPin, sub_eq_zero, apply_ite j]

open MatchedCoordinateRing in
/-- Dividing the numerator by the clearing power recovers the Laurent
coefficients, including those below the pole bound (X 2162–2172). -/
theorem coeff_pinNumerator_div (O : ValuationSubring F) (c : MvPolynomial (W × ℤ) ℚ →+* O)
    (d : ℕ) (w : W) (hbound : ∀ e : ℤ, e < -(d : ℤ) → O.subtype (c (MvPolynomial.X (w, e))) = 0)
    (e : ℤ) :
    (integralSeries O (pinNumerator O c d w) / integralSeries O (PowerSeries.X ^ d)).coeff e =
      O.subtype (c (MvPolynomial.X (w, e))) := by
  have hD : integralSeries O (PowerSeries.X ^ d) = HahnSeries.single (d : ℤ) (1 : F) := by
    simp [integralSeries, HahnSeries.ofPowerSeries_X_pow]
  rw [hD, div_eq_mul_inv, HahnSeries.inv_single, inv_one, HahnSeries.coeff_mul_single, mul_one,
    sub_neg_eq_add]
  change ((PowerSeries.map O.subtype (pinNumerator O c d w) : F⟦X⟧) : F⸨X⸩).coeff
    (e + d) = _
  rw [PowerSeries.coeff_coe]
  split
  · exact (hbound e (by omega)).symm
  · rename_i hn
    rw [PowerSeries.coeff_map, pinNumerator, PowerSeries.coeff_mk]
    have horder : ((e + (d : ℤ)).natAbs : ℤ) - d = e := by omega
    rw [horder]

open MatchedCoordinateRing in
/-- A nonzero minor at the pin remains nonzero over the Laurent-series field
for the same finite list of cleared squared-trace series (X 2173–2177). -/
theorem pinGramMinor_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : ValuationSubring F) (c : MvPolynomial (W × ℤ) ℚ →+* O)
    (pinnedTrace : W → K) (i : IsLocalRing.ResidueField O →+* L) (j : K →+* L)
    (hpin : i.comp ((IsLocalRing.residue O).comp c) = j.comp (oneColorPin pinnedTrace).toRingHom)
    (d : ℕ) (w : ι → ι → W)
    (hdet : (Matrix.of fun a b => pinnedTrace (w a b) - 1).det ≠ 0) :
    (Matrix.of fun a b => integralSeries O (pinNumerator O c d (w a b)) /
      integralSeries O (PowerSeries.X ^ d) - 1).det ≠ 0 := by
  let Q : Matrix ι ι O⟦X⟧ :=
    Matrix.of fun a b => pinNumerator O c d (w a b) - PowerSeries.X ^ d
  let P : Matrix ι ι K := Matrix.of fun a b => pinnedTrace (w a b) - 1
  let res := PowerSeries.map (i.comp (IsLocalRing.residue O))
  let constants : K →+* L⟦X⟧ := PowerSeries.C.comp j
  have hred : Q.map res = (PowerSeries.X ^ d : L⟦X⟧) • P.map constants := by
    apply Matrix.ext
    intro a b
    simp only [Q, P, res, constants, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_pow, PowerSeries.map_X, RingHom.comp_apply]
    rw [map_pinNumerator O c pinnedTrace i j hpin, mul_sub, map_one, map_one, mul_one, mul_comm]
  have hQ : Q.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hred
    have hl : (Q.map res).det = res Q.det := (res.map_det Q).symm
    have hr : (P.map constants).det = constants P.det := (constants.map_det P).symm
    rw [hl, Matrix.det_smul, hr, hz, map_zero] at he
    have hP : constants P.det ≠ 0 := fun h =>
      hdet ((PowerSeries.C_injective.comp j.injective) (h.trans (map_zero constants).symm))
    exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero d PowerSeries.X_ne_zero)) hP) he.symm
  let den : F⸨X⸩ := integralSeries O (PowerSeries.X ^ d)
  have hden : den ≠ 0 := fun h =>
    pow_ne_zero d PowerSeries.X_ne_zero (integralSeries_injective O (h.trans (map_zero _).symm))
  have hquot :
      (Matrix.of fun a b => integralSeries O (pinNumerator O c d (w a b)) / den - 1) =
        den⁻¹ • Q.map (integralSeries O) := by
    ext a b
    simp only [Q, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sub]
    rw [mul_sub, inv_mul_cancel₀ hden, div_eq_inv_mul]
  change (Matrix.of fun a b => integralSeries O (pinNumerator O c d (w a b)) / den - 1).det ≠ 0
  have hmap : (Q.map (integralSeries O)).det = integralSeries O Q.det :=
    ((integralSeries O).map_det Q).symm
  rw [hquot, Matrix.det_smul, hmap]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hden))
    (fun h => hQ (integralSeries_injective O (h.trans (map_zero _).symm)))

end ExoticS4.Characters

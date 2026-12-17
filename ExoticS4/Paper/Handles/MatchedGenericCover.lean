module

public import ExoticS4.Paper.Handles.MatchedConicDomain
public import ExoticS4.Paper.Characters.DoubleTwistSpecialization
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Integrality of the generic quadratic cover

Use the Laurent parameter on the second conic to embed its coordinate ring into
a rational function field. The nonsquare discriminant gives a field after the
monic adjunction of (Z). The monic injection descends integrality to the
coordinate ring (X 1177–1185, 6124–6146).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open Polynomial

variable {k : Type} [Field k] [CharZero k]

private abbrev paramX (q r B : k) : RatFunc k :=
  (RatFunc.C (q * B) / RatFunc.X - RatFunc.C r * RatFunc.X) / RatFunc.C (q - r)

private abbrev paramY (q r B : k) : RatFunc k :=
  (RatFunc.C B / RatFunc.X - RatFunc.X) / RatFunc.C (q - r)

private theorem paramX_transcendental (q r B : k) (hqr : q ≠ r) (hr : r ≠ 0) :
    Transcendental k (paramX q r B) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨d, hd⟩
  have hdiff : RatFunc.C q - RatFunc.C r ≠ 0 := by
    rw [← map_sub]
    exact (_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr hqr)
  have hv : algebraMap k[X] (RatFunc k) (C r * X ^ 2 + C ((q - r) * d) * X -
      C (q * B)) = 0 := by
    simp only [paramX, map_sub, map_mul] at hd
    field_simp [hdiff, RatFunc.X_ne_zero] at hd
    simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    linear_combination -hd
  have hp := (IsFractionRing.injective k[X] (RatFunc k)) (hv.trans (map_zero _).symm)
  have hf := congrArg (fun f : k[X] => f.coeff 2) hp
  exact hr (by simpa [coeff_sub, coeff_C_mul_X_pow, coeff_C_mul, coeff_X] using hf)

private theorem param_conic (q r B : k) (hqr : q ≠ r) (hm : q * r = 1) :
    paramY q r B ^ 2 - RatFunc.C (q + r) * paramX q r B * paramY q r B +
      (paramX q r B ^ 2 - RatFunc.C B) = 0 := by
  have hdiff : RatFunc.C q - RatFunc.C r ≠ 0 := by
    rw [← map_sub]
    exact (_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr hqr)
  have hqr' : RatFunc.C q * RatFunc.C r = (1 : RatFunc k) := by
    rw [← map_mul, hm, map_one]
  have hl : paramX q r B - RatFunc.C q * paramY q r B = RatFunc.X := by
    simp only [paramX, paramY, map_sub, map_mul]
    field_simp [hdiff, RatFunc.X_ne_zero]
    ring
  have hr : paramX q r B - RatFunc.C r * paramY q r B = RatFunc.C B / RatFunc.X := by
    simp only [paramX, paramY, map_sub, map_mul]
    field_simp [hdiff, RatFunc.X_ne_zero]
    ring
  have hh := congrArg₂ (· * ·) hl hr
  rw [mul_div_cancel₀ _ RatFunc.X_ne_zero] at hh
  rw [map_add]
  linear_combination hh - paramY q r B ^ 2 * hqr'

private theorem matchingDoubleCover_isDomain_split (q r B A : k)
    (hqr : q ≠ r) (hm : q * r = 1) (htr : q + r ≠ 0) (hB : B ≠ 0) (hA : A ≠ 0) :
    IsDomain (AdjoinRoot (matchingDoubleCover (q + r) B A)) := by
  let p := matchingSecondConic (q + r) B
  let f : k[X] →+* RatFunc k := algebraMap _ _
  have hc : (q + r) ^ 2 ≠ 4 := by
    apply sub_ne_zero.mp
    rw [show (q + r) ^ 2 - 4 = (q - r) ^ 2 by linear_combination 4 * hm]
    exact pow_ne_zero _ (sub_ne_zero.mpr hqr)
  let : Fact (Irreducible (p.map f)) := ⟨matchingSecondConic_irreducible _ _ hc hB⟩
  have hr : r ≠ 0 := right_ne_zero_of_mul (hm ▸ (one_ne_zero : (1 : k) ≠ 0))
  let x := paramX q r B
  let y := paramY q r B
  have hx : Function.Injective (aeval x : k[X] →ₐ[k] RatFunc k) :=
    transcendental_iff_injective.mp (paramX_transcendental q r B hqr hr)
  let σ : RatFunc k →+* RatFunc k :=
    IsFractionRing.lift (g := (aeval x : k[X] →ₐ[k] RatFunc k).toRingHom) hx
  have hσ (g : k[X]) : σ (f g) = aeval x g :=
    IsFractionRing.lift_algebraMap hx g
  have hp : (p.map f).eval₂ σ y = 0 := by
    rw [eval₂_map]
    simp only [p, matchingSecondConic, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_C, RingHom.comp_apply, hσ, map_sub, map_mul, map_pow, aeval_C, aeval_X]
    exact param_conic q r B hqr hm
  let e₁ : AdjoinRoot p →+* AdjoinRoot (p.map f) :=
    AdjoinRoot.map f p (p.map f) (dvd_refl _)
  have he₁ : Function.Injective e₁ :=
    adjoinRoot_map_injective f (IsFractionRing.injective k[X] (RatFunc k)) p
      (matchingSecondConic_monic _ _) _ rfl
  let e₂ : AdjoinRoot (p.map f) →+* RatFunc k := AdjoinRoot.lift σ y hp
  let g := e₂.comp e₁
  have hg : Function.Injective g := e₂.injective.comp he₁
  have hgX : g (secondConicX (q + r) B) = x := by
    change e₂ (e₁ (AdjoinRoot.of p X)) = x
    simp only [e₁, AdjoinRoot.map_of, e₂, AdjoinRoot.lift_of, hσ, aeval_X]
  have hgY : g (secondConicY (q + r) B) = y := by
    change e₂ (e₁ (AdjoinRoot.root p)) = y
    simp only [e₁, AdjoinRoot.map_root, e₂, AdjoinRoot.lift_root]
  have hgA : g (AdjoinRoot.of p (C A)) = RatFunc.C A := by
    change e₂ (e₁ (AdjoinRoot.of p (C A))) = _
    simp only [e₁, AdjoinRoot.map_of, e₂, AdjoinRoot.lift_of, hσ, aeval_C]
    rfl
  have hD : g (matchingDiscriminant (q + r) B A) =
      RatFunc.C A * (x ^ 2 - 4) + 4 * (y - 2) := by
    change g ((AdjoinRoot.of p (C A)) * (secondConicX (q + r) B ^ 2 - 4) +
      4 * (secondConicY (q + r) B - 2)) = _
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hgA, hgX, hgY]
  let d := RatFunc.C A * (x ^ 2 - 4) + 4 * (y - 2)
  have hn : ¬ IsSquare ((0 : RatFunc k) ^ 2 - 4 * (-d)) := by
    rintro ⟨z, hz⟩
    apply not_isSquare_matchingDiscriminant q r A B hqr htr hA hB
    exact ⟨z / 2, by linear_combination (1 / 4 : RatFunc k) * hz⟩
  let : Fact (Irreducible (X ^ 2 - C d : (RatFunc k)[X])) :=
    ⟨by simpa [sub_eq_add_neg] using quadratic_irreducible 0 (-d) hn⟩
  have hmapped : (matchingDoubleCover (q + r) B A).map g = X ^ 2 - C d := by
    simp [matchingDoubleCover, hD, d]
  exact (adjoinRoot_map_injective g hg _ (monic_X_pow_sub_C _ (by decide)) _ hmapped).isDomain _

/-- The successive monic quotient over an integral first conic is a domain.
One may split the second meridian over an algebraic closure of the function
field of that first conic (X l.6124–6146). -/
theorem matchingDoubleCover_isDomain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (c B A : R) (hc : c ^ 2 ≠ 4) (htr : c ≠ 0) (hB : B ≠ 0) (hA : A ≠ 0) :
    IsDomain (AdjoinRoot (matchingDoubleCover c B A)) := by
  let K := AlgebraicClosure (FractionRing R)
  let f : R →+* K := algebraMap R K
  have hf : Function.Injective f := (algebraMap (FractionRing R) K).injective.comp
    (IsFractionRing.injective R (FractionRing R))
  let : CharZero K := charZero_of_injective_algebraMap hf
  have hc' : f c ^ 2 ≠ 4 := fun h => hc (hf (by simpa only [map_pow, map_ofNat] using h))
  obtain ⟨q, hq, hq1, he⟩ := ExoticS4.Characters.DoubleTwist.exists_eigenvalue_of_trace hc'
  have hqr : q ≠ q⁻¹ := by
    intro hh
    exact hq1 (by rw [pow_two]; calc q * q = q⁻¹ * q := congrArg (· * q) hh
                                     _ = 1 := inv_mul_cancel₀ hq)
  have : IsDomain (AdjoinRoot (matchingDoubleCover (f c) (f B) (f A))) := by
    rw [← he]
    exact matchingDoubleCover_isDomain_split q q⁻¹ _ _ hqr (mul_inv_cancel₀ hq)
      (he.symm ▸ (map_ne_zero_iff f hf).mpr htr) ((map_ne_zero_iff f hf).mpr hB)
      ((map_ne_zero_iff f hf).mpr hA)
  exact (matchingDoubleCoverMap_injective f hf c B A).isDomain _

end ExoticS4.Handles.MatchedArcs

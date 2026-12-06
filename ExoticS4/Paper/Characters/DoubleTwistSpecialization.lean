module

public import ExoticS4.Paper.Characters.DoubleTwistGenericRepresentation
public import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# The branch through the abelian point

To vary the prime in Section 3.2, the paper takes the branch through `s = t = 2`.
The quadratic for `t` has simple root `2` at this fiber. Hensel lifting along
`s = 2 + X` gives a formal family whose squared meridian trace specializes to
`4 − 1/(2n)`. The longitude parameter specializes to zero for every power.
-/

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace ExoticS4.Characters.DoubleTwist

variable {k : Type*} [Field k]

/-- The preferred longitude trace as a polynomial function on the trace curve. -/
noncomputable def longitudeCoordinate {R : Type*} [CommRing R] (n : ℤ) (s t : R) : R :=
  2 + (Chebyshev.S R (n - 1)).eval s ^ 2 * (s - 2) * (s - 2 + 4 * t ^ 2 - t ^ 4)

/-- The `k⟦X⟧`-family used in the varying-prime argument for twist exponent `n` and
longitude power `m`. Its three coordinates are the product trace, the meridian trace
and the longitude parameter (3.5). -/
structure SpecializationBranch (k : Type*) [Field k] (n m : ℤ) where
  /-- Trace of the product of the first meridian with the inverse second meridian. -/
  t : k⟦X⟧
  /-- Common meridian trace along the branch. -/
  c : k⟦X⟧
  /-- Longitude parameter (3.5) for the chosen power. -/
  h : k⟦X⟧
  t_zero : PowerSeries.constantCoeff t = 2
  c_zero_sq : (PowerSeries.constantCoeff c) ^ 2 = 4 - 1 / (2 * (n : k))
  h_zero : PowerSeries.constantCoeff h = 0
  trace_eq : 2 + PowerSeries.X = 2 + t ^ 2 * ((t - 2) * (t + 2 - c ^ 2))
  relator_eq : (Chebyshev.S k⟦X⟧ (n - 2)).eval (2 + PowerSeries.X) =
    (Chebyshev.S k⟦X⟧ (n - 1)).eval (2 + PowerSeries.X) * (1 - t * (t - 1) * (t + 2 - c ^ 2))
  longitude_eq : h * (c ^ 2 - 4) =
    (Chebyshev.C k⟦X⟧ m).eval (longitudeCoordinate n (2 + PowerSeries.X) t) ^ 2 - 4

private theorem map_evalS {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (n : ℤ) (s : R) :
    f ((Chebyshev.S R n).eval s) = (Chebyshev.S T n).eval (f s) := by
  rw [← eval_map_apply, Chebyshev.map_S]

private theorem map_evalC {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (n : ℤ) (s : R) :
    f ((Chebyshev.C R n).eval s) = (Chebyshev.C T n).eval (f s) := by
  rw [← eval_map_apply, Chebyshev.map_C]

/-- The simple branch with `t(0) = 2` exists for both signs of every nonzero twist. -/
theorem exists_specializationBranch [CharZero k] [IsAlgClosed k] {n : ℤ} (hn : n ≠ 0) (m : ℤ) :
    Nonempty (SpecializationBranch k n m) := by
  let s : k⟦X⟧ := 2 + PowerSeries.X
  let U := (Chebyshev.S k⟦X⟧ (n - 1)).eval s
  let V := (Chebyshev.S k⟦X⟧ (n - 2)).eval s
  let A := (s - 2) * U
  let B := U - V
  let cc := PowerSeries.constantCoeff (R := k)
  have hs : cc s = 2 := by simp [cc, s, map_ofNat]
  have hU : cc U = n := by
    dsimp only [U]
    rw [map_evalS, hs, Chebyshev.S_eval_two]
    push_cast
    ring
  have hV : cc V = (n : k) - 1 := by
    dsimp only [V]
    rw [map_evalS, hs, Chebyshev.S_eval_two]
    push_cast
    ring
  have hA : cc A = 0 := by simp [A, hs, map_ofNat]
  have hB : cc B = 1 := by dsimp only [B]; rw [map_sub, hU, hV]; ring
  let Q : k⟦X⟧[X] := Polynomial.C B * X ^ 2 - Polynomial.C (A + 2 * B) * X + Polynomial.C A
  have hQ : Q.map cc = X ^ 2 - 2 * X := by
    simp [Q, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      hA, hB, map_ofNat]
  obtain ⟨t, ⟨htQ, ht⟩, _⟩ := Q.existsUnique_isRoot_constantCoeff_eq (a := (2 : k))
    (by change (Q.map cc).eval 2 = 0; rw [hQ]; norm_num)
    (by change IsUnit ((Q.map cc).derivative.eval 2); rw [hQ]; norm_num)
  change cc t = 2 at ht
  have hquad : B * t ^ 2 - (A + 2 * B) * t + A = 0 := by
    simpa only [IsRoot, Q, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] using htQ
  have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
  let D := U * t * (t - 1)
  have hD : cc D = 2 * n := by simp only [D, map_mul, map_sub, map_one, hU, ht]; ring
  have hDin : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel _ (hD ▸ mul_ne_zero (by norm_num) hn')
  let c2 := t + 2 - B * D⁻¹
  have hregular : (t + 2 - c2) * D = B := by
    dsimp only [c2]
    linear_combination B * hDin
  have hc2 : cc c2 = 4 - 1 / (2 * (n : k)) := by
    simp only [c2, map_sub, map_add, map_mul, map_ofNat, hB, ht, one_mul, one_div]
    rw [show cc D⁻¹ = (cc D)⁻¹ from PowerSeries.constantCoeff_inv _, hD]
    ring
  have hc20 : cc c2 ≠ 0 := by
    rw [hc2]
    intro h
    have h' : (8 : k) * n = 1 := by field_simp [hn'] at h; linear_combination h
    have : 8 * n = 1 := by exact_mod_cast h'
    omega
  obtain ⟨c, hc⟩ := PowerSeries.exists_pow_eq_of_isUnit (n := 2) (by norm_num)
    (PowerSeries.isUnit_iff_constantCoeff.mpr hc20.isUnit)
  have h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)) := by
    have hu0 : U ≠ 0 := fun h ↦ hn' (hU.symm.trans (h ▸ map_zero cc))
    have ht1 : t - 1 ≠ 0 := by
      intro he
      have h := congrArg cc he
      norm_num [ht] at h
    apply mul_left_cancel₀ (mul_ne_zero hu0 ht1)
    linear_combination (norm := (simp only [A, D]; ring)) -hquad - t * (t - 2) * hregular
  have h33 : V = U * (1 - t * (t - 1) * (t + 2 - c2)) := by
    linear_combination (norm := (simp only [D, B]; ring)) hregular
  let l := longitudeCoordinate n s t
  have hl : cc l = 2 := by simp [l, longitudeCoordinate, hs, map_ofNat]
  let H := ((Chebyshev.C k⟦X⟧ m).eval l ^ 2 - 4) * (c2 - 4)⁻¹
  have hc24 : cc (c2 - 4) ≠ 0 := by rw [map_sub, map_ofNat, hc2]; simp [hn']
  have hH : cc H = 0 := by
    simp only [H, map_mul, map_sub, map_pow, map_evalC, hl, Chebyshev.C_eval_two, map_ofNat]
    norm_num
  refine ⟨⟨t, c, H, ht, ?_, hH, hc ▸ h32, hc ▸ h33, ?_⟩⟩
  · rw [← map_pow cc, hc, hc2]
  · rw [hc]
    change (_ * (c2 - 4)⁻¹) * (c2 - 4) = _
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hc24, mul_one]

/-- The word-trace parameter of the formal specialization branch is transcendental. -/
theorem transcendental_seriesParameter :
    Transcendental k (2 + PowerSeries.X : k⟦X⟧) := by
  let ι := Polynomial.coeToPowerSeries.algHom k (R := k)
  have hι : Function.Injective ι := by
    intro p q h
    apply Polynomial.coe_injective k
    simpa [ι, Polynomial.coeToPowerSeries.algHom_apply] using h
  have hx : Transcendental k (ι X) :=
    (TauCeti.transcendental_algHom_iff ι hι).mpr (Polynomial.transcendental_X k)
  have h := hx.aeval (X + Polynomial.C 2 : k[X]) (by simp) (by simp)
  simpa [ι, Polynomial.coeToPowerSeries.algHom_apply, map_ofNat, add_comm] using h

/-- A trace with square different from four has a nonzero meridian eigenvalue
whose square differs from one. -/
theorem exists_eigenvalue_of_trace {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {c : K} (hc : c ^ 2 ≠ 4) : ∃ q : K, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q + q⁻¹ = c := by
  obtain ⟨q, hq, hq1, h⟩ := exists_trace_parameter hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · exact ⟨q, hq, hq1, he⟩
  · exact ⟨-q, neg_ne_zero.mpr hq, by simpa using hq1, by simp [← neg_add, he]⟩

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- The generic fiber of the lifted formal branch is an actual irreducible
double-twist representation with the chosen meridian sign and longitude parameter. -/
theorem SpecializationBranch.realize [CharZero k] [IsAlgClosed k]
    {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    {n m : ℤ} (b : SpecializationBranch k n m) (hn : 5 ≤ n.natAbs) (hm : m ≠ 0)
    (φ : k⟦X⟧ →ₐ[k] K) (hφ : Function.Injective φ) :
    ∃ u v : SL₂ K, SL2.tr u = φ b.c ∧ SL2.tr v = φ b.c ∧
      SL2.tr (w u v) = φ (2 + PowerSeries.X) ∧ w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧
      SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
      (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (SL2.tr u ^ 2 - 4) = φ b.h ∧
      φ b.h ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let s := φ (2 + PowerSeries.X)
  let t := φ b.t
  let c := φ b.c
  have hs : Transcendental k s :=
    (TauCeti.transcendental_algHom_iff φ hφ).mpr transcendental_seriesParameter
  have h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c ^ 2)) := by
    simpa only [s, t, c, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg φ b.trace_eq
  have hS (j : ℤ) : φ ((Chebyshev.S k⟦X⟧ j).eval (2 + PowerSeries.X)) =
      (Chebyshev.S K j).eval s := map_evalS φ.toRingHom _ _
  have h33 : (Chebyshev.S K (n - 2)).eval s = (Chebyshev.S K (n - 1)).eval s *
      (1 - t * (t - 1) * (t + 2 - c ^ 2)) := by
    simpa only [t, c, hS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using
      congrArg φ b.relator_eq
  have hs2 : s ≠ 2 := by
    rintro he
    apply hs
    rw [he]
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := K) (2 : k))
  have hd : (t - 2) * (t + 2 - c ^ 2) ≠ 0 := by intro h; apply hs2; simpa [h] using h32
  have hct := transcendental_meridianTraceSq hn hs h32 h33 hd
  have hc : c ^ 2 ≠ 4 := by
    intro he
    apply hct
    rw [he]
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := K) (4 : k))
  obtain ⟨q, hq, hq1, hqc⟩ := exists_eigenvalue_of_trace hc
  obtain ⟨u, v, _, hu, hv, ht, hw, hrel⟩ := exists_representation (n := n) (s := s) (t := t)
    hq hq1 (by rwa [hqc]) (by rwa [hqc])
  rw [hqc] at hu hv
  have huv := hu.trans hv.symm
  have hl : SL2.tr (w v u ^ n * w u v ^ n) = φ (longitudeCoordinate n (2 + PowerSeries.X) b.t) := by
    rw [longitude_trace u v huv n, hw, ht]
    simp only [longitudeCoordinate, map_add, map_sub, map_mul, map_pow, hS, map_ofNat, s, t]
  have hlm : SL2.tr ((w v u ^ n * w u v ^ n) ^ m) =
      φ ((Chebyshev.C k⟦X⟧ m).eval (longitudeCoordinate n (2 + PowerSeries.X) b.t)) := by
    rw [tr_zpow_eq_chebyshevC, hl]
    exact (map_evalC φ.toRingHom _ _).symm
  have hH : (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (SL2.tr u ^ 2 - 4) = φ b.h := by
    rw [hu, div_eq_iff (sub_ne_zero.mpr hc)]
    rw [hlm]
    simpa only [c, map_mul, map_sub, map_pow, map_ofNat] using (congrArg φ b.longitude_eq).symm
  refine ⟨u, v, hu, hv, hw, hrel, ?_, hH,
    hH ▸ (generic_longitude_parameter_ne_zero hn hm huv hrel (hw ▸ hs)).2⟩
  intro he
  have h := trace_commutator_eq hu hv
  rw [he, sub_self, ht] at h
  exact hd h.symm

end ExoticS4.Characters.DoubleTwist

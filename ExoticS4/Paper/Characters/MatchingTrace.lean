module

public import ExoticS4.Paper.Characters.External
public import ExoticS4.Paper.Characters.Matching
public import ExoticS4.Paper.Characters.RationalSpecialization
public import TauCeti.FieldTheory.RatFunc.Specialization
import all TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Signed traces of a squared-trace family

Equation (3.8) recovers a sign-invariant triple product from four squared traces.
For a family through the pin, the commutators determine the signs in the three
bars (X 1292–1308). The recovered conic coordinates can then be used in the
characteristic-zero rigidity theorem (X 1308–1309).
-/

@[expose] public section

namespace ExoticS4.Characters

open Polynomial TauCeti.RationalSpecialization

namespace RatFunc

variable {L : Type*} [Field L]

theorem eval_ne_zero_of_dvd {s : L} {p q : L[X]} (h : p ∣ q) (hq : q.eval s ≠ 0) :
    p.eval s ≠ 0 := fun hp ↦ hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h hp)

/-- Constants as functions regular at the pin. -/
noncomputable def constAt (s : L) : L →+* regularSubring s :=
  RatFunc.C.codRestrict _ (fun a ↦ by simp)

theorem specialize_constAt (s a : L) : regularEval s (constAt s a) = a := by
  exact RatFunc.eval_C (RingHom.id L) s

theorem coe_ne_zero_of_specialize {s : L} {f : regularSubring s} (h : regularEval s f ≠ 0) :
    (f : RatFunc L) ≠ 0 := fun e ↦ h (by simp [regularEval_apply, e])

/-- A regular function with nonzero value at the pin is a unit in its local ring (X 1299–1304). -/
noncomputable def unitAt {s : L} (f : regularSubring s) (hf : regularEval s f ≠ 0) :
    (regularSubring s)ˣ where
  val := f
  inv := ⟨(f : RatFunc L)⁻¹, mem_regularSubring_iff.mpr <|
    eval_ne_zero_of_dvd (RatFunc.denom_inv_dvd _) (fun h ↦
      hf (by simp [regularEval_apply, RatFunc.eval, h]))⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_specialize hf))
  inv_val := Subtype.ext (inv_mul_cancel₀ (coe_ne_zero_of_specialize hf))

end RatFunc

/-- Squared traces on the four words used in (3.8), X 1275–1277. -/
structure PairTraceSquares (R : Type*) where
  /-- The square of the first generator trace. -/
  left : R
  /-- The square of the second generator trace. -/
  right : R
  /-- The square of the product trace. -/
  product : R
  /-- The square of the trace of the first generator times the inverse of the second. -/
  quotient : R

namespace PairTraceSquares

open SL2

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply a coefficient map to all four squared traces. -/
def map (f : R →+* S) (p : PairTraceSquares R) : PairTraceSquares S :=
  ⟨f p.left, f p.right, f p.product, f p.quotient⟩

/-- The four squared traces from a pair of determinant-one matrices. -/
def ofPair (a b : Matrix.SpecialLinearGroup (Fin 2) R) : PairTraceSquares R :=
  ⟨tr a ^ 2, tr b ^ 2, tr (a * b) ^ 2, tr (a * b⁻¹) ^ 2⟩

/-- Twice the product of the three signed traces, by (3.8) at X 1277. -/
def twiceMixed (p : PairTraceSquares R) : R := p.left * p.right + p.product - p.quotient

@[simp] theorem twiceMixed_map (f : R →+* S) (p : PairTraceSquares R) :
    (p.map f).twiceMixed = f p.twiceMixed := by simp [map, twiceMixed]

/-- The square of `tr (ab⁻¹)` is determined by the three signed traces (X 1276). -/
def ofTraces (a b d : R) : PairTraceSquares R := ⟨a ^ 2, b ^ 2, d ^ 2, (a * b - d) ^ 2⟩

theorem ofPair_eq_ofTraces (a b : Matrix.SpecialLinearGroup (Fin 2) R) :
    ofPair a b = ofTraces (tr a) (tr b) (tr (a * b)) := by
  simp only [ofPair, ofTraces, tr_mul_inv]

/-- The triple product recovered by dividing (3.8) by two. -/
def mixed (half : R) (p : PairTraceSquares R) : R := half * p.twiceMixed

@[simp] theorem mixed_map (f : R →+* S) (half : R) (p : PairTraceSquares R) :
    (p.map f).mixed (f half) = f (p.mixed half) := by simp [mixed]

theorem mixed_ofTraces (half a b d : R) (h : half * 2 = 1) :
    (ofTraces a b d).mixed half = a * b * d := by
  simp only [mixed, twiceMixed, ofTraces]
  linear_combination (a * b * d) * h

/-- The external trace reconstructed at X 1292–1297. For bar 45 take `h = 1`. -/
def externalTrace (half h : R) (p : PairTraceSquares R) : R :=
  2 + h * (p.left + p.right + p.product - p.mixed half - 4)

@[simp] theorem externalTrace_map (f : R →+* S) (half h : R) (p : PairTraceSquares R) :
    (p.map f).externalTrace (f half) (f h) = f (p.externalTrace half h) := by
  simp only [externalTrace, map_add, map_mul, map_sub, map_ofNat, mixed_map]
  rfl

theorem externalTrace_ofTraces (half h a b d : R) (hhalf : half * 2 = 1) :
    (ofTraces a b d).externalTrace half h =
      2 + h * (a ^ 2 + b ^ 2 + d ^ 2 - a * b * d - 4) := by
  simp only [externalTrace, mixed_ofTraces half a b d hhalf]
  rfl

end PairTraceSquares

section Recover

open PairTraceSquares

variable {L : Type*} [Field L] [CharZero L] {s : L}

local notation "A" => regularSubring s
local notation "ev" => regularEval s
local notation "κ" => RatFunc.constAt s

omit [CharZero L] in
theorem recover_factor {m a b : A} (hb : ev b ≠ 0) (hm : m ^ 2 = a * b ^ 2) :
    ∃ f : A, f * b = m ∧ f ^ 2 = a := by
  let u := RatFunc.unitAt b hb
  let f : A := m * ↑u⁻¹
  have hf : f * b = m := by
    change m * (↑u⁻¹ : A) * (u : A) = m
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hb₀ : b ≠ 0 := fun e ↦ hb (by rw [e, map_zero])
  refine ⟨f, hf, mul_right_cancel₀ (pow_ne_zero 2 hb₀) ?_⟩
  rw [← mul_pow, hf, hm]

theorem eq_of_sq_eq_of_specialize {a b : A} (h : a ^ 2 = b ^ 2)
    (he : ev a = ev b) (hb : ev b ≠ 0) : a = b := by
  have hf : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · exfalso
    apply mul_ne_zero (show (2 : L) ≠ 0 by norm_num) hb
    have he₂ := congrArg ev h₂
    simp only [map_add, map_zero, he] at he₂
    exact (two_mul _).trans he₂

/-- Recover the signed matching coordinates on the original parameter curve (X 1292–1308).
The four squares on each pair satisfy (3.8), the peripheral data are fixed, and the three
external traces match the self squares. The pin values fix the sign of the first triple
product and ensure the two divisions in the recovery are regular there. -/
theorem exists_signed_matching (p : Fin 3 → PairTraceSquares A)
    {c h C H' x₀ y₀ X₀ Y₀ d₀ : L}
    (hp₀ : (p 0).map ev = ofTraces x₀ y₀ c)
    (hp₁ : (p 1).map ev = ofTraces X₀ Y₀ C)
    (hp₂ : (p 2).map ev = ofTraces X₀ x₀ d₀)
    (hpin₀ : x₀ = 2 + h * (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - x₀ * y₀ * c - 4))
    (hpin₁ : y₀ = 2 + H' * (X₀ ^ 2 + Y₀ ^ 2 + C ^ 2 - X₀ * Y₀ * C - 4))
    (hpin₂ : Y₀ = X₀ ^ 2 + x₀ ^ 2 + d₀ ^ 2 - X₀ * x₀ * d₀ - 2)
    (hnonzero : x₀ ≠ 0 ∧ y₀ ≠ 0 ∧ X₀ ≠ 0 ∧ Y₀ ≠ 0 ∧ c ≠ 0 ∧ C ≠ 0)
    (hc : (p 0).product = κ c ^ 2) (hC : (p 1).product = κ C ^ 2)
    (hm : ∀ i, ((p i).mixed (κ (2⁻¹))) ^ 2 = (p i).left * (p i).right * (p i).product)
    (hx : ((p 0).externalTrace (κ (2⁻¹)) (κ h)) ^ 2 = (p 0).left ∧ (p 0).left = (p 2).right)
    (hy : ((p 1).externalTrace (κ (2⁻¹)) (κ H')) ^ 2 = (p 0).right)
    (hY : ((p 2).externalTrace (κ (2⁻¹)) 1) ^ 2 = (p 1).right)
    (hX : (p 1).left = (p 2).left) :
    ∃ x y X Y d : A,
      IsMatched (κ c) (κ h) (κ C) (κ H') x y X Y (2 * d - X * x) ∧
      (ev x = x₀ ∧ ev y = y₀ ∧ ev X = X₀ ∧ ev Y = Y₀ ∧ ev d = d₀) ∧
      (x ^ 2 = (p 0).left ∧ y ^ 2 = (p 0).right ∧ X ^ 2 = (p 1).left ∧
        Y ^ 2 = (p 1).right ∧ d ^ 2 = (p 2).product) := by
  let half := κ (2⁻¹)
  let x := (p 0).externalTrace half (κ h)
  let y := (p 1).externalTrace half (κ H')
  let Y := (p 2).externalTrace half 1
  let m (i : Fin 3) := (p i).mixed half
  have half_spec : ev half = (2 : L)⁻¹ := RatFunc.specialize_constAt _ _
  have half_mul : (2 : L)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  have ex : ev x = x₀ := by
    rw [show x = _ from rfl, ← externalTrace_map, hp₀, half_spec, RatFunc.specialize_constAt,
      externalTrace_ofTraces _ _ _ _ _ half_mul, ← hpin₀]
  have ey : ev y = y₀ := by
    rw [show y = _ from rfl, ← externalTrace_map, hp₁, half_spec, RatFunc.specialize_constAt,
      externalTrace_ofTraces _ _ _ _ _ half_mul, ← hpin₁]
  have eY : ev Y = Y₀ := by
    rw [show Y = _ from rfl, ← externalTrace_map, hp₂, half_spec, map_one,
      externalTrace_ofTraces _ _ _ _ _ half_mul]
    linear_combination -hpin₂
  have em₀ : ev (m 0) = x₀ * y₀ * c := by
    rw [show m 0 = _ from rfl, ← mixed_map, hp₀, half_spec, mixed_ofTraces _ _ _ _ half_mul]
  have em₁ : ev (m 1) = X₀ * Y₀ * C := by
    rw [show m 1 = _ from rfl, ← mixed_map, hp₁, half_spec, mixed_ofTraces _ _ _ _ half_mul]
  have em₂ : ev (m 2) = X₀ * x₀ * d₀ := by
    rw [show m 2 = _ from rfl, ← mixed_map, hp₂, half_spec, mixed_ofTraces _ _ _ _ half_mul]
  obtain ⟨nx, ny, nX, nY, nc, nC⟩ := hnonzero
  have eC : ev (Y * κ C) = Y₀ * C := by rw [map_mul, eY, RatFunc.specialize_constAt]
  have hm₁ : m 1 ^ 2 = (p 1).left * (Y * κ C) ^ 2 := by
    rw [mul_pow, hY, ← hC, ← mul_assoc]
    exact hm 1
  obtain ⟨X, hXm, hXs⟩ := recover_factor (eC ▸ mul_ne_zero nY nC) hm₁
  have eX : ev X = X₀ := by
    apply mul_right_cancel₀ (mul_ne_zero nY nC)
    simpa only [map_mul, eC, em₁, mul_assoc] using congrArg ev hXm
  have eProd : ev (X * x) = X₀ * x₀ := by rw [map_mul, eX, ex]
  have hm₂ : m 2 ^ 2 = (p 2).product * (X * x) ^ 2 := by
    rw [mul_pow, hXs, hX, hx.1.trans hx.2, ← mul_assoc, mul_comm (p 2).product]
    exact (hm 2).trans (by ring)
  obtain ⟨d, hdm, hds⟩ := recover_factor (eProd ▸ mul_ne_zero nX nx) hm₂
  have ed : ev d = d₀ := by
    apply mul_right_cancel₀ (mul_ne_zero nX nx)
    simpa only [map_mul, eX, ex, em₂, mul_comm, mul_left_comm, mul_assoc] using congrArg ev hdm
  have hm₀ : m 0 = x * y * κ c := by
    refine eq_of_sq_eq_of_specialize ?_ ?_ ?_
    · rw [mul_pow, mul_pow, show x ^ 2 = _ from hx.1, show y ^ 2 = _ from hy, ← hc]
      exact hm 0
    · rw [em₀, map_mul, map_mul, ex, ey, RatFunc.specialize_constAt]
    · rw [map_mul, map_mul, ex, ey, RatFunc.specialize_constAt]
      exact mul_ne_zero (mul_ne_zero nx ny) nc
  refine ⟨x, y, X, Y, d, ⟨?_, ?_, ?_⟩, ⟨ex, ey, eX, eY, ed⟩, hx.1, hy, hXs, hY, hds⟩
  · have e : x = 2 + κ h * ((p 0).left + (p 0).right + (p 0).product - m 0 - 4) := rfl
    rw [← show x ^ 2 = _ from hx.1, ← show y ^ 2 = _ from hy, hc, hm₀] at e
    linear_combination e
  · have e : y = 2 + κ H' * ((p 1).left + (p 1).right + (p 1).product - m 1 - 4) := rfl
    rw [← hXs, ← show Y ^ 2 = _ from hY, hC, ← hXm] at e
    linear_combination e
  · have e : Y = 2 + 1 * ((p 2).left + (p 2).right + (p 2).product - m 2 - 4) := rfl
    rw [← hX, ← hXs, ← hx.2, ← show x ^ 2 = _ from hx.1, ← hds, ← hdm] at e
    linear_combination -4 * e

end Recover


open Certificate Matrix

section ConicChart

variable {K : Type*} [Field K]

theorem M_det_unit {q : K} (hq : q ≠ 0) (hq₁ : q ^ 2 ≠ 1) : IsUnit (M q).det := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  apply hq₁
  have hd : q - q⁻¹ = 0 := by simpa [M, Matrix.det_fin_two, sub_eq_add_neg, add_comm] using he
  field_simp at hd
  linear_combination hd

theorem M_inv_mulVec_cancel {q : K} (hq : q ≠ 0) (hq₁ : q ^ 2 ≠ 1) (v : Fin 2 → K) :
    (M q)⁻¹ *ᵥ (M q *ᵥ v) = v := by rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (M_det_unit hq hq₁), Matrix.one_mulVec]

/-- A matched point lies in the two multiplicative charts of X 1171–1184 whenever its
multiplicative coordinates are nonzero. -/
theorem IsMatched.eq_conic_chart {q Q h H' x y X Y Z T U : K}
    (hm : IsMatched (Certificate.tr q) h (Certificate.tr Q) H' x y X Y Z)
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hq₁ : q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hQ₁ : Q ^ 2 ≠ 1)
    (hh : h ≠ 0) (hH : H' ≠ 0) (hT : T ≠ 0) (hU : U ≠ 0)
    (eT : T = x - x₀ q h - q * (y - y₀ q h)) (eU : U = X - Q * Y) :
    x = Certificate.x q h T ∧ y = Certificate.y q h T ∧
    X = Certificate.X q Q h H' T U ∧ Y = Certificate.Y q Q h H' T U := by
  obtain ⟨hr₁, hr₂, hr₃⟩ := certificate_constants h2 hq hq₁ hh
  have eb := conic_factor x y q q⁻¹ h (x₀ q h) (y₀ q h) (b q h)
    (mul_inv_cancel₀ hq) hr₁ hr₂ hr₃
  rw [← eT, ← Certificate.tr, ← hm.first, sub_self, mul_zero] at eb
  have eb' := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left (mul_ne_zero h2 hh))
  have e₁ : x - x₀ q h - q⁻¹ * (y - y₀ q h) = b q h / T :=
    (eq_div_iff hT).mpr (by rw [mul_comm]; exact eb')
  have ev₁ : M q *ᵥ ![x - x₀ q h, y - y₀ q h] = ![T, b q h / T] := by
    ext i
    fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg, e₁, ← eT]
  have evec := (congrArg ((M q)⁻¹ *ᵥ ·) ev₁).symm.trans (M_inv_mulVec_cancel hq hq₁ _)
  have ex : x = Certificate.x q h T := by
    have e := congrFun evec 0
    change ((M q)⁻¹ *ᵥ ![T, b q h / T]) 0 = x - x₀ q h at e
    simp only [Certificate.x, xy, Pi.add_apply, Matrix.cons_val_zero, e]
    ring
  have ey : y = Certificate.y q h T := by
    have e := congrFun evec 1
    change ((M q)⁻¹ *ᵥ ![T, b q h / T]) 1 = y - y₀ q h at e
    simp only [Certificate.y, xy, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, e]
    ring
  have e₂ : X - Q⁻¹ * Y = B q Q h H' T / U := by
    apply (eq_div_iff hU).mpr
    rw [mul_comm, eU, second_conic_factor X Y Q Q⁻¹ (mul_inv_cancel₀ hQ), B, ← ey,
      (div_eq_iff hH).mpr (hm.second.trans (mul_comm _ _)), Certificate.tr]
    ring
  have ev₂ : M Q *ᵥ ![X, Y] = ![U, B q Q h H' T / U] := by
    ext i
    fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg, e₂, ← eU]
  have evec' := (congrArg ((M Q)⁻¹ *ᵥ ·) ev₂).symm.trans (M_inv_mulVec_cancel hQ hQ₁ _)
  exact ⟨ex, ey, (congrFun evec' 0).symm, (congrFun evec' 1).symm⟩

end ConicChart


open Certificate TauCeti.RationalSpecialization

/-- The signed matching family through a pin generic over the fixed knot field is constant
(X 1308–1309). The degree-36 theorem applies to the rational functions on the original line. -/
theorem IsMatched.constant_of_generic_pin {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] {s : L} {q Q h H' : k} (hq : q ≠ 0) (hq₁ : q ^ 2 ≠ 1)
    (hQ : Q ≠ 0) (hQ₁ : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0)
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36)
    {x y X Y d : regularSubring s}
    (hm : let c := (RatFunc.constAt s).comp (algebraMap k L)
      IsMatched (c (Certificate.tr q)) (c h) (c (Certificate.tr Q)) (c H') x y X Y (2 * d - X * x))
    (hi : let e := regularEval s
      AlgebraicIndependent k ![e x - algebraMap k L (x₀ q h) -
        algebraMap k L q * (e y - algebraMap k L (y₀ q h)), e X - algebraMap k L Q * e Y]) :
    ∃ a b c d' e : L, (x : RatFunc L) = RatFunc.C a ∧ (y : RatFunc L) = RatFunc.C b ∧
      (X : RatFunc L) = RatFunc.C c ∧ (Y : RatFunc L) = RatFunc.C d' ∧
      (d : RatFunc L) = RatFunc.C e := by
  let _ : CharZero L := Algebra.charZero_of_charZero k L
  let f := algebraMap k L
  let ι := RatFunc.C.comp f
  let κ := (RatFunc.constAt s).comp f
  let e := regularEval s
  let T := x - κ (x₀ q h) - κ q * (y - κ (y₀ q h))
  let U := X - κ Q * Y
  have eT : e T = e x - f (x₀ q h) - f q * (e y - f (y₀ q h)) := by
    simp only [T, κ, e, map_sub, map_mul, RingHom.comp_apply, RatFunc.specialize_constAt]
  have eU : e U = e X - f Q * e Y := by
    simp only [U, κ, e, map_sub, map_mul, RingHom.comp_apply, RatFunc.specialize_constAt]
  have hei : AlgebraicIndependent k ![e T, e U] := by simpa only [eT, eU] using hi
  have hT : (T : RatFunc L) ≠ 0 := RatFunc.coe_ne_zero_of_specialize (fun h ↦
    hei.transcendental 0 (show IsAlgebraic k (e T) from h.symm ▸ isAlgebraic_zero))
  have hU : (U : RatFunc L) ≠ 0 := RatFunc.coe_ne_zero_of_specialize (fun h ↦
    hei.transcendental 1 (show IsAlgebraic k (e U) from h.symm ▸ isAlgebraic_zero))
  have htud : ∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
      MvPolynomial.eval₂ ι ![(T : RatFunc L), (U : RatFunc L)] P ≠ 0 := by
    intro P hP
    apply eval₂_ratFunc_ne_zero_of_specialize s _ ?_ ?_ hP
    · intro i
      fin_cases i
      · exact mem_regularSubring_iff.mp T.property
      · exact mem_regularSubring_iff.mp U.property
    · have heq : (fun i : Fin 2 ↦ RatFunc.eval (RingHom.id L) s (![↑T, ↑U] i)) = ![e T, e U] := by
        funext i
        fin_cases i <;> rfl
      rwa [heq]
  have hqF : ι q ≠ 0 := (map_ne_zero ι).mpr hq
  have hQF : ι Q ≠ 0 := (map_ne_zero ι).mpr hQ
  have hqF₁ : ι q ^ 2 ≠ 1 := by simpa only [map_pow, map_one] using ι.injective.ne hq₁
  have hQF₁ : ι Q ^ 2 ≠ 1 := by simpa only [map_pow, map_one] using ι.injective.ne hQ₁
  have hqL : f q ≠ 0 := (map_ne_zero f).mpr hq
  have hQL : f Q ≠ 0 := (map_ne_zero f).mpr hQ
  have hqL₁ : f q ^ 2 ≠ 1 := by simpa only [map_pow, map_one] using f.injective.ne hq₁
  have hQL₁ : f Q ^ 2 ≠ 1 := by simpa only [map_pow, map_one] using f.injective.ne hQ₁
  let Z : RatFunc L := 2 * (d : RatFunc L) - (X : RatFunc L) * (x : RatFunc L)
  let j := (regularSubring s).subtype
  have htr (q : k) : ι (Certificate.tr q) = Certificate.tr (ι q) := by simp [Certificate.tr]
  have hmF : IsMatched (Certificate.tr (ι q)) (ι h) (Certificate.tr (ι Q)) (ι H')
      (x : RatFunc L) (y : RatFunc L) (X : RatFunc L) (Y : RatFunc L) Z := by
    change IsMatched (κ (Certificate.tr q)) (κ h) (κ (Certificate.tr Q)) (κ H') x y X Y
      (2 * d - X * x) at hm
    have coe (z : k) : j (κ z) = ι z := rfl
    have coe' (r : regularSubring s) : j r = (r : RatFunc L) := rfl
    refine ⟨?_, ?_, ?_⟩
    · have he := congrArg j hm.first
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at he
      simpa only [coe, htr, coe'] using he
    · have he := congrArg j hm.second
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at he
      simpa only [coe, htr, coe'] using he
    · have he := congrArg j hm.third
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at he
      simpa only [Z, coe'] using he
  have h2F : (2 : RatFunc L) ≠ 0 := by norm_num
  have eTF : (T : RatFunc L) = (x : RatFunc L) - x₀ (ι q) (ι h) -
      ι q * ((y : RatFunc L) - y₀ (ι q) (ι h)) := by
    change (x : RatFunc L) - ι (x₀ q h) - ι q * ((y : RatFunc L) - ι (y₀ q h)) = _
    simp only [x₀, y₀, Certificate.tr, map_div₀, map_mul, map_sub, map_ofNat, map_pow, map_add,
      map_inv₀]
  obtain ⟨ex, ey, eX, eY⟩ := hmF.eq_conic_chart h2F hqF hqF₁ hQF hQF₁
    ((map_ne_zero ι).mpr hh) ((map_ne_zero ι).mpr hH) hT hU eTF (rfl : (U : RatFunc L) = _)
  have hf : IsMatched (Certificate.tr (ι q)) (ι h) (Certificate.tr (ι Q)) (ι H')
      (Certificate.x (ι q) (ι h) T) (Certificate.y (ι q) (ι h) T)
      (Certificate.X (ι q) (ι Q) (ι h) (ι H') T U)
      (Certificate.Y (ι q) (ι Q) (ι h) (ι H') T U) Z := ex ▸ ey ▸ eX ▸ eY ▸ hmF
  obtain ⟨t, u, z, et, eu, ez⟩ := External.matchingSurface_not_uniruled hdeg htud
    ((isMatched_param_iff h2F hqF hqF₁ hQF hQF₁ ((map_ne_zero ι).mpr hh)
      ((map_ne_zero ι).mpr hH) hT hU).mp hf)
  let a := Certificate.x (f q) (f h) t
  let b' := Certificate.y (f q) (f h) t
  let c := Certificate.X (f q) (f Q) (f h) (f H') t u
  let d' := Certificate.Y (f q) (f Q) (f h) (f H') t u
  have mapx : (x : RatFunc L) = RatFunc.C a := by
    rw [ex, et, x_eq hqF hqF₁]
    simp only [a, x_eq hqL hqL₁, ι, RingHom.comp_apply, b, x₀, y₀,
      Certificate.tr, map_div₀, map_mul, map_sub, map_ofNat, map_pow, map_add, map_inv₀, map_one]
  have mapy : (y : RatFunc L) = RatFunc.C b' := by
    rw [ey, et, y_eq hqF hqF₁]
    simp only [b', y_eq hqL hqL₁, ι, RingHom.comp_apply, b, x₀, y₀,
      Certificate.tr, map_div₀, map_mul, map_sub, map_ofNat, map_pow, map_add, map_inv₀, map_one]
  have mapB : B (ι q) (ι Q) (ι h) (ι H') T = RatFunc.C (B (f q) (f Q) (f h) (f H') t) := by
    rw [B, ← ey, mapy]
    simp only [B, b', ι, RingHom.comp_apply, Certificate.tr, map_div₀, map_sub,
      map_ofNat, map_pow, map_add, map_inv₀]
  have mapX : (X : RatFunc L) = RatFunc.C c := by
    rw [eX, X_eq, mapB, eu, α_eq hQF hQF₁, β_eq hQF hQF₁]
    simp only [c, X_eq, α_eq hQL hQL₁, β_eq hQL hQL₁,
      ι, RingHom.comp_apply, map_div₀, map_mul, map_sub, map_pow, map_add, map_neg, map_one]
  have mapY : (Y : RatFunc L) = RatFunc.C d' := by
    rw [eY, Y_eq, mapB, eu, γ_eq hQF hQF₁, ε_eq hQF hQF₁]
    simp only [d', Y_eq, γ_eq hQL hQL₁, ε_eq hQL hQL₁,
      ι, RingHom.comp_apply, map_div₀, map_mul, map_sub, map_pow, map_add, map_neg, map_one]
  refine ⟨a, b', c, d', (z + c * a) / 2, mapx, mapy, mapX, mapY, ?_⟩
  change 2 * (d : RatFunc L) - (X : RatFunc L) * (x : RatFunc L) = _ at ez
  rw [mapX, mapx] at ez
  simp only [map_div₀, map_add, map_mul, map_ofNat]
  apply (eq_div_iff h2F).mpr
  linear_combination ez

end ExoticS4.Characters

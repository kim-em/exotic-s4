import ExoticS4.Spikes.ProductBar
import ExoticS4.Spikes.FrickeDescentSelf
import ExoticS4.Paper.Characters.FiniteTrace

/-!
# Rigidity on the affine line holds on the product bars

`ProductBar.not_externalRigid` shows that Proposition 3.2(2) of X (l.1161–1163) fails on the
product bars `S¹ × Σ₁,₁ × I` for families on open subsets of the line. This file proves the
form consumed by the one-colour proof of Theorem 5.A (X l.2206–2207): families on the whole
affine line through representations with very general squared traces are constant
(`externalAffineRigid`, blueprint/spikes/X-product-bar.md, Section 4).

A family regular on the affine line over an algebraically closed field has polynomial
squared traces. The argument treats the three bars in turn.

* Bar `03`. The self circle `a` and the external circle `[a, b]` lie on polygon `0`, so
  `(tr [a, b])² = (tr a)²`. The trace of the commutator and the signed product
  `± tr b · tr ab` are then polynomials (`exists_selfPoint`), giving a polynomial point of
  the surface of `FrickeDescentSelf.lean`. It is constant by
  `SelfPoint.constant_of_veryGeneral`.
* Bar `12`. Its commutator has the squared trace of `b` on bar `03`, now constant, so the
  commutator trace is a constant `c` and the squared traces form a polynomial point of the
  squared Fricke cubic `Σ_c`. It is constant by `FrickeDescent.constant_of_veryGeneral`.
* Bar `45`. The squared traces of `a`, `b` and the commutator are matched to constants, and
  the squared trace of `ab` satisfies a monic quadratic with constant coefficients.

With the squared traces of `a`, `b`, `ab` constant on each bar, every word has constant
trace (`constant_of_generator_squares`).

The hypothesis `AffineGeneric` consists of countably many closed conditions on the squared
traces. That they are satisfied by some representations is not proved here; each condition
is the vanishing of a nonconstant function on an irreducible surface.
-/

noncomputable section

namespace ExoticS4.Spikes.FrickeDescent

/-! ## Extension of the field -/

section Extension

variable {K L : Type*} [Field K] [Field L] (f : K →+* L)

theorem special_map (c η : K) : Special (f c) (f η) ↔ Special c η := by
  have h0 : f η = 0 ↔ η = 0 := map_eq_zero f
  have h4 : f η = 4 ↔ η = 4 := by rw [← map_ofNat f 4, f.injective.eq_iff]
  have hc : f η = 2 + f c ↔ η = 2 + c := by
    rw [← map_ofNat f 2, ← map_add, f.injective.eq_iff]
  simp only [Special, h0, h4, hc]

theorem onSurface_map_iff (c : K) (v : Fin 3 → K) : OnSurface (f c) (f ∘ v) ↔ OnSurface c v := by
  simp only [OnSurface, tripleTrace, Function.comp_apply]
  rw [← map_ofNat f 2, ← map_sum, ← map_prod, ← map_sub, ← map_sub, ← map_pow,
    f.injective.eq_iff]

theorem VeryGeneral.map {c : K} {π : Fin 3 → K} (h : VeryGeneral c π) :
    VeryGeneral (f c) (f ∘ π) := fun w j hs =>
  h w j ((special_map f c _).mp (by
    have e := congrFun (map_moves f c w π) j
    rw [Function.comp_apply] at e
    rwa [e]))

theorem onSurface_three {A : Type*} [CommRing A] (c a b d : A) :
    OnSurface c ![a, b, d] ↔ (a + b + d - 2 - c) ^ 2 = a * b * d := by
  simp [OnSurface, tripleTrace, Fin.sum_univ_three, Fin.prod_univ_three]

namespace SelfPoint

theorem OnSurface.map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) {p : SelfPoint A}
    (h : p.OnSurface) : (p.map g).OnSurface := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simpa only [SelfPoint.map, map_pow, map_mul] using congrArg g h1
  · simpa only [SelfPoint.map, map_pow, map_mul, map_add, map_sub, map_ofNat, map_zero] using
      congrArg g h2

theorem onSurface_map_iff (π : SelfPoint K) : (π.map f).OnSurface ↔ π.OnSurface := by
  simp only [OnSurface, map]
  rw [← map_ofNat f 2, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add,
    ← map_sub, ← map_sub, ← map_sub, f.injective.eq_iff, map_eq_zero]

theorem special_map (π : SelfPoint K) : Special (π.map f) ↔ Special π := by
  have k0 (u : K) : f u = 0 ↔ u = 0 := map_eq_zero f
  have k2 (u : K) : f u = 2 ↔ u = 2 := by rw [← map_ofNat f 2, f.injective.eq_iff]
  have k3 (u : K) : f u = 3 ↔ u = 3 := by rw [← map_ofNat f 3, f.injective.eq_iff]
  have k4 (u : K) : f u = 4 ↔ u = 4 := by rw [← map_ofNat f 4, f.injective.eq_iff]
  have km2 (u : K) : f u = -2 ↔ u = -2 := by
    rw [← map_ofNat f 2, ← map_neg, f.injective.eq_iff]
  have km1 (u : K) : f u = -1 ↔ u = -1 := by rw [← map_one f, ← map_neg, f.injective.eq_iff]
  simp only [Special, map, k0, k2, k3, k4, km2, km1]

theorem VeryGeneral.map {π : SelfPoint K} (h : VeryGeneral π) : VeryGeneral (π.map f) :=
  fun w hs => h w ((special_map f _).mp (by rwa [map_moves]))

end SelfPoint

end Extension

end ExoticS4.Spikes.FrickeDescent

namespace ExoticS4.Spikes.ProductBar

open Polynomial FrickeDescent
open scoped commutatorElement

local notation "F₂" => FreeGroup (Fin 2)
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

section Rational

variable {L : Type*} [Field L]

/-- A rational function with no pole on the affine line over an algebraically closed field
is a polynomial. -/
theorem exists_polynomial_of_regular [IsAlgClosed L] (f : RatFunc L)
    (h : ∀ a, f.denom.eval a ≠ 0) : ∃ p : L[X], f = algebraMap L[X] (RatFunc L) p := by
  have hd : f.denom.natDegree = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f.denom
      (fun e => hne (natDegree_eq_zero_iff_degree_le_zero.mpr e.le))
    exact h a ha
  have h1 : f.denom = 1 := by
    have := eq_C_of_natDegree_eq_zero hd
    have lead := RatFunc.monic_denom f
    rw [this, Monic, leadingCoeff_C] at lead
    rw [this, lead, map_one]
  refine ⟨f.num, ?_⟩
  have := RatFunc.num_div_denom f
  rw [h1, map_one, div_one] at this
  exact this.symm

/-- A rational function whose square is a polynomial is a polynomial. -/
theorem exists_polynomial_of_sq (f : RatFunc L) (p : L[X])
    (h : f ^ 2 = algebraMap L[X] (RatFunc L) p) :
    ∃ q : L[X], f = algebraMap L[X] (RatFunc L) q := by
  have hi : IsIntegral L[X] f := ⟨X ^ 2 - C p, by monicity!, by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, h, sub_self]⟩
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨q, hq.symm⟩

/-- Squared-trace coordinates of bar `03` at the generic point of a family. If the squared
traces of `a`, `b`, `ab` are polynomials and the commutator has the squared trace of `a`,
then the trace of the commutator and the signed product `W` are polynomials. -/
theorem exists_selfPoint [IsAlgClosed L] {E : Type*} [Field E] (I : RatFunc L →+* E)
    (h2 : (2 : E) ≠ 0) (x y z : E) (P Q R : L[X])
    (hP : I (algebraMap L[X] (RatFunc L) P) = x ^ 2)
    (hQ : I (algebraMap L[X] (RatFunc L) Q) = y ^ 2)
    (hR : I (algebraMap L[X] (RatFunc L) R) = z ^ 2) (hP0 : P ≠ 0)
    (hc : (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2) ^ 2 = x ^ 2) :
    ∃ ξ W : L[X], SelfPoint.OnSurface ⟨ξ, Q, R, W⟩ ∧ ξ ^ 2 = P := by
  let ι := algebraMap L[X] (RatFunc L)
  have ιinj : Function.Injective ι := IsFractionRing.injective L[X] (RatFunc L)
  set c := x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 with hcdef
  have two : (2 : RatFunc L) ≠ 0 := fun e => h2 (by rw [← map_ofNat I 2, e, map_zero])
  have hx : x ≠ 0 := fun e => hP0 (ιinj (I.injective (by
    rw [hP, e]; simp)))
  have hc0 : c ≠ 0 := fun e => hx (by simpa [e] using hc.symm)
  -- the commutator trace is a rational function
  obtain ⟨g, hg⟩ : ∃ g : RatFunc L, I g = c := by
    have rel : 2 * I (ι (P + Q + R - 2)) * c = I (ι ((P + Q + R - 2) ^ 2 + P - P * Q * R)) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ι, hP, hQ, hR]
      linear_combination hc
    by_cases hσ : P + Q + R - 2 = 0
    · have hunit : P * (1 - Q * R) = 0 := by
        apply ιinj
        apply I.injective
        have := rel
        rw [hσ] at this
        simp only [map_zero, mul_zero, zero_mul] at this
        rw [map_zero, map_zero, this]
        congr 2
        ring
      have hQR : Q * R = 1 := by
        rcases mul_eq_zero.mp hunit with e | e
        · exact (hP0 e).elim
        · linear_combination -e
      have dQ : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hQR)
      have dR : R.natDegree = 0 :=
        natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ (by rwa [mul_comm]))
      have eP : P = C (2 - Q.coeff 0 - R.coeff 0) := by
        rw [map_sub, map_sub, ← eq_C_of_natDegree_eq_zero dQ, ← eq_C_of_natDegree_eq_zero dR,
          map_ofNat]
        linear_combination hσ
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 - Q.coeff 0 - R.coeff 0)
        (show 0 < 2 by decide)
      have hfac : (c - I (ι (C b))) * (c + I (ι (C b))) = 0 := by
        have e : I (ι (C b)) ^ 2 = x ^ 2 := by
          rw [← map_pow, ← map_pow, ← map_pow, hb, ← eP, hP]
        linear_combination hc - e
      rcases mul_eq_zero.mp hfac with e | e
      · exact ⟨ι (C b), (sub_eq_zero.mp e).symm⟩
      · exact ⟨-ι (C b), by rw [map_neg]; linear_combination -e⟩
    · have hne : I (2 * ι (P + Q + R - 2)) ≠ 0 :=
        (map_ne_zero I).mpr (mul_ne_zero two ((map_ne_zero_iff ι ιinj).mpr hσ))
      refine ⟨ι ((P + Q + R - 2) ^ 2 + P - P * Q * R) / (2 * ι (P + Q + R - 2)), ?_⟩
      rw [map_div₀, div_eq_iff hne, ← rel, map_mul, map_ofNat]
      ring
  obtain ⟨ξ, hξ⟩ := exists_polynomial_of_sq g P (I.injective (by rw [map_pow, hg, hc, hP]))
  have hξ0 : ι ξ ≠ 0 := fun e => hc0 (by rw [← hg, hξ, e, map_zero])
  have hIξ : I (ι ξ) = c := by rw [← hξ, hg]
  have hW2 : (ι (ξ ^ 2 + Q + R - 2 - ξ) / ι ξ) ^ 2 = ι (Q * R) := by
    apply I.injective
    have e1 : I (ι (ξ ^ 2 + Q + R - 2 - ξ)) = x * y * z := by
      simp only [map_add, map_sub, map_pow, map_ofNat, hIξ, hQ, hR, ι]
      rw [hc]
      ring
    have e2 : I (ι (Q * R)) = y ^ 2 * z ^ 2 := by rw [map_mul, map_mul, hQ, hR]
    rw [map_pow, map_div₀, e1, hIξ, e2, div_pow, hc]
    field_simp
  obtain ⟨W, hW⟩ := exists_polynomial_of_sq _ (Q * R) hW2
  refine ⟨ξ, W, ⟨ιinj ?_, ιinj ?_⟩, ιinj ?_⟩
  · rw [map_pow, ← hW, hW2]
  · have := (div_eq_iff hξ0).mp hW
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at this ⊢
    linear_combination this
  · apply I.injective
    rw [map_pow, map_pow, hIξ, hc, hP]

end Rational

section Final

open Characters Characters.SL2

variable {L : Type} [Field L] [IsAlgClosed L]

/-- An element of an extension whose square lies in an algebraically closed base lies in
the base. -/
theorem mem_bot_of_sq {E : Type*} [Field E] [Algebra L E] {a : E}
    (h : a ^ 2 ∈ (⊥ : Subalgebra L E)) : a ∈ (⊥ : Subalgebra L E) := by
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)
  have he : (a - algebraMap L E b) * (a + algebraMap L E b) = 0 := by
    have hh := hc.symm.trans (congrArg (algebraMap L E) hb).symm
    rw [map_pow] at hh
    linear_combination hh
  rcases mul_eq_zero.mp he with hh | hh
  · exact Algebra.mem_bot.mpr ⟨b, (sub_eq_zero.mp hh).symm⟩
  · exact Algebra.mem_bot.mpr ⟨-b, by rw [map_neg, eq_neg_of_add_eq_zero_left hh]⟩

/-- A family of representations of a free group of rank two whose squared traces on `a`,
`b`, `ab` are constant has all squared traces constant. -/
theorem constant_of_generator_squares (ρ : F₂ →* SL₂ (AlgebraicClosure (RatFunc L)))
    (r : F₂ → RatFunc L)
    (hρ : ∀ g, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r g) =
      (ρ g).val.trace ^ 2)
    (htr : let σ := (algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))).comp RatFunc.C
      (∃ a : L, σ a = (ρ ga).val.trace ^ 2) ∧ (∃ b : L, σ b = (ρ gb).val.trace ^ 2) ∧
        (∃ c : L, σ c = (ρ (ga * gb)).val.trace ^ 2)) (g : F₂) :
    ∃ a : L, r g = RatFunc.C a := by
  let E := AlgebraicClosure (RatFunc L)
  let I : RatFunc L →+* E := algebraMap _ _
  let σ := I.comp RatFunc.C
  let _ : Algebra L E := σ.toAlgebra
  let S : Subalgebra L E := ⊥
  have ha : tr (ρ ga) ∈ S := mem_bot_of_sq (Algebra.mem_bot.mpr htr.1)
  have hb : tr (ρ gb) ∈ S := mem_bot_of_sq (Algebra.mem_bot.mpr htr.2.1)
  have hab : tr (ρ ga * ρ gb) ∈ S := by
    rw [← map_mul]
    exact mem_bot_of_sq (Algebra.mem_bot.mpr htr.2.2)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (tr_mem_of_free_pair S ρ ha hb hab g)
  change σ c = _ at hc
  exact ⟨c ^ 2, I.injective
    ((hρ g).trans ((congrArg (· ^ 2) hc).symm.trans (map_pow σ _ _).symm))⟩

/-- The Fricke relation for the two free generators. -/
theorem trace_commutator_gen {E : Type*} [CommRing E] (ρ : F₂ →* SL₂ E) :
    (ρ ⁅ga, gb⁆).val.trace = (ρ ga).val.trace ^ 2 + (ρ gb).val.trace ^ 2 +
      (ρ (ga * gb)).val.trace ^ 2 -
        (ρ ga).val.trace * (ρ gb).val.trace * (ρ (ga * gb)).val.trace - 2 := by
  simp only [commutatorElement_def, map_mul, map_inv]
  exact SL2.trace_commutator (ρ ga) (ρ gb)

omit [IsAlgClosed L] in
/-- The squared Fricke relation of a family with constant commutator trace. -/
theorem fricke_polynomial {E : Type*} [Field E] (I : RatFunc L →+* E) (σ : F₂ →* SL₂ E)
    (P Q R : L[X]) (c : L)
    (hP : I (algebraMap L[X] (RatFunc L) P) = (σ ga).val.trace ^ 2)
    (hQ : I (algebraMap L[X] (RatFunc L) Q) = (σ gb).val.trace ^ 2)
    (hR : I (algebraMap L[X] (RatFunc L) R) = (σ (ga * gb)).val.trace ^ 2)
    (hc : (σ ⁅ga, gb⁆).val.trace = I (algebraMap L[X] (RatFunc L) (C c))) :
    (P + Q + R - 2 - C c) ^ 2 = P * Q * R := by
  rw [trace_commutator_gen] at hc
  generalize (σ ga).val.trace = x at hP hc
  generalize (σ gb).val.trace = y at hQ hc
  generalize (σ (ga * gb)).val.trace = z at hR hc
  apply IsFractionRing.injective L[X] (RatFunc L)
  apply I.injective
  simp only [map_pow, map_sub, map_add, map_mul, map_ofNat, hP, hQ, hR]
  rw [← hc]
  ring

omit [IsAlgClosed L] in
/-- An element whose square is the square of a constant is a constant. -/
theorem eq_const_of_sq {E : Type*} [Field E] (I : RatFunc L →+* E) (u : E) (b : L)
    (h : u ^ 2 = I (algebraMap L[X] (RatFunc L) (C b)) ^ 2) :
    u = I (algebraMap L[X] (RatFunc L) (C b)) ∨ u = I (algebraMap L[X] (RatFunc L) (C (-b))) := by
  rcases mul_eq_zero.mp (show (u - I (algebraMap L[X] (RatFunc L) (C b))) *
      (u + I (algebraMap L[X] (RatFunc L) (C b))) = 0 by linear_combination h) with e | e
  · exact .inl (sub_eq_zero.mp e)
  · exact .inr (by rw [map_neg, map_neg, map_neg]; linear_combination e)

omit [IsAlgClosed L] in
/-- A quadratic relation with constant coefficients has constant solutions. -/
theorem natDegree_eq_zero_of_two_const (R : L[X]) (a b c : L)
    (h : (C a + C b + R - 2 - C c) ^ 2 = C a * C b * R) : R.natDegree = 0 := by
  have e : C a + C b + R - 2 - C c = R + C (a + b - 2 - c) := by
    simp only [map_add, map_sub, map_ofNat]
    ring
  have d1 := congrArg natDegree h
  rw [e, natDegree_pow, natDegree_add_C, ← C_mul] at d1
  have := natDegree_C_mul_le (a * b) R
  omega

end Final

section Core

variable {k : Type} [Field k] [CharZero k]

/-- The hypotheses on three representations of the product bars under which rigidity on the
affine line is proved: every point of the squared-trace surface of bar `03` over the squared
traces of the first representation is very general, and the squared traces of the second
are a very general point of each squared Fricke cubic which contains them and whose
parameter is, up to sign, the polygon trace shared with bar `03`. -/
structure AffineGeneric (ρ : Fin 3 → (F₂ →* SL₂ k)) : Prop where
  trace_ne_zero : (ρ 0 ga).val.trace ≠ 0
  self : ∀ π : SelfPoint k, π.OnSurface → π.ξ ^ 2 = (ρ 0 ga).val.trace ^ 2 →
    π.Q = (ρ 0 gb).val.trace ^ 2 → π.R = (ρ 0 (ga * gb)).val.trace ^ 2 → π.VeryGeneral
  fricke : ∀ c : k, c ^ 2 = (ρ 0 gb).val.trace ^ 2 →
    FrickeDescent.OnSurface c ![(ρ 1 ga).val.trace ^ 2, (ρ 1 gb).val.trace ^ 2,
      (ρ 1 (ga * gb)).val.trace ^ 2] →
    FrickeDescent.VeryGeneral c ![(ρ 1 ga).val.trace ^ 2, (ρ 1 gb).val.trace ^ 2,
      (ρ 1 (ga * gb)).val.trace ^ 2]

/-- The statement of `externalAffineRigid` with the three bar groups written as the free
group of rank two. -/
theorem affine_core {ρ : Fin 3 → (F₂ →* SL₂ k)} (hgen : AffineGeneric ρ)
    {L : Type} [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : Fin 3 → (F₂ →* SL₂ (AlgebraicClosure (RatFunc L))))
    (r : Fin 3 → F₂ → RatFunc L) (s₀ : L)
    (hρ : ∀ i g, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i g) =
      (ρ' i g).val.trace ^ 2)
    (hreg : ∀ i g a, (r i g).denom.eval a ≠ 0)
    (hpin : ∀ i g, (r i g).eval (RingHom.id L) s₀ = algebraMap k L ((ρ i g).val.trace ^ 2))
    (m00 : (ρ' 0 ⁅ga, gb⁆).val.trace ^ 2 = (ρ' 0 ga).val.trace ^ 2)
    (m01 : (ρ' 2 gb).val.trace ^ 2 = (ρ' 0 ga).val.trace ^ 2)
    (m1 : (ρ' 1 ⁅ga, gb⁆).val.trace ^ 2 = (ρ' 0 gb).val.trace ^ 2)
    (m2 : (ρ' 2 ga).val.trace ^ 2 = (ρ' 1 ga).val.trace ^ 2)
    (m3 : (ρ' 2 ⁅ga, gb⁆).val.trace ^ 2 = (ρ' 1 gb).val.trace ^ 2) :
    ∀ i g, ∃ a : L, r i g = RatFunc.C a := by
  obtain ⟨hx, h0, h1⟩ := hgen
  let E := AlgebraicClosure (RatFunc L)
  let I : RatFunc L →+* E := algebraMap _ _
  let ι : L[X] →+* RatFunc L := algebraMap _ _
  have ιinj : Function.Injective ι := IsFractionRing.injective L[X] (RatFunc L)
  let f : k →+* L := algebraMap k L
  have : CharZero L := Algebra.charZero_of_charZero k L
  have h2E : (2 : E) ≠ 0 := by
    intro e
    have e1 : I (ι (C (2 : L))) = 0 := by rw [map_ofNat C 2, map_ofNat ι 2, map_ofNat I 2, e]
    exact two_ne_zero (C_eq_zero.mp ((map_eq_zero_iff ι ιinj).mp ((map_eq_zero I).mp e1)))
  choose p hp using fun i g => exists_polynomial_of_regular (r i g) (hreg i g)
  have hJ (i g) : I (ι (p i g)) = (ρ' i g).val.trace ^ 2 := by rw [← hp, hρ]
  have hev (i g) : (p i g).eval s₀ = f ((ρ i g).val.trace ^ 2) := by
    have := hpin i g
    rw [hp i g] at this
    simpa using this
  -- bar 03
  have P0ne : p 0 ga ≠ 0 := fun e => hx (by
    have := hev 0 ga
    rw [e, eval_zero] at this
    exact (pow_eq_zero_iff two_ne_zero).mp ((map_eq_zero f).mp this.symm))
  obtain ⟨ξ, W, hS, hξ⟩ := exists_selfPoint I h2E (ρ' 0 ga).val.trace (ρ' 0 gb).val.trace
    (ρ' 0 (ga * gb)).val.trace (p 0 ga) (p 0 gb) (p 0 (ga * gb)) (hJ 0 ga) (hJ 0 gb)
    (hJ 0 (ga * gb)) P0ne (by rw [← trace_commutator_gen]; exact m00)
  have ha2 : ξ.eval s₀ ^ 2 = f (ρ 0 ga).val.trace ^ 2 := by
    rw [← eval_pow, hξ, hev, map_pow]
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ : k, f δ = ξ.eval s₀ ∧ δ ^ 2 = (ρ 0 ga).val.trace ^ 2 := by
    rcases mul_eq_zero.mp (show (ξ.eval s₀ - f (ρ 0 ga).val.trace) *
      (ξ.eval s₀ + f (ρ 0 ga).val.trace) = 0 by linear_combination ha2) with e | e
    · exact ⟨_, (sub_eq_zero.mp e).symm, rfl⟩
    · exact ⟨-(ρ 0 ga).val.trace, by rw [map_neg]; linear_combination -e, by ring⟩
  have hδ0 : δ ≠ 0 := fun e => hx (by
    rw [e] at hδ2
    exact (pow_eq_zero_iff two_ne_zero).mp (hδ2.symm.trans (by ring)))
  let πk : SelfPoint k := ⟨δ, (ρ 0 gb).val.trace ^ 2, (ρ 0 (ga * gb)).val.trace ^ 2,
    (δ ^ 2 + (ρ 0 gb).val.trace ^ 2 + (ρ 0 (ga * gb)).val.trace ^ 2 - 2 - δ) / δ⟩
  have hmap : (⟨ξ, p 0 gb, p 0 (ga * gb), W⟩ : SelfPoint L[X]).map (evalRingHom s₀) =
      πk.map f := by
    ext
    · exact hδ.symm
    · exact hev 0 gb
    · exact hev 0 (ga * gb)
    · change W.eval s₀ = f ((δ ^ 2 + (ρ 0 gb).val.trace ^ 2 +
        (ρ 0 (ga * gb)).val.trace ^ 2 - 2 - δ) / δ)
      have e2 := congrArg (eval s₀) hS.2
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_zero] at e2
      rw [hev 0 gb, hev 0 (ga * gb), ← hδ, map_pow, map_pow] at e2
      rw [map_div₀, eq_div_iff ((map_ne_zero f).mpr hδ0)]
      simp only [map_sub, map_add, map_pow, map_ofNat]
      linear_combination -e2
  have hSk : πk.OnSurface :=
    (SelfPoint.onSurface_map_iff f πk).mp (hmap ▸ hS.map (evalRingHom s₀))
  have hV : SelfPoint.VeryGeneral (πk.map f) := (h0 πk hSk hδ2 rfl rfl).map f
  have hconst := SelfPoint.constant_of_veryGeneral hV _ hS s₀ hmap
  have cξ : ξ = C (f δ) := congrArg SelfPoint.ξ hconst
  have cQ0 : p 0 gb = C (f ((ρ 0 gb).val.trace ^ 2)) := congrArg SelfPoint.Q hconst
  have cR0 : p 0 (ga * gb) = C (f ((ρ 0 (ga * gb)).val.trace ^ 2)) :=
    congrArg SelfPoint.R hconst
  have cP0 : p 0 ga = C (f ((ρ 0 ga).val.trace ^ 2)) := by
    rw [← hξ, cξ, ← C_pow, ← map_pow, hδ2]
  -- bar 12
  have sq (u : k) : I (ι (C (f (u ^ 2)))) = I (ι (C (f u))) ^ 2 := by
    rw [map_pow, map_pow, map_pow, map_pow]
  obtain ⟨δ₁, hδ₁, hc₁⟩ : ∃ δ₁ : k, δ₁ ^ 2 = (ρ 0 gb).val.trace ^ 2 ∧
      (ρ' 1 ⁅ga, gb⁆).val.trace = I (ι (C (f δ₁))) := by
    rcases eq_const_of_sq I _ (f (ρ 0 gb).val.trace)
      (by rw [m1, ← hJ 0 gb, cQ0, sq]) with e | e
    · exact ⟨_, rfl, e⟩
    · exact ⟨-(ρ 0 gb).val.trace, by ring, by rw [map_neg]; exact e⟩
  have hpoly₁ := fricke_polynomial I (ρ' 1) _ _ _ _ (hJ 1 ga) (hJ 1 gb) (hJ 1 (ga * gb)) hc₁
  have hF₁k : FrickeDescent.OnSurface δ₁ ![(ρ 1 ga).val.trace ^ 2, (ρ 1 gb).val.trace ^ 2,
      (ρ 1 (ga * gb)).val.trace ^ 2] := by
    apply (onSurface_three ..).mpr
    apply f.injective
    have e := congrArg (eval s₀) hpoly₁
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_C, hev] at e
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using e
  have hV₁ := (h1 δ₁ hδ₁ hF₁k).map f
  have c₁ := FrickeDescent.constant_of_veryGeneral hV₁ ![p 1 ga, p 1 gb, p 1 (ga * gb)]
    ((onSurface_three ..).mpr hpoly₁) s₀ (by
      intro j
      fin_cases j <;> simp [hev])
  have cP1 : p 1 ga = C (f ((ρ 1 ga).val.trace ^ 2)) := c₁ 0
  have cQ1 : p 1 gb = C (f ((ρ 1 gb).val.trace ^ 2)) := c₁ 1
  have cR1 : p 1 (ga * gb) = C (f ((ρ 1 (ga * gb)).val.trace ^ 2)) := c₁ 2
  -- bar 45
  have cP2 : p 2 ga = C (f ((ρ 1 ga).val.trace ^ 2)) := by
    rw [← cP1]
    exact ιinj (I.injective (by rw [hJ, hJ, m2]))
  have cQ2 : p 2 gb = C (f ((ρ 0 ga).val.trace ^ 2)) := by
    rw [← cP0]
    exact ιinj (I.injective (by rw [hJ, hJ, m01]))
  obtain ⟨δ₂, hc₂⟩ : ∃ δ₂ : L, (ρ' 2 ⁅ga, gb⁆).val.trace = I (ι (C δ₂)) := by
    rcases eq_const_of_sq I _ (f (ρ 1 gb).val.trace)
      (by rw [m3, ← hJ 1 gb, cQ1, sq]) with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have hpoly₂ := fricke_polynomial I (ρ' 2) _ _ _ _ (hJ 2 ga) (hJ 2 gb) (hJ 2 (ga * gb)) hc₂
  rw [cP2, cQ2] at hpoly₂
  have cR2 := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_two_const _ _ _ _ hpoly₂)
  -- all words
  have key (P : L[X]) (b : L) (hP : P = C b) (u : E) (h : I (ι P) = u) :
      ∃ a : L, (I.comp RatFunc.C) a = u :=
    ⟨b, by rw [← h, hP, RingHom.comp_apply, ← RatFunc.algebraMap_C]⟩
  intro i g
  refine constant_of_generator_squares (ρ' i) (r i) (hρ i) ?_ g
  fin_cases i
  · exact ⟨key _ _ cP0 _ (hJ 0 ga), key _ _ cQ0 _ (hJ 0 gb), key _ _ cR0 _ (hJ 0 (ga * gb))⟩
  · exact ⟨key _ _ cP1 _ (hJ 1 ga), key _ _ cQ1 _ (hJ 1 gb), key _ _ cR1 _ (hJ 1 (ga * gb))⟩
  · exact ⟨key _ _ cP2 _ (hJ 2 ga), key _ _ cQ2 _ (hJ 2 gb), key _ _ cR2 _ (hJ 2 (ga * gb))⟩

/-- **Rigidity on the affine line holds on the product bars** at representations whose
squared traces are very general (`AffineGeneric`): every family of external squared traces
which is regular on the whole affine line, comes at its generic point from representations
of the three product bars with matching polygon squared traces, and passes through the
given representations, is constant. Compare `not_externalRigid`, where the family has
four punctures. -/
theorem externalAffineRigid {ρ : Fin 3 → (F₂ →* SL₂ k)} (hgen : AffineGeneric ρ) :
    ExternalAffineRigid barGroups ρ := by
  intro L _ _ _ ρ' r t' s₀ hρ hreg hpin hm
  let σ : Fin 3 → (F₂ →* SL₂ (AlgebraicClosure (RatFunc L))) := ρ'
  let r' : Fin 3 → F₂ → RatFunc L := fun i g => r i (.piece 0 g)
  have hp0 : (σ 0 ga).val.trace ^ 2 = t' 0 ∧ (σ 2 gb).val.trace ^ 2 = t' 0 ∧
      (σ 0 ⁅ga, gb⁆).val.trace ^ 2 = t' 0 := hm.p0
  have hp1 : (σ 0 gb).val.trace ^ 2 = t' 1 ∧ (σ 1 ⁅ga, gb⁆).val.trace ^ 2 = t' 1 := hm.p1
  have hp2 : (σ 1 ga).val.trace ^ 2 = t' 2 ∧ (σ 2 ga).val.trace ^ 2 = t' 2 := hm.p2
  have hp3 : (σ 1 gb).val.trace ^ 2 = t' 3 ∧ (σ 2 ⁅ga, gb⁆).val.trace ^ 2 = t' 3 := hm.p3
  have hσ (i : Fin 3) (g : F₂) :
      algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r' i g) = (σ i g).val.trace ^ 2 :=
    hρ i (.piece 0 g)
  have core := affine_core hgen σ r' s₀ hσ (fun i g => hreg i (.piece 0 g))
    (fun i g => hpin i (.piece 0 g)) (hp0.2.2.trans hp0.1.symm) (hp0.2.1.trans hp0.1.symm)
    (hp1.2.trans hp1.1.symm) (hp2.2.trans hp2.1.symm) (hp3.2.trans hp3.1.symm)
  rintro i (⟨j, g⟩ | _)
  · obtain ⟨a, ha⟩ := core i g
    refine ⟨a, (algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))).injective ?_⟩
    rw [← ha]
    exact (hρ i (.piece j g)).trans (hσ i g).symm
  · obtain ⟨a, ha⟩ := core i ⁅ga, gb⁆
    refine ⟨a, (algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))).injective ?_⟩
    rw [← ha]
    exact (hρ i .circle).trans (hσ i ⁅ga, gb⁆).symm

/-- On the product bars a pin of the form required by `MatchedPinData` is rigid on the
affine line when its squared traces are very general. -/
theorem affineRigid (pin : MatchedPinData k barGroups) (hgen : AffineGeneric pin.ρ) :
    pin.AffineRigid :=
  externalAffineRigid hgen

end Core

end ExoticS4.Spikes.ProductBar

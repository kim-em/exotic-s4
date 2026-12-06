module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Specializing the recovered matching coordinates

The rational curve in X 1266–1309 has its coefficients in an extension of the fixed knot field.
Its conic coordinates specialize to the pin over that extension. Polynomial relations over the
fixed knot field can be tested there using regular evaluation.
-/

@[expose] public section

namespace ExoticS4.Characters

/-- Evaluating a polynomial in rational functions regular at the pin commutes with specialization
and again gives a function regular there (X 1266–1269, 1302–1309). -/
theorem eval₂_ratFunc_specialize {k L ι : Type*} [Field k] [Field L]
    (f : k →+* L) (s : L) (v : ι → RatFunc L)
    (hv : ∀ i, Polynomial.eval₂ (RingHom.id L) s (v i).denom ≠ 0)
    (P : MvPolynomial ι k) :
    let r := MvPolynomial.eval₂ (RatFunc.C.comp f) v P
    Polynomial.eval₂ (RingHom.id L) s r.denom ≠ 0 ∧
      RatFunc.eval (RingHom.id L) s r =
        MvPolynomial.eval₂ f (fun i => RatFunc.eval (RingHom.id L) s (v i)) P := by
  have eval_ne_zero_of_dvd {p q : Polynomial L} (hd : p ∣ q)
      (hq : Polynomial.eval₂ (RingHom.id L) s q ≠ 0) :
      Polynomial.eval₂ (RingHom.id L) s p ≠ 0 :=
    fun h => hq (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd h)
  induction P using MvPolynomial.induction_on
  case C c => simp [RatFunc.denom_C]
  case add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add]
    refine ⟨eval_ne_zero_of_dvd (RatFunc.denom_add_dvd _ _) ?_, ?_⟩
    · simpa only [Polynomial.eval₂_mul] using mul_ne_zero hP.1 hQ.1
    · rw [RatFunc.eval_add (RingHom.id L) s hP.1 hQ.1, hP.2, hQ.2]
  case mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    refine ⟨eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd _ _) ?_, ?_⟩
    · simpa only [Polynomial.eval₂_mul] using mul_ne_zero hP.1 (hv i)
    · rw [RatFunc.eval_mul (RingHom.id L) s hP.1 (hv i), hP.2]

/-- A polynomial relation over the fixed knot field would specialize to a relation between the
pin coordinates. This supplies the generic-point test of X 1263–1269, 1308–1309 on the original
rational parameter. -/
theorem eval₂_ratFunc_ne_zero_of_specialize {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (s : L) (v : ι → RatFunc L)
    (hv : ∀ i, Polynomial.eval₂ (RingHom.id L) s (v i).denom ≠ 0)
    (hi : AlgebraicIndependent k (fun i => RatFunc.eval (RingHom.id L) s (v i)))
    {P : MvPolynomial ι k} (hP : P ≠ 0) :
    MvPolynomial.eval₂ (RatFunc.C.comp (algebraMap k L)) v P ≠ 0 := by
  intro h
  apply hP
  apply hi.eq_zero_of_aeval_eq_zero
  simpa only [h, RatFunc.eval_zero, MvPolynomial.aeval_def] using
    (eval₂_ratFunc_specialize (algebraMap k L) s v hv P).2.symm

end ExoticS4.Characters

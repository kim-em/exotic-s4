/-
The Lee fiber `k[X]/(X^2 - 1)` of the disk webs and its idempotent decomposition.

Paper F, Lemma 2.2 (F l.1229-1232), computes the Hom module between matching generators with
one closed circle in the closure as `A[X]/(X^2 - T)` (for `c(a,b)` circles the module is
`(A[X]/(X^2 - T))^{⊗ c(a,b)}`), where `T` is the blue-dot parameter. This file treats the
one-circle factor, i.e. the algebra `A[X]/(X² - T)` at the Lee specialization `T = 1`. At the Lee
specialization and after forgetting the quantum grading (F l.1263-1270), this algebra
`k[X]/(X^2 - 1)` splits along the two idempotents

  `e₊ = (1 + X)/2`,   `e₋ = (1 - X)/2`.

This file proves the algebraic part of that splitting for a commutative ring `k` with `2`
invertible: `e₊ + e₋ = 1`, `e₊e₋ = 0`, `e₊² = e₊`, `e₋² = e₋`, and the Chinese remainder
isomorphism `k[X]/(X^2 - 1) ≃+* k × k` obtained by evaluating at `1` and `-1`, under which
`e₊ ↦ (1, 0)` and `e₋ ↦ (0, 1)`. It follows that `k[X]/(X^2 - 1)` is semisimple when `k` is
semisimple, the algebraic content of F l.1263-1270. The identification of the two lines with
colored matching summands and the module-level statement on Hom spaces ("Closing two summands
gives zero if their colors disagree and a line otherwise") are not treated here.

This is item 5 of `blueprint/notes-F-companion.md` (§F).
-/
module

public import Mathlib

/-!
# The Lee fiber `k[X]/(X² − 1)`

For a commutative ring `k` in which `2` is invertible, the algebra `k[X]/(X² − 1)` splits as
the product of the two sign evaluations: the idempotents `e± = (1 ± X)/2` are orthogonal and
sum to one, and the Chinese remainder theorem gives a ring isomorphism
`k[X]/(X² − 1) ≃+* k × k` sending `e₊` to `(1,0)` and `e₋` to `(0,1)`. In particular the Lee
fiber is semisimple when `k` is semisimple (F l.1263-1270).

## Main declarations

* `leeX_sq`, `ePlus_add_eMinus`, `ePlus_mul_eMinus`, `ePlus_sq`, `eMinus_sq`:
the idempotent algebra of `e± = (1 ± X)/2`.
* `leeRingEquivProd`: the isomorphism `k[X]/(X² − 1) ≃+* k × k`.
* `leeRingEquivProd_ePlus`, `leeRingEquivProd_eMinus`: the two idempotents are the two
coordinate projections.
* `isSemisimpleRing_leeAlg`: the Lee algebra is semisimple if `k` is.
-/

@[expose] public noncomputable section

namespace ExoticS4.LeeFiber

open Polynomial

variable {k : Type*} [CommRing k] [Invertible (2 : k)]

/-- The Lee algebra `k[X]/(X² − 1)` (F l.1263-1270). -/
abbrev LeeAlg : Type _ := k[X] ⧸ Ideal.span {(X : Polynomial k) ^ 2 - 1}

/-- The class of `X` in the Lee algebra; F l.1263 writes the idempotent `(1 ± X)/2`. -/
noncomputable def leeX : LeeAlg (k := k) := Ideal.Quotient.mk _ (X : Polynomial k)

omit [Invertible (2 : k)] in
/-- `X² = 1` in the Lee algebra (F l.1263-1270). -/
theorem leeX_sq : (leeX (k := k)) ^ 2 = 1 := by
  have h0 : (Ideal.Quotient.mk (Ideal.span {((X : Polynomial k) ^ 2) - 1}))
      (((X : Polynomial k) ^ 2) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow, map_one] at h0
  rw [show leeX (k := k) ^ 2 = Ideal.Quotient.mk _ ((X : Polynomial k) ^ 2) by
    rw [leeX, ← map_pow]]
  exact sub_eq_zero.mp h0

/-- The idempotent `e₊ = (1 + X)/2` of the Lee fiber (F l.1263-1264). -/
noncomputable def ePlus : LeeAlg (k := k) := ⅟ (2 : k) • (1 + leeX)

/-- The idempotent `e₋ = (1 − X)/2` of the Lee fiber (F l.1263-1264). -/
noncomputable def eMinus : LeeAlg (k := k) := ⅟ (2 : k) • (1 - leeX)

/-- The two Lee idempotents sum to one (F l.1263-1264). -/
theorem ePlus_add_eMinus : ePlus (k := k) + eMinus (k := k) = 1 := by
  have h : ∀ a : LeeAlg (k := k), ⅟(2 : k) • a + ⅟(2 : k) • a = a := fun a =>
    invOf_two_smul_add_invOf_two_smul k a
  have key : ePlus (k := k) + eMinus (k := k)
      = ⅟(2 : k) • (1 : LeeAlg (k := k)) + ⅟(2 : k) • (1 : LeeAlg (k := k)) := by
    rw [ePlus, eMinus, smul_add, smul_sub]
    abel
  rw [key]
  exact h 1

/-- The two Lee idempotents are orthogonal: `e₊e₋ = 0` (F l.1263-1264). -/
theorem ePlus_mul_eMinus : ePlus (k := k) * eMinus (k := k) = 0 := by
  have h1 : (leeX (k := k)) * (leeX (k := k)) = 1 := by rw [← sq]; exact leeX_sq
  have h : (1 + (leeX (k := k))) * (1 - (leeX (k := k))) = 0 := by
    linear_combination -h1
  rw [ePlus, eMinus, smul_mul_smul_comm, h, smul_zero]

/-- The two Lee idempotents are orthogonal in the other order: `e₋e₊ = 0`
(F l.1263-1264). -/
theorem eMinus_mul_ePlus : eMinus (k := k) * ePlus (k := k) = 0 := by
  rw [mul_comm]; exact ePlus_mul_eMinus

/-- `e₊` is idempotent (F l.1263-1264). -/
theorem ePlus_sq : ePlus (k := k) ^ 2 = ePlus (k := k) := by
  have h1 : (leeX (k := k)) * (leeX (k := k)) = 1 := by rw [← sq]; exact leeX_sq
  have h : (1 + (leeX (k := k))) * (1 + (leeX (k := k))) = 2 * (1 + (leeX (k := k))) := by
    linear_combination h1
  rw [ePlus, pow_two, smul_mul_smul_comm, h,
    show ((2 : LeeAlg (k := k))) = algebraMap k (LeeAlg (k := k)) 2 from (map_ofNat _ 2).symm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [mul_assoc, invOf_mul_self, mul_one]

/-- `e₋` is idempotent (F l.1263-1264). -/
theorem eMinus_sq : eMinus (k := k) ^ 2 = eMinus (k := k) := by
  have h1 : (leeX (k := k)) * (leeX (k := k)) = 1 := by rw [← sq]; exact leeX_sq
  have h : (1 - (leeX (k := k))) * (1 - (leeX (k := k))) = 2 * (1 - (leeX (k := k))) := by
    linear_combination h1
  rw [eMinus, pow_two, smul_mul_smul_comm, h,
    show ((2 : LeeAlg (k := k))) = algebraMap k (LeeAlg (k := k)) 2 from (map_ofNat _ 2).symm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [mul_assoc, invOf_mul_self, mul_one]

/-- `e₊` is idempotent in the Lee algebra (F l.1263-1264). -/
theorem isIdempotentElem_ePlus : IsIdempotentElem (ePlus (k := k)) := by
  rw [IsIdempotentElem, ← pow_two]; exact ePlus_sq

/-- `e₋` is idempotent in the Lee algebra (F l.1263-1264). -/
theorem isIdempotentElem_eMinus : IsIdempotentElem (eMinus (k := k)) := by
  rw [IsIdempotentElem, ← pow_two]; exact eMinus_sq

/-- The two linear factors of `X² − 1` are comaximal: `(X−1)(X+1) = X²−1` and
`1 = ½(X+1) − ½(X−1)`; this is the Chinese remainder splitting used at F l.1263-1270. -/
theorem coprime_X_sub_one_X_add_one :
    IsCoprime ((X - 1 : Polynomial k)) ((X + 1 : Polynomial k)) := by
  refine ⟨-Polynomial.C (⅟ (2 : k)), Polynomial.C (⅟ (2 : k)), ?_⟩
  have hsum : (X : Polynomial k) + 1 - ((X : Polynomial k) - 1) = 2 := by ring
  have key : (-Polynomial.C (⅟ (2 : k))) * ((X : Polynomial k) - 1)
        + Polynomial.C (⅟ (2 : k)) * ((X : Polynomial k) + 1)
      = Polynomial.C (⅟ (2 : k)) * (2 : Polynomial k) := by
    rw [← hsum]; ring
  rw [key]
  have h2 : (2 : k) * ⅟(2 : k) = 1 := mul_invOf_self _
  have hC : (C (⅟(2 : k)) : Polynomial k) * 2 = 1 := by
    rw [← mul_comm, show (2 : Polynomial k) = C (2 : k) from (map_ofNat C 2).symm]
    rw [← map_mul, h2]
    exact map_one C
  exact hC

/-- Evaluation at the first root of `X² − 1`: `k[X]/(X − 1) ≃ₐ[k] k`; this is the
`X = 1` idempotent summand of F l.1263-1270. -/
noncomputable def evalAtOne :
    (Polynomial k ⧸ Ideal.span {(X - 1 : Polynomial k)}) ≃ₐ[k] k :=
  Ideal.quotientEquivAlgOfEq k (by
    change Ideal.span {(X - 1 : Polynomial k)} = Ideal.span {(X - Polynomial.C (1 : k))}
    rw [Polynomial.C_1]) |>.trans (Polynomial.quotientSpanXSubCAlgEquiv 1)

/-- Evaluation at the second root of `X² − 1`: `k[X]/(X + 1) ≃ₐ[k] k`; this is the
`X = −1` idempotent summand of F l.1263-1270. -/
noncomputable def evalAtNegOne :
    (Polynomial k ⧸ Ideal.span {(X + 1 : Polynomial k)}) ≃ₐ[k] k :=
  Ideal.quotientEquivAlgOfEq k (by
    change Ideal.span {(X + 1 : Polynomial k)} = Ideal.span {(X - Polynomial.C (-1 : k))}
    rw [Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add]) |>.trans
    (Polynomial.quotientSpanXSubCAlgEquiv (-1))

/-- The Chinese remainder isomorphism to the product of the two quotient factors
`k[X]/(X − 1) × k[X]/(X + 1)`; this is the idempotent splitting of F l.1263-1270. -/
noncomputable def crtFactors : LeeAlg (k := k) ≃+*
    (Polynomial k ⧸ Ideal.span {(X - 1 : Polynomial k)}) ×
      (Polynomial k ⧸ Ideal.span {(X + 1 : Polynomial k)}) :=
  (Ideal.quotEquivOfEq (show Ideal.span {(X ^ 2 - 1 : Polynomial k)}
      = Ideal.span {(X - 1 : Polynomial k)} * Ideal.span {(X + 1 : Polynomial k)} by
    rw [show (X ^ 2 - 1 : Polynomial k) = (X - 1) * (X + 1) by ring]
    exact (Ideal.span_singleton_mul_span_singleton _ _).symm)).trans
    (Ideal.quotientMulEquivQuotientProd _ _
      ((Ideal.isCoprime_span_singleton_iff _ _).mpr coprime_X_sub_one_X_add_one))

/-- The Chinese remainder isomorphism `k[X]/(X² − 1) ≃+* k × k`, evaluation at the two roots;
the isomorphism underlying the Lee-fiber splitting at F l.1263-1270. -/
noncomputable def leeRingEquivProd : LeeAlg (k := k) ≃+* k × k :=
  crtFactors.trans (RingEquiv.prodCongr evalAtOne.toRingEquiv evalAtNegOne.toRingEquiv)

omit [Invertible (2 : k)] in
/-- Evaluation of a quotient class at `1` (the first factor of the splitting at
F l.1263-1270). -/
theorem evalAtOne_mk (p : Polynomial k) :
    evalAtOne (k := k) (Ideal.Quotient.mk _ p) = p.eval 1 := by
  rw [evalAtOne, AlgEquiv.trans_apply]
  exact Polynomial.quotientSpanXSubCAlgEquiv_mk 1 p

omit [Invertible (2 : k)] in
/-- Evaluation of a quotient class at `−1` (the second factor of the splitting at
F l.1263-1270). -/
theorem evalAtNegOne_mk (p : Polynomial k) :
    evalAtNegOne (k := k) (Ideal.Quotient.mk _ p) = p.eval (-1) := by
  rw [evalAtNegOne, AlgEquiv.trans_apply]
  exact Polynomial.quotientSpanXSubCAlgEquiv_mk (-1) p

/-- The Chinese remainder map sends a quotient class to the pair of quotient classes in the
splitting at F l.1263-1270. -/
theorem crtFactors_mk (p : Polynomial k) :
    crtFactors (k := k) (Ideal.Quotient.mk _ p : LeeAlg (k := k))
      = (Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ p) := by
  apply Prod.ext
  · rw [crtFactors, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      Ideal.quotientMulEquivQuotientProd_fst]
    exact Ideal.Quotient.factor_mk _ p
  · rw [crtFactors, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      Ideal.quotientMulEquivQuotientProd_snd]
    exact Ideal.Quotient.factor_mk _ p

/-- The isomorphism sends the class of a polynomial to its two sign evaluations, so the two
idempotent summands of F l.1263-1270 are the two coordinate factors. -/
theorem leeRingEquivProd_mk (p : Polynomial k) :
    leeRingEquivProd (k := k) (Ideal.Quotient.mk _ p : LeeAlg (k := k))
      = (p.eval 1, p.eval (-1)) := by
  rw [leeRingEquivProd, RingEquiv.trans_apply, crtFactors_mk, RingEquiv.prodCongr_apply]
  exact Prod.ext (evalAtOne_mk p) (evalAtNegOne_mk p)

/-- The idempotent `e₊ = (1+X)/2` is the first coordinate projection, `e₊ ↦ (1,0)`
(F l.1263-1270). -/
theorem leeRingEquivProd_ePlus : leeRingEquivProd (k := k) ePlus = (1, 0) := by
  have he : ePlus = Ideal.Quotient.mk _ (Polynomial.C (⅟(2 : k)) * (1 + X)) := by
    change Ideal.Quotient.mk _ (⅟ (2 : k) • (1 + X)) = _
    rw [Polynomial.smul_eq_C_mul]
  rw [he, leeRingEquivProd_mk]
  simp only [eval_mul, eval_add, eval_one, eval_X, eval_C]
  apply Prod.ext
  · change ⅟ (2 : k) * (1 + 1) = 1
    rw [one_add_one_eq_two, mul_comm]
    exact mul_invOf_self _
  · change ⅟ (2 : k) * (1 + (-1)) = 0
    rw [show (1 + (-1) : k) = 0 by ring, mul_zero]

/-- The idempotent `e₋ = (1−X)/2` is the second coordinate projection, `e₋ ↦ (0,1)`
(F l.1263-1270). -/
theorem leeRingEquivProd_eMinus : leeRingEquivProd (k := k) eMinus = (0, 1) := by
  have he : eMinus = Ideal.Quotient.mk _ (Polynomial.C (⅟(2 : k)) * (1 - X)) := by
    change Ideal.Quotient.mk _ (⅟ (2 : k) • (1 - X)) = _
    rw [Polynomial.smul_eq_C_mul]
  rw [he, leeRingEquivProd_mk]
  simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C]
  apply Prod.ext
  · change ⅟ (2 : k) * (1 - 1) = 0
    rw [sub_self, mul_zero]
  · change ⅟ (2 : k) * (1 - (-1)) = 1
    rw [show (1 - (-1 : k)) = 2 by ring, mul_comm]
    exact mul_invOf_self _

/-- The Lee algebra of a semisimple coefficient ring is semisimple: this is the semisimplicity
asserted at F l.1263-1270 for the one-circle Hom factor. -/
instance isSemisimpleRing_leeAlg [IsSemisimpleRing k] : IsSemisimpleRing (LeeAlg (k := k)) :=
  leeRingEquivProd.symm.isSemisimpleRing

end ExoticS4.LeeFiber

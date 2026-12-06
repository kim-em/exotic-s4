module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.DualNumber

/-! # The marked collar does not determine translation on a bank

A one-object, zero-differential polynomial bank separates the all-Hom
marking from its restriction to the collar (X l.7739–7745, 7997–8001).
-/

@[expose] public section

namespace ExoticS4.SewnSheet

open Polynomial TrivSqZeroExt
open scoped Polynomial

variable {A : Type*} [CommRing A]

/-- A residual variable can move by the first-jet increment while the whole
coefficient collar, including the corrected trace, stays marked (X l.6072,
7997–8001). Give the variable the degree of η times the first jet. -/
noncomputable def residualShift (s : A) : (DualNumber A)[X] ≃ₐ[DualNumber A] (DualNumber A)[X] :=
  taylorEquiv (inr s)

/-- The entire polynomial Hom reduces identically and every collar element
has the same placement. Nevertheless the bank endomorphism differs on the
residual generator whenever the marked jet is nonzero (X l.7997–8001). -/
theorem residualShift_test (s : A) (hs : s ≠ 0) :
    (∀ c : DualNumber A, residualShift s (C c) = C c) ∧
    (∀ f : (DualNumber A)[X], (residualShift s f).map (fstHom A A A).toRingHom =
        f.map (fstHom A A A).toRingHom) ∧
    residualShift s X ≠ X :=
  ⟨fun c => taylor_C _ c,
    fun f => (map_taylor f (inr s) (fstHom A A A).toRingHom).trans
      (show taylor (0 : A) _ = _ from by simp),
    fun h =>
      have hX : (X : (DualNumber A)[X]) + C (inr s) = X := (taylor_X _).symm.trans h
      have hz : (C (inr s) : (DualNumber A)[X]) = 0 := add_left_cancel (hX.trans (add_zero _).symm)
      have hs' : (inr s : DualNumber A) = 0 := C_injective (hz.trans C_0.symm)
      hs (congrArg TrivSqZeroExt.snd hs')⟩

/-- On the classical pants root, translating its squared cuff product
does determine the first jet uniquely: twice the localized root is a unit
(X l.8042–8053, 8088–8091). This computes the local root before sewing. -/
theorem classical_pants_root_jet (b d : A) (h : IsUnit (2 * b)) :
    ∃! u : DualNumber A, u.fst = b ∧ u ^ 2 = ⟨b ^ 2, d⟩ :=
  have sq (u : DualNumber A) : (u ^ 2).snd = (2 * u.fst) * u.snd :=
    (congrArg TrivSqZeroExt.snd (pow_two u)).trans
      ((DualNumber.snd_mul u u).trans (by ring))
  let v : DualNumber A := ⟨b, ↑(h.unit⁻¹) * d⟩
  have sol : (2 * b) * v.snd = d :=
    (congrArg (· * v.snd) h.unit_spec.symm).trans (h.unit.mul_inv_cancel_left d)
  have first : (v ^ 2).fst = b ^ 2 := map_pow (fstHom A A A) v 2
  ⟨v, ⟨rfl, TrivSqZeroExt.ext first ((sq v).trans sol)⟩,
    fun u hu => TrivSqZeroExt.ext hu.1 (h.mul_right_inj.mp
      (show (2 * b) * u.snd = (2 * b) * v.snd from
        (congrArg (fun t => (2 * t) * u.snd) hu.1.symm).trans
          ((sq u).symm.trans ((congrArg TrivSqZeroExt.snd hu.2).trans sol.symm))))⟩

end ExoticS4.SewnSheet

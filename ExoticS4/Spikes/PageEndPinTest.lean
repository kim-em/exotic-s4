module

public import ExoticS4.Paper.BasedPageLoops
public import ExoticS4.Lib.Gluing.SweepAlgebra.Character
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Independent readings of the same rational page pin

F 3151–3169, X 1998–2024. Test the inference from invertibility at both
ends to the end comparison on ordinary Homs. Both evaluations below use
the *entire* prescribed pin, including all its rational trace relations.
-/

@[expose] public noncomputable section

namespace ExoticS4.PageEndPinTest

open TensorProduct Polynomial

variable {k : Type} [Field k] [CharZero k]

/-- The two images of a transcendental trace in the tensor square over the
ground field have non-nilpotent difference (X 1464–1475, 2019–2022).
The polynomial tensor square embeds by flatness. Specializing its two
variables to one and zero detects every power before the embedding. -/
theorem sub_pow_ne_zero {t : k} (ht : Transcendental ℚ t) (n : ℕ) :
    (t ⊗ₜ[ℚ] (1 : k) - (1 : k) ⊗ₜ[ℚ] t) ^ n ≠ 0 :=
  let e := aeval (R := ℚ) t
  let j := Algebra.TensorProduct.map (S := ℚ) e e
  let v := X (R := ℚ) ⊗ₜ[ℚ] (1 : ℚ[X]) - (1 : ℚ[X]) ⊗ₜ[ℚ] X
  have inj : Function.Injective j := TensorProduct.map_injective_of_flat_flat
    e.toLinearMap e.toLinearMap (transcendental_iff_injective.mp ht)
      (transcendental_iff_injective.mp ht)
  let s := Algebra.TensorProduct.lift (aeval (R := ℚ) (1 : ℚ)) (aeval (R := ℚ) (0 : ℚ))
    (fun _ _ => Commute.all _ _)
  have hv : s v = 1 := by simp [s, v]
  have hj : j v = t ⊗ₜ[ℚ] (1 : k) - (1 : k) ⊗ₜ[ℚ] t := by simp [j, v, e]
  fun h =>
    have hn : j (v ^ n) = j 0 := by simpa only [map_pow, hj, map_zero] using h
    have hz := congrArg s (inj hn)
    by simp [hv] at hz

/-- All the specified page fractions exist on the two ends of the regular
bimodule of the tensor square. Nevertheless no power of the end difference
of the order-zero cuff kills the class of one. Here the cuff may be any
marked word of transcendental squared trace (X 1464–1475, 1998–2024).
This tests the fraction hypotheses in isolation from the geometric slides. -/
theorem independent_pin_ends {B : BarGroups} {pin : MatchedPin k B} (loops : BasedPageLoops pin)
    (w : loops.Words) (ht : Transcendental ℚ (loops.atPin w)) :
    let ev := SweepAlgebra.oneColorPin loops.atPin
    let l := (Algebra.TensorProduct.includeLeft : k →ₐ[ℚ] k ⊗[ℚ] k).comp ev
    let r := (Algebra.TensorProduct.includeRight : k →ₐ[ℚ] k ⊗[ℚ] k).comp ev
    let x : MvPolynomial (loops.Words × ℤ) ℚ := MvPolynomial.X (w, 0)
    (∀ d : SweepAlgebra.oneColorDenominators loops.atPin, IsUnit (l d.val) ∧ IsUnit (r d.val)) ∧
      x ∈ SweepAlgebra.oneColorDenominators loops.atPin ∧
      ∀ n : ℕ, (l x - r x) ^ n * 1 ≠ 0 :=
  let ev := SweepAlgebra.oneColorPin loops.atPin
  let l : k →ₐ[ℚ] k ⊗[ℚ] k := Algebra.TensorProduct.includeLeft
  let r : k →ₐ[ℚ] k ⊗[ℚ] k := Algebra.TensorProduct.includeRight
  ⟨fun d =>
    have h : IsUnit (ev d.val) := isUnit_iff_ne_zero.mpr d.property.2
    ⟨h.map l, h.map r⟩,
   ⟨MvPolynomial.isWeightedHomogeneous_X ℚ Prod.snd (w, (0 : ℤ)), by
     simpa only [SweepAlgebra.mem_pinDenominators, SweepAlgebra.oneColorPin,
       AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, ite_true] using ht.ne_zero⟩,
   fun n => by simpa [SweepAlgebra.oneColorPin, Algebra.TensorProduct.includeLeft_apply,
     Algebra.TensorProduct.includeRight_apply] using sub_pow_ne_zero ht n⟩

end ExoticS4.PageEndPinTest

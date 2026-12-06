module

public import ExoticS4.Lib.Algebra.PoleRescaling
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Ring

/-!
# Polynomial relations under rescaling and reduction

In X l.2176–2196 (blueprint §3.2), the scaled numerators and the common
denominator acquire the same factor. Clearing denominators before reducing
shows that every relation of the original Laurent-series point survives
in the residue rational-function field.
-/

@[expose] public section

namespace ExoticS4.PoleRescaling

open MvPolynomial
open scoped PowerSeries LaurentSeries RatFunc

/-- Clearing a common denominator in a polynomial relation is compatible with
rescaling by a common nonzero factor. The coefficient reduction can kill that
factor: cancellation takes place before reduction. -/
private theorem transport_relation {ι R O F E : Type*} [CommRing R] [CommRing O] [IsDomain O]
    [Field F] [Field E] (embed : O →+* F) (hinj : Function.Injective embed) (red : O →+* E)
    (scale : O →+* O) (c : O) (hc : c ≠ 0) (coeff : R →+* O)
    (hcoeff : ∀ a, scale (coeff a) = coeff a)
    (D D' : O) (hD : scale D = c * D') (hD' : red D' ≠ 0)
    (A A' : ι → O) (hA : ∀ j, scale (A j) = c * A' j)
    (before : MvPolynomial ι R →+* F) (after : MvPolynomial ι R →+* E)
    (hC : ∀ a, before (C a) = embed (coeff a)) (hC' : ∀ a, after (C a) = red (coeff a))
    (hX : ∀ j, embed (A j) = embed D * before (X j))
    (hX' : ∀ j, red (A' j) = red D' * after (X j))
    (p : MvPolynomial ι R) (hp : before p = 0) : after p = 0 := by
  have clear (f : MvPolynomial ι R) : ∃ (n : ℕ) (u v : O),
      scale u = c ^ n * v ∧ embed u = embed D ^ n * before f ∧ red v = red D' ^ n * after f := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, coeff a, coeff a, by simp [hcoeff], by simp [hC], by simp [hC']⟩
    | add f g hf hg =>
      obtain ⟨n, u, v, hu, hf, hv⟩ := hf
      obtain ⟨m, w, z, hw, hg, hz⟩ := hg
      refine ⟨n + m, u * D ^ m + w * D ^ n, v * D' ^ m + z * D' ^ n, ?_, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, hu, hw, hD, mul_pow, pow_add]
        ring
      · simp only [map_add, map_mul, map_pow, hf, hg, pow_add]
        ring
      · simp only [map_add, map_mul, map_pow, hv, hz, pow_add]
        ring
    | mul_X f j hf =>
      obtain ⟨n, u, v, hu, hf, hv⟩ := hf
      refine ⟨n + 1, u * A j, v * A' j, ?_, ?_, ?_⟩
      · rw [map_mul, hu, hA, pow_succ]
        ring
      · rw [map_mul, hf, hX, pow_succ, map_mul]
        ring
      · rw [map_mul, hv, hX', pow_succ, map_mul]
        ring
  obtain ⟨n, u, v, hu, hup, hvp⟩ := clear p
  have hzero : u = 0 := hinj (by simpa only [hp, mul_zero, map_zero] using hup)
  have hvzero : v = 0 :=
    (mul_eq_zero.mp (by simpa only [hzero, map_zero] using hu.symm)).resolve_left (pow_ne_zero n hc)
  exact (mul_eq_zero.mp (by simpa only [hvzero, map_zero] using hvp.symm)).resolve_left
    (pow_ne_zero n hD')

variable {ι R O F k : Type*} [CommRing R] [CommRing O] [IsDomain O] [Field F] [Field k]

/-- The rational-function values obtained after reducing the scaled numerators. -/
noncomputable def reducedValue (res : O →+* k) (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) : RatFunc k :=
  algebraMap _ _ (reduced res b d A low) / RatFunc.X ^ d

/-- Every polynomial relation at the original Laurent-series point holds at the
reduced rational-function point. The given embedding can be the inclusion of
integral power series into the original Laurent-series field. -/
theorem relation_reducedValue (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed)
    (base : R →+* O) (res : O →+* k) (b : O) (hb : b ≠ 0) (hbr : res b = 0)
    (d : ℕ) (A : ι → O⟦X⟧) (low : ∀ j n, n < d → b ^ (d - n) ∣ (A j).coeff n)
    (before : MvPolynomial ι R →+* F)
    (hC : ∀ a, before (C a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) * before (X j))
    (p : MvPolynomial ι R) (hp : before p = 0) :
    eval₂Hom (RatFunc.C.comp (res.comp base))
      (fun j => reducedValue res b d (A j) (low j)) p = 0 := by
  let red := (HahnSeries.ofPowerSeries ℤ k).comp (PowerSeries.map res)
  let inc := algebraMap (RatFunc k) k⸨X⸩
  let out := eval₂Hom (RatFunc.C.comp (res.comp base))
    (fun j => reducedValue res b d (A j) (low j))
  have hredD : red (PowerSeries.X ^ d) = inc (RatFunc.X ^ d) := by
    change (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.map res (PowerSeries.X ^ d)) = _
    rw [map_pow, PowerSeries.map_X, map_pow, map_pow]
    exact congrArg (· ^ d) (PowerSeries.coe_X.trans RatFunc.coe_X.symm)
  have hinc : Function.Injective inc := inc.injective
  have hden : (RatFunc.X : RatFunc k) ^ d ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hc : PowerSeries.C (b ^ d) ≠ 0 :=
    fun h => pow_ne_zero d hb (PowerSeries.C_injective (h.trans (map_zero _).symm))
  apply hinc
  rw [map_zero]
  apply transport_relation embed hinj red (PowerSeries.rescale b) (PowerSeries.C (b ^ d))
    hc (PowerSeries.C.comp base) _ (PowerSeries.X ^ d) (PowerSeries.X ^ d) _ _ A
    (fun j => normalized b d (A j) (low j)) (fun j => rescale_eq _ _ _ _) before
    (inc.comp out) hC _ hX _ p hp
  · intro a
    ext n
    change (PowerSeries.coeff n) (PowerSeries.rescale b (PowerSeries.C (base a))) = _
    cases n <;> simp [PowerSeries.coeff_C]
  · rw [map_pow, PowerSeries.rescale_X, mul_pow, map_pow]
  · rw [hredD]
    exact fun h => hden (hinc (h.trans (map_zero _).symm))
  · intro a
    change inc (out (C a)) = (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.map res _)
    rw [RingHom.comp_apply, PowerSeries.map_C]
    change inc (eval₂Hom _ _ (C a)) = _
    rw [eval₂Hom_C]
    change inc (RatFunc.C (res (base a))) = _
    rw [← Polynomial.coe_C]
    exact (RatFunc.coe_coe _).symm
  · intro j
    change (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.map res _) =
      red (PowerSeries.X ^ d) * inc (out (X j))
    rw [← coe_reduced res b hbr d (A j) (low j), hredD, ← map_mul]
    change _ = inc (_ * eval₂Hom _ _ (X j))
    rw [eval₂Hom_X', reducedValue, mul_div_cancel₀ _ hden]
    exact RatFunc.coe_coe _

end ExoticS4.PoleRescaling

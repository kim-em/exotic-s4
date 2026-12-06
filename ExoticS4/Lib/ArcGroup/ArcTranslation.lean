module

public import ExoticS4.Lib.ArcGroup.ArcPresentation
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Arc translation through the marked localizations

Infinitesimal translation of a series is substitution by `X + ε` over the
square-zero extension. It acts on every coefficient relation and on the
inverses of both types of test (X l.6163–6177, 6417–6428).
-/

public noncomputable section

open scoped PowerSeries

namespace ExoticS4.ArcPresentation

open MvPolynomial TrivSqZeroExt

variable {k σ R : Type*} [CommRing k] [CommRing R] [Algebra k R]

private def shiftCoeff (f : R⟦X⟧) (n : ℕ) : TrivSqZeroExt R R :=
  (PowerSeries.coeff n f, PowerSeries.coeff n (PowerSeries.derivative f))

private def shiftSeries : R⟦X⟧ →ₐ[k] (TrivSqZeroExt R R)⟦X⟧ where
  toFun f := PowerSeries.mk (shiftCoeff f)
  map_zero' := by
    apply PowerSeries.ext (R := TrivSqZeroExt R R)
    intro n
    rw [PowerSeries.coeff_mk]
    apply TrivSqZeroExt.ext <;> simp [shiftCoeff]
  map_one' := by
    apply PowerSeries.ext (R := TrivSqZeroExt R R)
    intro n
    rw [PowerSeries.coeff_mk]
    cases n <;> apply TrivSqZeroExt.ext <;> simp [shiftCoeff, PowerSeries.coeff_one]
  map_add' f g := by
    apply PowerSeries.ext (R := TrivSqZeroExt R R)
    intro n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    apply TrivSqZeroExt.ext
    · rw [fst_add]
      simp [shiftCoeff]
    · rw [snd_add]
      simp [shiftCoeff]
  map_mul' f g := by
    apply PowerSeries.ext (R := TrivSqZeroExt R R)
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    apply TrivSqZeroExt.ext
    · simp only [fst_sum, PowerSeries.coeff_mk, shiftCoeff, fst_mk, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun i _ => (fst_mul (shiftCoeff f i.1) (shiftCoeff g i.2)).symm
    · have h : PowerSeries.derivative (f * g) =
          f * PowerSeries.derivative g + PowerSeries.derivative f * g := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]
      simp only [snd_sum, PowerSeries.coeff_mk, shiftCoeff, snd_mk, h, map_add,
        PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (DualNumber.snd_mul (shiftCoeff f i.1) (shiftCoeff g i.2)).symm
  commutes' r := by
    apply PowerSeries.ext (R := TrivSqZeroExt R R)
    intro n
    rw [PowerSeries.coeff_mk]
    cases n <;> apply TrivSqZeroExt.ext <;>
      simp [shiftCoeff, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, algebraMap_eq_inl']

private theorem coeff_shiftSeries (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shiftSeries (k := k) f) = shiftCoeff f n := by
  change PowerSeries.coeff n (PowerSeries.mk (shiftCoeff f)) = _
  exact PowerSeries.coeff_mk (R := TrivSqZeroExt R R) n _

variable (P : ArcPresentation k σ)

private theorem shiftSeries_aeval (a : P.Point R) (f : MvPolynomial σ k) :
    aeval (fun v => shiftSeries (k := k) (a.val v)) f =
      shiftSeries (k := k) (aeval a.val f) :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval a.val (shiftSeries (k := k) (R := R))).symm f

private def shiftInverse (b c : R) : TrivSqZeroExt R R := ⟨b, -(b * c * b)⟩

private theorem shift_mul_inverse (x b c : R) (h : x * b = 1) :
    (show TrivSqZeroExt R R from (x, c)) * shiftInverse b c = 1 := by
  apply TrivSqZeroExt.ext
  · exact h
  · change x * -(b * c * b) + c * b = 0
    rw [mul_neg, ← mul_assoc, ← mul_assoc, h, one_mul, neg_add_cancel]

/-- Move any test arc by an infinitesimal in the source. The specified inverses
are transported along with the ordinary coefficients and the first jets. -/
def Point.translate (a : P.Point R) : P.Point (TrivSqZeroExt R R) where
  val v := shiftSeries (a.val v)
  satisfies f := by rw [shiftSeries_aeval P, a.satisfies f, map_zero]
  ordinaryInv d := shiftInverse (a.ordinaryInv d)
    (PowerSeries.coeff 0 (PowerSeries.derivative (aeval a.val d.val)))
  ordinary_inv d := by
    rw [shiftSeries_aeval P]
    simpa only [coeff_shiftSeries, shiftCoeff] using
      shift_mul_inverse _ _ _ (a.ordinary_inv d)
  firstInv d := shiftInverse (a.firstInv d)
    (PowerSeries.coeff 1 (PowerSeries.derivative (aeval a.val d.val)))
  first_inv d := by
    rw [shiftSeries_aeval P]
    simpa only [coeff_shiftSeries, shiftCoeff] using
      shift_mul_inverse _ _ _ (a.first_inv d)

/-- Infinitesimal translation of the universal arc on the localized chart. -/
def translation : P.Ring →ₐ[k] TrivSqZeroExt P.Ring P.Ring :=
  ((Point.ofHom P (AlgHom.id k _)).translate P).eval P

/-- Equality on all coordinate coefficients determines a map from the arc
presentation, including its specified ordinary and first-jet inverses. -/
theorem algHom_ext_read {f g : P.Ring →ₐ[k] R}
    (h : ∀ v n, f (P.read (X v) n) = g (P.read (X v) n)) : f = g := by
  apply (P.pointsEquiv (R := R)).injective
  change Point.ofHom P f = Point.ofHom P g
  apply Point.ext_val
  exact funext fun v => PowerSeries.ext fun n => by
    simpa [Point.ofHom, read, coeff, series] using h v n

/-- The two coordinates of the universal translation on any coefficient. -/
theorem translation_read (f : MvPolynomial σ k) (n : ℕ) :
    P.translation (P.read f n) = ⟨P.read f n, P.read f (n + 1) * (n + 1)⟩ := by
  let a := Point.ofHom P (AlgHom.id k P.Ring)
  have ha (m : ℕ) : PowerSeries.coeff m (aeval a.val f) = P.read f m := by
    rw [← Point.eval_read P a, Point.eval_ofHom, AlgHom.id_apply]
  change (a.translate P).eval P (P.read f n) = _
  rw [Point.eval_read, Point.translate, shiftSeries_aeval P, coeff_shiftSeries, shiftCoeff,
    PowerSeries.coeff_derivative, ha, ha]

@[simp] theorem translation_fst (x : P.Ring) : (P.translation x).fst = x := by
  suffices (TrivSqZeroExt.fstHom k P.Ring P.Ring).comp P.translation = AlgHom.id k P.Ring by
    exact DFunLike.congr_fun this x
  exact P.algHom_ext_read fun v n => by
    change (P.translation (P.read (X v) n)).fst = _
    rw [translation_read, fst_mk, AlgHom.id_apply]

/-- The total arc derivative, on the ring with both kinds of denominator
already inverted (X l.6169–6177). -/
def derivative : Derivation k P.Ring P.Ring where
  toFun x := (P.translation x).snd
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul, mul_comm]

/-- The derivation sends the coefficient of order `n` to `n+1` times the
next one, on the ordinary and first-jet charts alike (X l.6169–6177). -/
theorem derivative_read (f : MvPolynomial σ k) (n : ℕ) :
    P.derivative (P.read f n) = P.read f (n + 1) * (n + 1) :=
  congrArg TrivSqZeroExt.snd (P.translation_read f n)

private def mapDual {S : Type*} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    TrivSqZeroExt R R →ₐ[k] TrivSqZeroExt S S where
  toFun x := (f x.fst, f x.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f x.fst y.fst) (map_add f x.snd y.snd)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f x.fst y.fst
    · change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
      simp only [map_add, map_mul]
  commutes' r := TrivSqZeroExt.ext (f.commutes r) (map_zero f)

/-- A coordinate substitution preserves the total arc derivative as soon as
it preserves the coefficients of those coordinates. The equality includes
all the inverses of tests appearing in the source presentation. -/
theorem derivative_natural {τ : Type*} (Q : ArcPresentation k τ) (g : σ → τ)
    (f : P.Ring →ₐ[k] Q.Ring)
    (hf : ∀ v n, f (P.read (X v) n) = Q.read (X (g v)) n) (x : P.Ring) :
    f (P.derivative x) = Q.derivative (f x) := by
  have commute : (mapDual f).comp P.translation = Q.translation.comp f := by
    apply P.algHom_ext_read
    intro v n
    simp only [AlgHom.comp_apply, hf, translation_read]
    change (f (P.read (X v) n), f (P.read (X v) (n + 1) * (n + 1))) = _
    rw [map_mul, map_add, map_natCast, map_one, hf, hf]
  exact congrArg (fun h : P.Ring →ₐ[k] TrivSqZeroExt Q.Ring Q.Ring => (h x).snd) commute

end ExoticS4.ArcPresentation

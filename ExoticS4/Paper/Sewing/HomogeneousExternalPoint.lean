import ExoticS4.Paper.Characters.PinGramMinor
import ExoticS4.Paper.Characters.ExternalIntegrality
import TauCeti.RingTheory.HahnSeries.Map
import ExoticS4.Paper.Sewing.ExternalLaurentPoint

/-!
# The individual pin test for external Laurent series

The homogeneous support prime gives the external point and the pin valuation
in the same field. Homogeneous coefficients of the external relations survive
passage to the homogeneous core (X 2116–2126, 2143–2177).
-/

namespace ExoticS4.Characters.MatchedCoordinateRing

open MatchedPoint SweepAlgebra
open scoped PowerSeries LaurentSeries

variable {k A : Type} [Field k] [CharZero k] [CommRing A] {B : BarGroups}

/-- Construct the input to `PinSeriesReading.mem_of_neg` for an external word
in the rational individual test (X 2143–2177). The Laurent relations at the
support prime need only be checked on generators of the relation ideal.
The grading preserves those equations at its homogeneous core. -/
theorem exists_pinSeriesReading_of_homogeneous_relations
    {𝒜 : ℤ → AddSubgroup A} [GradedRing 𝒜]
    (pin : MatchedPinData k B) (realizable : pin.Realizable)
    (tested : MvPolynomial.weightedHomogeneousSubmodule ℚ
      (Prod.snd : (Σ i, ExternalWord B i) × ℤ → ℤ) →+*ᵍ 𝒜)
    (hunit : ∀ f ∈ oneColorDenominators (fun w => SL2.tr (pin.ρ w.1 w.2.eval) ^ 2),
      IsUnit (tested f))
    (series : (Σ i, ExternalWord B i) → LaurentSeries A)
    (hcoeff : ∀ w n, (series w).coeff n = tested (MvPolynomial.X (w, n)))
    (q : Ideal A) [q.IsPrime]
    (relations : Set (MvPolynomial (Σ i, ExternalWord B i) ℚ))
    (hgen : RingHom.ker (externalPresentation B ℚ).toRingHom ≤ Ideal.span relations)
    (hrelations : ∀ f ∈ relations, ∀ n : ℤ,
      let r := (MvPolynomial.eval₂Hom
        (HahnSeries.C.comp (tested.toRingHom.comp MvPolynomial.C)) series f).coeff n
      r ∈ q ∧ r ∈ 𝒜 n)
    {ι : Type} [Finite ι] (word : ι → Σ i, ExternalWord B i)
    (generates : Algebra.adjoin ℚ (Set.range fun j =>
      squareSymbol (universal B ℚ) ℚ (word j).1 (word j).2) = ⊤)
    (w : Σ i, ExternalWord B i) :
    Nonempty (PinSeriesReading pin (fun n => (series w).coeff n) q) := by
  let trPin (w : Σ i, ExternalWord B i) := SL2.tr (pin.ρ w.1 w.2.eval) ^ 2
  let p := (q.homogeneousCore 𝒜).toIdeal
  let : p.IsPrime := Ideal.IsPrime.homogeneousCore ‹q.IsPrime›
  let L := AlgebraicClosure p.ResidueField
  obtain ⟨θ, hθ, O, c, hval, M, _, _, i, j, hpin⟩ :=
    exists_valuation_at_homogeneous_pin trPin tested hunit q
  let read := MvPolynomial.eval₂Hom
    (HahnSeries.C.comp (tested.toRingHom.comp MvPolynomial.C)) series
  let f := (HahnSeries.mapRingHom θ).comp read
  let present := (externalPresentation B ℚ).toRingHom
  have hpresent : Function.Surjective present := externalPresentation_surjective B ℚ
  have hker : RingHom.ker present ≤ RingHom.ker f := by
    apply hgen.trans (Ideal.span_le.mpr ?_)
    intro r hr
    change (read r).map θ = 0
    apply HahnSeries.coeff_injective
    funext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_zero]
    have hm : (read r).coeff n ∈ RingHom.ker θ := by
      rw [hθ]
      exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
        ⟨n, (hrelations r hr n).2⟩ (hrelations r hr n).1
    exact hm
  let point := present.liftOfSurjective hpresent ⟨f, hker⟩
  have point_eval (P : MvPolynomial (Σ i, ExternalWord B i) ℚ) :
      point (present P) = f P := present.liftOfSurjective_comp_apply hpresent ⟨f, hker⟩ P
  have word_point (w : Σ i, ExternalWord B i) :
      point (squareSymbol (universal B ℚ) ℚ w.1 w.2) = (series w).map θ := by
    simpa [present, externalPresentation, f, read, HahnSeries.mapRingHom_apply] using
      point_eval (MvPolynomial.X w)
  have bounds : ∀ a : ι, ∃ d : ℕ, ∀ e < -(d : ℤ), (series (word a)).coeff e = 0 := by
    intro a
    refine ⟨(series (word a)).order.natAbs, fun e he => ?_⟩
    apply HahnSeries.coeff_eq_zero_of_lt_order
    omega
  classical
  let := Fintype.ofFinite ι
  choose d hd using bounds
  let m := Finset.univ.sup d
  have hm (a : ι) : d a ≤ m := Finset.le_sup (Finset.mem_univ a)
  let scalars := c.comp (MvPolynomial.C : ℚ →+* MvPolynomial ((Σ i, ExternalWord B i) × ℤ) ℚ)
  refine ⟨{
    base := ℚ
    field := L
    pinField := M
    pinAlgebra := j.toAlgebra
    realizable := realizable
    index := ι
    word := word
    generates := generates
    integers := O
    scalars := scalars
    residue := i
    bound := m
    numerator := fun a => pinNumerator O c m (word a)
    point := point
    point_scalar := ?_
    point_generator := ?_
    low := ?_
    top := ?_
    eval := θ
    ker_le := hθ.le.trans (q.toIdeal_homogeneousCore_le 𝒜)
    element := squareSymbol (universal B ℚ) ℚ w.1 w.2
    reads := ?_ }⟩
  · intro r
    have h := point_eval (MvPolynomial.C r)
    simp only [present, externalPresentation, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_C, f, read, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      HahnSeries.mapRingHom_apply, HahnSeries.map_C] at h
    rw [h]
    simp only [integralSeries, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    exact congrArg (HahnSeries.C : L →+* L⸨X⸩)
      (RingHom.congr_fun hval (MvPolynomial.C r)).symm
  · intro a
    rw [word_point]
    apply HahnSeries.coeff_injective
    funext e
    rw [HahnSeries.map_coeff, coeff_pinNumerator_div O c m (word a) (fun n hn => ?_)]
    · exact (congrArg θ (hcoeff _ _)).trans
        (RingHom.congr_fun hval (MvPolynomial.X (word a, e))).symm
    · change (O.subtype.comp c) (MvPolynomial.X (word a, n)) = 0
      rw [RingHom.congr_fun hval (MvPolynomial.X (word a, n)), RingHom.comp_apply]
      change θ (tested (MvPolynomial.X (word a, n))) = 0
      rw [← hcoeff, hd a n (by have := hm a; omega), map_zero]
  · intro a n hn
    have hv := congrArg (PowerSeries.coeff n) (map_pinNumerator O c trPin i j hpin m (word a))
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hn.ne] at hv
    exact i.injective (hv.trans i.map_zero.symm)
  · intro a
    have hv := congrArg (PowerSeries.coeff m) (map_pinNumerator O c trPin i j hpin m (word a))
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl] at hv
    exact hv
  · intro n
    rw [word_point, HahnSeries.map_coeff]

end ExoticS4.Characters.MatchedCoordinateRing

module

public import ExoticS4.Lib.Algebra.Support
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Laurent trace relations at a support prime

F l.3088–3112 and X l.2044–2052 use one Laurent series per word.
Relations may be verified coefficient by coefficient on the supported object
before taking the residue-field point.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

variable {P A R S M : Type*} [CommRing P] [CommRing A] [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M]

private def mapLaurent (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

/-- To descend a Laurent reading at a prime, it suffices to check coefficient
vanishing there on generators of the relation ideal (F l.3088–3112). -/
theorem exists_laurentPoint_of_prime_span (present : P →+* A) (hsurj : Function.Surjective present)
    (read : P →+* LaurentSeries R) (q : PrimeSpectrum R)
    (s : Set P) (hgen : RingHom.ker present ≤ Ideal.span s)
    (relations : ∀ p ∈ s, ∀ n : ℤ, (read p).coeff n ∈ q.asIdeal) :
    ∃ χ : A →+* LaurentSeries q.asIdeal.ResidueField, ∀ p n,
      (χ (present p)).coeff n = algebraMap R q.asIdeal.ResidueField ((read p).coeff n) := by
  let f := (mapLaurent (algebraMap R q.asIdeal.ResidueField)).comp read
  have hker : RingHom.ker present ≤ RingHom.ker f := by
    apply hgen.trans (Ideal.span_le.mpr ?_)
    intro p hp
    change f p = 0
    apply HahnSeries.coeff_injective
    exact funext fun n => Ideal.algebraMap_residueField_eq_zero.mpr (relations p hp n)
  exact ⟨present.liftOfSurjective hsurj ⟨f, hker⟩, fun p n =>
    congrArg (fun x : LaurentSeries q.asIdeal.ResidueField => x.coeff n)
      (present.liftOfSurjective_comp_apply hsurj ⟨f, hker⟩ p)⟩

/-- Suppose the series readings of a polynomial presentation respect each relation
up to coefficientwise local nilpotence on the module. At a prime supporting that
module the readings descend to the presented algebra, with all their Laurent
coefficients given by residue-field specialization (F l.3088–3112, X l.2044–2052,
2116–2138). Taking the presented algebra to be the common external square-trace
algebra gives the point required before matched character realization. -/
theorem exists_laurentPoint_of_support (present : P →+* A) (hsurj : Function.Surjective present)
    (read : P →+* LaurentSeries R) (q : PrimeSpectrum R) (hq : q ∈ Module.support R M)
    (relations : ∀ p ∈ RingHom.ker present, ∀ n : ℤ, ∀ x : M,
      ∃ k : ℕ, ((read p).coeff n) ^ k • x = 0) :
    ∃ χ : A →+* LaurentSeries q.asIdeal.ResidueField, ∀ p n,
      (χ (present p)).coeff n = algebraMap R q.asIdeal.ResidueField ((read p).coeff n) :=
  exists_laurentPoint_of_prime_span present hsurj read q (RingHom.ker present)
    (by rw [Ideal.span_eq])
    (fun p hp n => mem_of_mem_support_of_locallyNilpotent (relations p hp n) hq)

end ExoticS4.SweepAlgebra

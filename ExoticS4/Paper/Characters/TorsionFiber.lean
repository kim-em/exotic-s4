module

public import ExoticS4.Paper.Characters.CyclotomicTrace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Torsion traces on dominant affine families

For the auxiliary points in Proposition 3.3, the word trace must have the form
`ζ + ζ⁻¹` while finitely many functions on the character curve remain nonzero.
A finite-type integral family dominant over the trace line is flat over that
line. Its nonempty principal opens therefore have open image.
-/

@[expose] public section

namespace ExoticS4.Characters

open Polynomial Ideal PrimeSpectrum

/-- On a dominant finite-type integral family over the word-trace line, any
finite collection of nonzero regular functions survives at a ground-field
point over a trace of a root of arbitrarily large prime order. -/
theorem exists_torsion_trace_on_family {k A : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra k[X] A]
    [IsScalarTower k k[X] A] [Algebra.FiniteType k[X] A]
    (hd : Function.Injective (algebraMap k[X] A)) (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max 2 N < p ∧ ∃ ζ : k, IsPrimitiveRoot ζ p ∧
      ∃ f : A →ₐ[k] k, f (algebraMap k[X] A X) = ζ + ζ⁻¹ ∧ ∀ a ∈ T, f a ≠ 0 := by
  classical
  let x := ∏ a ∈ T, a
  have hx : x ≠ 0 := Finset.prod_ne_zero_iff.mpr hT
  let : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Module.Flat k[X] A := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (by
    apply eq_bot_iff.mpr
    rintro a ⟨⟨r, hr⟩, h⟩
    change r • a = 0 at h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff _ hd).mpr (nonZeroDivisors.ne_zero hr)))
  let σ := PrimeSpectrum.comap (algebraMap k[X] A)
  let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hopen := isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := k[X]) (S := A)
    _ (isOpen_basicOpen (a := x))
  have hmem : σ η ∈ σ '' (basicOpen x : Set (PrimeSpectrum A)) := ⟨η, hx, rfl⟩
  obtain ⟨_, ⟨_, ⟨P, rfl⟩, rfl⟩, hP, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmem hopen
  obtain ⟨p, hp, hN, ζ, hζ, hs⟩ := exists_torsion_trace_on_open P
    (fun h ↦ hP (h ▸ Ideal.zero_mem _)) N
  let s := ζ + ζ⁻¹
  let I := RingHom.ker (evalRingHom s)
  let : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, hQI⟩ := hsub (show (⟨I, inferInstance⟩ : PrimeSpectrum k[X]) ∈ basicOpen P from hs)
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  obtain ⟨f, hf, hfx⟩ := TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical
    (k := k) (K := k) Q.asIdeal (x := x) (by rwa [Q.isPrime.isRadical.radical])
  have hXs : X - C s ∈ I := by
    change eval s (X - C s) = 0
    simp
  have hQa : algebraMap k[X] A (X - C s) ∈ Q.asIdeal := by
    change X - C s ∈ (σ Q).asIdeal
    rw [hQI]
    exact hXs
  have hh := hf hQa
  change f (algebraMap k[X] A (X - C s)) = 0 at hh
  rw [map_sub, map_sub, sub_eq_zero] at hh
  change f (algebraMap k[X] A X) = f (algebraMap k[X] A (algebraMap k k[X] s)) at hh
  rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at hh
  refine ⟨p, hp, hN, ζ, hζ, f, hh, ?_⟩
  exact Finset.prod_ne_zero_iff.mp (by simpa only [x, map_prod] using hfx)

end ExoticS4.Characters

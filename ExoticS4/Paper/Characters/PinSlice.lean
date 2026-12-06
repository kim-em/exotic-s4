module

public import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Slicing the residue model with varying traces

For X l.1523–1545 and l.1567–1590, a finite-type domain carrying the ordered residue pin,
with the test opens inverted, can be cut down to a curve preserving any finite list of
nonconstant traces. The construction uses a polynomial path in Noether normalization.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Polynomial

private theorem exists_polynomial_path {k : Type*} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) k) (hp : p ≠ 0) :
    ∃ path : MvPolynomial (Fin (n + 1)) k →ₐ[k] k[X],
      Function.Surjective path ∧ path p ≠ 0 ∧
      (Polynomial.aeval (0 : k)).comp path =
        MvPolynomial.aeval (fun _ : Fin (n + 1) ↦ (0 : k)) := by
  let zeroTail : MvPolynomial (Fin n) k →ₐ[k] k := MvPolynomial.aeval fun _ ↦ 0
  let path := (Polynomial.mapAlgHom zeroTail).comp
    ((MvPolynomial.finSuccEquiv k n).toAlgHom.comp
      (NoetherNormalization.varChange p).toAlgHom)
  refine ⟨path, ?_, ?_, ?_⟩
  · exact (Polynomial.map_surjective (f := zeroTail.toRingHom)
        (fun a ↦ ⟨MvPolynomial.C a, by simp [zeroTail]⟩)).comp
        ((MvPolynomial.finSuccEquiv k n).surjective.comp
          (NoetherNormalization.varChange p).surjective)
  · let q := MvPolynomial.finSuccEquiv k n (NoetherNormalization.varChange p p)
    have hq : IsUnit q.leadingCoeff := NoetherNormalization.varChange_leadingCoeff_isUnit p hp
    exact fun h ↦ (hq.map zeroTail.toRingHom).ne_zero <| by
      rw [← Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff _ hq]
      exact congrArg Polynomial.leadingCoeff h
  · apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases <;>
      simp [path, zeroTail, MvPolynomial.finSuccEquiv_X_zero,
        MvPolynomial.finSuccEquiv_X_succ,
        zero_pow (pow_ne_zero _ (by omega : 2 + p.totalDegree ≠ 0))]

private theorem aeval_ne_zero_map_zero_transcendental {k D E : Type*} [Field k]
    [CommRing D] [IsDomain D] [CommRing E] [Nontrivial E] [Algebra k D] [Algebra k E]
    (φ : D →ₐ[k] E) {x : D} {p : k[X]} (hnz : aeval x p ≠ 0)
    (hz : φ (aeval x p) = 0) : Transcendental k x := by
  intro h
  have ha : IsAlgebraic k (aeval x p) := by
    let x' : integralClosure k D := ⟨x, h.isIntegral⟩
    have h' : IsAlgebraic k ((integralClosure k D).val (aeval x' p)) :=
      (aeval x' p).property.isAlgebraic
    rwa [← Polynomial.aeval_algHom_apply] at h'
  obtain ⟨c, hc, hdvd⟩ := ha.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hnz)
  exact hc ((algebraMap k E).injective (by simpa [hz] using map_dvd φ hdvd))

private theorem exists_slice_of_normalization {k A ι : Type*} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Finite ι] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) k →ₐ[k] A) (hg : Function.Injective g) (hfin : g.Finite)
    (f : ι → A) (hf : ∀ i, Transcendental k (f i)) :
    ∃ (Q : Ideal A) (_ : Q.IsPrime) (j : k[X] →ₐ[k] A ⧸ Q),
      Function.Injective j ∧ j.Finite ∧
      ∀ i, Transcendental k (Ideal.Quotient.mkₐ k Q (f i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let R := MvPolynomial (Fin (n + 1)) k
  let : Algebra R A := g.toRingHom.toAlgebra
  have hR : Algebra.IsIntegral R A := ⟨hfin.to_isIntegral⟩
  choose H hmon hroot using (fun i ↦ hR.isIntegral (f i))
  let origin : R →ₐ[k] k := MvPolynomial.aeval fun _ ↦ 0
  let P (i : ι) : k[X] := (H i).map origin.toRingHom
  have hvalue (i : ι) : aeval (f i) (P i) ≠ 0 :=
    fun he ↦ hf i ⟨P i, ((hmon i).map origin.toRingHom).ne_zero, he⟩
  let J (i : ι) := Ideal.span ({aeval (f i) (P i)} : Set A)
  have hcontract (i : ι) : (J i).under R ≠ ⊥ :=
    (J i).under_ne_bot_of_integral_mem (hvalue i) (Ideal.subset_span (Set.mem_singleton _))
      (hR.isIntegral _)
  choose r hr hr0 using fun i ↦ ((J i).under R).ne_bot_iff.mp (hcontract i)
  obtain ⟨path, hsurj, hprod, horigin⟩ := exists_polynomial_path (∏ i, r i)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i)
  rw [map_prod] at hprod
  let p := RingHom.ker path.toRingHom
  let p₀ := RingHom.ker origin.toRingHom
  have hp : p.IsPrime := RingHom.ker_isPrime path.toRingHom
  have hp₀ : p₀.IsPrime := RingHom.ker_isPrime origin.toRingHom
  change (Polynomial.aeval (0 : k)).comp path = origin at horigin
  have hp_le : p ≤ p₀ := by
    intro x hx
    change origin x = 0
    rw [← horigin, AlgHom.comp_apply, show path x = 0 from hx, map_zero]
  obtain ⟨Q, hQ, hQunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := A) p
    (calc RingHom.ker g.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hg
          _ ≤ p := bot_le)
  obtain ⟨Q₀, hQQ₀, hQ₀, hQ₀under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p₀ Q
    (hQunder ▸ hp_le)
  let q := Ideal.Quotient.mkₐ k Q
  let gQ := q.comp g
  have hker : RingHom.ker gQ.toRingHom = p := by
    ext x
    change Ideal.Quotient.mk Q (g x) = 0 ↔ x ∈ p
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hQunder]
    rfl
  let j := path.liftOfSurjective hsurj gQ hker.ge
  have hj : j.comp path = gQ := path.liftOfSurjective_comp hsurj gQ hker.ge
  have hj_inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ RingHom.ker gQ.toRingHom := by
      change gQ x = 0
      rwa [← hj]
    change x ∈ p
    rwa [← hker]
  have hj_fin : j.Finite := by
    apply AlgHom.Finite.of_comp_finite (f := path)
    rw [hj]
    exact (AlgHom.Finite.of_surjective q (Ideal.Quotient.mkₐ_surjective k Q)).comp hfin
  let q₀ := Ideal.Quotient.mkₐ k Q₀
  let φ := q.liftOfSurjective (Ideal.Quotient.mkₐ_surjective k Q) q₀
    (by simpa [q, q₀] using hQQ₀)
  have hscalar : (algebraMap k (A ⧸ Q₀)).comp origin.toRingHom =
      q₀.toRingHom.comp (algebraMap R A) := by
    apply RingHom.ext
    intro x
    have hx : x - MvPolynomial.C (origin x) ∈ p₀ := by
      change origin (x - MvPolynomial.C (origin x)) = 0
      rw [map_sub, show MvPolynomial.C (origin x) = algebraMap k R (origin x) from rfl,
        origin.commutes]
      exact sub_self _
    rw [← hQ₀under] at hx
    have hz : q₀ (g (x - MvPolynomial.C (origin x))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [map_sub, map_sub, MvPolynomial.algHom_C, q₀.commutes, sub_eq_zero] at hz
    exact hz.symm
  refine ⟨Q, hQ, j, hj_inj, hj_fin, fun i ↦
    aeval_ne_zero_map_zero_transcendental φ (p := P i) ?_ ?_⟩
  · rw [Polynomial.aeval_algHom_apply]
    intro hz
    have hJ : J i ≤ Q := Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hrQ : r i ∈ Q.under R := hJ (hr i)
    have hrp : r i ∈ p := hQunder ▸ hrQ
    exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ _) hrp
  · rw [Polynomial.aeval_algHom_apply, AlgHom.liftOfSurjective_apply,
      ← Polynomial.aeval_algHom_apply]
    change aeval (q₀.toRingHom (f i)) ((H i).map origin.toRingHom) = 0
    rw [← Polynomial.map_aeval_eq_aeval_map hscalar]
    exact congrArg q₀ (hroot i) |>.trans (map_zero q₀)

/-- The open residue model in X l.1523–1545 admits a single affine curve quotient
on which every trace in the finite list varies. The quotient map specializes all
coordinates of `A`, including the matrix and eigenvalue coordinates. -/
theorem exists_pin_slice {k A ι : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Finite ι] [Nonempty ι]
    (f : ι → A) (hf : ∀ i, Transcendental k (f i)) :
    ∃ (Q : Ideal A) (_ : Q.IsPrime) (j : k[X] →ₐ[k] A ⧸ Q),
      Function.Injective j ∧ j.Finite ∧
      ∀ i, Transcendental k (Ideal.Quotient.mkₐ k Q (f i)) := by
  classical
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  cases n with
  | zero =>
    have hcomp : g.comp (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toAlgHom =
        Algebra.ofId k A := by
      ext
    have h : (Algebra.ofId k A).Finite := by
      rw [← hcomp]
      exact hfin.comp (AlgHom.Finite.of_surjective _
        (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.surjective)
    have : Module.Finite k A := RingHom.finite_algebraMap.mp h
    exact (hf (Classical.choice ‹Nonempty ι›) (IsAlgebraic.of_finite k _)).elim
  | succ n => exact exists_slice_of_normalization g hg hfin f hf

end ExoticS4.Characters.Marking

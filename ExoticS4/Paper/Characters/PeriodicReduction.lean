module

public import ExoticS4.Paper.Characters.JointTorsionPoints
public import ExoticS4.Paper.Characters.CyclotomicReduction
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Common finite reductions of periodic peripheral representations

For Proposition 3.3, the two periodic points and all specified integral tests must
specialize at the same place. We take a closed point of the finite-type integral
model after excluding the bad tests and the small residue characteristics.
-/

@[expose] public section

namespace ExoticS4.Characters.DoubleTwist

private theorem jacobson_int : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases e : I = ⊥
  · subst I
    apply Ideal.eq_jacobson_iff_notMem.mpr
    intro x hx
    have hne : x ≠ 0 := hx
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
    have hpmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime hpi.ne_zero).mpr hpi).isMaximal (by simpa using hpi.ne_zero)
    refine ⟨Ideal.span {(p : ℤ)}, ⟨bot_le, hpmax⟩, ?_⟩
    intro h
    have hd := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp h)
    exact (by omega : x.natAbs < p).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd)
  · have := hI.isMaximal e
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- In a finite-type characteristic-zero domain over `ℤ`, a nonzero test survives at a
closed point with finite residue field and arbitrarily large residue characteristic. -/
theorem exists_finite_residue_preserving {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] {d : A} (hd : d ≠ 0) (B : ℕ) :
    ∃ (I : Ideal A) (_hI : I.IsMaximal), letI := Ideal.Quotient.field I
      Finite (A ⧸ I) ∧ B < ringChar (A ⧸ I) ∧ Ideal.Quotient.mk I d ≠ 0 := by
  have h : d * (B.factorial : A) ≠ 0 := mul_ne_zero hd (Nat.cast_ne_zero.mpr B.factorial_ne_zero)
  have : IsJacobsonRing ℤ := jacobson_int
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨I, ⟨_, hI⟩, hbad⟩ := Ideal.eq_jacobson_iff_notMem.mp
    (hJ.out Ideal.isRadical_bot) (d * (B.factorial : A)) h
  let F := A ⧸ I
  let := Ideal.Quotient.field I
  have : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hpos : ringChar F ≠ 0 := by
    intro e
    have := (CharP.ringChar_zero_iff_CharZero (R := F)).mp e
    exact Int.not_isField (isField_of_isIntegral_of_isField
      (show Function.Injective (algebraMap ℤ F) from Int.cast_injective) (Field.toIsField F))
  let p := ringChar F
  have : NeZero p := ⟨hpos⟩
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  have : Module.Finite (ZMod p) F := Module.Finite.of_restrictScalars_finite ℤ _ _
  have hf : Finite F := Module.finite_of_finite (ZMod p)
  have hh : Ideal.Quotient.mk I (d * (B.factorial : A)) ≠ 0 :=
    fun e ↦ hbad (Ideal.Quotient.eq_zero_iff_mem.mp e)
  rw [map_mul, map_natCast] at hh
  refine ⟨I, hI, hf, ?_, (mul_ne_zero_iff.mp hh).1⟩
  by_contra! hle
  exact (mul_ne_zero_iff.mp hh).2 ((ringChar.spec F B.factorial).mpr
    (Nat.dvd_factorial (Nat.pos_of_ne_zero hpos) hle))

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "SLmap" => Matrix.SpecialLinearGroup.map (n := Fin 2)

/-- Two peripheral representations are related by actual reduction of both meridian
matrices and the longitude parameter in a common integral model. -/
def IsPeripheralReduction {K F : Type*} [Field K] [Field F] {n m : ℤ}
    (A : Subalgebra ℤ K) (φ : A →+* F) (x : PeripheralRepresentation K n m)
    (y : PeripheralRepresentation F n m) : Prop :=
  ∃ (U V : SL₂ A) (H : A), SLmap A.val.toRingHom U = x.u ∧
    SLmap A.val.toRingHom V = x.v ∧ A.val H = x.h ∧
    SLmap φ U = y.u ∧ SLmap φ V = y.v ∧ φ H = y.h

private theorem map_trace {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : SL₂ R) :
    φ (SL2.tr u) = SL2.tr (SLmap φ u) := by
  simp [SL2.tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map]

private theorem map_word_trace {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u v : SL₂ R) : φ (SL2.tr (w u v)) = SL2.tr (w (SLmap φ u) (SLmap φ v)) := by
  rw [map_trace]
  simp only [w, map_mul, map_inv, map_pow]

/-- **Common good reduction of the two periodic points of Proposition 3.3.**
The two given representations specialize together at one closed point of a finitely
generated integral model. The residue field is finite of arbitrarily large
characteristic, both word periods are preserved, and all supplied integral
nonvanishing tests on the four peripheral coordinates survive. -/
theorem exists_common_periodic_reduction {K : Type u} [Field K] [CharZero K]
    {n m : Fin 2 → ℤ} (x : ∀ i, PeripheralRepresentation K (n i) (m i))
    (r : Fin 2 → ℕ) (hr : ∀ i, 2 < r i) (hx : ∀ i, (x i).HasPeriodicWord (r i))
    (T : Finset (MvPolynomial (Fin 4) ℤ)) (hT : ∀ P ∈ T,
      MvPolynomial.aeval ![(x 0).point.1, (x 1).point.1, (x 0).h, (x 1).h] P ≠ 0) (B : ℕ) :
    ∃ (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
      letI := Ideal.Quotient.field I
      Finite (A ⧸ I) ∧ max B (max (r 0) (r 1)) < ringChar (A ⧸ I) ∧
        ∃ y : ∀ i, PeripheralRepresentation (A ⧸ I) (n i) (m i),
          (∀ i, IsPeripheralReduction A (Ideal.Quotient.mk I) (x i) (y i)) ∧
          (∀ i, (y i).HasPeriodicWord (r i)) ∧ ∀ P ∈ T,
            MvPolynomial.aeval ![(y 0).point.1, (y 1).point.1, (y 0).h, (y 1).h] P ≠ 0 := by
  classical
  choose ζ hζ htrace _ using hx
  let entries (a : Fin 2 → SL₂ K) :=
    Set.range (fun ij : Fin 2 × Fin 2 × Fin 2 ↦ (a ij.1).val ij.2.1 ij.2.2)
  let A := Algebra.adjoin ℤ ((entries (fun i ↦ (x i).u) ∪ entries (fun i ↦ (x i).v)) ∪
    (Set.range (fun i ↦ (x i).h) ∪ Set.range ζ))
  have hA : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite
    (((Set.finite_range _).union (Set.finite_range _)).union
      ((Set.finite_range _).union (Set.finite_range _)))
  choose U V H d hU hV hH hd hmodel using fun i ↦ exists_integral_peripheral_model (x i) A
    (fun j t ↦ Algebra.subset_adjoin (Or.inl (Or.inl ⟨(i, j, t), rfl⟩)))
    (fun j t ↦ Algebra.subset_adjoin (Or.inl (Or.inr ⟨(i, j, t), rfl⟩)))
    (Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩)))
  let Z (i : Fin 2) : A := ⟨ζ i, Algebra.subset_adjoin (Or.inr (Or.inr ⟨i, rfl⟩))⟩
  have hZ (i : Fin 2) : IsPrimitiveRoot (Z i) (r i) :=
    (show IsPrimitiveRoot (A.val (Z i)) (r i) from hζ i).of_map_of_injective Subtype.val_injective
  have htr (i : Fin 2) : A.val (SL2.tr (U i)) = (x i).point.1 := by
    change A.val.toRingHom _ = SL2.tr ((x i).u)
    rw [map_trace, hU]
  let test (P : MvPolynomial (Fin 4) ℤ) :=
    MvPolynomial.aeval ![SL2.tr (U 0), SL2.tr (U 1), H 0, H 1] P
  have htest (P) (hP : P ∈ T) : test P ≠ 0 := by
    intro e
    have eq := congrArg A.val e
    change A.val (MvPolynomial.aeval _ P) = A.val 0 at eq
    rw [eval_four_map, htr, htr, hH, hH, map_zero] at eq
    exact hT P hP eq
  obtain ⟨I, hI, hf, hbound, hnonzero⟩ := exists_finite_residue_preserving
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i))
      (Finset.prod_ne_zero_iff.mpr htest)) (max B (max (r 0) (r 1)))
  let F := A ⧸ I
  let := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  rw [map_mul, map_prod, map_prod] at hnonzero
  obtain ⟨hdφ, htφ⟩ := mul_ne_zero_iff.mp hnonzero
  choose y hyu hyv hyh using fun i ↦ hmodel i F φ
    (Finset.prod_ne_zero_iff.mp hdφ i (Finset.mem_univ _))
  refine ⟨A, hA, I, hI, hf, hbound, y, fun i ↦
    ⟨U i, V i, H i, hU i, hV i, hH i, (hyu i).symm, (hyv i).symm, (hyh i).symm⟩, ?_, ?_⟩
  · intro i
    have hi : r i < ringChar F := by fin_cases i <;> dsimp [F] <;> omega
    have hrpos : 0 < r i := (by have := hr i; omega)
    have : NeZero ((r i : ℕ) : F) :=
      ⟨fun e ↦ hi.not_ge (Nat.le_of_dvd hrpos ((ringChar.spec F _).mp e))⟩
    have hroot := isPrimitiveRoot_specialize φ (hZ i)
    have hzero := hroot.ne_zero hrpos.ne'
    have hword : SL2.tr (w (U i) (V i)) * Z i = Z i ^ 2 + 1 := by
      apply (show Function.Injective A.val.toRingHom from Subtype.val_injective)
      rw [map_mul, map_word_trace, hU, hV, htrace, map_add, map_pow, map_one]
      change (ζ i + (ζ i)⁻¹) * ζ i = ζ i ^ 2 + 1
      rw [add_mul, inv_mul_cancel₀ ((hζ i).ne_zero hrpos.ne'), pow_two]
    have hres := congrArg φ hword
    rw [map_mul φ, map_add φ, map_pow φ, map_one φ, map_word_trace φ, ← hyu i, ← hyv i] at hres
    have htrace' : SL2.tr (w (y i).u (y i).v) = φ (Z i) + (φ (Z i))⁻¹ := by
      apply mul_right_cancel₀ hzero
      simpa only [add_mul, inv_mul_cancel₀ hzero, ← pow_two] using hres
    have hne2 : (φ (Z i)) ^ 2 ≠ 1 := fun e ↦ (hr i).not_ge
      (Nat.le_of_dvd (by decide) ((hroot.pow_eq_one_iff_dvd 2).mp e))
    exact ⟨_, hroot, htrace', SL2.pow_eq_one_of_eigenvalue _ hne2 htrace' hroot.pow_eq_one⟩
  · intro P hP
    have hh := Finset.prod_ne_zero_iff.mp htφ P hP
    change (Ideal.Quotient.mkₐ ℤ I) (MvPolynomial.aeval _ P) ≠ 0 at hh
    rw [eval_four_map] at hh
    change MvPolynomial.aeval ![φ (SL2.tr (U 0)), φ (SL2.tr (U 1)), φ (H 0), φ (H 1)] P ≠ 0 at hh
    simpa only [map_trace, ← hyu, ← hyh, PeripheralRepresentation.point] using hh

end ExoticS4.Characters.DoubleTwist

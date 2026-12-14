module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Character
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.TensorProduct.Nontrivial
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Specialization at the pin from a homogeneous prime

For the one-centre test of Theorem 5.A (X 2143–2157), the tested coefficients
form a graded ring. Its pin kills homogeneous elements of nonzero degree.
Only degree-zero tests with nonzero value at the pin have to become units.
-/

@[expose] public section

namespace ExoticS4.Characters

open DirectSum SweepAlgebra
open scoped TensorProduct

universe u v

variable {D : Type*} {A : Type u} {K : Type v} [CommRing D] [CommRing A] [Field K]
    {σ τ : Type*} [SetLike σ D] [AddSubmonoidClass σ D] [SetLike τ A] [AddSubmonoidClass τ A]
    {𝒟 : ℤ → σ} {𝒜 : ℤ → τ} [GradedRing 𝒟] [GradedRing 𝒜]

/-- In the individual test (X 2143–2154), the contraction of the homogeneous
core of the support prime lies in the kernel of evaluation at the pin. -/
theorem homogeneousCore_comap_le_pinKernel
    (tested : 𝒟 →+*ᵍ 𝒜) (pin : D →+* K)
    (hpin : ∀ {n : ℤ}, n ≠ 0 → ∀ {a}, a ∈ 𝒟 n → pin a = 0)
    (hunit : ∀ {a}, a ∈ 𝒟 0 → pin a ≠ 0 → IsUnit (tested a))
    (q : Ideal A) [q.IsPrime] :
    ((q.homogeneousCore 𝒜).toIdeal.comap tested.toRingHom) ≤ RingHom.ker pin := by
  classical
  intro a ha
  have parts (n : ℤ) : tested (decompose 𝒟 a n) ∈ q := by
    rw [tested.map_directSumDecompose]
    exact q.toIdeal_homogeneousCore_le 𝒜
      (((q.homogeneousCore 𝒜).isHomogeneous.mem_iff 𝒜).mp ha n)
  have vanishes (n : ℤ) : pin (decompose 𝒟 a n) = 0 := by
    by_cases hn : n = 0
    · subst n
      by_contra h
      exact q.notMem_of_isUnit (hunit (decompose 𝒟 a 0).property h) (parts 0)
    · exact hpin hn (decompose 𝒟 a n).property
  rw [RingHom.mem_ker, ← sum_support_decompose 𝒟 a, map_sum]
  exact Finset.sum_eq_zero fun n _ => vanishes n

private theorem exists_common_algClosed_field {L : Type u} [Field L]
    (pin : D →+* K) (residue : D →+* L) (hker : RingHom.ker residue = RingHom.ker pin) :
    ∃ (M : Type (max u v)) (_ : Field M) (_ : IsAlgClosed M)
      (i : L →+* M) (j : K →+* M), i.comp residue = j.comp pin := by
  let J := RingHom.ker pin
  let : J.IsPrime := RingHom.ker_isPrime pin
  let f := Ideal.ResidueField.lift J residue hker.ge (by
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hx
    change x ∈ RingHom.ker pin
    rw [← hker]
    exact h)
  let g := Ideal.ResidueField.lift J pin le_rfl (by
    intro x hx
    exact isUnit_iff_ne_zero.mpr hx)
  let : Algebra J.ResidueField L := f.toAlgebra
  let : Algebra J.ResidueField K := g.toAlgebra
  let R := L ⊗[J.ResidueField] K
  let : Nontrivial R :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
      J.ResidueField L K f.injective g.injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  let : m.IsPrime := hm.isPrime
  let M := AlgebraicClosure m.ResidueField
  let quot : R →+* M := (algebraMap m.ResidueField M).comp (algebraMap R m.ResidueField)
  let i : L →+* R := Algebra.TensorProduct.includeLeftRingHom
  let j : K →+* R := Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨M, inferInstance, inferInstance, quot.comp i, quot.comp j, RingHom.ext fun x => ?_⟩
  have hf : f (algebraMap D J.ResidueField x) = residue x := Ideal.ResidueField.lift_algebraMap ..
  have hg : g (algebraMap D J.ResidueField x) = pin x := Ideal.ResidueField.lift_algebraMap ..
  change quot (i (residue x)) = quot (j (pin x))
  rw [← hf, ← hg]
  exact congrArg quot ((Algebra.TensorProduct.includeRight (R := J.ResidueField)
    (A := L) (B := K)).commutes (algebraMap D J.ResidueField x)).symm

/-- At the homogeneous support prime (X 2143–2161), the images of the tested
coefficients lie in one valuation ring in the algebraic closure of the support
field. Their residues and the prescribed pin values agree in a common
algebraically closed extension of the residue field and the pin field. -/
theorem exists_valuation_at_homogeneous_pin {W : Type*} [CharZero K] (pinnedTrace : W → K)
    (tested : MvPolynomial.weightedHomogeneousSubmodule ℚ (Prod.snd : W × ℤ → ℤ) →+*ᵍ 𝒜)
    (hunit : ∀ f ∈ oneColorDenominators pinnedTrace, IsUnit (tested f))
    (q : Ideal A) [q.IsPrime] :
    let p := (q.homogeneousCore 𝒜).toIdeal
    let : p.IsPrime := Ideal.IsPrime.homogeneousCore ‹q.IsPrime›
    ∃ θ : A →+* AlgebraicClosure p.ResidueField, RingHom.ker θ = p ∧
      ∃ (O : ValuationSubring (AlgebraicClosure p.ResidueField)) (c : MvPolynomial (W × ℤ) ℚ →+* O),
        O.subtype.comp c = θ.comp tested.toRingHom ∧
        ∃ (M : Type (max u v)) (_ : Field M) (_ : IsAlgClosed M)
          (i : IsLocalRing.ResidueField O →+* M) (j : K →+* M),
          i.comp ((IsLocalRing.residue O).comp c) = j.comp (oneColorPin pinnedTrace).toRingHom := by
  dsimp only
  let pin := (oneColorPin pinnedTrace).toRingHom
  let p := (q.homogeneousCore 𝒜).toIdeal
  let : p.IsPrime := Ideal.IsPrime.homogeneousCore ‹q.IsPrime›
  let L := AlgebraicClosure p.ResidueField
  let θ : A →+* L := (algebraMap p.ResidueField L).comp (algebraMap A p.ResidueField)
  have hθ : RingHom.ker θ = p := by
    simp [θ, RingHom.ker_comp_of_injective _ (algebraMap p.ResidueField L).injective]
  let f := θ.comp tested.toRingHom
  have hker : RingHom.ker f ≤ RingHom.ker pin := by
    change (RingHom.ker θ).comap tested.toRingHom ≤ RingHom.ker pin
    rw [hθ]
    let _ := MvPolynomial.weightedGradedAlgebra ℚ (Prod.snd : W × ℤ → ℤ)
    refine homogeneousCore_comap_le_pinKernel tested pin (fun {_} hn {_} hf => ?_)
      (fun hf hne => hunit _ ⟨hf, hne⟩) q
    exact ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hf).eval₂_eq_zero hn
      (algebraMap ℚ K) fun w hw => ite_eq_right hw
  let : (RingHom.ker pin).IsPrime := RingHom.ker_isPrime pin
  obtain ⟨O, hmem, hnon⟩ :=
    f.exists_valuationSubring_mem_and_mem_nonunits_iff (RingHom.ker pin) hker
  let c := f.codRestrict O.toSubring hmem
  refine ⟨θ, hθ, O, c, rfl, exists_common_algClosed_field pin _ (Ideal.ext fun a => ?_)⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  exact hnon a

end ExoticS4.Characters

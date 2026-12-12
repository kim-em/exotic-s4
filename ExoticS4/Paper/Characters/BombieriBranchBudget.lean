module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Ramification
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Equiv
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Uniform loss of ramified fibers

For a fixed separable cover of the affine parameter line, the ramified places
on the geometric fibers cost at most the degree of one divisor on the original
cover. This bound is independent of any further finite extension of constants
(Bombieri §III, X l.1537–1545).
-/

public section

namespace ExoticS4.Characters.Bombieri

open TauCeti AlgebraicGeometry

/-- The degree of the reduced ramification divisor is a uniform budget for all
constant extensions. Given one distinct lift for each parameter, removing the
ramified lifts costs at most this budget (X l.1537–1545). -/
theorem exists_uniform_ramification_budget {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ R : ℕ, ∀ (L A I : Type*) [Field L] [Field A] [Algebra k L] [FiniteDimensional k L]
      [Algebra k A] [Algebra L A] [Algebra F A] [IsScalarTower k L A] [IsScalarTower k F A]
      [Algebra (RatFunc L) A] [IsScalarTower L (RatFunc L) A] [Fintype I]
      (_hcomp : constantCompositum F L A = ⊤)
      (_hX : algebraMap F A (algebraMap (RatFunc k) F RatFunc.X) =
        algebraMap (RatFunc L) A RatFunc.X) (P : I → Place L A), Function.Injective P →
        Fintype.card I ≤ Nat.card {i : I // (P i).ramificationIdx (RatFunc L) = 1} + R := by
  classical
  let hF := (IsFunctionField.ratFunc k).finite_extension (E := F)
  let T := (Place.finite_setOf_ramificationIdx_ne_one (k' := k) (F' := F) k (RatFunc k)
    (IsFunctionField.ratFunc k)).toFinset
  let D : Divisor k F := WeilDivisor.ofFinset T
  refine ⟨(Divisor.degree D).toNat, ?_⟩
  intro L A I _ _ _ _ _ _ _ _ _ _ _ _ hcomp hX P hinj
  have : FiniteDimensional F A := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have : FiniteDimensional (RatFunc L) A :=
    finiteDimensional_ratFunc_of_constantCompositum_eq_top hcomp hX
  let D' := Divisor.conorm L A D
  have hcard := Divisor.card_support_le_degree (hF.of_constantCompositum_eq_top hcomp)
    (Divisor.conorm_nonneg (k' := L) (F' := A) (WeilDivisor.ofFinset_nonneg T))
  change (D'.support.card : ℤ) ≤ Divisor.degree D' at hcard
  rw [Divisor.degree_conorm_of_constantCompositum_eq_top hF hex hcomp D] at hcard
  have hsup (i : I) (hi : (P i).ramificationIdx (RatFunc L) ≠ 1) : P i ∈ D'.support := by
    apply (Divisor.mem_support_conorm_iff ..).mpr
    rw [WeilDivisor.support_ofFinset]
    simpa only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      ← Place.ramificationIdx_ratFunc_eq_of_constantCompositum_eq_top hcomp hX] using hi
  have hbad : (Finset.univ.filter fun i ↦ (P i).ramificationIdx (RatFunc L) ≠ 1).card ≤
      D'.support.card := Finset.card_le_card_of_injOn P
        (fun i hi ↦ hsup i (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ hinj h)
  have htotal := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : I ↦ (P i).ramificationIdx (RatFunc L) = 1)
  rw [Finset.card_univ] at htotal
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : D'.support.card ≤ (Divisor.degree D).toNat := by
    exact_mod_cast hcard.trans (Int.self_le_toNat _)
  rw [← htotal]
  exact Nat.add_le_add_left (hbad.trans hR) _

/-- A finite family of places splits over a single extension of the constants.
Its degree can simultaneously be made divisible by any specified positive d,
as required for the periods of the twists (Bombieri §III, X l.1537–1545). -/
theorem exists_simultaneous_rational_lifts {k F I : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] [Finite I] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : I → Place k F) {d : ℕ} (hd : 0 < d) :
    ∃ (A : IntermediateField F (AlgebraicClosure F)) (L : IntermediateField k A),
      FiniteDimensional k L ∧ IsGalois k L ∧ d ∣ Module.finrank k L ∧
        constantCompositum F L A = ⊤ ∧
        ∃ Q : I → Place L A, (∀ i, (Q i).restrict k F = P i) ∧ ∀ i, (Q i).degree = 1 := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨f, _, hf, hdeg⟩ := exists_monic_irreducible_natDegree_eq k d hd
  let V := Place.adicOfIrreducible hf
  let hK := IsFunctionField.ratFunc k
  obtain ⟨A, L, hL, hnL, hsL, hcomp, hPs, hV⟩ :=
    Place.exists_constantCompositum_eq_top_nonempty_algHom hF hK (Finset.univ.image P) {V}
      (fun R _ ↦ by have := R.finiteDimensional_residueField hF; infer_instance)
      (fun R _ ↦ by have := R.finiteDimensional_residueField hK; infer_instance)
  have : FiniteDimensional F A := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have hA := hF.of_constantCompositum_eq_top hcomp
  have dV : V.degree = d := (Place.degree_adicOfIrreducible hf).trans hdeg
  have := V.finiteDimensional_residueField hK
  have : Finite L := Module.finite_of_finite k
  have hdiv := (_root_.FiniteField.nonempty_algHom_iff_finrank_dvd).mp (hV V (by simp))
  rw [← Place.degree_eq_finrank, dV] at hdiv
  choose Q hQ using fun i ↦ Place.restrict_surjective_of_finiteDimensional hF hA (P i)
  refine ⟨A, L, hL, ⟨⟩, hdiv, hcomp, Q, hQ, fun i ↦ ?_⟩
  apply Place.degree_eq_one_of_constantCompositum_eq_top hF hex hcomp
  rw [show (Q i).restrict k F = P i from hQ i]
  exact (hPs (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))).some

/-- Every rational affine parameter has a rational lift after one finite extension
of constants of prescribed divisibility. The coefficients of the linear place
extend along the embedding of the original constants (X l.1537–1545). -/
theorem exists_rational_parameter_lifts {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] (hex : IsIntegrallyClosedIn k F) {d : ℕ} (hd : 0 < d) :
    ∃ (A : IntermediateField F (AlgebraicClosure F)) (L : IntermediateField k A),
      FiniteDimensional k L ∧ IsGalois k L ∧ d ∣ Module.finrank k L ∧
        constantCompositum F L A = ⊤ ∧ ∃ Q : k → Place L A, (∀ a, (Q a).degree = 1) ∧
          ∀ a, ((Q a).restrict k F).restrict k (RatFunc k) =
            Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
  let hK := IsFunctionField.ratFunc k
  let hF := hK.finite_extension (E := F)
  choose P hP using fun a : k ↦ Place.restrict_surjective_of_finiteDimensional hK hF
    (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
  obtain ⟨A, L, hL, hgal, hdiv, hcomp, Q, hQ, hdeg⟩ :=
    exists_simultaneous_rational_lifts hF hex P hd
  refine ⟨A, L, hL, hgal, hdiv, hcomp, Q, hdeg, ?_⟩
  intro a
  rw [hQ]
  exact hP a

/-- The linear parameter under a lifted place extends along the map of constants
(X l.1537–1545). -/
theorem parameter_after_constant_extension {k L F A : Type*} [Field k] [PerfectField k]
    [Field L] [Field F] [Field A] [Algebra k L] [FiniteDimensional k L]
    [Algebra k F] [Algebra k A] [Algebra L A] [Algebra F A]
    [IsScalarTower k L A] [IsScalarTower k F A]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    [Algebra (RatFunc L) A] [IsScalarTower L (RatFunc L) A] [FiniteDimensional (RatFunc L) A]
    [FiniteDimensional F A] (hcomp : constantCompositum F L A = ⊤)
    (hX : algebraMap F A (algebraMap (RatFunc k) F RatFunc.X) = algebraMap (RatFunc L) A RatFunc.X)
    (Q : Place L A) (a : k) (hP : (Q.restrict k F).restrict k (RatFunc k) =
      Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)) :
    Q.restrict L (RatFunc L) =
      Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (algebraMap k L a)) := by
  have ho := Place.ord_restrict_algebraMap_eq_of_constantCompositum_eq_top hcomp hX Q
    (Polynomial.X - Polynomial.C a)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C] at ho
  apply Place.ord_X_sub_C_pos_iff.mp
  rw [← ho]
  exact Place.ord_X_sub_C_pos_iff.mpr hP

/-- Frobenius preserves the valuation on the base function field above a parameter
it fixes. This verifies the base invariance used to obtain the substitution
(X l.1537–1545). -/
theorem invariant_rational_parameter {L A : Type*} [Field L] [Field A] [Algebra L A]
    [Algebra (RatFunc L) A] [IsScalarTower L (RatFunc L) A] [Algebra.IsIntegral (RatFunc L) A]
    (φ : L ≃+* L) (τ : A ≃+* A) (hτ : ∀ x, τ (algebraMap (RatFunc L) A x) =
      algebraMap (RatFunc L) A (TauCeti.RatFunc.mapRingEquiv φ x)) (Q : Place L A)
    {a : L} (ha : φ a = a) (hQ : Q.restrict L (RatFunc L) =
      Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)) (x : RatFunc L) :
    Q.valuation (τ (algebraMap (RatFunc L) A x)) = Q.valuation (algebraMap (RatFunc L) A x) := by
  have hf := Place.equivOfRingEquiv_mapRingEquiv_adicOfIrreducible_X_sub_C φ a
  rw [ha] at hf
  have hv := congrArg (fun R : Place L (RatFunc L) ↦ R.valuation (RatFunc.mapRingEquiv φ x)) hf
  rw [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply] at hv
  rw [hτ, Place.valuation_algebraMap_restrict L (RatFunc L) Q,
    Place.valuation_algebraMap_restrict L (RatFunc L) Q, hQ, hv]

end ExoticS4.Characters.Bombieri

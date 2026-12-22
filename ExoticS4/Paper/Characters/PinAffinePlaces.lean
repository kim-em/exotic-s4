module

public import TauCeti.FieldTheory.FunctionField.Place.Adic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.FiniteType.AlgHom
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Counting points on the normalized affine slice

For the affine chart of X l.1537–1545, a rational place regular on its
coordinate ring evaluates to a point. On a Dedekind model the kernel of
evaluation determines the place. Removing the poles of affine generators
therefore costs only a constant under finite extensions of the constants.
-/

public section

namespace ExoticS4.Characters.Marking

open TauCeti IsDedekindDomain
open scoped TensorProduct

variable {k R F : Type*} [Field k] [CommRing R] [IsDedekindDomain R] [Algebra k R]
    [Field F] [Algebra R F] [Algebra k F] [IsScalarTower k R F] [IsFractionRing R F]

/-- A rational place integral on a Dedekind chart evaluates to a rational point,
and its kernel determines the place (X l.1537–1545). -/
theorem exists_affine_evaluation (P : Place k F) (hP : P.degree = 1)
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) :
    ∃ (p : HeightOneSpectrum R) (f : R →ₐ[k] k),
      P = Place.ofPrime k F p ∧ RingHom.ker (f : R →+* k) = p.asIdeal := by
  obtain ⟨p, hp, _⟩ := Valuation.existsUnique_heightOneSpectrum_valuation_eq R
    P.valuation_surjective (fun r ↦ P.mem_integers_iff.mp (hR r))
  have he : P = Place.ofPrime k F p := Place.ext (by rw [Place.valuation_ofPrime, hp])
  subst P
  rw [Place.degree_ofPrime] at hP
  have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hP
  let e := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ p.asIdeal)) hb
  refine ⟨p, e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p.asIdeal), rfl, ?_⟩
  ext r
  change e.symm (Ideal.Quotient.mk p.asIdeal r) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- Distinct rational places which are regular on the affine Dedekind chart
give distinct algebra maps (X l.1537–1545). -/
theorem card_regular_places_le_points [Finite (R →ₐ[k] k)]
    (S : Finset (Place k F)) (hS : ∀ P ∈ S, P.degree = 1)
    (hR : ∀ P ∈ S, ∀ r : R, algebraMap R F r ∈ P.integers) :
    S.card ≤ Nat.card (R →ₐ[k] k) := by
  choose p f hp hf using fun (P : S) ↦
    exists_affine_evaluation P.val (hS P.val P.property) (hR P.val P.property)
  suffices hinj : Function.Injective f by simpa using Nat.card_le_card_of_injective f hinj
  intro P Q h
  apply Subtype.ext
  have he : p P = p Q := by
    apply HeightOneSpectrum.ext
    rw [← hf, ← hf, h]
  rw [hp P, hp Q, he]

/-- A geometrically integral Dedekind chart stays Dedekind after a finite
separable extension of its constants (X l.1537–1545). -/
theorem isDedekindDomain_affine_baseChange {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsDomain (E ⊗[k] R)] :
    IsDedekindDomain (E ⊗[k] R) := by
  let e := Algebra.TensorProduct.comm k R E
  have : IsDomain (R ⊗[k] E) := e.toMulEquiv.isDomain _
  have : Algebra.Etale k E := Algebra.Etale.of_isSeparable k E
  have hnormal := TauCeti.Algebra.Etale.isIntegrallyClosed R (R ⊗[k] E)
  have : IsIntegrallyClosed (E ⊗[k] R) := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : Ring.DimensionLEOne (R ⊗[k] E) := Ring.DimensionLEOne.of_isIntegral R _
  have : Ring.DimensionLEOne (E ⊗[k] R) := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
  have : IsNoetherianRing (R ⊗[k] E) := isNoetherian_of_tower R inferInstance
  have : IsNoetherianRing (E ⊗[k] R) := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  exact {}

omit [IsDedekindDomain R] [IsFractionRing R F] in
/-- All functions of a finitely generated affine chart are regular outside one
finite set of places, the union of the poles of any finite generating family
(X l.1537–1545). -/
theorem exists_affine_boundary [Algebra.FiniteType k R] (hF : IsFunctionField k F) :
    ∃ T : Finset (Place k F), ∀ P ∉ T, ∀ r : R, algebraMap R F r ∈ P.integers := by
  classical
  obtain ⟨a, ha⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let poles (r : R) := (Place.finite_setOf_ord_neg hF (algebraMap R F r)).toFinset
  refine ⟨a.biUnion poles, fun P hP r ↦ ?_⟩
  have hr : r ∈ Algebra.adjoin k (a : Set R) := ha.symm ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem y hy =>
    apply P.mem_integers_iff_ord_nonneg.mpr
    exact le_of_not_gt (fun hn ↦ hP (Finset.mem_biUnion.mpr ⟨y, hy, by simpa [poles] using hn⟩))
  | algebraMap y => simpa only [← IsScalarTower.algebraMap_apply] using P.algebraMap_mem_integers y
  | add y z _ _ hy hz => simpa only [map_add] using P.integers.add_mem _ _ hy hz
  | mul y z _ _ hy hz => simpa only [map_mul] using P.integers.mul_mem _ _ hy hz

open AlgebraicGeometry

omit [IsScalarTower k R F] [IsFractionRing R F] in
/-- Compare the rational places on a constant extension with the original
affine coordinate ring. T is any boundary over the original constants. Its
degree bounds the loss over every finite separable extension (X l.1537–1545). -/
theorem card_places_le_affine_points_add_boundary
    [Algebra.FiniteType k R] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (T : Finset (Place k F)) (hT : ∀ P ∉ T, ∀ r : R, algebraMap R F r ∈ P.integers)
    {E L : Type*} [Field E] [Finite E] [Algebra k E] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [Field L] [Algebra E L] [Algebra F L] [Algebra k L]
    [IsScalarTower k E L] [IsScalarTower k F L] [IsDomain (E ⊗[k] R)]
    [Algebra (E ⊗[k] R) L] [IsScalarTower E (E ⊗[k] R) L] [IsFractionRing (E ⊗[k] R) L]
    (hmap : ∀ (a : E) (r : R), algebraMap (E ⊗[k] R) L (a ⊗ₜ[k] r) =
      algebraMap E L a * algebraMap F L (algebraMap R F r))
    (hcomp : constantCompositum F E L = ⊤)
    (S : Finset (Place E L)) (hS : ∀ P ∈ S, P.degree = 1) :
    S.card ≤ Nat.card (R →ₐ[k] E) + (Divisor.degree (WeilDivisor.ofFinset T)).toNat := by
  classical
  have : IsDedekindDomain (E ⊗[k] R) := isDedekindDomain_affine_baseChange
  have : FiniteDimensional F L := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  let D : Divisor k F := WeilDivisor.ofFinset T
  let D' := Divisor.conorm E L D
  have hdeg : Divisor.degree D' = Divisor.degree D :=
    Divisor.degree_conorm_of_constantCompositum_eq_top hF hex hcomp D
  have hcard := Divisor.card_support_le_degree (hF.of_constantCompositum_eq_top hcomp)
    (Divisor.conorm_nonneg (k' := E) (F' := L) (WeilDivisor.ofFinset_nonneg T))
  have hgood (P : Place E L) (hP : P ∈ S \ D'.support) :
      ∀ r : E ⊗[k] R, algebraMap (E ⊗[k] R) L r ∈ P.integers := by
    have hbase : P.restrict k F ∉ T := by
      intro he
      apply (Finset.mem_sdiff.mp hP).2
      apply (Divisor.mem_support_conorm_iff ..).mpr
      simpa only [D, WeilDivisor.support_ofFinset] using he
    intro r
    induction r using TensorProduct.inductionOn with
    | tmul a r =>
      rw [hmap]
      exact P.integers.mul_mem _ _ (P.algebraMap_mem_integers a)
        ((Place.mem_integers_restrict_iff k F P _).mp (hT _ hbase r))
    | add x y hx hy => rw [map_add]; exact P.integers.add_mem _ _ hx hy
  have hpts := card_regular_places_le_points _ (fun P hp ↦ hS P (Finset.mem_sdiff.mp hp).1) hgood
  rw [← Nat.card_congr (AlgHom.liftEquiv k E R E)] at hpts
  change (D'.support.card : ℤ) ≤ Divisor.degree D' at hcard
  rw [hdeg] at hcard
  apply Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add hpts ?_)
  exact_mod_cast hcard.trans (Int.self_le_toNat _)

universe v

/-- The number of rational places of the scalar-extended function field exceeds
the number of affine points by at most one constant, chosen before the extension
E. Apply this to the common localized normal pin chart (X l.1537–1545). -/
theorem exists_uniform_affine_boundary [Algebra.FiniteType k R]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ B : ℕ, ∀ (E : Type v) [Field E] [Finite E] [Algebra k E] [FiniteDimensional k E]
      [Algebra.IsSeparable k E] [IsDomain (E ⊗[k] R)]
      (S : Finset (Place E (FractionRing (E ⊗[k] R)))), (∀ P ∈ S, P.degree = 1) →
        S.card ≤ Nat.card (R →ₐ[k] E) + B := by
  classical
  obtain ⟨T, hT⟩ := exists_affine_boundary (R := R) hF
  refine ⟨(Divisor.degree (WeilDivisor.ofFinset T)).toNat, ?_⟩
  intro E _ _ _ _ _ _ S hS
  let A := E ⊗[k] R
  let L := FractionRing A
  let j : R →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := (IsFractionRing.injective A L).comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective)
  let φ : F →ₐ[k] L := IsFractionRing.liftAlgHom hj
  let : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  have hmap (a : E) (r : R) : algebraMap A L (a ⊗ₜ[k] r) =
      algebraMap E L a * algebraMap F L (algebraMap R F r) := by
    change _ = algebraMap E L a * IsFractionRing.lift hj (algebraMap R F r)
    rw [IsFractionRing.lift_algebraMap]
    change _ = algebraMap E L a * algebraMap A L (1 ⊗ₜ[k] r)
    rw [IsScalarTower.algebraMap_apply E A L a, ← map_mul]
    simp [A, Algebra.TensorProduct.algebraMap_apply]
  let C := constantCompositum F E L
  have hA (z : A) : algebraMap A L z ∈ C := by
    induction z using TensorProduct.inductionOn with
    | tmul a r =>
      rw [hmap]
      exact C.mul_mem (algebraMap_mem_constantCompositum ..) (C.algebraMap_mem _)
    | add a b ha hb => rw [map_add]; exact C.add_mem ha hb
  have hcomp : C = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact C.div_mem (hA a) (hA b)
  exact card_places_le_affine_points_add_boundary hF hex T hT hmap hcomp S hS

end ExoticS4.Characters.Marking

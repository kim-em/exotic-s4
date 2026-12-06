module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Rational places of the Frobenius twists

For the twist estimates used at X l.1537–1545, a semilinear Galois action
descends a geometric function field to a form over the field of the count.
An invariant geometric place of degree one restricts to a rational place of
this form. Restriction is injective on these places, and the genus of the
form is the geometric genus. See Bombieri, *Counting points on curves over
finite fields*, §III.
-/

public section

namespace ExoticS4.Characters.Bombieri

open TauCeti IntermediateField

variable {k L F : Type*} [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
    [IsGalois k L] (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F))
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))

local notation "D" => fixedField ρ.range

include hρ in
/-- A degree-one place invariant under all the descent automorphisms has
rational restriction to their fixed field (X l.1537–1545). -/
theorem rational_restrict_of_invariant [Algebra.IsIntegral D F] (P : Place L F)
    (hP : P.degree = 1) (hfix : ∀ σ x, P.valuation (ρ σ x) = P.valuation x) :
    (P.restrict k D).degree = 1 := by
  apply (P.restrict k D).degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mpr
  intro f hf
  obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP (f : F)
    ((Place.mem_integers_restrict_iff k D P f).mp hf)
  have hfσ (σ) : ρ σ (f : F) = f := (mem_fixedField_iff _ _).mp f.property _ ⟨σ, rfl⟩
  have hσ (σ : L ≃ₐ[k] L) : σ c = c := P.eq_of_valuation_sub_lt_one
    (by simpa only [map_sub, hfσ, hρ] using (hfix σ _).trans_lt hc) hc
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed c).mpr hσ)
  exact ⟨b, lt_of_not_ge (fun h ↦ hc.not_ge (by
    simpa only [← IsScalarTower.algebraMap_apply, ← Place.valuation_algebraMap_restrict,
      map_sub, IntermediateField.algebraMap_apply] using one_le_pow₀ (n := P.ramificationIdx D) h))⟩

include hρ in
/-- In a discrete Galois descent datum, every finite set of invariant degree-one
places descends without identifications. The descended field has the same genus,
so the error coefficient in X l.1537–1545 is uniform across the twists. -/
theorem descend_invariant_places (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x})
    (S : Finset (Place L F)) (hS : ∀ P ∈ S, P.degree = 1)
    (hfix : ∀ P ∈ S, ∀ σ x, P.valuation (ρ σ x) = P.valuation x) :
    IsFunctionField k D ∧ IsIntegrallyClosedIn k D ∧ genus k D = genus L F ∧
      ∃ T : Finset (Place k D), S.card = T.card ∧ ∀ Q ∈ T, Q.degree = 1 := by
  classical
  have hcomp := GaloisDescent.constantCompositum_fixedField_eq_top_of_isOpen hρ hopen
  have hD := GaloisDescent.isFunctionField_fixedField hρ hopen hF
  have hexD := GaloisDescent.isIntegrallyClosedIn_fixedField hρ hex
  have : Algebra.IsAlgebraic D F := isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  have hres (P) (hP : P ∈ S) := rational_restrict_of_invariant ρ hρ P (hS P hP) (hfix P hP)
  have hcomap (P : Place L F) : P.integers.comap (algebraMap D F) = (P.restrict k D).integers :=
    SetLike.ext fun x ↦ (Place.mem_integers_restrict_iff k D P x).symm
  refine ⟨hD, hexD, (genus_eq_genus_of_constantCompositum_eq_top hD hexD hcomp).symm,
    S.image (fun P ↦ P.restrict k D), (Finset.card_image_of_injOn ?_).symm,
    by simpa only [Finset.forall_mem_image] using hres⟩
  intro P hP Q _ hPQ
  exact Place.eq_of_degree_eq_one_of_integers_comap_eq
    (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hexD) hcomp (hres P hP)
    (hcomap P) ((hcomap Q).trans (congrArg Place.integers hPQ.symm))

omit [Algebra L F] [IsScalarTower k L F] in
/-- A lift of finite-field Frobenius whose power by the constant extension degree
is one defines a cyclic descent action (Bombieri §III, X l.1537–1545). -/
theorem exists_action_of_frobenius_lift [Fintype k] [Finite L] (τ : F ≃ₐ[k] F)
    (hτ : τ ^ Module.finrank k L = 1) :
    ∃ θ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F), ∀ n : ℕ,
      θ (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n) = τ ^ n := by
  classical
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hs (σ : L ≃ₐ[k] L) : ∃ n : ℕ, φ ^ n = σ := by
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective σ
    exact ⟨n, hn⟩
  choose d hd using hs
  have heq {a b : ℕ} (h : φ ^ a = φ ^ b) : τ ^ a = τ ^ b := by
    apply pow_eq_pow_iff_modEq.mpr
    apply (pow_eq_pow_iff_modEq.mp h).of_dvd
    simpa only [φ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using
      orderOf_dvd_of_pow_eq_one hτ
  refine ⟨{ toFun := fun σ ↦ τ ^ d σ
            map_one' := (heq ((hd 1).trans (pow_zero φ).symm)).trans (pow_zero τ)
            map_mul' := fun σ η ↦ (heq ((hd _).trans (by rw [pow_add, hd, hd]))).trans
              (pow_add τ (d σ) (d η)) }, fun n ↦ heq (hd (φ ^ n))⟩

/-- For a finite constant field extension it suffices to fix each place under
one lift of Frobenius. The resulting twist has the geometric genus and at least
as many rational places as this fixed set (X l.1537–1545). -/
theorem descend_frobenius_places [Fintype k] [Finite L] (τ : F ≃ₐ[k] F)
    (hτ : τ ^ Module.finrank k L = 1)
    (hφ : ∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k))
    (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (S : Finset (Place L F)) (hS : ∀ P ∈ S, P.degree = 1)
    (hfix : ∀ P ∈ S, ∀ x, P.valuation (τ x) = P.valuation x) :
    ∃ K : IntermediateField k F, IsFunctionField k K ∧ IsIntegrallyClosedIn k K ∧
      genus k K = genus L F ∧ ∃ T : Finset (Place k K),
        S.card = T.card ∧ ∀ Q ∈ T, Q.degree = 1 := by
  obtain ⟨θ, hθ⟩ := exists_action_of_frobenius_lift (L := L) τ hτ
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hsem (n : ℕ) (a : L) : (τ ^ n) (algebraMap L F a) = algebraMap L F ((φ ^ n) a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hφ]
                   exact congrArg (algebraMap L F) (congrFun
                     (FiniteField.coe_frobeniusAlgEquivOfAlgebraic k L).symm _)
  refine ⟨_, descend_invariant_places θ ?_ hF hex (fun _ ↦ isOpen_discrete _) S hS ?_⟩
  · intro σ a
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective σ
    rw [hθ]
    exact hsem n a
  · intro P hP σ x
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective σ
    rw [hθ]
    generalize (n : ℕ) = m
    induction m with
    | zero => rfl
    | succ m ih => simpa only [pow_succ', AlgEquiv.mul_apply, hfix P hP] using ih

end ExoticS4.Characters.Bombieri

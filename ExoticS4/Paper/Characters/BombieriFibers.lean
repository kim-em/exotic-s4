module

public import ExoticS4.Paper.Characters.BombieriTwists
public import ExoticS4.Paper.Characters.BombieriAuxiliary
public import ExoticS4.Paper.Characters.BombieriDescent
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Frobenius substitutions on unramified fibers

For the lower count in X l.1537–1545, count the points of each Frobenius twist
over good base places by descending their distinct, invariant places.
See Bombieri, *Counting points on curves over finite fields*, §III.
-/

public section

namespace ExoticS4.Characters.Bombieri

open TauCeti

section Fibers

variable {L K F I : Type*} [Field L] [Field K] [Field F]
  [Algebra L K] [Algebra L F] [Algebra K F] [IsScalarTower L K F]
  [FiniteDimensional K F]

/-- Distinct deck translates over the chosen good base places are distinct places
of the cover (Bombieri §III, X l.1537–1545). -/
theorem injective_split_fibers (P : I → Place L F)
    (hdist : Function.Injective fun i ↦ (P i).restrict L K)
    (he : ∀ i, (P i).ramificationIdx K = 1) (hf : ∀ i, (P i).relativeDegree L K = 1) :
    Function.Injective (fun t : I × (F ≃ₐ[K] F) ↦ t.2⁻¹ • P t.1) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ huv
  change u⁻¹ • P i = v⁻¹ • P j at huv
  have hij := congrArg (fun Q : Place L F ↦ Q.restrict L K) huv
  simp only [Place.restrict_smul] at hij
  obtain rfl := hdist hij
  have h := congrArg (fun Q : Place L F ↦ v • Q) huv
  simp only [smul_inv_smul] at h
  have hone := Place.eq_one_of_smul_eq_self_of_ramificationIdx_eq_one_of_relativeDegree_eq_one
    (σ := v * u⁻¹) (by simpa only [mul_smul] using h) (he i) (hf i)
  exact congrArg (Prod.mk i) (mul_inv_eq_one.mp hone).symm

/-- Frobenius above an invariant base place is represented by a deck transformation.
The base invariance only concerns the valuation on the smaller field (X l.1537–1545). -/
theorem exists_frobenius_substitution [IsGalois K F] (P : Place L F)
    (φ : L ≃+* L) (τ : F ≃+* F)
    (hφ : ∀ a, τ (algebraMap L F a) = algebraMap L F (φ a))
    (hbase : ∀ x : K, P.valuation (τ (algebraMap K F x)) = P.valuation (algebraMap K F x)) :
    ∃ s : F ≃ₐ[K] F, ∀ x, P.valuation (τ x) = P.valuation (s x) := by
  let Q := (Place.equivOfRingEquiv φ τ hφ).symm P
  have hres : P.restrict L K = Q.restrict L K := by
    apply Place.integers_injective
    refine SetLike.ext fun x ↦ ?_
    rw [Place.mem_integers_restrict_iff L K P x, Place.mem_integers_restrict_iff L K Q x,
      Place.mem_integers_iff, Place.mem_integers_iff, show Q.valuation _ = _ from
        Place.valuation_equivOfRingEquiv_symm φ τ hφ P (algebraMap K F x), hbase]
  obtain ⟨u, hu⟩ := Place.exists_smul_eq_of_restrict_eq hres
  refine ⟨u⁻¹, fun x ↦ ?_⟩
  calc P.valuation (τ x) = Q.valuation x := (Place.valuation_equivOfRingEquiv_symm φ τ hφ P x).symm
       _ = (u • P).valuation x := congrArg (fun R : Place L F ↦ R.valuation x) hu.symm
       _ = _ := Place.valuation_smul u P x

variable {k : Type*} [Field k] [Algebra k L] [Algebra k K] [Algebra k F]
  [IsScalarTower k L F] [IsScalarTower k K F] [Fintype k] [Finite L] [IsGalois k L]
  [Fintype I] [Fintype (F ≃ₐ[K] F)]

/-- Each point counted by a Frobenius substitution becomes a distinct rational
place on its descended twist (Bombieri §III, X l.1537–1545). -/
theorem twistCount_le_of_split_fibers (p : ℕ) [CharP k p]
    (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (P : I → Place L F) (hdist : Function.Injective fun i ↦ (P i).restrict L K)
    (he : ∀ i, (P i).ramificationIdx K = 1) (hf : ∀ i, (P i).relativeDegree L K = 1)
    (hdeg : ∀ i, (P i).degree = 1)
    (τ : F ≃ₐ[k] F) (hτ : τ ^ Module.finrank k L = 1)
    (hφ : ∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k))
    (hcomm : ∀ u : F ≃ₐ[K] F, Commute τ (u.restrictScalars k))
    (σ : I → (F ≃ₐ[K] F)) (hσ : ∀ i x, (P i).valuation (τ x) = (P i).valuation (σ i x))
    (γ : F ≃ₐ[K] F) (hγ : γ ^ Module.finrank k L = 1) :
    twistCount σ γ ≤ Fintype.card k + (12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k) := by
  classical
  let A := (i : I) × {u : F ≃ₐ[K] F // u⁻¹ * σ i * u = γ}
  let f (a : A) : Place L F := a.2.val⁻¹ • P a.1
  have hinj : Function.Injective f := by
    rintro ⟨i, u, hu⟩ ⟨j, v, hv⟩ huv
    have h := injective_split_fibers P hdist he hf (a₁ := (i,u)) (a₂ := (j,v)) huv
    cases h
    rfl
  let S := Finset.univ.image f
  have hc : twistCount σ γ = S.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [A, twistCount, Fintype.card_sigma, Fintype.card_subtype]
  let θ := τ * (γ⁻¹.restrictScalars k)
  have hpow : θ ^ Module.finrank k L = 1 := by
    rw [show θ = _ from rfl, (hcomm γ⁻¹).mul_pow, hτ, one_mul]
    change (AlgEquiv.restrictScalarsHom k (γ⁻¹)) ^ _ = 1
    rw [← map_pow, inv_pow, hγ, inv_one, map_one]
  have hconst (a : L) : θ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k) := by
    change τ (γ⁻¹ (algebraMap L F a)) = _
    rw [IsScalarTower.algebraMap_apply L K F, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply, hφ]
  have hfix (a : A) (x : F) : (f a).valuation (θ x) = (f a).valuation x := by
    obtain ⟨i, u, hu⟩ := a
    have hm : σ i * u = u * γ := by rw [← hu]; group
    have hor (y : F) : u (τ y) = τ (u y) := congrArg (fun w : F ≃ₐ[k] F ↦ w y) (hcomm u).eq.symm
    change (u⁻¹ • P i).valuation (τ (γ⁻¹ x)) = (u⁻¹ • P i).valuation x
    simp only [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm, hor, hσ]
    exact congrArg (P i).valuation ((congrArg (fun w : F ≃ₐ[K] F ↦ w (γ⁻¹ x)) hm).trans
      (by simp))
  obtain ⟨D, hD, hexD, hgen, T, hT, hrat⟩ := descend_frobenius_places θ hpow hconst hF hex S
    (by simpa only [S, Finset.forall_mem_image, Finset.mem_univ, forall_const] using
        fun a : A ↦ (Place.degree_smul _ _).trans (hdeg a.1)) (by simpa [S] using hfix)
  rw [hc, hT, ← hgen]
  exact card_rational_places_le p hD hexD T hrat

omit [Finite L] [Fintype I] [Fintype (F ≃ₐ[K] F)] in
/-- Restricting distinct cosets gives distinct places on the intermediate curve
above an unramified fiber (Bombieri §III, X l.1537–1545). -/
theorem injective_intermediate_fibers [IsGalois K F] (E : IntermediateField K F)
    (P : I → Place L F) (hdist : Function.Injective fun i ↦ (P i).restrict L K)
    (he : ∀ i, (P i).ramificationIdx K = 1) (hf : ∀ i, (P i).relativeDegree L K = 1) :
    Function.Injective (fun a : I × ((F ≃ₐ[K] F) ⧸ E.fixingSubgroup) ↦
      (a.2.out⁻¹ • P a.1).restrict L E) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change (x.out⁻¹ • P i).restrict L E = (y.out⁻¹ • P j).restrict L E at h
  have hb := congrArg (fun Q : Place L E ↦ Q.restrict L K) h
  simp only [Place.restrict_restrict, Place.restrict_smul] at hb
  obtain rfl := hdist hb
  obtain ⟨w, hw⟩ := Place.exists_smul_eq_of_restrict_eq h
  let v := w.restrictScalars K
  have hv : v ∈ E.fixingSubgroup := w.commutes
  have hfix : (y.out * v * x.out⁻¹) • P i = P i := by
    rw [mul_smul, mul_smul, show v = _ from rfl, Place.restrictScalars_smul, hw, smul_inv_smul]
  have h1 := Place.eq_one_of_smul_eq_self_of_ramificationIdx_eq_one_of_relativeDegree_eq_one
    hfix (he i) (hf i)
  have hv' : y.out⁻¹ * x.out = v := by
    calc _ = y.out⁻¹ * 1 * x.out := by simp
         _ = _ := by rw [← h1]; group
  apply congrArg (Prod.mk i)
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
  exact (QuotientGroup.eq.mpr (hv' ▸ hv)).symm


omit [Algebra k L] [IsScalarTower k L F] [Finite L] [Fintype k] [IsGalois k L]
    [Fintype (F ≃ₐ[K] F)] in
/-- The fixed cosets give actual degree-one places on the intermediate curve,
invariant under the induced Frobenius (X l.1537–1545). -/
theorem exists_intermediate_frobenius_places [IsGalois K F] (E : IntermediateField K F)
    (P : I → Place L F) (hdist : Function.Injective fun i ↦ (P i).restrict L K)
    (he : ∀ i, (P i).ramificationIdx K = 1) (hf : ∀ i, (P i).relativeDegree L K = 1)
    (hdeg : ∀ i, (P i).degree = 1)
    (τ : F ≃ₐ[k] F) (hcomm : ∀ u : F ≃ₐ[K] F, Commute τ (u.restrictScalars k))
    (σ : I → (F ≃ₐ[K] F)) (hσ : ∀ i x, (P i).valuation (τ x) = (P i).valuation (σ i x))
    (ρ : E → E) (hρ : ∀ x, (ρ x : F) = τ (x : F)) :
    ∃ S : Finset (Place L E), S.card = fixedCosetCount E.fixingSubgroup σ ∧
      (∀ Q ∈ S, Q.degree = 1) ∧ ∀ Q ∈ S, ∀ x, Q.valuation (ρ x) = Q.valuation x := by
  classical
  let A := (i : I) × {x : (F ≃ₐ[K] F) ⧸ E.fixingSubgroup // σ i • x = x}
  let Q (a : A) := a.2.val.out⁻¹ • P a.1
  let f (a : A) := (Q a).restrict L E
  have hinj : Function.Injective f := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    cases injective_intermediate_fibers E P hdist he hf (a₁ := (i,x)) (a₂ := (j,y)) h
    rfl
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hinj, fixedCosetCount, A, Nat.card_eq_fintype_card]
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
    intro a
    have h : (Q a).degree = 1 := (Place.degree_smul _ _).trans (hdeg _)
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree L E] at h
    exact (mul_eq_one.mp h).1
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
    rintro ⟨i, c, hc⟩ x
    let u := c.out
    let γ := u⁻¹ * σ i * u
    have hγ : γ ∈ E.fixingSubgroup := by
      change u⁻¹ * σ i * u ∈ E.fixingSubgroup
      rw [mul_assoc, ← QuotientGroup.eq, eq_comm]
      change σ i • (QuotientGroup.mk u : (F ≃ₐ[K] F) ⧸ E.fixingSubgroup) = _
      simpa only [u, QuotientGroup.out_eq'] using hc
    have hx : γ (x : F) = x := hγ x
    have hm : σ i * u = u * γ := by dsimp [γ]; group
    have heQ : (u⁻¹ • P i).ramificationIdx E = 1 :=
      ((Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict
        (k₁ := L) (F₁ := E) _).mp ((Place.ramificationIdx_smul _ _).trans (he i))).1
    have hv (y : E) : ((u⁻¹ • P i).restrict L E).valuation y =
        (u⁻¹ • P i).valuation (y : F) := by
      simpa only [heQ, pow_one, IntermediateField.algebraMap_apply] using
        (Place.valuation_algebraMap_restrict L E (u⁻¹ • P i) y).symm
    change ((u⁻¹ • P i).restrict L E).valuation (ρ x) = _
    rw [hv, hρ]
    change _ = ((u⁻¹ • P i).restrict L E).valuation x
    rw [hv, Place.valuation_smul, Place.valuation_smul]
    have hor (y : F) : u (τ y) = τ (u y) := congrArg (fun w : F ≃ₐ[k] F ↦ w y) (hcomm u).eq.symm
    simp only [AlgEquiv.aut_inv, AlgEquiv.symm_symm, hor, hσ]
    exact congrArg (P i).valuation ((congrArg (fun w : F ≃ₐ[K] F ↦ w x) hm).trans
      (congrArg u hx))


end Fibers

section Descent

variable {k L M A : Type*} [Field k] [Field L] [Field M] [Field A]
    [Algebra k L] [Algebra k M] [Algebra k A] [Algebra L A] [Algebra M A]
    [IsScalarTower k L A] [IsScalarTower k M A] [Fintype k] [Finite L]

/-- Invariant degree-one places restrict injectively to rational places of the
specified constant-field form, with no choice of an isomorphic twist (X l.1537–1545). -/
theorem restrict_frobenius_places (hex : IsIntegrallyClosedIn k M)
    (hcomp : constantCompositum M L A = ⊤) (ρ : A ≃+* A)
    (hρ : ∀ a : L, ρ (algebraMap L A a) = algebraMap L A (a ^ Fintype.card k))
    (hid : ∀ x : M, ρ (algebraMap M A x) = algebraMap M A x)
    (S : Finset (Place L A)) (hS : ∀ P ∈ S, P.degree = 1)
    (hfix : ∀ P ∈ S, ∀ x, P.valuation (ρ x) = P.valuation x) :
    ∃ T : Finset (Place k M), T.card = S.card ∧ ∀ P ∈ T, P.degree = 1 := by
  classical
  have : Algebra.IsAlgebraic M A := isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  have hres (P : Place L A) (hP : P ∈ S) : (P.restrict k M).degree = 1 := by
    apply (P.restrict k M).degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mpr
    intro f hf
    obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp (hS P hP)
      (algebraMap M A f) ((Place.mem_integers_restrict_iff k M P f).mp hf)
    have heq : c ^ Fintype.card k = c := P.eq_of_valuation_sub_lt_one
      (by simpa only [map_sub, hid, hρ] using (hfix P hP _).trans_lt hc) hc
    obtain ⟨b, rfl⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap c).mp heq
    exact ⟨b, lt_of_not_ge (fun h ↦ hc.not_ge (by
      simpa only [← IsScalarTower.algebraMap_apply, ← Place.valuation_algebraMap_restrict,
        map_sub] using one_le_pow₀ (n := P.ramificationIdx M) h))⟩
  have hcomap (P : Place L A) : P.integers.comap (algebraMap M A) = (P.restrict k M).integers :=
    SetLike.ext fun x ↦ (Place.mem_integers_restrict_iff k M P x).symm
  refine ⟨S.image (fun P ↦ P.restrict k M), Finset.card_image_of_injOn ?_,
    by simpa only [Finset.forall_mem_image] using hres⟩
  intro P hP Q _ hPQ
  exact Place.eq_of_degree_eq_one_of_integers_comap_eq
    (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex) hcomp (hres P hP) (hcomap P)
    ((hcomap Q).trans (congrArg Place.integers hPQ.symm))


end Descent

/-- **Bombieri's lower estimate for an intermediate curve of a split Galois cover.**
Given unramified fibers over all but R rational parameters, the estimate on the
specified form M has constant loss D·R and square-root coefficient
(D−1)(12g+10)p, where D is the subgroup index and g the genus of the Galois cover.
No estimate on any twist is an input (Bombieri §III, X l.1537–1545). -/
theorem lower_rational_places_of_split_cover
    {k L K F M I : Type*} [Field k] [Field L] [Field K] [Field F] [Field M]
    [Algebra k L] [Algebra k K] [Algebra k F] [Algebra k M]
    [Algebra L K] [Algebra L F] [Algebra K F]
    [IsScalarTower k L K] [IsScalarTower k L F] [IsScalarTower k K F] [IsScalarTower L K F]
    [FiniteDimensional K F] [IsGalois K F] [Fintype k] [Finite L] [Fintype I]
    (p : ℕ) [CharP k p] (hF : IsFunctionField L F) (hexF : IsIntegrallyClosedIn L F)
    (E : IntermediateField K F) [Algebra M E] [IsScalarTower k M E]
    (hexM : IsIntegrallyClosedIn k M) (hcomp : constantCompositum M L E = ⊤)
    (τ : F ≃ₐ[k] F) (hτ : τ ^ Module.finrank k L = 1)
    (hφ : ∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k))
    (hcomm : ∀ u : F ≃ₐ[K] F, Commute τ (u.restrictScalars k))
    (hperiod : ∀ u : F ≃ₐ[K] F, u ^ Module.finrank k L = 1)
    (ρ : E ≃+* E) (hρ : ∀ x, (ρ x : F) = τ (x : F))
    (hid : ∀ x : M, ρ (algebraMap M E x) = algebraMap M E x)
    (P : I → Place L F) (hdist : Function.Injective fun i ↦ (P i).restrict L K)
    (he : ∀ i, (P i).ramificationIdx K = 1) (hf : ∀ i, (P i).relativeDegree L K = 1)
    (hdeg : ∀ i, (P i).degree = 1)
    (hbase : ∀ i (x : K), (P i).valuation (τ (algebraMap K F x)) =
      (P i).valuation (algebraMap K F x)) (R : ℕ) (hR : Fintype.card k ≤ Fintype.card I + R) :
    ∃ S : Finset (Place k M), (∀ P ∈ S, P.degree = 1) ∧
      Fintype.card k ≤ S.card + Nat.card ((F ≃ₐ[K] F) ⧸ E.fixingSubgroup) * R +
        (Nat.card ((F ≃ₐ[K] F) ⧸ E.fixingSubgroup) - 1) *
          ((12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k)) := by
  classical
  let φ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hφ' (a : L) : τ (algebraMap L F a) = algebraMap L F (φ a) := hφ a
  choose σ hσ using fun i ↦ exists_frobenius_substitution (P i) φ.toRingEquiv τ.toRingEquiv
    hφ' (hbase i)
  have hup (γ : F ≃ₐ[K] F) := twistCount_le_of_split_fibers p hF hexF P hdist he hf hdeg τ hτ
    hφ hcomm σ hσ γ (hperiod γ)
  obtain ⟨T, hc, hT, hfix⟩ := exists_intermediate_frobenius_places E P hdist he hf hdeg τ
    hcomm σ hσ ρ hρ
  have hcoe (a : L) : ((algebraMap L E a : E) : F) = algebraMap L F a :=
    (IsScalarTower.algebraMap_apply L E F a).symm
  let : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun a ↦ by
    apply Subtype.ext
    rw [hcoe, ← IsScalarTower.algebraMap_apply]
    exact (IsScalarTower.algebraMap_apply k E F a).symm
  have hcst (a : L) : ρ (algebraMap L E a) = algebraMap L E (a ^ Fintype.card k) := by
    apply Subtype.ext
    simpa only [hρ, hcoe] using hφ a
  obtain ⟨S, hST, hS⟩ := restrict_frobenius_places hexM hcomp ρ hcst hid T hT hfix
  refine ⟨S, hS, ?_⟩
  rw [hST, hc]
  exact lower_fixedCosetCount _ σ _ R _ hR (fun γ _ ↦ hup γ)

end ExoticS4.Characters.Bombieri

/-
Paper X, Proposition 14.2: the arc derivative on an ordinary localization of the jet ring.
-/
module

public import ExoticS4.Lib.Algebra.JetDerivationKernel
public import ExoticS4.Lib.Algebra.ProfileKernel
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The kernel of the arc derivative on an ordinary localization (Proposition 14.2)

In the proof of Proposition 14.2 the scalar match ring is a product of arc algebras of smooth
geometrically integral charts, and "passing to the union and taking the indicated ordinary
localizations preserve the assertion. The derivative of an ordinary function on the product at
a universal arc evaluates its differential on an arbitrary tuple of tangent vectors. Thus an
ordinary function it kills is constant over `k`, by geometric integrality and characteristic
zero" (X l.≈8324–8327). The conclusion is used at X l.≈8362–8363: "The universal tangent-vector
test above gives exactly `k^{Ω^I}`".

`ExoticS4.Lib.Algebra.JetDerivationKernel` treats the jet ring `R = k[t_{v,n} | v ∈ σ, n ∈ ℕ]`
of affine space with the arc derivative `∂ t_{v,n} = (n + 1) t_{v,n+1}`. This file treats its
localizations `S⁻¹R` at a multiplicative set `S` of ordinary functions, i.e. polynomials in the
order-zero coordinates `t_{·,0}` only; these are the jet rings of the principal open subsets of
affine space. Here `k` is a field of characteristic zero.

**Results.**
* `MvPolynomial.pderiv_eq_zero_of_dvd`: if a polynomial over a domain divides its partial
  derivative in `Xᵢ`, that partial derivative vanishes (compare degrees in `Xᵢ`).
* `MvPolynomial.exists_eq_C_mul_of_mul_pderiv_eq`: if `g ≠ 0` and
  `f ∂ᵢg = g ∂ᵢf` for all `i`, then `f = c g` for a constant `c ∈ k`; that is, a rational
  function all of whose partial derivatives vanish is constant (characteristic zero; the proof
  writes `f / g` in lowest terms in the factorial ring `k[σ]`).
* `eq_C_mul_of_jetDerivation_mul_eq`: if `s ≠ 0` is ordinary and `∂a · s = a · ∂s` in `R`,
  then `a = c s` with `c ∈ k`. The quotient rule identity first forces `a` to be ordinary
  (differentiate in the top jet coordinate `t_{v,n+1}` of `a`: the left side gives
  `(n + 1) ∂a/∂t_{v,n} · s`, while `∂s` only involves jet orders `≤ 1`); then the coefficient of
  `t_{v,1}` is `∂_v a · s - a · ∂_v s`, the differential of `a / s` evaluated on the universal
  tangent vector.
* `localizedJetDerivation`, `localizedJetDerivation_algebraMap`: the arc derivative extends to
  every localization `S⁻¹R` (by the quotient rule; formally, `S⁻¹R` is formally étale over `R`,
  so `Ω_{S⁻¹R/k} = S⁻¹R ⊗_R Ω_{R/k}`).
* `derivation_eq_zero_iff_of_algebraMap`, `ker_derivation_eq_range_of_algebraMap`: if `S`
  consists of ordinary functions, a `k`-derivation of `S⁻¹R` extending the arc derivative
  kills exactly the constants `k`. `ker_localizedJetDerivation` states this for
  `localizedJetDerivation`.
* `ker_derivation_tensor_profileAlgebra`: combined with `ProfileKernel.ker_derivation`, the
  horizontal classes of `S⁻¹R ⊗_k P` (`P` the profile algebra) are exactly `1 ⊗ P`, spanned by
  the sign idempotents (X l.≈8359–8363).

**Scope.** Only the affine model is treated: the jet rings of the smooth geometrically integral
charts of X l.≈8318–8323 and the passage to the union are not formalized, and the
identification of the length-zero cable piece with `A₀₀ ⊗_k P` (X l.≈8345–8358) is not treated.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace MvPolynomial

variable {R σ : Type*}

/-- Over a domain, if a polynomial divides its partial derivative in `Xᵢ`, that partial
derivative vanishes: otherwise its degree in `Xᵢ` would be both smaller than and at least that
of the polynomial. -/
theorem pderiv_eq_zero_of_dvd [CommRing R] [IsDomain R] {i : σ} {p : MvPolynomial σ R}
    (h : p ∣ pderiv i p) : pderiv i p = 0 := by
  classical
  by_contra hne
  obtain ⟨q, hq⟩ := h
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne (map_zero _)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hne hq
  have hle : degreeOf i p ≤ degreeOf i (pderiv i p) := by
    rw [hq, degreeOf_mul_eq hp hq0]
    exact Nat.le_add_right _ _
  have key : ∀ m ∈ (pderiv i p).support, m i < degreeOf i p := fun m hm => by
    have hm' : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff] at hm ⊢
      intro h0
      rw [coeff_pderiv, h0, zero_mul] at hm
      exact hm rfl
    have := monomial_le_degreeOf i hm'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  obtain ⟨m, hm⟩ := support_nonempty.2 hne
  have hlt : degreeOf i (pderiv i p) < degreeOf i p := by
    rw [degreeOf_eq_sup i (pderiv i p)]
    exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (key m hm))).2 key
  omega

/-- A rational function all of whose partial derivatives vanish is constant: over a field of
characteristic zero, if `g ≠ 0` and `f ∂ᵢg = g ∂ᵢf` for every variable `Xᵢ`, then `f = c g` for
some `c ∈ k`. -/
theorem exists_eq_C_mul_of_mul_pderiv_eq [Field R] [CharZero R] {f g : MvPolynomial σ R}
    (hg : g ≠ 0) (h : ∀ i, f * pderiv i g = g * pderiv i f) : ∃ c, f = C c * g := by
  classical
  -- Write `f / g` in lowest terms.
  obtain ⟨f', g', c, hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' f g hg
  have hc : c ≠ 0 := left_ne_zero_of_mul hg
  have hg' : g' ≠ 0 := right_ne_zero_of_mul hg
  have h' (i : σ) : f' * pderiv i g' = g' * pderiv i f' := by
    have hi := h i
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at hi
    refine mul_left_cancel₀ (mul_ne_zero hc hc) ?_
    linear_combination hi
  -- `g'` divides `f' ∂ᵢg' = g' ∂ᵢf'` and is prime to `f'`, so it divides `∂ᵢg'`.
  have hpg (i : σ) : pderiv i g' = 0 :=
    pderiv_eq_zero_of_dvd (hrel.symm.dvd_of_dvd_mul_left ⟨pderiv i f', h' i⟩)
  have hpf (i : σ) : pderiv i f' = 0 := by
    have hi := h' i
    rw [hpg i, mul_zero, eq_comm, mul_eq_zero] at hi
    exact hi.resolve_left hg'
  have hconst {p : MvPolynomial σ R} (hp : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) :=
    vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem fun i =>
      notMem_vars_of_pderiv_eq_zero (hp i))
  obtain ⟨a, ha⟩ : ∃ a, f' = C a := ⟨_, hconst hpf⟩
  obtain ⟨b, hb⟩ : ∃ b, g' = C b := ⟨_, hconst hpg⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [C_0] at hb
    exact hg' hb
  refine ⟨a / b, ?_⟩
  rw [ha, hb]
  calc c * C a = c * C (a / b * b) := by rw [div_mul_cancel₀ _ hb0]
    _ = C (a / b) * (c * C b) := by
        rw [C_mul]
        ring

end MvPolynomial

namespace ExoticS4

variable {k σ : Type*}

section Jet

variable [CommRing k]

/-- Differentiating the arc derivative in a jet coordinate `t_{v,n+1}` that `f` does not
involve: `∂(∂f)/∂t_{v,n+1} = (n + 1) ∂f/∂t_{v,n}`. -/
theorem pderiv_jetDerivation_of_notMem_vars {f : MvPolynomial (σ × ℕ) k} {v : σ} {n : ℕ}
    (hf : (v, n + 1) ∉ f.vars) :
    pderiv (v, n + 1) (jetDerivation k f) = (n + 1) • pderiv (v, n) f := by
  classical
  have hzero : pderiv (v, n + 1) f = 0 := pderiv_eq_zero_of_notMem_vars hf
  by_cases hvn : (v, n) ∈ f.vars
  · rw [derivation_eq_sum_pderiv (jetDerivation k) f, map_sum, Finset.sum_eq_single (v, n)]
    · rw [pderiv_mul, pderiv_comm, hzero, map_zero, zero_mul, zero_add, jetDerivation_X,
        map_nsmul, pderiv_X_self, mul_smul_comm, mul_one]
    · rintro ⟨w, m⟩ _ hwm
      rw [pderiv_mul, pderiv_comm, hzero, map_zero, zero_mul, zero_add, jetDerivation_X,
        map_nsmul, pderiv_X_of_ne, smul_zero, mul_zero]
      intro h
      apply hwm
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      rw [h.1, h.2]
    · exact fun h => absurd hvn h
  · rw [pderiv_eq_zero_of_notMem_vars hvn, smul_zero, derivation_eq_sum_pderiv (jetDerivation k) f,
      map_sum]
    refine Finset.sum_eq_zero fun ⟨w, m⟩ hwm => ?_
    rw [pderiv_mul, pderiv_comm, hzero, map_zero, zero_mul, zero_add, jetDerivation_X,
      map_nsmul, pderiv_X_of_ne, smul_zero, mul_zero]
    intro h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    rw [h.1, h.2] at hwm
    exact hvn hwm

/-- An ordinary function `f(t_{·,0})` does not involve the jet coordinates of positive
order. -/
theorem pderiv_rename_eq_zero (f : MvPolynomial σ k) {v : σ} {m : ℕ} (hm : m ≠ 0) :
    pderiv (v, m) (rename (·, 0) f) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => hm ?_
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (vars_rename _ f h)
  exact (Prod.mk.inj hw).2.symm

/-- The arc derivative of an ordinary function only involves the jet coordinates of order at
most one. -/
theorem pderiv_jetDerivation_rename_eq_zero (f : MvPolynomial σ k) {v : σ} {m : ℕ}
    (hm : 2 ≤ m) : pderiv (v, m) (jetDerivation k (rename (·, 0) f)) = 0 := by
  classical
  rw [jetDerivation_rename, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [pderiv_mul, pderiv_rename_eq_zero _ (by omega), zero_mul, zero_add, pderiv_X_of_ne,
    mul_zero]
  intro h
  have := (Prod.mk.inj h).2
  omega

/-- The derivative in `t_{v,1}` of the arc derivative of an ordinary function `f(t_{·,0})` is
`(∂_v f)(t_{·,0})`. -/
theorem pderiv_one_jetDerivation_rename (f : MvPolynomial σ k) (v : σ) :
    pderiv (v, 1) (jetDerivation k (rename (·, 0) f)) = rename (·, 0) (pderiv v f) := by
  classical
  have hinj : Function.Injective fun v : σ => (v, 0) := fun _ _ h => (Prod.mk.inj h).1
  rw [pderiv_jetDerivation_of_notMem_vars, zero_add, one_smul]
  · exact pderiv_rename hinj v f
  · intro h
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (vars_rename _ f h)
    exact absurd (Prod.mk.inj hw).2 (by omega)

end Jet

section Localization

variable [CommRing k]

variable (S : Submonoid (MvPolynomial (σ × ℕ) k)) {L : Type*} [CommRing L] [Algebra k L]
  [Algebra (MvPolynomial (σ × ℕ) k) L] [IsScalarTower k (MvPolynomial (σ × ℕ) k) L]
  [IsLocalization S L]

variable (L) in
/-- The arc derivative on a localization `S⁻¹R` of the jet ring, given by the quotient rule
`∂(a / s) = (∂a · s - a · ∂s) / s²`. It is defined through the isomorphism
`S⁻¹R ⊗_R Ω_{R/k} ≅ Ω_{S⁻¹R/k}` (a localization is formally étale). -/
def localizedJetDerivation : Derivation k L L :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) S
  ((((Algebra.linearMap (MvPolynomial (σ × ℕ) k) L).comp
      (jetDerivation k).liftKaehlerDifferential).liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k
      (MvPolynomial (σ × ℕ) k) L).symm.toLinearMap).compDer (KaehlerDifferential.D k L)

/-- `localizedJetDerivation` extends the arc derivative. -/
theorem localizedJetDerivation_algebraMap (f : MvPolynomial (σ × ℕ) k) :
    localizedJetDerivation S L (algebraMap _ L f) = algebraMap _ L (jetDerivation k f) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) S
  simp only [localizedJetDerivation, Derivation.coe_comp, LinearMap.coe_comp,
    Function.comp_apply, Derivation.coeFn_coe, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Algebra.linearMap_apply,
    Derivation.liftKaehlerDifferential_comp_D]

end Localization

section Field

variable [Field k] [CharZero k]

/-- The quotient rule identity on the jet ring: if `s = g(t_{·,0}) ≠ 0` is ordinary and
`∂a · s = a · ∂s`, then `a = c s` for a constant `c ∈ k`. In other words, an element `a / s`
of an ordinary localization of the jet ring killed by the arc derivative is constant
(X l.≈8324–8327). -/
theorem eq_C_mul_of_jetDerivation_mul_eq {a : MvPolynomial (σ × ℕ) k} {g : MvPolynomial σ k}
    (hg : g ≠ 0)
    (h : jetDerivation k a * rename (·, 0) g = a * jetDerivation k (rename (·, 0) g)) :
    ∃ c, a = C c * rename (·, 0) g := by
  classical
  have hinj : Function.Injective fun v : σ => (v, 0) := fun _ _ h => (Prod.mk.inj h).1
  have hs : rename (·, 0) g ≠ 0 := by
    rw [Ne, ← map_zero (rename fun v : σ => (v, 0)), (rename_injective _ hinj).eq_iff]
    exact hg
  -- Step 1: `a` is ordinary. Differentiate in the top jet coordinate of `a`.
  have hord : ∀ p ∈ a.vars, p.2 = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨p, hp, hp0⟩ := hne
    obtain ⟨⟨v, n⟩, hvn, hmax⟩ := a.vars.exists_max_image Prod.snd ⟨p, hp⟩
    have hn : 1 ≤ n := by
      have := hmax p hp
      simp only at this
      omega
    have hnot : (v, n + 1) ∉ a.vars := fun h' => by simpa using hmax _ h'
    have key := congrArg (pderiv (v, n + 1)) h
    rw [pderiv_mul, pderiv_mul, pderiv_jetDerivation_of_notMem_vars hnot,
      pderiv_rename_eq_zero _ (by omega), pderiv_eq_zero_of_notMem_vars hnot,
      pderiv_jetDerivation_rename_eq_zero _ (by omega), mul_zero, add_zero, zero_mul,
      zero_add, mul_zero, mul_eq_zero] at key
    have hpd : pderiv (v, n) a = 0 :=
      (smul_eq_zero.1 (key.resolve_right hs)).resolve_left (by omega)
    exact notMem_vars_of_pderiv_eq_zero hpd hvn
  obtain ⟨f, rfl⟩ := exists_rename_eq_of_vars_subset_range a (fun v : σ => (v, 0)) hinj
    fun p hp => ⟨p.1, Prod.ext rfl (hord p hp).symm⟩
  -- Step 2: the coefficient of `t_{v,1}` is `∂_v f · g - f · ∂_v g`.
  have hpd (v : σ) : f * pderiv v g = g * pderiv v f := by
    have key := congrArg (pderiv (v, 1)) h
    rw [pderiv_mul, pderiv_mul, pderiv_one_jetDerivation_rename, pderiv_one_jetDerivation_rename,
      pderiv_rename_eq_zero _ one_ne_zero, pderiv_rename_eq_zero _ one_ne_zero, mul_zero,
      add_zero, zero_mul, zero_add, ← map_mul, ← map_mul, (rename_injective _ hinj).eq_iff] at key
    rw [← key, mul_comm]
  obtain ⟨c, rfl⟩ := exists_eq_C_mul_of_mul_pderiv_eq hg hpd
  exact ⟨c, by rw [map_mul, rename_C]⟩

variable (S : Submonoid (MvPolynomial (σ × ℕ) k)) {L : Type*} [CommRing L] [Algebra k L]
  [Algebra (MvPolynomial (σ × ℕ) k) L] [IsScalarTower k (MvPolynomial (σ × ℕ) k) L]
  [IsLocalization S L]

/-- The tangent-vector test on an ordinary localization (X l.≈8324–8327): let `S` be a
multiplicative set of ordinary functions `g(t_{·,0})` of the jet ring, and `D` a
`k`-derivation of the localization `S⁻¹R` extending the arc derivative. Then `D x = 0` if and
only if `x` is a constant. -/
theorem derivation_eq_zero_iff_of_algebraMap
    (hS : ∀ s ∈ S, ∃ g : MvPolynomial σ k, rename (·, 0) g = s) (D : Derivation k L L)
    (hD : ∀ f : MvPolynomial (σ × ℕ) k,
      D (algebraMap _ L f) = algebraMap _ L (jetDerivation k f)) {x : L} :
    D x = 0 ↔ ∃ c, algebraMap k L c = x := by
  constructor
  · intro hx
    by_cases h0 : (0 : MvPolynomial (σ × ℕ) k) ∈ S
    · have := IsLocalization.uniqueOfZeroMem (S := L) h0
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S x
    simp only at has
    obtain ⟨g, hg⟩ := hS s s.property
    have hs0 : (s : MvPolynomial (σ × ℕ) k) ≠ 0 := fun h => h0 (h ▸ s.property)
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [map_zero] at hg
      exact hs0 hg.symm
    -- Apply `D` to `x s = a`: the quotient rule gives `∂a · s = a · ∂s` in `S⁻¹R`.
    have hDa := congrArg D has
    rw [D.leibniz, hD, hD, hx, smul_zero, add_zero, smul_eq_mul] at hDa
    have hloc : algebraMap _ L (jetDerivation k a * s) =
        algebraMap _ L (a * jetDerivation k (s : MvPolynomial (σ × ℕ) k)) := by
      rw [map_mul, map_mul, ← hDa, ← has]
      ring
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists S L).1 hloc
    have ht0 : (t : MvPolynomial (σ × ℕ) k) ≠ 0 := fun h => h0 (h ▸ t.property)
    have hq := mul_left_cancel₀ ht0 ht
    rw [← hg] at hq
    obtain ⟨c, hc⟩ := eq_C_mul_of_jetDerivation_mul_eq hg0 hq
    refine ⟨c, (IsLocalization.map_units L s).mul_left_injective ?_⟩
    dsimp only
    rw [has, hc, hg, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  · rintro ⟨c, rfl⟩
    exact D.map_algebraMap c

/-- If `S` consists of ordinary functions, the kernel of a `k`-derivation of `S⁻¹R` extending
the arc derivative is `k` (X l.≈8324–8327). -/
theorem ker_derivation_eq_range_of_algebraMap
    (hS : ∀ s ∈ S, ∃ g : MvPolynomial σ k, rename (·, 0) g = s) (D : Derivation k L L)
    (hD : ∀ f : MvPolynomial (σ × ℕ) k,
      D (algebraMap _ L f) = algebraMap _ L (jetDerivation k f)) :
    LinearMap.ker (D : L →ₗ[k] L) = LinearMap.range (Algebra.linearMap k L) := by
  ext x
  rw [LinearMap.mem_ker, Derivation.coeFn_coe, derivation_eq_zero_iff_of_algebraMap S hS D hD,
    LinearMap.mem_range]
  rfl

/-- On an ordinary localization `S⁻¹R` of the jet ring the arc derivative kills exactly the
constants `k` (X l.≈8324–8327). -/
theorem ker_localizedJetDerivation
    (hS : ∀ s ∈ S, ∃ g : MvPolynomial σ k, rename (·, 0) g = s) :
    LinearMap.ker (localizedJetDerivation S L : L →ₗ[k] L) =
      LinearMap.range (Algebra.linearMap k L) :=
  ker_derivation_eq_range_of_algebraMap S hS _ (localizedJetDerivation_algebraMap S)

open SignIdempotents TensorProduct in
/-- The horizontal classes of `S⁻¹R ⊗_k P` for an ordinary localization `S⁻¹R` of the jet ring
and the profile algebra `P`: a `k`-derivation `D` with `D (a ⊗ 1) = ∂a ⊗ 1` for the arc
derivative `∂` has kernel `1 ⊗ P`, spanned by the sign idempotents `1 ⊗ e_ω`
(X l.≈8359–8363). This discharges the hypothesis `ker ∂ = k · 1` of
`ProfileKernel.ker_derivation`. -/
theorem ker_derivation_tensor_profileAlgebra
    (hS : ∀ s ∈ S, ∃ g : MvPolynomial σ k, rename (·, 0) g = s) {τ : Type*} [Finite τ]
    (D : Derivation k (L ⊗[k] ProfileAlgebra k τ) (L ⊗[k] ProfileAlgebra k τ))
    (hD : ∀ a, D (a ⊗ₜ 1) = localizedJetDerivation S L a ⊗ₜ 1) :
    LinearMap.ker (D : L ⊗[k] ProfileAlgebra k τ →ₗ[k] L ⊗[k] ProfileAlgebra k τ) =
      LinearMap.range
        (Algebra.TensorProduct.includeRight : ProfileAlgebra k τ →ₐ[k] L ⊗[k] _).toLinearMap :=
  haveI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  ProfileKernel.ker_derivation D _ hD (ker_localizedJetDerivation S hS)

end Field

end ExoticS4

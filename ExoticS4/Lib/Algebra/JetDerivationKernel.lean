module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The kernel of the arc derivative on the jet ring (Proposition 14.2)

In the proof of Proposition 14.2 the scalar match ring is a product of arc algebras, and
the derivative at a universal arc kills only the constants: "The derivative of an ordinary
function on the product at a universal arc evaluates its differential on an arbitrary tuple
of tangent vectors. Thus an ordinary function it kills is constant over `k`, by geometric
integrality and characteristic zero" (X l.8325–8327). The derivative is translation of the
arc parameter, normalized by `∂tₙ = (n + 1) tₙ₊₁` (X l.6185, 6834, 8343).

We prove this for the affine model: the jet ring `k[t_{v,n} | v ∈ σ, n ∈ ℕ]` of affine space
with coordinates `σ`, where `t_{v,n}` is the order-`n` coefficient of the universal arc in the
coordinate `v`. The paper's charts are smooth, geometrically integral and ordinarily
localized; this file does not treat them, nor the first-jet regularity used afterwards in the
same proof.

* `jetDerivation` is the derivation `t_{v,n} ↦ (n + 1) t_{v,n+1}`.
* `MvPolynomial.derivation_eq_sum_pderiv`: every derivation of a polynomial ring is
  `D f = ∑ᵢ ∂f/∂Xᵢ · D Xᵢ`, the sum over the variables of `f`.
* `jetDerivation_rename`: on an ordinary function `f(t_{·,0})` the arc derivative is
  `∑ᵥ (∂f/∂v)(t_{·,0}) · t_{v,1}`, the differential of `f` evaluated on the universal
  tangent vector `(t_{v,1})ᵥ`; `jetDerivation_rename_eq_sum` sums over all coordinates when
  `σ` is finite.
* `MvPolynomial.notMem_vars_of_pderiv_eq_zero`: in characteristic zero a polynomial whose
  partial derivative in `Xᵢ` vanishes does not involve `Xᵢ`.
* `jetDerivation_eq_zero_iff`, `ker_jetDerivation`: in characteristic zero the kernel of the
  arc derivative on the whole jet ring is `k`.
* `jetDerivation_rename_eq_zero_iff`: in particular an ordinary function killed by the arc
  derivative is constant (X l.8325–8327); equivalently all its partial derivatives vanish
  (`jetDerivation_rename_eq_zero_iff_forall_pderiv`).
-/

@[expose] public section

open MvPolynomial

namespace MvPolynomial

variable {R σ : Type*}

section CommSemiring

variable [CommSemiring R]

/-- A derivation of a polynomial ring is determined by its values on the variables:
`D f = ∑ᵢ ∂f/∂Xᵢ · D Xᵢ` for any finite set of indices containing the variables of `f`. -/
theorem derivation_eq_sum_pderiv_of_vars_subset (D : Derivation R (MvPolynomial σ R)
    (MvPolynomial σ R)) {f : MvPolynomial σ R} {s : Finset σ} (hs : f.vars ⊆ s) :
    D f = ∑ i ∈ s, pderiv i f * D (X i) := by
  classical
  have hD' (g : MvPolynomial σ R) : (∑ i ∈ s, D (X i) • pderiv i :
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) g = ∑ i ∈ s, pderiv i g * D (X i) := by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.coeFn_coe, smul_apply, smul_eq_mul, mul_comm]
  rw [← hD']
  refine derivation_eq_of_forall_mem_vars fun j hj => ?_
  rw [hD', Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [pderiv_X_of_ne (Ne.symm hij)]
  · exact fun hj' => absurd (hs hj) hj'

/-- The chain rule for a derivation of a polynomial ring: `D f = ∑ᵢ ∂f/∂Xᵢ · D Xᵢ`, the sum
over the variables of `f`. -/
theorem derivation_eq_sum_pderiv (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (f : MvPolynomial σ R) : D f = ∑ i ∈ f.vars, pderiv i f * D (X i) :=
  derivation_eq_sum_pderiv_of_vars_subset D subset_rfl

end CommSemiring

/-- In characteristic zero, a polynomial whose partial derivative in `Xᵢ` vanishes does not
involve `Xᵢ`. -/
theorem notMem_vars_of_pderiv_eq_zero [CommRing R] [IsDomain R] [CharZero R] {i : σ}
    {f : MvPolynomial σ R} (h : pderiv i f = 0) : i ∉ f.vars := by
  classical
  intro hi
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).1 hi
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hmi)
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  have h0 : (0 : MvPolynomial σ R).coeff (m - Finsupp.single i 1) = 0 := by simp
  rw [h, h0, tsub_add_cancel_of_le hle] at hc
  have hmi' : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hmi))
  have hcast : ((m - Finsupp.single i 1 : σ →₀ ℕ) i : R) + 1 = (m i : R) := by
    exact_mod_cast hmi'
  rw [hcast] at hc
  exact mul_ne_zero (mem_support_iff.1 hm)
    (Nat.cast_ne_zero.2 (Finsupp.mem_support_iff.1 hmi)) hc.symm

end MvPolynomial

namespace ExoticS4

variable (k : Type*) {σ : Type*}

section CommSemiring

variable [CommSemiring k]

/-- The arc derivative on the jet ring `k[t_{v,n}]` of affine space with coordinates `σ`:
translation of the arc parameter, `t_{v,n} ↦ (n + 1) t_{v,n+1}` (X l.6185, 6834, 8343).
Here `t_{v,n} = X (v, n)` is the order-`n` coefficient of the universal arc in the
coordinate `v`. -/
noncomputable def jetDerivation : Derivation k (MvPolynomial (σ × ℕ) k)
    (MvPolynomial (σ × ℕ) k) :=
  mkDerivation k fun p => (p.2 + 1) • X (p.1, p.2 + 1)

variable {k}

@[simp]
theorem jetDerivation_X (v : σ) (n : ℕ) :
    jetDerivation k (X (v, n) : MvPolynomial (σ × ℕ) k) = (n + 1) • X (v, n + 1) :=
  mkDerivation_X _ _ _

/-- The chain rule for the arc derivative of an ordinary function: for `f` in the coordinates
`σ`, the arc derivative of `f(t_{·,0})` is `∑ᵥ (∂f/∂v)(t_{·,0}) · t_{v,1}`, the differential
of `f` evaluated on the universal tangent vector `(t_{v,1})ᵥ` (X l.8325–8326). -/
theorem jetDerivation_rename (f : MvPolynomial σ k) :
    jetDerivation k (rename (·, 0) f) =
      ∑ v ∈ f.vars, rename (·, 0) (pderiv v f) * X (v, 1) := by
  classical
  have hinj : Function.Injective fun v : σ => (v, 0) := fun _ _ h => (Prod.mk.inj h).1
  rw [derivation_eq_sum_pderiv_of_vars_subset _ (vars_rename _ f), Finset.sum_image
    fun _ _ _ _ h => hinj h]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pderiv_rename hinj, jetDerivation_X, zero_add, one_smul]

/-- The chain rule for the arc derivative of an ordinary function, summed over all
coordinates. -/
theorem jetDerivation_rename_eq_sum [Fintype σ] (f : MvPolynomial σ k) :
    jetDerivation k (rename (·, 0) f) = ∑ v, rename (·, 0) (pderiv v f) * X (v, 1) := by
  classical
  rw [jetDerivation_rename]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
  rw [pderiv_eq_zero_of_notMem_vars hv, map_zero, zero_mul]

end CommSemiring

section CharZero

variable [CommRing k] [IsDomain k] [CharZero k]

/-- In characteristic zero the arc derivative kills only the constants of the jet ring. -/
theorem jetDerivation_eq_zero_iff {f : MvPolynomial (σ × ℕ) k} :
    jetDerivation k f = 0 ↔ ∃ c, f = C c := by
  classical
  refine ⟨fun hf => ?_, ?_⟩
  · refine ⟨f.coeff 0, vars_eq_empty_iff_eq_C.1 ?_⟩
    by_contra hne
    -- A variable `t_{v,n}` of `f` of maximal jet order `n`.
    obtain ⟨⟨v, n⟩, hvn, hmax⟩ :=
      f.vars.exists_max_image Prod.snd (Finset.ne_empty_iff_nonempty.1 hne)
    have hnot : (v, n + 1) ∉ f.vars := fun h => by simpa using hmax _ h
    have hzero : pderiv (v, n + 1) f = 0 := pderiv_eq_zero_of_notMem_vars hnot
    -- Differentiating `∂f = 0` in `t_{v,n+1}` gives `(n + 1) ∂f/∂t_{v,n} = 0`.
    have key : pderiv (v, n + 1) (jetDerivation k f) = (n + 1) • pderiv (v, n) f := by
      rw [derivation_eq_sum_pderiv (jetDerivation k) f, map_sum, Finset.sum_eq_single (v, n)]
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
    rw [hf, map_zero] at key
    have hpd : pderiv (v, n) f = 0 := (smul_eq_zero.1 key.symm).resolve_left (by omega)
    exact notMem_vars_of_pderiv_eq_zero hpd hvn
  · rintro ⟨c, rfl⟩
    exact derivation_C _ c

/-- In characteristic zero the kernel of the arc derivative on the jet ring is `k`. -/
theorem ker_jetDerivation :
    LinearMap.ker (jetDerivation k (σ := σ)).toLinearMap =
      LinearMap.range (Algebra.linearMap k (MvPolynomial (σ × ℕ) k)) := by
  ext f
  rw [LinearMap.mem_ker, Derivation.coeFn_coe, jetDerivation_eq_zero_iff,
    LinearMap.mem_range]
  simp [eq_comm, algebraMap_eq]

/-- The universal tangent-vector test (X l.8325–8327): in characteristic zero an ordinary
function `f(t_{·,0})` killed by the arc derivative is constant. -/
theorem jetDerivation_rename_eq_zero_iff {f : MvPolynomial σ k} :
    jetDerivation k (rename (·, 0) f) = 0 ↔ ∃ c, f = C c := by
  have hinj : Function.Injective fun v : σ => (v, 0) := fun _ _ h => (Prod.mk.inj h).1
  rw [jetDerivation_eq_zero_iff]
  refine exists_congr fun c => ?_
  rw [← rename_C (fun v : σ => (v, 0)) c]
  exact (rename_injective _ hinj).eq_iff

/-- The universal tangent-vector test in terms of partial derivatives: in characteristic zero
an ordinary function `f(t_{·,0})` is killed by the arc derivative if and only if all its
partial derivatives vanish. -/
theorem jetDerivation_rename_eq_zero_iff_forall_pderiv {f : MvPolynomial σ k} :
    jetDerivation k (rename (·, 0) f) = 0 ↔ ∀ v, pderiv v f = 0 := by
  rw [jetDerivation_rename_eq_zero_iff]
  constructor
  · rintro ⟨c, rfl⟩ v
    exact pderiv_C
  · intro h
    exact ⟨f.coeff 0, vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem
      fun v => notMem_vars_of_pderiv_eq_zero (h v))⟩

end CharZero

end ExoticS4

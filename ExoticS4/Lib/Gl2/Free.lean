/-
Freeness of the Hom lattices of the arc category over `k[T]`: paper F, Lemma 2.2 (F l.1201-1232).
-/
module

public import ExoticS4.Lib.Gl2.Basis
public import ExoticS4.Lib.Gl2.Laurent

/-!
# The Hom lattices are free over `k[T]`

If the value `(u / 2)²` of `T` is transcendental over `k`, the functions `T^j b_S`, for `j : ℕ` and
`S` a set of cycles of `π`, are `k`-linearly independent. With `homSub_eq_span` they form a
`k`-basis of `Hom = λ_π 𝔸`, that is, the `b_S` form a `k[T]`-basis:
`Hom(z_a, z_b) ≅ (A[X]/(X² - T))^{⊗ c(a,b)}` as `A = k[T]`-modules (F l.1206-1209).

For the Laurent pigments `t`, `i t`, `T = t⁴ / 4` is transcendental
(`Pigments.laurent_transcendental`).

The quantum degree of `T^j b_S` is `|O| - c + 2 |S| + 4 j`, `c` the number of cycles
(F l.1229-1230: "An undotted cup has degree `-c`, and each dot adds 2", shifted by `m = |O|`;
`deg T = 4`, F l.1197). `card_filter_degree` counts the `b_S` of a given degree: the rank formula
of the fibre `T = 0`.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv Polynomial

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R]

namespace Pigments

variable (P : Pigments R)

/-- The value of the constant function `T`. -/
def teeVal : R := (⅟2 * (P.r false : R) ^ 2) ^ 2

omit [Fintype O] in
theorem tee_eq : (P.tee : ColFun O R) = fun _ => P.teeVal := rfl

open Classical in
/-- **Independence over `k[T]`.** If `T` is transcendental over `k`, the functions `T^j b_S` are
`k`-linearly independent. -/
theorem linearIndependent_tee_pow_mul_dotted (hT : Transcendental k P.teeVal) (π : Perm O) :
    LinearIndependent k
      (fun x : ℕ × Finset (Quotient (Perm.SameCycle.setoid π)) => P.tee ^ x.1 * P.dotted π x.2) := by
  rw [linearIndependent_iff']
  intro s g hg x hx
  -- collect the coefficient of each `b_S` into a polynomial in `T`
  let p : Finset (Quotient (Perm.SameCycle.setoid π)) → k[X] := fun S =>
    ∑ y ∈ s with y.2 = S, monomial y.1 (g y)
  have hsum : ∑ S, aeval P.teeVal (p S) • P.dotted π S = 0 := by
    rw [← hg, ← Finset.sum_fiberwise s (fun y => y.2)]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [p, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2.symm, aeval_monomial]
    funext σ
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, tee_eq, smul_eq_mul, Algebra.smul_def]
    ring
  have hp := congrFun (P.dotted_injective π _ hsum) x.2
  have hp0 : p x.2 = 0 := (transcendental_iff.1 hT) _ hp
  have hc : (p x.2).coeff x.1 = 0 := by rw [hp0, coeff_zero]
  have hx' : x ∈ s.filter fun y => y.2 = x.2 := Finset.mem_filter.2 ⟨hx, rfl⟩
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem x hx', coeff_monomial_same] at hc
  · exact hc
  · intro y hy hne
    exact coeff_monomial_of_ne _ fun h => hne (Prod.ext h.symm (Finset.mem_filter.1 hy).2)

/-- **Lemma F:2.2, freeness.** For `T` transcendental, the functions `T^j b_S` form a `k`-basis
of `Hom`; equivalently the `b_S` form a `k[T]`-basis. -/
noncomputable def homBasis (hT : Transcendental k P.teeVal) (π : Perm O) :
    Module.Basis (ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) k (P.homSub k π) :=
  (Module.Basis.span (P.linearIndependent_tee_pow_mul_dotted hT π)).map
    (LinearEquiv.ofEq _ _ (P.homSub_eq_span k π).symm)

theorem homBasis_apply (hT : Transcendental k P.teeVal) (π : Perm O)
    (x : ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) :
    (P.homBasis hT π x : ColFun O R) = P.tee ^ x.1 * P.dotted π x.2 := by
  simp only [homBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

end Pigments

open LaurentPolynomial in
/-- For the Laurent pigments over a domain `K`, `T = t⁴ / 4` is transcendental over any
subring `k` of `K`. -/
theorem Pigments.laurent_transcendental {K : Type*} [CommRing K] [IsDomain K]
    [Invertible (2 : K)] [Invertible (2 : K[T;T⁻¹])] (i : K) (hi : i ^ 2 = -1)
    {k : Type*} [CommRing k] [Algebra k K] (hinj : Function.Injective (algebraMap k K)) :
    Transcendental k (Pigments.laurent i hi).teeVal := by
  have h2 : (⅟2 : K[T;T⁻¹]) = LaurentPolynomial.C (⅟2 : K) := by
    refine invOf_eq_right_inv ?_
    rw [← map_ofNat (LaurentPolynomial.C (R := K)) 2, ← map_mul, mul_invOf_self, map_one]
  have hτ : (Pigments.laurent i hi).teeVal =
      toLaurent (Polynomial.C ((⅟2 : K) ^ 2) * X ^ 4) := by
    rw [Pigments.teeVal, h2, Pigments.laurent]
    simp only [Bool.false_eq_true, if_false, T_pow, mul_pow, ← map_pow, map_mul,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
    norm_num
  rw [transcendental_iff]
  intro p hp
  rw [hτ, aeval_def, IsScalarTower.algebraMap_eq k K K[T;T⁻¹], ← eval₂_map] at hp
  have hC : algebraMap K K[T;T⁻¹] = (toLaurent : K[X] →+* K[T;T⁻¹]).comp Polynomial.C := by
    ext r
    rw [← LaurentPolynomial.C_eq_algebraMap, RingHom.comp_apply, Polynomial.toLaurent_C]
  rw [hC, ← hom_eval₂, ← Polynomial.comp] at hp
  have hp' := Polynomial.toLaurent_injective (R := K) (hp.trans (map_zero _).symm)
  rcases Polynomial.comp_eq_zero_iff.1 hp' with h | ⟨-, h⟩
  · exact (Polynomial.map_eq_zero_iff hinj).1 h
  · exfalso
    have hc : ((⅟2 : K) ^ 2) ≠ 0 := pow_ne_zero _ (Invertible.ne_zero _)
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_C_mul_X_pow _ _ hc, Polynomial.natDegree_C] at this
    omega

/-- **Lemma F:2.2, rank at `T = 0`.** Among the subsets `S` of a set of `c` circles, the number
with `m - c + 2 |S| = q` is the coefficient of `q^{m - c} (1 + q²)^c` ("An undotted cup has
degree `-c`, and each dot adds 2", F l.1229-1230, shifted by `m`). -/
theorem card_filter_degree (Q : Type*) [Fintype Q] [DecidableEq Q] (m : ℕ) (q : ℤ) :
    (Finset.univ.filter fun S : Finset Q =>
      (m : ℤ) - Fintype.card Q + 2 * S.card = q).card =
      ∑ j ∈ (Finset.range (Fintype.card Q + 1)).filter
        (fun j : ℕ => q = (m : ℤ) - Fintype.card Q + 2 * j), (Fintype.card Q).choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (Fintype.card Q + 1))
    (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ S))),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have : (Finset.univ.filter fun S : Finset Q =>
        (m : ℤ) - Fintype.card Q + 2 * S.card = q).filter (fun S => S.card = j) =
        Finset.powersetCard j Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun hS => hS.2, fun hS => ⟨by rw [hS, h], hS⟩⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hj
    exact h (by rw [← (Finset.mem_filter.1 hS).2, hj])

end ExoticS4.Gl2

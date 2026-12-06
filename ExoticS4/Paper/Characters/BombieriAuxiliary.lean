module

public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Bombieri's auxiliary function for counting rational places

For the curve estimate at X l.1537–1545, take two families of sections with
consecutive pole orders at one rational place. When the cardinality of the
constant field factors as two Frobenius powers, a relation among the products
using the first power produces a nonzero function using the second power.
Its zeros include every other rational place.

Reference: E. Bombieri, *Counting points on curves over finite fields*, §II.
-/

public section

namespace ExoticS4.Characters.Bombieri

open TauCeti AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem exists_pole_family (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (n : ℕ) :
    ∃ a : Fin n → F, ∀ i, a i ≠ 0 ∧ P.ord (a i) = -(2 * (genus k F : ℤ) + i) ∧
      a i ∈ riemannRochSpace (((2 * genus k F + n : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
  have h (i : Fin n) := P.exists_ord_eq_neg_and_forall_ne_ord_nonneg hF hex
    (n := 2 * genus k F + i) (Nat.le_add_right _ _)
  choose a ha ho hr using h
  exact ⟨a, fun i ↦ ⟨ha i, by simpa using ho i,
    (mem_riemannRochSpace_zsmul_ofPoint_iff (ha i)).mpr ⟨by have := ho i; omega, hr i⟩⟩⟩

private theorem independent_products (P : Place k F) {w m : ℕ} {a : Fin w → F} {b : Fin m → F}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) {t : ℤ}
    (oa : ∀ i, P.ord (a i) = -(t + i)) (ob : ∀ j, P.ord (b j) = -(t + j)) :
    LinearIndependent k (fun u : Fin m × Fin w ↦ a u.2 * b u.1 ^ w) := by
  refine P.linearIndependent_of_injective_ord (fun u ↦ mul_ne_zero (ha _) (pow_ne_zero _ (hb _))) ?_
  intro x y h
  simp only [P.ord_mul (ha _) (pow_ne_zero _ (hb _)), P.ord_pow, oa, ob] at h
  exact finProdFinEquiv.injective (Fin.ext (show x.2.val + w * x.1.val = y.2.val + w * y.1.val
    by exact_mod_cast (show (x.2.val : ℤ) + w * x.1.val = y.2.val + w * y.1.val by linarith)))

private theorem product_mem (P : Place k F) {A B : ℕ} {a b : F}
    (ha : a ∈ riemannRochSpace ((A : ℤ) • WeilDivisor.ofPoint P))
    (hb : b ∈ riemannRochSpace ((B : ℤ) • WeilDivisor.ofPoint P)) (v w : ℕ) :
    a ^ v * b ^ w ∈ riemannRochSpace (((v * A + w * B : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
  simpa [smul_smul, add_smul] using mul_mem_riemannRochSpace_add
    (pow_mem_riemannRochSpace_zsmul ha v) (pow_mem_riemannRochSpace_zsmul hb w)

private theorem singlePole_relation (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (hP : P.degree = 1) {n : ℕ} {I : Type*} [Fintype I]
    (f : I → F) (hf : ∀ i, f i ∈ riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P))
    (hsize : n + 1 < Fintype.card I) :
    ∃ c : I → k, ∑ i, c i • f i = 0 ∧ ∃ i, c i ≠ 0 := by
  let D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint P
  have hD : 0 ≤ D := zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (by positivity)
  have hdim : (Divisor.dim D : ℤ) ≤ n + 1 := by
    simpa only [posPart_of_nonneg hD, D, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP,
      Nat.cast_one, mul_one] using
      Divisor.dim_le_degree_posPart_add_one hF hex D
  have := finiteDimensional_riemannRochSpace hF D
  have hdep : ¬ LinearIndependent k (fun i ↦ (⟨f i, hf i⟩ : riemannRochSpace D)) :=
    fun h ↦ (show Fintype.card I ≤ Divisor.dim D from
      (Divisor.dim_def D).symm ▸ h.fintype_card_le_finrank).not_gt (by omega)
  obtain ⟨c, hc, hn⟩ := Fintype.not_linearIndependent_iff.mp hdep
  exact ⟨c, by simpa using congrArg (Submodule.subtype (riemannRochSpace D)) hc, hn⟩

private theorem frobenius_relation [Fintype k] {p : ℕ} [ExpChar k p] {v t : ℕ}
    (hq : v * p ^ t = Fintype.card k) {I : Type*} [Fintype I] (c a b : I → k)
    (h : ∑ i, c i * (a i ^ v * b i) = 0) :
    ∑ i, c i ^ p ^ t * (a i * b i ^ p ^ t) = 0 := by
  simpa only [map_sum, map_mul, map_pow, map_zero, iterateFrobenius_def, ← pow_mul,
    Nat.mul_comm (p ^ t) v, hq, FiniteField.pow_card] using congrArg (iterateFrobenius k p t) h

private theorem positive_order_of_relation [Fintype k] {p : ℕ} [ExpChar k p] {v t : ℕ}
    (hq : v * p ^ t = Fintype.card k) {I : Type*} [Fintype I] (Q : Place k F) (hQ : Q.degree = 1)
    (c : I → k) (a b : I → Q.integers) (h : ∑ i, c i • (a i ^ v * b i) = 0)
    (f : Q.integers) (hf : f = ∑ i, c i ^ p ^ t • (a i * b i ^ p ^ t)) (h0 : (f : F) ≠ 0) :
    0 < Q.ord (f : F) := by
  let ev := (Q.residueFieldEquivOfDegreeEqOne hQ).symm.toAlgHom.comp Q.eval
  have hvan : ev f = 0 := by
    simpa only [Function.comp_apply, hf, map_sum, map_smul, smul_eq_mul, map_pow, map_mul] using
      frobenius_relation hq c (ev ∘ a) (ev ∘ b) (by simpa using congrArg ev h)
  exact (Q.residue_eq_zero_iff_ord_pos h0).mp ((Q.residueFieldEquivOfDegreeEqOne hQ).symm.injective
    (by simpa only [ev, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Q.eval_apply,
      map_zero] using hvan))

private theorem positive_order_of_field_relation [Fintype k] {p : ℕ} [ExpChar k p] {v t : ℕ}
    (hq : v * p ^ t = Fintype.card k) {I : Type*} [Fintype I] (Q : Place k F) (hQ : Q.degree = 1)
    (c : I → k) (a b : I → F) (ha : ∀ i, a i ∈ Q.integers) (hb : ∀ i, b i ∈ Q.integers)
    (h : ∑ i, c i • (a i ^ v * b i) = 0) (h0 : ∑ i, c i ^ p ^ t • (a i * b i ^ p ^ t) ≠ 0) :
    0 < Q.ord (∑ i, c i ^ p ^ t • (a i * b i ^ p ^ t)) := by
  let A (i : I) : Q.integers := ⟨a i, ha i⟩
  let B (i : I) : Q.integers := ⟨b i, hb i⟩
  let inc := IsScalarTower.toAlgHom k Q.integers F
  have hreg : ∑ i, c i • (A i ^ v * B i) = 0 := Subtype.val_injective
    (show inc _ = inc 0 by simpa only [map_sum, map_smul, map_mul, map_pow, map_zero,
      inc, IsScalarTower.toAlgHom_apply, ValuationSubring.algebraMap_apply, A, B] using h)
  let z := ∑ i, c i ^ p ^ t • (A i * B i ^ p ^ t)
  have hz : (z : F) = ∑ i, c i ^ p ^ t • (a i * b i ^ p ^ t) :=
    show inc z = _ by simp only [z, map_sum, map_smul, map_mul, map_pow, inc,
      IsScalarTower.toAlgHom_apply, ValuationSubring.algebraMap_apply, A, B]
  exact hz ▸ positive_order_of_relation hq Q hQ c A B hreg z rfl (hz ▸ h0)

/-- Bombieri interpolation at one rational place for the count of X l.1537–1545.
Here `v * w = q` and `w` is a Frobenius power. The auxiliary function vanishes
at every other rational place, with an explicit bound on its only possible pole. -/
theorem exists_auxiliary [Fintype k] {p : ℕ} [ExpChar k p] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) (hP : P.degree = 1)
    {v w t : ℕ} (hw : w = p ^ t) (hq : v * w = Fintype.card k) (m : ℕ)
    (hsize : v * (2 * genus k F + w) + (2 * genus k F + m) + 1 < m * w) :
    ∃ f : F, f ≠ 0 ∧ f ∈ riemannRochSpace
      ((((2 * genus k F + w) + w * (2 * genus k F + m) : ℕ) : ℤ) • WeilDivisor.ofPoint P) ∧
      ∀ Q : Place k F, Q ≠ P → Q.degree = 1 → 0 < Q.ord f := by
  obtain ⟨a, ha⟩ := exists_pole_family hF hex P w
  obtain ⟨b, hb⟩ := exists_pole_family hF hex P m
  obtain ⟨c, hc, j, hj⟩ := singlePole_relation hF hex P hP
    (fun u : Fin m × Fin w ↦ a u.2 ^ v * b u.1)
    (fun u ↦ by simpa only [pow_one, one_mul] using product_mem P (ha u.2).2.2 (hb u.1).2.2 v 1)
    (by simpa using hsize)
  let f := ∑ u, c u ^ w • (a u.2 * b u.1 ^ w)
  have hf : f ≠ 0 := fun h ↦ pow_ne_zero w hj
    (Fintype.linearIndependent_iff.mp (independent_products P
      (fun i ↦ (ha i).1) (fun i ↦ (hb i).1) (fun i ↦ (ha i).2.1) (fun i ↦ (hb i).2.1))
      (fun u ↦ c u ^ w) h j)
  refine ⟨f, hf, Submodule.sum_mem _ (fun u _ ↦ Submodule.smul_mem _ _ (by
    simpa only [pow_one, one_mul] using product_mem P (ha u.2).2.2 (hb u.1).2.2 1 w)),
    fun Q hne hQ ↦ ?_⟩
  subst w
  exact positive_order_of_field_relation hq Q hQ c (fun u ↦ a u.2) (fun u ↦ b u.1)
    (fun u ↦ Q.mem_integers_iff_ord_nonneg.mpr
      (((mem_riemannRochSpace_zsmul_ofPoint_iff (ha u.2).1).mp (ha u.2).2.2).2 Q hne))
    (fun u ↦ Q.mem_integers_iff_ord_nonneg.mpr
      (((mem_riemannRochSpace_zsmul_ofPoint_iff (hb u.1).1).mp (hb u.1).2.2).2 Q hne)) hc hf

private theorem card_le_of_auxiliary (hF : IsFunctionField k F) (S : Finset (Place k F))
    {P : Place k F} (hP : P ∈ S) (hdeg : P.degree = 1) {n : ℕ} {f : F} (h0 : f ≠ 0)
    (hf : f ∈ riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P))
    (hz : ∀ Q ∈ S, Q ≠ P → 0 < Q.ord f) : S.card ≤ n + 1 := by
  classical
  let z := Units.mk0 f h0
  have hs : S.erase P ⊆ (Divisor.zeros hF z).support := fun Q h ↦
    (Divisor.mem_support_zeros_iff hF).mpr (hz Q (Finset.mem_of_mem_erase h)
      (Finset.ne_of_mem_erase h))
  have hpole := (poles_le_iff_mem_riemannRochSpace hF
    (zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (Int.natCast_nonneg n)) z).mpr hf
  have hbound := (Divisor.card_support_le_degree hF (Divisor.zeros_nonneg hF z)).trans
    ((Divisor.degree_zeros_eq_degree_poles hF z).le.trans (Divisor.degree_le_of_le hpole))
  simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg, Nat.cast_one, mul_one] at hbound
  exact (Finset.card_erase_add_one hP) ▸ Nat.add_le_add_right
    ((Finset.card_le_card hs).trans (by exact_mod_cast hbound)) 1

private theorem card_le_of_factors [Fintype k] {p : ℕ} [ExpChar k p]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {v w t : ℕ}
    (hw : w = p ^ t) (hq : v * w = Fintype.card k) (hvw : v ≤ w) (hw₂ : 2 ≤ w)
    (S : Finset (Place k F)) (hS : ∀ Q ∈ S, Q.degree = 1) :
    S.card ≤ Fintype.card k + (12 * genus k F + 10) * w := by
  obtain h | ⟨P, hP⟩ := S.eq_empty_or_nonempty
  · simp [h]
  let g := genus k F
  let m := v + 8 * g + 8
  have hsize : v * (2 * g + w) + (2 * g + m) + 1 < m * w := by
    dsimp only [m]
    nlinarith [Nat.mul_le_mul_left g hvw, Nat.mul_le_mul_left g hw₂]
  obtain ⟨f, h0, hf, hz⟩ := exists_auxiliary hF hex P (hS P hP) hw hq m hsize
  refine (card_le_of_auxiliary hF S hP (hS P hP) h0 hf
    (fun Q hQ hne ↦ hz Q hne (hS Q hQ))).trans ?_
  dsimp only [m, g]
  nlinarith only [hq, hw₂, Nat.mul_le_mul_left (genus k F) hw₂]

/-- Uniform Stepanov–Bombieri upper estimate on rational places (X l.1537–1545).
In characteristic `p`, the error coefficient `p * (12g + 10)` works in both
even and odd absolute degrees. -/
theorem card_rational_places_le [Fintype k] (p : ℕ) [CharP k p]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) (hS : ∀ Q ∈ S, Q.degree = 1) :
    S.card ≤ Fintype.card k + (12 * genus k F + 10) * p * Nat.sqrt (Fintype.card k) := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  let v := p ^ (n.val / 2)
  let w := p ^ ((n.val + 1) / 2)
  have hq : v * w = Fintype.card k := by
    rw [hn, show v * w = p ^ (n.val / 2 + (n.val + 1) / 2) from (pow_add ..).symm,
      show n.val / 2 + (n.val + 1) / 2 = n.val by omega]
  have hvw : v ≤ w := Nat.pow_le_pow_right hp.pos (by omega : n.val / 2 ≤ (n.val + 1) / 2)
  have hw₂ : 2 ≤ w := hp.two_le.trans (by
    simpa only [pow_one] using
      Nat.pow_le_pow_right hp.pos (show 1 ≤ (n.val + 1) / 2 by have := n.pos; omega))
  have hwv : w ≤ p * v := by
    simpa only [v, pow_succ'] using Nat.pow_le_pow_right hp.pos
      (show (n.val + 1) / 2 ≤ n.val / 2 + 1 by omega)
  have hv : v ≤ Nat.sqrt (Fintype.card k) :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left v hvw).trans_eq hq)
  exact (card_le_of_factors hF hex (p := p) (t := (n.val + 1) / 2) rfl hq hvw hw₂ S hS).trans
    (Nat.add_le_add_left (by
      simpa only [mul_assoc] using
        Nat.mul_le_mul_left (12 * genus k F + 10) (hwv.trans (Nat.mul_le_mul_left p hv))) _)

end ExoticS4.Characters.Bombieri

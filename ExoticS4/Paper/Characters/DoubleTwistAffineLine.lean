module

public import ExoticS4.Paper.Characters.DoubleTwistRationalPoint
import ExoticS4.Paper.Characters.TraceDescent

/-!
# Filled double-twist coordinates on the residue affine line

On the entire affine line over an algebraically closed field a nonconstant
polynomial attains a root of the positive-degree Chebyshev denominator.
Equation (3.3) rules this out. After rational trace descent the regularity of
the squared traces suffices for the specialization (X 1285–1292).
-/

@[expose] public noncomputable section

open Polynomial

namespace ExoticS4.Characters.DoubleTwist

variable {k : Type*} [Field k]

/-- The degree of the Chebyshev denominator for the signed twist parameter,
in every characteristic other than two. -/
theorem natDegree_filled_chebyshev (h2 : (2 : k) ≠ 0) (n : ℤ) :
    (Chebyshev.S k (n - 1)).natDegree = n.natAbs - 1 := by
  let : Invertible (2 : k) := invertibleOfNonzero h2
  let : NeZero (2 : k) := ⟨h2⟩
  rw [Chebyshev.S_eq_U_comp_half_mul_X, natDegree_comp, Chebyshev.natDegree_U,
    natDegree_C_mul_X _ (by rw [invOf_eq_inv]; exact inv_ne_zero h2), mul_one, sub_add_cancel]

variable [IsAlgClosed k]

/-- A rational function regular at every finite point of the affine line
is represented by its numerator polynomial. -/
theorem eq_num_of_regular_affine {f : RatFunc k} (h : ∀ a : k, f.denom.eval a ≠ 0) :
    f = algebraMap k[X] (RatFunc k) f.num := by
  have hd : f.denom.natDegree = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f.denom
      (fun he => hn (Nat.eq_zero_of_le_zero (natDegree_le_of_degree_le he.le)))
    exact h a ha
  have h1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom f) hd
  simpa only [h1, map_one, div_one] using (RatFunc.num_div_denom f).symm

/-- Equation (3.3) with a polynomial multiplier forces its polynomial
commutator coordinate to be constant on the entire residue affine line. -/
theorem eq_C_of_affine_chebyshev (h2 : (2 : k) ≠ 0) {n : ℤ} (hn : 2 ≤ n.natAbs)
    (s m : k[X]) (h : (Chebyshev.S k (n - 2)).comp s =
      (Chebyshev.S k (n - 1)).comp s * m) : s = C (s.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra hs
  have hd : ((Chebyshev.S k (n - 1)).comp s).natDegree ≠ 0 := by
    rw [natDegree_comp, natDegree_filled_chebyshev h2]
    exact mul_ne_zero (by omega) hs
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root ((Chebyshev.S k (n - 1)).comp s)
    (fun he => hd (Nat.eq_zero_of_le_zero (natDegree_le_of_degree_le he.le)))
  have hrel := congrArg (Polynomial.eval a) h
  simp only [eval_comp, eval_mul] at hrel
  exact S_eval_ne_zero hrel (by simpa only [IsRoot, eval_comp] using ha)

/-- For a generically irreducible rational filled-knot pair, regularity of
`t²` and `c²` on all of the residue affine line forces the three
coordinates to be constant (X 1285–1292). -/
theorem rational_constant_of_regular_affine (h2 : (2 : k) ≠ 0) {n : ℤ} (hn : 2 ≤ n.natAbs)
    {s t c2 : RatFunc k}
    (ht : ∀ a : k, (t ^ 2).denom.eval a ≠ 0)
    (hc : ∀ a : k, c2.denom.eval a ≠ 0)
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S (RatFunc k) (n - 2)).eval s =
      (Chebyshev.S (RatFunc k) (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ s₀ t₀ c₀ : k, s = RatFunc.C s₀ ∧ t = RatFunc.C t₀ ∧ c2 = RatFunc.C c₀ := by
  have tp := eq_num_of_regular_affine fun a => regularAt_of_square (ht a)
  have cp := eq_num_of_regular_affine hc
  let m := 1 - t.num * (t.num - 1) * (t.num + 2 - c2.num)
  let i := IsScalarTower.toAlgHom k k[X] (RatFunc k)
  have ht' : i t.num = t := tp.symm
  have hc' : i c2.num = c2 := cp.symm
  let p := 2 + t.num ^ 2 * ((t.num - 2) * (t.num + 2 - c2.num))
  have sp : i p = s := by
    simp only [p, map_add, map_sub, map_pow, map_mul, map_ofNat, ht', hc', ← h32]
  have hS (j : ℤ) : i ((Chebyshev.S k j).comp p) = (Chebyshev.S (RatFunc k) j).eval s := by
    rw [comp_eq_aeval, ← aeval_algHom_apply i, Chebyshev.aeval_S]
    rw [sp]
  have hm : i m = 1 - t * (t - 1) * (t + 2 - c2) := by
    simp only [m, map_sub, map_mul, map_one, map_add, map_ofNat, ht', hc']
  have hpoly : (Chebyshev.S k (n - 2)).comp p = (Chebyshev.S k (n - 1)).comp p * m := by
    apply RatFunc.algebraMap_injective (K := k)
    change i _ = i _
    rw [map_mul, hS, hS, hm, h33]
  have he := eq_C_of_affine_chebyshev h2 hn p m hpoly
  have hconst : s = RatFunc.C (p.coeff 0) :=
    sp.symm.trans ((congrArg (algebraMap k[X] (RatFunc k)) he).trans (RatFunc.algebraMap_C _))
  obtain ⟨t₀, c₀, ht₀, hc₀⟩ := remaining_coordinates_constant hconst h32 h33 hd
  exact ⟨_, t₀, c₀, hconst, ht₀, hc₀⟩

end ExoticS4.Characters.DoubleTwist

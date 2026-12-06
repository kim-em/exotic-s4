module

public import ExoticS4.Paper.Characters.DoubleTwist
public import ExoticS4.Paper.Characters.QuadraticBranch
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Link representations on a selected residue branch

In X l.1055–1066, 1353–1377 the residue point selects the roots of (3.4).
Lift the actual signed relation in a valuation ring of an algebraically closed
field. Both character coordinates then specialize to the chosen values.
-/

public section

open Polynomial IsLocalRing

namespace ExoticS4.Characters.DoubleTwist

universe u

private theorem map_eval_S {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : A) (j : ℤ) : f ((Chebyshev.S A j).eval x) = (Chebyshev.S B j).eval (f x) := by
  rw [← eval_map_apply, Chebyshev.map_S]

/-- Equations (3.2) and (3.3) for the specified sign of the twist (X l.1049–1057). -/
structure LinkCoordinates {A : Type*} [CommRing A] (n : ℤ) (s t c : A) : Prop where
  word : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c ^ 2))
  relation : (Chebyshev.S A (n - 2)).eval s =
    (Chebyshev.S A (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c ^ 2))

/-- The residue character equations persist under field embeddings (X l.1353–1354). -/
theorem LinkCoordinates.map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n : ℤ} {s t c : A} (h : LinkCoordinates n s t c) : LinkCoordinates n (f s) (f t) (f c) := by
  constructor
  · simpa only [map_add, map_pow, map_mul, map_sub, map_ofNat] using congrArg f h.word
  · simpa only [map_eval_S, map_mul, map_sub, map_one, map_add, map_ofNat, map_pow] using
      congrArg f h.relation

/-- A selected solution in the residue field of (3.2)–(3.3) lifts over any
prescribed integral word trace with this residue (X l.1353–1377). -/
theorem lift_link_coordinates {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    (s : V) {n : ℤ} {t₀ c₀ : ResidueField V} (h : LinkCoordinates n (residue V s) t₀ c₀)
    (hs : residue V s ≠ 2) (ht : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) :
    ∃ t c : V, residue V t = t₀ ∧ residue V c = c₀ ∧ LinkCoordinates n (s : K) (t : K) (c : K) := by
  let U := (Chebyshev.S V (n - 1)).eval s
  let W := (Chebyshev.S V (n - 2)).eval s
  have hu : IsUnit U := (residue_ne_zero_iff_isUnit U).mp (by
    rw [map_eval_S]; exact S_eval_ne_zero h.relation)
  have hd : IsUnit (s - 2) := (residue_ne_zero_iff_isUnit _).mp (by
    simpa only [map_sub, map_ofNat] using sub_ne_zero.mpr hs)
  let l : V := (1 - W * ↑hu.unit⁻¹) * ↑hd.unit⁻¹
  have hl {B : Type u} [Field B] (f : V →+* B) : f l =
      (1 - (Chebyshev.S B (n - 2)).eval (f s) / (Chebyshev.S B (n - 1)).eval (f s)) /
        (f s - 2) := by
    simp only [l, map_mul, map_sub, map_one, map_units_inv, div_eq_mul_inv,
      hu.unit_spec, hd.unit_spec, U, W, map_eval_S, map_ofNat]
  obtain ⟨y, t, c, _, htr, hcr, hy, hyt, hunit, hc⟩ :=
    exists_lift_quadratic_branch V s l t₀⁻¹ t₀ c₀
      (by rw [hl]; exact (curve_of_relation h.word h.relation (S_eval_ne_zero h.relation) hs).1)
      (inv_mul_cancel₀ ht) ht₂ (by linear_combination -h.word)
  let f := V.subtype
  have hy' : f y = (f t)⁻¹ := eq_inv_of_mul_eq_one_left (by
    simpa only [map_mul, map_one] using congrArg f hyt)
  have hden : f t ^ 2 * (f t - 2) ≠ 0 := by
    simpa only [map_mul, map_pow, map_sub, map_ofNat] using (hunit.map f).ne_zero
  have hc' := congrArg f hc
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat] at hc'
  obtain ⟨h32, h33⟩ := relation_of_curve (c2 := (f c) ^ 2)
    (fun he ↦ hden (by simp [he])) (sub_ne_zero.mp (right_ne_zero_of_mul hden))
    (sub_ne_zero.mp (by simpa only [map_sub, map_ofNat] using (hd.map f).ne_zero))
    (by simpa only [U, map_eval_S] using (hu.map f).ne_zero)
    (by simpa only [map_add, map_sub, map_pow, map_mul, map_one, map_zero, map_ofNat, hy', hl f]
        using congrArg f hy)
    (by rw [← hc', mul_div_cancel_right₀ _ hden]; ring)
  exact ⟨t, c, htr, hcr, h32, h33⟩

/-- The two lifted trace coordinates give actual determinant-one link matrices
with the prescribed signed filling word (X l.1062–1066, 1364–1377). -/
theorem lift_link_representation {K : Type*} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    (s : V) {n : ℤ} {t₀ c₀ : ResidueField V} (h : LinkCoordinates n (residue V s) t₀ c₀)
    (hs : residue V s ≠ 2) (ht : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) (hc₀ : c₀ ^ 2 ≠ 4) :
    ∃ (t c : V) (u v : Matrix.SpecialLinearGroup (Fin 2) K),
      residue V t = t₀ ∧ residue V c = c₀ ∧ SL2.tr u = c ∧ SL2.tr v = c ∧
      SL2.tr (u * v⁻¹) = t ∧ SL2.tr (w u v) = s ∧ w u v ^ n * u * (w u v ^ n)⁻¹ = v := by
  obtain ⟨t, c, htr, hcr, hK⟩ := lift_link_coordinates V s h hs ht ht₂
  let p : K[X] := X ^ 2 - C (c : K) * X + 1
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_root p (by
    have hp : p.degree = 2 := by dsimp [p]; compute_degree!
    rw [hp]; decide)
  have he : q ^ 2 - (c : K) * q + 1 = 0 := by simpa [p, IsRoot] using hq
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at he
  have heq : q + q⁻¹ = (c : K) := by field_simp; linear_combination he
  have hq1 : q ^ 2 ≠ 1 := by
    intro hq1
    have hc4 : (c : K) ^ 2 = 4 := by rw [← heq]; field_simp; linear_combination (q ^ 2 - 1) * hq1
    have hc4' : c ^ 2 = 4 := Subtype.val_injective hc4
    exact hc₀ (by simpa only [map_pow, map_ofNat, hcr] using congrArg (residue V) hc4')
  obtain ⟨u, v, _, hu, hv, htuv, hw, hrel⟩ := exists_representation (n := n) hq0 hq1
    (heq.symm ▸ hK.word) (heq.symm ▸ hK.relation)
  exact ⟨t, c, u, v, htr, hcr, hu.trans heq, hv.trans heq, htuv, hw, hrel⟩

/-- In odd characteristic the positive-index polynomials S have their full
degree, including at indices divisible by the characteristic (X l.1055–1060). -/
private theorem natDegree_S_nat {k : Type*} [Field k] [NeZero (2 : k)] (m : ℕ) :
    (Chebyshev.S k m).natDegree = m := by
  let := invertibleOfNonzero (NeZero.ne (2 : k))
  rw [Chebyshev.S_eq_U_comp_half_mul_X, natDegree_comp, Chebyshev.natDegree_U_natCast,
    invOf_eq_inv, natDegree_C_mul_X _ (inv_ne_zero (NeZero.ne _)), mul_one]

/-- For a negative signed twist, a transcendental word trace forces the squared
meridian trace to vary in odd characteristic (X l.1079–1090, 1507–1511).
If the latter were constant, (3.2) would be quartic in t. The two sides of
(3.3) would then have degrees 4m+4 and at most 4m+3. -/
theorem LinkCoordinates.transcendental_meridian_sq {k K : Type*} [Field k] [Field K]
    [Algebra k K] [NeZero (2 : k)] {s t c : K} {m : ℕ}
    (h : LinkCoordinates (-((m : ℤ) + 1)) s t c) (hs : Transcendental k s) :
    Transcendental k (c ^ 2) := by
  intro hc
  let L := algebraicClosure k K
  let b : L := ⟨c ^ 2, mem_algebraicClosure_iff.mpr hc⟩
  let P : L[X] := 2 + X ^ 2 * ((X - 2) * (X + 2 - C b))
  let Q : L[X] := 1 - X * (X - 1) * (X + 2 - C b)
  have hp : P.natDegree = 4 := by dsimp [P]; compute_degree!
  have hq : Q.natDegree ≤ 3 := by dsimp [Q]; compute_degree
  have hb : algebraMap L K b = c ^ 2 := rfl
  have hP : aeval t P = s := by
    simpa only [P, map_add, map_pow, map_sub, map_mul, aeval_C, map_ofNat, aeval_X, hb]
      using h.word.symm
  have hts : Transcendental L t := by
    intro ha
    have ht : t ∈ L := mem_algebraicClosure_iff.mpr (ha.restrictScalars k)
    apply hs <| mem_algebraicClosure_iff.mp ?_
    rw [h.word]
    have ht2 : t ^ 2 ∈ L := by simpa only [sq] using L.mul_mem ht ht
    exact L.add_mem (L.natCast_mem 2) (L.mul_mem ht2 (L.mul_mem
      (L.sub_mem ht (L.natCast_mem 2)) (L.sub_mem (L.add_mem ht (L.natCast_mem 2)) b.property)))
  have he := h.relation
  rw [Chebyshev.S_neg_sub_two, Chebyshev.S_neg_sub_one, add_sub_cancel_right] at he
  simp only [eval_neg, neg_mul, neg_inj] at he
  have hpoly : (Chebyshev.S L (m + 1)).comp P = (Chebyshev.S L m).comp P * Q := by
    apply (transcendental_iff_injective.mp hts)
    simpa only [aeval_comp, hP, Chebyshev.aeval_S, map_mul, Q, map_sub, map_one,
      map_add, map_ofNat, aeval_C, aeval_X, hb] using he
  have hdeg := (congrArg natDegree hpoly).le.trans (natDegree_mul_le ..)
  have : NeZero (2 : L) := ⟨fun h ↦ NeZero.ne (2 : k) ((algebraMap k L).injective
    (by simpa only [map_ofNat, map_zero] using h))⟩
  rw [← Int.natCast_succ, natDegree_comp, natDegree_comp,
    natDegree_S_nat, natDegree_S_nat, hp] at hdeg
  omega

/-- Specialize independent trace parameters to any prescribed tuple over the
constant field, at one valuation of the whole ambient field (X l.1353–1377). -/
theorem exists_valuation_of_parameters {ι k K : Type*} [Field k] [Field K] [Algebra k K]
    {x : ι → K} (hx : AlgebraicIndependent k x) (a : ι → k) :
    ∃ (V : ValuationSubring K) (f : k →+* V) (s : ι → V),
      (∀ j, (s j : K) = x j) ∧ ∀ j, residue V (s j) = residue V (f (a j)) := by
  let e := AlgEquiv.ofInjective (MvPolynomial.aeval x)
    (algebraicIndependent_iff_injective_aeval.mp hx)
  let A := (MvPolynomial.aeval (R := k) x).range
  let ψ : A →+* k := (MvPolynomial.eval a).comp e.symm.toRingHom
  obtain ⟨V, hAV, hker⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (RingHom.ker ψ)
    (RingHom.ker_ne_top ψ)
  let g := (Subring.inclusion hAV).comp e.toRingHom
  refine ⟨V, g.comp MvPolynomial.C, fun j ↦ g (MvPolynomial.X j), fun j ↦ ?_, fun j ↦ ?_⟩
  · exact MvPolynomial.aeval_X x j
  · rw [← sub_eq_zero, ← map_sub]
    apply (residue_eq_zero_iff _).mpr
    apply V.coe_mem_nonunits_iff.mp
    refine hker ⟨e (MvPolynomial.X j - MvPolynomial.C (a j)), ?_, ?_⟩
    · change MvPolynomial.eval a (e.symm (e _)) = 0
      simp
    · rw [map_sub]
      rfl

/-- The signed matrix relator yields the two scalar equations at the selected
residue point (X l.1050–1057, 1364–1377). -/
theorem LinkCoordinates.of_rep {K : Type*} [Field K] {u v : Matrix.SpecialLinearGroup (Fin 2) K}
    {s t c : K} {n : ℤ} (hs : SL2.tr (w u v) = s) (ht : SL2.tr (u * v⁻¹) = t)
    (hu : SL2.tr u = c) (hv : SL2.tr v = c) (ht₂ : t ≠ 2)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v) : LinkCoordinates n s t c := by
  have hne : u ≠ v := by rintro rfl; apply ht₂; simpa using ht.symm
  exact ⟨by simpa only [hs, ht] using tr_w hu hv,
    by simpa only [hs, ht] using (relator_iff hu hv hne n).mp hrel⟩

end ExoticS4.Characters.DoubleTwist

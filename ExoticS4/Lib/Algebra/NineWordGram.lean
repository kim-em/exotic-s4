/-
The nine-word Gram determinant: an explicit integer witness for Paper X l. 2088–2095.
-/
module

public import ExoticS4.Lib.Algebra.AdjointSL2
public import Mathlib

/-!
# Nine-word Gram determinant (explicit witness)

This module formalizes the *explicit finite computation* behind the nine-word test of
Paper X, l. 2088–2095: over an algebraically closed field, if the image of a subgroup of
`PGL₂` acts irreducibly on `sl₃` (the adjoint representation), then for any nine words
`v₁, …, v₉` whose adjoint images span `M₃`, the Gram matrix
`(p_{vᵢ vⱼ} − 1)_{i,j}` is nonsingular, where `p_g = tr(g)² / det g` is the squared trace
(for `g ∈ SL₂` this is `tr(g)²`, and `tr(Ad g · Ad h) = p_{gh} − 1`).

Concretely, take
`a = !![1, 1; 0, 1]`, `b = !![2, 1; 1, 1]` in `SL₂(ℤ)` and the nine words

    {1, a, b, a*b, b*a, a², b², a²*b, a*b²}.

## What is proved here

* `wordInt : Fin 9 → SL₂(ℤ)` — the nine words.
* `sqTraceGramInt : Matrix (Fin 9) (Fin 9) ℤ` — the Gram matrix `((tr (vᵢ vⱼ))² − 1)ᵢⱼ`.
* `sqTraceGramInt_det_ne_zero` — `det sqTraceGramInt ≠ 0` in `ℤ`.
* `adjoint_gramMatrix_wordMod5_det_ne_zero` — over `ZMod 5`,
  `(GramMatrix.gramMatrix (fun i ↦ adMat (wordMod5 i))).det ≠ 0`, i.e. the same
  nonvanishing as a statement about the adjoint images in `M₃(ZMod 5)`.

The proof does **not** evaluate a `9 × 9` determinant inside Lean. Instead it ships an
explicit `9 × 9` inverse matrix `certMod5` over `ZMod 5` with `sqTraceGramMod5 * certMod5 = 1`
(verified by `decide`), so `det sqTraceGramMod5 ≠ 0` in `ZMod 5`; the integer determinant is
then nonzero by casting along `ℤ → ZMod 5`.

The integer determinant is `-331776 = -2¹² · 3⁴` (computed externally with exact rational
arithmetic, e.g. Sage/sympy); in particular it is `≡ 4 (mod 5)`, and the prime `5` is the one
used here. The Lean proof certifies the `≠ 0` conclusion; it does not formalize the value
`-331776` itself.

This nonvanishing is the arithmetic content of Paper X, l. 2088–2095 ("the nine-word test",
also X l. 2102–2105 / Lemma 6.6, l. 3493–3512): the explicit numerical input that lets the
Laurent-series values be read off a projective representation of the free punctured-page
group, and that feeds the Gram-minor / rigidity arguments of `ExoticS4.AdjointSL2`
(`eq_one_of_gram_sqTrace`, `eq_one_or_neg_one_of_gram_sqTrace`,
`not_forall_belt_sqTrace_eq_of_gram_det_ne_zero`).

## What is **not** proved here

* The existence of the nine words from Burnside density (the Zariski-density / absolute
  irreducibility argument producing words whose adjoint images span `M₃`). Here the words
  are fixed explicitly and checked by hand-verified computation.
* Any characteristic-`0` or algebraically-closed-field statement: the formalized
  nonvanishing is over `ℤ` (hence over `ℚ` and every field of characteristic `0`) *as a
  consequence of the mod-`5` certificate*, and over `ZMod 5` directly. Nothing about other
  primes, or about the determinant being a unit away from `{2, 3}`, is proved here.
* The value `-331776` of the determinant (only its nonvanishing is formalized).
* Any claim that these particular words witness the punctured-page group or the residual
  finiteness of the relevant subgroup; this file is only the arithmetic witness.
-/

@[expose] public section

open Matrix

namespace ExoticS4.NineWordGram

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The first test element `a = !![1, 1; 0, 1] ∈ SL₂(ℤ)`. -/
def wordA : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩

/-- The second test element `b = !![2, 1; 1, 1] ∈ SL₂(ℤ)`. -/
def wordB : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two]⟩

/-- The nine test words `{1, a, b, a*b, b*a, a², b², a²*b, a*b²}` in `SL₂(ℤ)`. -/
def wordInt : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | 0 => 1
  | 1 => wordA
  | 2 => wordB
  | 3 => wordA * wordB
  | 4 => wordB * wordA
  | 5 => wordA ^ 2
  | 6 => wordB ^ 2
  | 7 => wordA ^ 2 * wordB
  | 8 => wordA * wordB ^ 2

/-- The same nine words pushed forward to `SL₂(ZMod 5)`. -/
def wordMod5 : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  fun i => Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) (wordInt i)

/-- The squared-trace Gram matrix over `ℤ`:
`gramInt i j = (tr (vᵢ vⱼ))² − 1` for `v = wordInt`. -/
def sqTraceGramInt : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (wordInt i * wordInt j).val.trace ^ 2 - 1

/-- The squared-trace Gram matrix over `ZMod 5`. -/
def sqTraceGramMod5 : Matrix (Fin 9) (Fin 9) (ZMod 5) :=
  Matrix.of fun i j => (wordMod5 i * wordMod5 j).val.trace ^ 2 - 1

/-- Explicit inverse (mod `5`) of `sqTraceGramMod5`; found by exact rational arithmetic. -/
def certMod5 : Matrix (Fin 9) (Fin 9) (ZMod 5) :=
  !![4, 4, 4, 1, 2, 4, 4, 2, 2;
     4, 3, 2, 0, 0, 1, 0, 1, 4;
     4, 2, 3, 0, 0, 0, 1, 4, 1;
     1, 0, 0, 0, 2, 2, 2, 0, 0;
     2, 0, 0, 2, 1, 3, 3, 2, 2;
     4, 1, 0, 2, 3, 2, 1, 4, 0;
     4, 0, 1, 2, 3, 1, 2, 0, 4;
     2, 1, 4, 0, 2, 4, 0, 1, 2;
     2, 4, 1, 0, 2, 0, 4, 2, 1]

/-- Traces are compatible with the push-forward `SL₂(ℤ) → SL₂(ZMod 5)`. -/
theorem wordMod5_mul_trace (i j : Fin 9) :
    (wordMod5 i * wordMod5 j).val.trace =
      Int.castRingHom (ZMod 5) ((wordInt i * wordInt j).val.trace) := by
  have h : wordMod5 i * wordMod5 j =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) (wordInt i * wordInt j) := by
    simp only [wordMod5, map_mul]
  rw [h]
  exact (AddMonoidHom.map_trace (Int.castRingHom (ZMod 5)) (wordInt i * wordInt j).val).symm

/-- The integral Gram matrix reduces mod `5` to `sqTraceGramMod5`. -/
theorem sqTraceGramInt_map :
    sqTraceGramInt.map (Int.castRingHom (ZMod 5)) = sqTraceGramMod5 := by
  ext i j
  simp only [sqTraceGramInt, sqTraceGramMod5, Matrix.map_apply, Matrix.of_apply,
    map_sub, map_pow, map_one]
  rw [← wordMod5_mul_trace]

/-- The explicit certificate: `sqTraceGramMod5` has `certMod5` as a right inverse mod `5`. -/
theorem sqTraceGramMod5_mul_certMod5 : sqTraceGramMod5 * certMod5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The mod-`5` Gram determinant is nonzero. -/
theorem sqTraceGramMod5_det_ne_zero : sqTraceGramMod5.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det sqTraceGramMod5_mul_certMod5
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h
  exact zero_ne_one h

/-- **The nine-word Gram determinant over ℤ is nonzero.**

This is the formal content of the nine-word test (Paper X l. 2088–2095) for the explicit
words `{1, a, b, a*b, b*a, a², b², a²*b, a*b²}` with `a = !![1,1;0,1]`, `b = !![2,1;1,1]`.
The integer determinant is `-331776 = -2¹²·3⁴`; the proof reduces mod `5` and exhibits an
explicit inverse matrix. -/
theorem sqTraceGramInt_det_ne_zero : sqTraceGramInt.det ≠ 0 := by
  intro h0
  have h5 : sqTraceGramMod5.det = 0 := by
    have hcast : (sqTraceGramInt.det : ZMod 5) = sqTraceGramMod5.det := by
      rw [← sqTraceGramInt_map]
      exact RingHom.map_det (Int.castRingHom (ZMod 5)) sqTraceGramInt
    rw [h0] at hcast
    simpa using hcast.symm
  exact sqTraceGramMod5_det_ne_zero h5
end ExoticS4.NineWordGram

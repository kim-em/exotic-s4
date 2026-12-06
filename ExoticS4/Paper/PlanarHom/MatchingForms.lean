import ExoticS4.Paper.PlanarHom.MatchingTensors
import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
import TauCeti.RepresentationTheory.Character.Twist

/-!
# Determinant evaluation of a bent matching

Each arc contributes the determinant of its two input vectors. Together they
define a multilinear form of determinant weight equal to the number of arcs.
Its values on binary basis words are the cut coefficients (X 1796–1804).
-/

noncomputable section

namespace ExoticS4.Matching

open Matrix TauCeti Representation
open scoped TensorProduct

variable {m : ℕ} (a : Matching m) (k : Type) [Field k]

private abbrev Arc := {i : Fin (2 * m) // i < a.σ i}

private def foot (p : a.Arc) (j : Fin 2) : Fin (2 * m) := if j = 0 then p.val else a.σ p.val

private theorem arcEquiv_aux (i : Fin (2 * m)) (h : ¬ i < a.σ i) : a.σ i < a.σ (a.σ i) := by
  rw [a.invol]
  exact lt_of_le_of_ne (le_of_not_gt h) (a.noFix i)

private def arcEquiv : (Σ _ : a.Arc, Fin 2) ≃ Fin (2 * m) where
  toFun p := a.foot p.1 p.2
  invFun i := if h : i < a.σ i then ⟨⟨i, h⟩, 0⟩ else ⟨⟨a.σ i, a.arcEquiv_aux i h⟩, 1⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, j⟩
    fin_cases j <;> simp [foot, hi, a.invol, hi.not_gt]
  right_inv i := by by_cases h : i < a.σ i <;> simp [h, foot, a.invol]

private theorem card_arcs : Fintype.card a.Arc = m := by
  have h := Fintype.card_congr a.arcEquiv
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h
  omega

/-- Tensor product of the two-by-two determinants on the arcs, in the
specified order of the feet. -/
def bracketForm : (Fin (2 * m) → Fin 2 → k) →ₘₗ[k] k :=
  ((MultilinearMap.mkPiAlgebra k a.Arc k).compMultilinearMap
    (fun _ => (Matrix.detRowAlternating (n := Fin 2) (R := k)).toMultilinearMap)).domDomCongr
      a.arcEquiv

private theorem bracketForm_apply (v : Fin (2 * m) → Fin 2 → k) :
    a.bracketForm k v = ∏ p : a.Arc, (Matrix.of (fun j => v (a.foot p j))).det := rfl

/-- Acting on all feet multiplies the evaluated matching by the determinant
to the number of arcs (X 1798–1804). -/
theorem bracketForm_equivariant (g : GL (Fin 2) k) (v : Fin (2 * m) → Fin 2 → k) :
    a.bracketForm k (fun i => stdRep k 2 g (v i)) = (g.val.det) ^ m * a.bracketForm k v := by
  have block (p : a.Arc) :
      (Matrix.of (fun j => stdRep k 2 g (v (a.foot p j)))) =
      (Matrix.of (fun j => v (a.foot p j))) * g.val.transpose := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, mul_comm]
  simp only [bracketForm_apply, block, Matrix.det_mul, Matrix.det_transpose,
    Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, card_arcs, mul_comm]

/-- The linear matching functional intertwines the diagonal tensor action
with the determinant character to the power `m`. -/
def bracketIntertwiner : (tensorPowerRep k 2 (2 * m)).IntertwiningMap
    (ofLinearCharacter ((GeneralLinearGroup.det : GL (Fin 2) k →* kˣ) ^ m)) where
  toLinearMap := PiTensorProduct.lift (a.bracketForm k)
  isIntertwining' g := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change PiTensorProduct.lift (a.bracketForm k) (tensorPowerRep k 2 (2 * m) g
      (PiTensorProduct.tprod k v)) =
      ofLinearCharacter _ g (PiTensorProduct.lift _ (PiTensorProduct.tprod k v))
    simpa [Representation.tensorPower_apply, ofLinearCharacter_apply] using
      a.bracketForm_equivariant k g v

/-- On arbitrary vectors each arc contributes its determinant, with the smaller
foot first (X 1796–1801). -/
theorem bracketIntertwiner_tprod (v : Fin (2 * m) → Fin 2 → k) :
    a.bracketIntertwiner k (PiTensorProduct.tprod k v) =
      ∏ i ∈ Finset.univ.filter (fun i => i < a.σ i),
        (v i 0 * v (a.σ i) 1 - v i 1 * v (a.σ i) 0) := by
  simpa [bracketIntertwiner, bracketForm_apply, Matrix.det_fin_two, foot] using
    (Finset.prod_subtype_eq_prod_filter (s := Finset.univ) (p := fun i => i < a.σ i)
      (fun i => v i 0 * v (a.σ i) 1 - v i 1 * v (a.σ i) 0))

/-- The marked up and down vectors of X 1798–1801. -/
def wordVector (b : Bool) : Fin 2 → k := if b then ![1, 0] else ![0, 1]

private def arcValue (w : Fin (2 * m) → Bool) (i : Fin (2 * m)) : k :=
  if w (a.σ i) = !w i then (if w i then 1 else -1) else 0

/-- The actual intertwiner evaluates on a tensor basis word with the signs
and zero entries of the normalized disk comparison. -/
theorem bracketIntertwiner_word (w : Fin (2 * m) → Bool) :
    a.bracketIntertwiner k (PiTensorProduct.tprod k (fun i => wordVector k (w i))) =
      a.tensorEntry k w := by
  classical
  change PiTensorProduct.lift (a.bracketForm k) (PiTensorProduct.tprod k _) = _
  rw [PiTensorProduct.lift.tprod]
  rw [bracketForm_apply]
  have localEntry (p : a.Arc) : (Matrix.of (fun j => wordVector k (w (a.foot p j)))).det =
      a.arcValue k w p := by
    cases hl : w p.val <;> cases hr : w (a.σ p.val) <;>
      simp [Matrix.det_fin_two, foot, wordVector, hl, hr, arcValue]
  simp only [localEntry]
  let lefts := Finset.univ.filter (fun i => i < a.σ i)
  have prod_eq : (∏ p : a.Arc, a.arcValue k w p) = ∏ i ∈ lefts, a.arcValue k w i := by
    simpa [lefts] using (Finset.prod_subtype_eq_prod_filter (s := Finset.univ)
      (p := fun i => i < a.σ i) (a.arcValue k w))
  rw [prod_eq]
  by_cases valid : ∀ i, w (a.σ i) = !w i
  · simp only [arcValue, valid, ite_true, tensorEntry]
    rw [Finset.prod_ite]
    simp [lefts, openingWord, Finset.filter_filter]
  · simp only [tensorEntry, valid, ite_false]
    obtain ⟨i, hi⟩ := not_forall.mp valid
    by_cases h : i < a.σ i
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        (by simp [arcValue, hi])
    · have bad : w (a.σ (a.σ i)) ≠ !w (a.σ i) := by
        rw [a.invol]
        exact fun eqn => hi (by simpa using (congrArg Bool.not eqn).symm)
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.arcEquiv_aux i h⟩)
        (by simp only [arcValue, bad, ite_false])

/-- The ordinary `GL₂` matching intertwiners are linearly independent, by
evaluation on the ordered basis words (X 1796–1801). -/
theorem bracketIntertwiner_independent :
    LinearIndependent k (fun a : Matching m => a.bracketIntertwiner k) := by
  let eval : (tensorPowerRep k 2 (2 * m)).IntertwiningMap
      (ofLinearCharacter ((GeneralLinearGroup.det : GL (Fin 2) k →* kˣ) ^ m)) →ₗ[k]
      ((Fin (2 * m) → Bool) → k) :=
    { toFun := fun f w => f (PiTensorProduct.tprod k (fun i => wordVector k (w i)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp eval
  simpa only [Function.comp_def, eval, LinearMap.coe_mk, AddHom.coe_mk, bracketIntertwiner_word]
    using (tensorEntry_independent (m := m) k)

end ExoticS4.Matching

namespace ExoticS4.Gl2.Annular

open TauCeti Representation Matrix

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

/-- Faithful evaluation of the normalized bent disk cut in the ordinary Hom
from the tensor power to the determinant line (X 1796–1806). -/
def cutIntertwiner : (normalizedComplex hT r).Hdeg 0 0 →ₗ[k]
    (tensorPowerRep k 2 (2 * m)).IntertwiningMap
      (ofLinearCharacter ((GeneralLinearGroup.det : GL (Fin 2) k →* kˣ) ^ m)) :=
  (Finsupp.linearCombination k (fun a : Matching m => a.bracketIntertwiner k)).comp
    (matchingClasses hT r).symm.toLinearMap

theorem cutIntertwiner_injective : Function.Injective (cutIntertwiner hT r) :=
  fun _ _ h => (matchingClasses hT r).symm.injective
    (Matching.bracketIntertwiner_independent (m := m) k h)

theorem cutIntertwiner_single (a : Matching m) :
    cutIntertwiner hT r (matchingClasses hT r (Finsupp.single a 1)) = a.bracketIntertwiner k := by
  simp [cutIntertwiner]

end ExoticS4.Gl2.Annular

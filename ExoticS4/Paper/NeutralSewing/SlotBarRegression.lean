module

public import ExoticS4.Lib.Homological.DGCat.Yoneda
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Paper.NeutralSewing.SlotCharge

/-!
# The slot `0|6` regression

The regular Laurent bar models both transpositions of the even seam-0 fiber.
The length-one boundary preserves total quotient charge and changes raw match
charges (X l.2874–2905). This test does not use geometric cap excision.
-/

@[expose] public section

namespace ExoticS4.NeutralSewing

open DGCat
open scoped LaurentPolynomial TensorProduct

namespace SlotZeroSix

noncomputable section

local notation "A" => LaurentPolynomial ℚ
local notation "C" => (DGCat.ofAlgebra (k := ℚ) A)
local notation "M" => (DGCat.coyoneda C ())
local notation "L" => (DGCat.yoneda C ())

/-- The ordinary two-sided Laurent bar with regular modules (X l.2895–2898). -/
abbrev bar : GComplex ℚ := barTensor M L

local notation "z" => LaurentPolynomial.T (R := ℚ)

/-- The length-one word `z⁻¹[z]1` at slot `0|6` (X l.2881–2898). -/
def word : bar.V := crossingWord M L (a := ()) (b := ()) (z (-1)) (z 1) (1 : A)

/-- The left absorption of the marked word, `1[]1` (X l.2887–2892). -/
def leftEnd : bar.V := (barPair M L ()).f ((1 : A) ⊗ₜ[ℚ] (1 : A))

/-- The right absorption of the marked word, `z⁻¹[]z` (X l.2891–2892). -/
def rightEnd : bar.V := (barPair M L ()).f (z (-1) ⊗ₜ[ℚ] z 1)

private theorem leftEnd_ne_zero : leftEnd ≠ 0 := by
  intro h
  have haug := congrArg (yonedaAug M ()).f h
  change (yonedaAug M ()).f ((yonedaUnit M ()).f (1 : A)) = _ at haug
  exact (one_ne_zero : (1 : A) ≠ 0)
    (((yonedaAug_unit M () (1 : A)).symm.trans haug).trans (map_zero (yonedaAug M ()).f))

private theorem word_boundary : bar.d word = rightEnd - leftEnd := by
  have hright : LeftModule.actL L () () (z 1) (1 : A) = z 1 := by
    change LinearMap.mul' ℚ A (z 1 ⊗ₜ[ℚ] (1 : A)) = z 1
    simp only [LinearMap.mul'_apply, mul_one]
  have hleft : RightModule.actR M () () (z (-1)) (z 1) = (1 : A) := by
    change LinearMap.mul' ℚ A (z (-1) ⊗ₜ[ℚ] z 1) = 1
    rw [LinearMap.mul'_apply, ← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  exact (crossingWord_boundary M L (a := ()) (b := ()) (z (-1)) (z 1) (1 : A)
    rfl rfl rfl).trans
      (congrArg₂ (fun (r l : A) =>
        (barPair M L ()).f (z (-1) ⊗ₜ[ℚ] r) -
          (barPair M L ()).f (l ⊗ₜ[ℚ] (1 : A))) hright hleft)

/-- Raw match filtering would kill the word and its right face, and keep its
left face. Both face labels have total quotient charge zero (X l.2881–2898). -/
theorem seamZeroSix_raw_match_labels :
    let v : EvenCharge := (0, 1)
    let n : SlotData := (0, 0, -v, 0)
    n.2.2.1 ≠ 0 ∧
      (leftFace seamZeroOffset n v).2.2 = 0 ∧
      (rightFace seamSixOffset n v).2.2 ≠ 0 ∧
      (QuotientAddGroup.mk' (slotRelation seamZeroOffset seamSixOffset).range)
        (rightFace seamSixOffset n v) = 0 :=
  ⟨by decide, by decide, by decide, seamZeroSix_fiber_faces.2.2⟩

/-- No chain endomorphism of the actual two-sided Laurent bar has the effect of
raw match filtering on `z⁻¹[z]1` and its two faces (X l.2895–2905). -/
theorem seamZeroSix_no_raw_match_projection :
    ¬ ∃ P : GComplex.Hom bar bar, P.f word = 0 ∧ P.f leftEnd = leftEnd ∧ P.f rightEnd = 0 := by
  rintro ⟨P, hword, hleft, hright⟩
  have h := P.comm_apply word
  rw [word_boundary, map_sub, hleft, hright, hword, map_zero, zero_sub, neg_eq_zero] at h
  exact leftEnd_ne_zero h

end
end SlotZeroSix
end ExoticS4.NeutralSewing

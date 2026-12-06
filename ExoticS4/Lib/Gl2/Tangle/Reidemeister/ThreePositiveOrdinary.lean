/-
Two ordinary positive R3 differential comparisons (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveEntries
/-!
# The other Schur-free positive R3 entries

Three actual cube nonedges remove the corrections from `0 → 2` and `1 → 3`.
Their common boundary-colour coefficients then prove equality of the actual
reduced foams on both braid words (F l.1272–1283). The two Schur corners remain.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem first_positive_backwards :
    (first (P := P) (k := k) true).complex.d true false = 0 := rfl
private theorem second_positive_backwards :
    (second (P := P) (k := k) true).complex.d true false = 0 := rfl

/-- A cube differential cannot change all three crossing bits. -/
theorem positiveCube_zero_001110 (w : Bool) :
    (word (P := P) (k := k) w true).complex.d (vertex w true false false true)
      (vertex w true true true false) = 0 := by
  cases w <;> simp [word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_positive_backwards,
    second_positive_backwards, Cx.sgn, Mat_.id_apply,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]

/-- The other three-bit nonedge is absent from the cube differential. -/
theorem positiveCube_zero_010101 (w : Bool) :
    (word (P := P) (k := k) w true).complex.d (vertex w true false true false)
      (vertex w true true false true) = 0 := by
  cases w <;> simp only [word, cond, left, right, vertex, stack_d_apply,
    tensor_d_apply, ne_eq, reduceCtorEq, not_false_eq_true, Mat_.id_apply_of_ne,
    Pairing.map_zero_right, Cx.sgn, smul_zero, first_positive_backwards,
    second_positive_backwards, add_zero, Functor.map_zero,
    Mat_.id_apply, smul_dite, zero_add]
  all_goals erw [dite_eq_right
    (show ((false, true) : Bool × Bool) ≠ (true, false) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- Reversing one bit and changing the other two cannot be a cube edge. -/
theorem positiveCube_zero_100011 (w : Bool) :
    (word (P := P) (k := k) w true).complex.d (vertex w true true false false)
      (vertex w true false true true) = 0 := by
  cases w <;> simp only [word, cond, left, right, vertex, stack_d_apply,
    tensor_d_apply, ne_eq, reduceCtorEq, not_false_eq_true, Mat_.id_apply_of_ne,
    Pairing.map_zero_right, Cx.sgn, smul_zero, first_positive_backwards,
    second_positive_backwards, Pairing.map_zero_left, add_zero, Functor.map_zero,
    Mat_.id_apply, smul_dite, zero_add]
  all_goals erw [dite_eq_right
    (show ((true, false) : Bool × Bool) ≠ (false, true) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- The `0 → 2` positive entry has no Schur correction on either word. -/
theorem normalReduced_02_plain (w : Bool) :
    normalReducedDifferential (P := P) (k := k) w 0 2 =
      (normalVertexCylinder w 0).hom ≫
        (word w true).complex.d (normalVertex w 0) (normalVertex w 2) ≫
        (normalVertexCylinder w 2).inv := by
  rw [normalReducedDifferential_unfold]
  cases w
  case false =>
    have hz : (word (P := P) (k := k) false true).complex.d (normalVertex false 0)
        (vertex false true false true true) = 0 := positiveCube_zero_100011 false
    simp only [hz, Limits.zero_comp, sub_zero]
  case true =>
    have hz : (word (P := P) (k := k) true true).complex.d (circleVertex true true)
        (normalVertex true 2) = 0 := positiveCube_zero_010101 true
    simp only [hz, Limits.comp_zero, sub_zero]

/-- The `1 → 3` positive entry also has no Schur correction. -/
theorem normalReduced_13_plain (w : Bool) :
    normalReducedDifferential (P := P) (k := k) w 1 3 =
      (normalVertexCylinder w 1).hom ≫
        (word w true).complex.d (normalVertex w 1) (normalVertex w 3) ≫
        (normalVertexCylinder w 3).inv := by
  rw [normalReducedDifferential_unfold]
  cases w
  case false =>
    have hz : (word (P := P) (k := k) false true).complex.d (circleVertex false true)
        (normalVertex false 3) = 0 := positiveCube_zero_010101 false
    simp only [hz, Limits.comp_zero, sub_zero]
  case true =>
    have hz : (word (P := P) (k := k) true true).complex.d (normalVertex true 1)
        (vertex true true false true true) = 0 := positiveCube_zero_100011 true
    simp only [hz, Limits.zero_comp, sub_zero]

private theorem normalExpand_02_eq (w : Bool) (σ : Fin 3 → Bool) :
    normalExpand w 0 σ = normalExpand w 2 σ ↔ σ 0 = σ 1 := by
  simp only [normalExpand_eq]
  decide +revert

private theorem normalExpand_13_eq (w : Bool) (σ : Fin 3 → Bool) :
    normalExpand w 1 σ = normalExpand w 3 σ ↔ σ 0 = σ 1 := by
  simp only [normalExpand_eq]
  decide +revert

/-- The first surviving source has the common `0,1` saddle coefficient to term two. -/
theorem normalReduced_02_coefficient (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 0 2).val σ σ =
      Web.chi (σ 0 = σ 1) * (P.r (σ 0) : R) := by
  rw [normalReduced_02_plain, normalCube_transport_apply]
  cases w <;> norm_num [normalBits]
  all_goals first | rw [positiveCube_first] | rw [positiveCube_middle]
  all_goals simp only [↓reduceIte, Bool.not_true, Bool.not_false, Fin.isValue, id_eq,
    Matrix.diagonal_apply, normalExpand_02_eq]
  case false =>
    have ha : (resolution false false true true).Adm (normalExpand false 0 σ) :=
      normalExpand_adm false 0 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      middleArc, middleTwo, Web.chi]
  case true =>
    have ha : (resolution true true true false).Adm (normalExpand true 0 σ) :=
      normalExpand_adm true 0 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      Web.chi]

open Fin.NatCast in
private theorem finNine_cast_one : (↑(1 : ℕ) : Fin 9) = 1 := rfl

/-- The second surviving source has the common `0,1` saddle coefficient to term three. -/
theorem normalReduced_13_coefficient (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 1 3).val σ σ =
      Web.chi (σ 0 = σ 1) * (P.r (σ 1) : R) := by
  rw [normalReduced_13_plain, normalCube_transport_apply]
  cases w <;> norm_num [normalBits]
  all_goals first | rw [positiveCube_first] | rw [positiveCube_middle]
  all_goals simp only [↓reduceIte, Bool.not_true, Bool.not_false, Fin.isValue, id_eq,
    Matrix.diagonal_apply, normalExpand_13_eq]
  case false =>
    have ha : (resolution false true true false).Adm (normalExpand false 1 σ) :=
      normalExpand_adm false 1 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      Web.chi, finNine_cast_one, Matrix.cons_val_one]
  case true =>
    have ha : (resolution true false true true).Adm (normalExpand true 1 σ) :=
      normalExpand_adm true 1 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      middleArc, middleTwo, Web.chi]

/-- The actual `0 → 2` positive reduced foams agree on the two braid words. -/
theorem normalReduced_compare02 :
    normalReducedDifferential (P := P) (k := k) true 0 2 =
      normalReducedDifferential false 0 2 :=
  normalHom_ext fun σ => (normalReduced_02_coefficient true σ).trans
    (normalReduced_02_coefficient false σ).symm

/-- The actual `1 → 3` positive reduced foams agree on the two braid words. -/
theorem normalReduced_compare13 :
    normalReducedDifferential (P := P) (k := k) true 1 3 =
      normalReducedDifferential false 1 3 :=
  normalHom_ext fun σ => (normalReduced_13_coefficient true σ).trans
    (normalReduced_13_coefficient false σ).symm

end ExoticS4.Gl2.Tangle.ReidemeisterThree

/- Adjoint Morse foams and their exact quantum endpoints (F l.1279–1280). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Dual
public import ExoticS4.Lib.Gl2.Tangle.Morse

/-!
# Algebraic adjoints of the Morse generators

Birth and death are adjoints under quantum-negating duality, not inverses.
For saddles the reverse surgery is the original web. The endpoint equations
and coefficient equalities below provide the exact algebraic dictionary.
Geometric blue orientation and extending normal frames remain separate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Negating the quantum shift exchanges the two circle endpoint conventions. -/
theorem dualObj_withCircle (X : FoamCat P k C) (n : ℤ) :
    dualObj (X.withCircle n) = (dualObj X).withCircle (-n) := by
  simp only [dualObj, withCircle, neg_add]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The adjoint of a birth has exactly the death's shifted source. -/
theorem dual_birth_source (X : FoamCat P k C) :
    dualObj (X.withCircle (-1)) = (dualObj X).withCircle 1 := by
  simpa only [neg_neg] using dualObj_withCircle X (-1)

/-- The adjoint birth matrix is the death matrix, with no scalar or sign. -/
theorem dual_birth_val (X : FoamCat P k C) :
    (dualMap X.birth).val = ((dualObj X).death).val := rfl

/-- The adjoint death matrix is the birth matrix, with no scalar or sign. -/
theorem dual_death_val (X : FoamCat P k C) :
    (dualMap X.death).val = ((dualObj X).birth).val := rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Reverse surgery after dualizing restores the original quantum endpoint. -/
theorem dual_saddle_target (X : FoamCat P k C) (a b : X.E) :
    (dualObj (X.surgery a b)).surgery a b = dualObj X := by
  simp [dualObj, surgery, Web.surgery_surgery]

/-- The reverse saddle matrix is precisely the transpose of the original one. -/
theorem dual_saddle_val (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (dualMap (X.saddle h)).val = ((dualObj (X.surgery a b)).saddle h).val := by
  simpa only [dualMap_val, saddle, homMk_val, dualObj, surgery,
    Web.saddleMat, Matrix.diagonal_transpose] using (Web.surgery_saddleMat P X.web a b).symm

end ExoticS4.Gl2.Tangle.FoamCat

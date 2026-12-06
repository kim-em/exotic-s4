/-
The positive R3 differential in common coordinates (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeChainComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSchurCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveEdges

/-!
# The positive R3 Schur differential

Undo the delooping and surviving-index object transports in the actual reduced
differential (F l.1272–1283), retaining the explicit inverse-pivot correction.
The cross-word coefficient and chain comparisons remain separate obligations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem plainIndex_fst (leftWord positive : Bool)
    (i : (word (P := P) (k := k) leftWord positive).complex.X.ι)
    (h : i ≠ circleVertex leftWord positive) :
    (plainIndex leftWord positive i h).1 = i := rfl

private theorem splitCircleIndex_fst (leftWord positive b : Bool) :
    (splitCircleIndex (P := P) (k := k) leftWord positive b).1 =
      circleVertex leftWord positive := rfl

/-- Undo the two index transports in the actual positive Schur formula. -/
theorem normalReducedDifferential_unfold (leftWord : Bool) (i j : Fin 5) :
    normalReducedDifferential (P := P) (k := k) leftWord i j =
      (normalVertexCylinder leftWord i).hom ≫
        ((word leftWord true).complex.d (normalVertex leftWord i) (normalVertex leftWord j) -
          (word leftWord true).complex.d (normalVertex leftWord i)
            (vertex leftWord true false true true) ≫
          (positiveSecondPivotIso leftWord).inv ≫
          (circleVertexDelooping leftWord true).inv false PUnit.unit ≫
          (word leftWord true).complex.d (circleVertex leftWord true)
            (normalVertex leftWord j)) ≫ (normalVertexCylinder leftWord j).inv := by
  simp only [normalReducedDifferential, normalReduced_d_schur, normalReducedCylinder,
    delooped_d_apply, normalExpandedIndex, plainIndex_fst, splitCircleIndex_fst,
    plainIndex_inv, plainIndex_hom,
    positiveSecondSource, positiveSecondTarget, splitCircleIndex_inv,
    positiveSecondExpandedIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ExoticS4.Gl2.Tangle.ReidemeisterThree

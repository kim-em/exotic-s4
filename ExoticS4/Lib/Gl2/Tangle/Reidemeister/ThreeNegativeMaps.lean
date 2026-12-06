/- Explicit negative R3 maps and inverse homotopies (paper F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeEntries

/-! # The negative R3 homotopy equivalence
Compare the actual five-term reductions and compose their named Gaussian maps.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The common five labels bijectively enumerate each actual negative reduction. -/
def negativeReducedCoordinates (w : Bool) :
    Fin 5 ≃ (negativeReducedComplex (P := P) (k := k) w).X.ι :=
  Equiv.ofBijective (negativeNormalReducedIndex w) (negativeNormalReducedIndex_bijective w)

/-- Put each actual negative reduction on the same five-element index type. -/
def negativeCoordinatesComplex (w : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.reindex (negativeReducedComplex w) (Fin 5) (negativeReducedCoordinates w)

/-- The common subdivision cylinders compare the actual retained objects. -/
def negativeCoordinatesCylinder (i : Fin 5) :
    (negativeCoordinatesComplex (P := P) (k := k) true).X.X i ≅
      (negativeCoordinatesComplex false).X.X i :=
  (negativeNormalReducedCylinder true i).symm ≪≫ negativeNormalReducedCylinder false i

/-- Reindexing identifies the same opposite common homological degrees. -/
theorem negativeCoordinates_deg (i : Fin 5) :
    (negativeCoordinatesComplex (P := P) (k := k) false).deg i =
      (negativeCoordinatesComplex (P := P) (k := k) true).deg i :=
  (negativeNormalReducedIndex_deg (P := P) (k := k) false i).trans
    (negativeNormalReducedIndex_deg (P := P) (k := k) true i).symm

/-- The actual retained cylinder comparison commutes with the Schur differentials. -/
theorem negativeCoordinates_comm (i j : Fin 5) :
    (negativeCoordinatesComplex (P := P) (k := k) true).d i j ≫
      (negativeCoordinatesCylinder j).hom = (negativeCoordinatesCylinder i).hom ≫
        (negativeCoordinatesComplex false).d i j := by
  change (negativeReducedComplex true).d (negativeNormalReducedIndex true i)
      (negativeNormalReducedIndex true j) ≫
      ((negativeNormalReducedCylinder true j).inv ≫ (negativeNormalReducedCylinder false j).hom) =
    ((negativeNormalReducedCylinder true i).inv ≫ (negativeNormalReducedCylinder false i).hom) ≫
      (negativeReducedComplex false).d (negativeNormalReducedIndex false i)
        (negativeNormalReducedIndex false j)
  have h := congrArg (fun f => (negativeNormalReducedCylinder (P := P) (k := k) true i).inv ≫
    f ≫ (negativeNormalReducedCylinder false j).hom)
    (negativeNormalReducedDifferential_eq (P := P) (k := k) i j)
  simpa only [negativeNormalReducedDifferential, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- The common-index negative reductions are explicitly chain isomorphic. -/
def negativeCoordinatesIso :
    negativeCoordinatesComplex (P := P) (k := k) true ≅ negativeCoordinatesComplex false :=
  Cx.coordinateIso _ _ (Equiv.refl (Fin 5)) negativeCoordinatesCylinder
    negativeCoordinates_deg negativeCoordinates_comm

/-- Return the common-index comparison to the two actual Gaussian reductions. -/
def negativeReducedIso :
    negativeReducedComplex (P := P) (k := k) true ≅ negativeReducedComplex false :=
  (Cx.reindexIso (negativeReducedComplex true) (Fin 5) (negativeReducedCoordinates true)).symm ≪≫
    negativeCoordinatesIso ≪≫
    Cx.reindexIso (negativeReducedComplex false) (Fin 5) (negativeReducedCoordinates false)

/-- The negative braid R3 chain maps and both inverse homotopies (F l.1272–1283). -/
def negativeEquiv :
    Cx.HEquiv (left (P := P) (k := k) false).complex (right false).complex :=
  (negativeReductionEquiv true).trans
    ((Cx.HEquiv.ofIso negativeReducedIso).trans (negativeReductionEquiv false).symm)

/-- The actual forward negative braid R3 chain map (F l.1272–1283). -/
def negativeHom : (left (P := P) (k := k) false).complex ⟶ (right false).complex :=
  negativeEquiv.hom

/-- The actual reverse negative braid R3 chain map (F l.1272–1283). -/
def negativeInv : (right (P := P) (k := k) false).complex ⟶ (left false).complex :=
  negativeEquiv.inv

/-- The left-side inverse homotopy is built from the actual Gaussian contractions. -/
theorem negative_hom_inv :
    Cx.Homotopic (negativeHom (P := P) (k := k) ≫ negativeInv)
      (𝟙 (left false).complex) := negativeEquiv.hom_inv

/-- The right-side inverse homotopy uses the other actual Gaussian contraction. -/
theorem negative_inv_hom :
    Cx.Homotopic (negativeInv (P := P) (k := k) ≫ negativeHom)
      (𝟙 (right false).complex) := negativeEquiv.inv_hom

end ExoticS4.Gl2.Tangle.ReidemeisterThree

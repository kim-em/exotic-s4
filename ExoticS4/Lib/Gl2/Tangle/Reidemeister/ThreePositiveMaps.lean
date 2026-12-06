/- Explicit positive R3 maps and inverse homotopies (F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveComparison
/-!
# The positive R3 homotopy equivalence

Compare the actual five-term reductions using all six proved common-coordinate
entries, then compose their named Gaussian maps and homotopies (F l.1272–1283).
No map is selected from the admitted R3 scaffold.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The five common labels bijectively enumerate each actual positive reduction. -/
def positiveReducedCoordinates (w : Bool) :
    Fin 5 ≃ (positiveReducedComplex (P := P) (k := k) w).X.ι :=
  Equiv.ofBijective (normalReducedIndex w) (normalReducedIndex_bijective w)

/-- The actual positive reduction on the common five-element index type. -/
def positiveCoordinatesComplex (w : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.reindex (positiveReducedComplex w) (Fin 5) (positiveReducedCoordinates w)

/-- The proved common subdivision cylinders compare the retained objects. -/
def positiveCoordinatesCylinder (i : Fin 5) :
    (positiveCoordinatesComplex (P := P) (k := k) true).X.X i ≅
      (positiveCoordinatesComplex false).X.X i :=
  (normalReducedCylinder true i).symm ≪≫ normalReducedCylinder false i

/-- Reindexing retains exactly the same common homological degrees. -/
theorem positiveCoordinates_deg (i : Fin 5) :
    (positiveCoordinatesComplex (P := P) (k := k) false).deg i =
      (positiveCoordinatesComplex (P := P) (k := k) true).deg i :=
  (normalReducedIndex_deg (P := P) (k := k) false i).trans
    (normalReducedIndex_deg (P := P) (k := k) true i).symm

/-- The actual retained cylinders commute with the proved positive Schur differentials. -/
theorem positiveCoordinates_comm (i j : Fin 5) :
    (positiveCoordinatesComplex (P := P) (k := k) true).d i j ≫
      (positiveCoordinatesCylinder j).hom = (positiveCoordinatesCylinder i).hom ≫
        (positiveCoordinatesComplex false).d i j := by
  change (positiveReducedComplex true).d (normalReducedIndex true i)
      (normalReducedIndex true j) ≫
      ((normalReducedCylinder true j).inv ≫ (normalReducedCylinder false j).hom) =
    ((normalReducedCylinder true i).inv ≫ (normalReducedCylinder false i).hom) ≫
      (positiveReducedComplex false).d (normalReducedIndex false i)
        (normalReducedIndex false j)
  have h := congrArg (fun f => (normalReducedCylinder (P := P) (k := k) true i).inv ≫
    f ≫ (normalReducedCylinder false j).hom)
    (normalReducedDifferential_eq (P := P) (k := k) i j)
  simpa only [normalReducedDifferential, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using h

/-- The common-index positive reductions are explicitly chain isomorphic. -/
def positiveCoordinatesIso :
    positiveCoordinatesComplex (P := P) (k := k) true ≅ positiveCoordinatesComplex false :=
  Cx.coordinateIso _ _ (Equiv.refl (Fin 5)) positiveCoordinatesCylinder
    positiveCoordinates_deg positiveCoordinates_comm

/-- The actual five-term positive Gaussian reductions are explicitly chain isomorphic. -/
def positiveReducedIso :
    positiveReducedComplex (P := P) (k := k) true ≅ positiveReducedComplex false :=
  (Cx.reindexIso (positiveReducedComplex true) (Fin 5) (positiveReducedCoordinates true)).symm ≪≫
    positiveCoordinatesIso ≪≫
    Cx.reindexIso (positiveReducedComplex false) (Fin 5) (positiveReducedCoordinates false)

/-- The positive braid R3 chain maps and both inverse homotopies (F l.1272–1283). -/
def positiveEquiv :
    Cx.HEquiv (left (P := P) (k := k) true).complex (right true).complex :=
  (positiveReductionEquiv true).trans
    ((Cx.HEquiv.ofIso positiveReducedIso).trans (positiveReductionEquiv false).symm)

/-- The actual forward positive braid R3 chain map (F l.1272–1283). -/
def positiveHom : (left (P := P) (k := k) true).complex ⟶ (right true).complex :=
  positiveEquiv.hom

/-- The actual backward positive braid R3 chain map (F l.1272–1283). -/
def positiveInv : (right (P := P) (k := k) true).complex ⟶ (left true).complex :=
  positiveEquiv.inv

/-- The left inverse homotopy comes from the actual Gaussian contractions. -/
theorem positive_hom_inv :
    Cx.Homotopic (positiveHom (P := P) (k := k) ≫ positiveInv)
      (𝟙 (left true).complex) := positiveEquiv.hom_inv

/-- The right inverse homotopy comes from the other actual Gaussian contraction. -/
theorem positive_inv_hom :
    Cx.Homotopic (positiveInv (P := P) (k := k) ≫ positiveHom)
      (𝟙 (right true).complex) := positiveEquiv.inv_hom

end ExoticS4.Gl2.Tangle.ReidemeisterThree

module

public import ExoticS4.Lib.Annular.DerivedModules
public import ExoticS4.Lib.Annular.GradedArc
public import ExoticS4.Lib.Annular.RationalTensor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-!
# The defect of winding-zero realization

In X l.3890–3896 and 4316–4353 the defect is the value of a right adjoint
on the annular unit. The paper identifies its bounded-below part using
rational cochains. This file specifies that value by the restricted
Yoneda comparison on the actual bounded derived category of graded
finite-dimensional rational representations.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Pretriangulated
open scoped TensorProduct

namespace ExoticS4.Annular

/-- Coordinate Hopf algebra for the extension by loop rotation (X l.3868–3888).
The presentation is required on all commutative algebras. -/
structure GradedArcCoordinates (k : Type) [Field k] where
  /-- The coordinate Hopf algebra of the semidirect product. -/
  coordinate : CommHopfAlgCat.{0} k
  /-- Its represented points with their multiplication over every value algebra. -/
  points : HopfAlgebra.pointsFunctor (R := k) (H := coordinate) ≅ gradedArcPoints k

variable {k : Type} [Field k]

/-- The arc Hopf algebra represents arcs, naturally in the value algebra. -/
def arcPointsIso (k : Type) [Field k] :
    HopfAlgebra.pointsFunctor (R := k) (H := ArcGroup.PGL2Arc k) ≅
      HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) := by
  let e (A : CommAlgCat.{0} k) :
      (HopfAlgebra.pointsFunctor (R := k) (H := ArcGroup.PGL2Arc k)).obj A ≅
        (HopfAlgebra.positiveLoopGroup k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A :=
    (HopfAlgebra.positiveLoopPointsMulEquiv k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A).toGrpIso
  refine NatIso.ofComponents e fun {A B} f => GrpCat.ext fun x => ?_
  change HopfAlgebra.positiveLoopPointsMulEquiv k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) B (AlgHom.mapValue f.hom x) =
    AlgHom.mapValue (PowerSeries.mapAlgHom f.hom) (HopfAlgebra.positiveLoopPointsMulEquiv k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A x)
  exact HopfAlgebra.positiveLoopPointsMulEquiv_naturality f.hom x

/-- The coordinate restriction to the normal subgroup of arcs. -/
def GradedArcCoordinates.restrict (B : GradedArcCoordinates k) :
    B.coordinate ⟶ CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) :=
  TauCeti.CommHopfAlgCat.homOfPointsMap ((arcPointsIso k).hom ≫
    gradedArcInclusion k ≫ B.points.inv)

/-- Rational representations including the grading torus. -/
abbrev GradedArcCoordinates.Rep (B : GradedArcCoordinates k) :=
  ComoduleCat.{0, 0, 0} k B.coordinate

/-- Use the standard localization of rational cochain complexes. -/
scoped instance instDerivedRationalComodules (k H : Type) [Field k] [Ring H] [Bialgebra k H] :
    HasDerivedCategory.{1} (ComoduleCat.{0, 0, 0} k H) := HasDerivedCategory.standard _

/-- Forget the grading torus and retain the rational arc action. -/
def GradedArcCoordinates.forgetGrading (B : GradedArcCoordinates k) :
    B.Rep ⥤ ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k) :=
  ComoduleCat.corestrict B.restrict.hom.toCoalgHom

/-- The trivial representation in perverse degree zero. -/
def GradedArcCoordinates.unit (B : GradedArcCoordinates k) : DerivedCategory B.Rep :=
  letI : Comodule k B.coordinate k := Comodule.trivial
  (DerivedCategory.singleFunctor B.Rep 0).obj (ComoduleCat.of k B.coordinate k)

/-- Over the grading torus extension, the bounded derived objects of finite-dimensional
representations are tested by perverse bounds and finite-dimensional cohomology. -/
def GradedArcCoordinates.boundedFinite (B : GradedArcCoordinates k)
    (X : DerivedCategory B.Rep) : Prop :=
  (∃ lo hi : ℤ, X.IsGE lo ∧ X.IsLE hi) ∧
    ∀ n : ℤ, Module.Finite k ((DerivedCategory.homologyFunctor B.Rep n).obj X)

/-- The source of compact tests in X l.4330–4353. -/
abbrev GradedArcCoordinates.Compact (B : GradedArcCoordinates k) :=
  ObjectProperty.FullSubcategory B.boundedFinite

/-- Winding-zero realization and its right-adjoint value on the empty core,
specified on bounded finite tests (X l.3890–3896, 4330–4353). -/
structure DefectRealization (C : DGCat k) (one : C.Obj) where
  /-- Rational coordinates for the grading-torus extension. -/
  coordinates : GradedArcCoordinates k
  /-- Winding-zero realization on bounded finite rational tests. -/
  L : coordinates.Compact ⥤ C.DerivedRightModules
  /-- Realizations of bounded objects come from the annular dg category. -/
  realization : ∀ X : coordinates.Compact, Σ a : C.Obj, L.obj X ≅ C.derivedRepresentable a
  /-- The source of the adjoint unit is the actual trivial rational representation. -/
  unit_compact : coordinates.boundedFinite coordinates.unit
  /-- Realization sends the trivial representation to the empty core. -/
  unitIso : L.obj ⟨coordinates.unit, unit_compact⟩ ≅ C.derivedRepresentable one
  /-- The bounded-below rational object representing maps to the empty core. -/
  defect : DerivedCategory coordinates.Rep
  /-- The bounded-below rational model of the right-adjoint value (X l.4346–4353). -/
  defect_boundedBelow : ∃ lo : ℤ, defect.IsGE lo
  /-- The adjunction on the unit, natural in every bounded finite test. -/
  adjunctionOnUnit : L.op ⋙ yoneda.obj (C.derivedRepresentable one) ≅
    (ObjectProperty.ι coordinates.boundedFinite).op ⋙ yoneda.obj defect

/-- The projection formula on bounded finite objects (X l.3890–3896, 4330–4332).
The tensor functor is required to be the descent of tensoring with a complex
representing the same defect. The two-variable comparison expresses the
adjunction on objects in the image of realization. -/
structure DefectProjection {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) where
  [coproducts : Limits.HasCoproducts.{0} D.coordinates.Rep]
  /-- A rational cochain model for the defect. -/
  model : CochainComplex D.coordinates.Rep ℤ
  /-- Identification of the model with the adjunction defect. -/
  modelIso : DerivedCategory.Q.obj model ≅ D.defect
  /-- The functor of derived tensor with the defect on the left. -/
  tensorWithDefect : DerivedCategory D.coordinates.Rep ⥤ DerivedCategory D.coordinates.Rep
  /-- This functor descends the total tensor of rational cochain complexes. -/
  tensorModel : DerivedCategory.Q ⋙ tensorWithDefect ≅
    ((rationalTensor k D.coordinates.coordinate).map₂CochainComplex.obj model) ⋙ DerivedCategory.Q
  /-- The Hom comparison, natural in the two bounded finite arguments. -/
  compare : (D.L.op.prod D.L) ⋙ Functor.hom C.DerivedRightModules ≅
    ((ObjectProperty.ι D.coordinates.boundedFinite).op.prod
      (ObjectProperty.ι D.coordinates.boundedFinite ⋙ tensorWithDefect)) ⋙
        Functor.hom (DerivedCategory D.coordinates.Rep)
  /-- Tensoring the defect with the trivial representation recovers the defect. -/
  tensorUnitIso : tensorWithDefect.obj D.coordinates.unit ≅ D.defect
  compareUnit : ∀ (X : D.coordinates.Compact)
    (f : D.L.obj X ⟶ D.L.obj ⟨D.coordinates.unit, D.unit_compact⟩),
    compare.hom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩) f ≫
        tensorUnitIso.hom =
      D.adjunctionOnUnit.hom.app (Opposite.op X) (f ≫ D.unitIso.hom)

namespace DefectRealization

variable {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- The unit map into `D` is adjoint to the annular unit comparison (X l.4923–4924). -/
def defectUnit : D.coordinates.unit ⟶ D.defect :=
  D.adjunctionOnUnit.hom.app (Opposite.op ⟨D.coordinates.unit, D.unit_compact⟩) D.unitIso.hom

/-- The cofiber of the adjunction unit begins in perverse degree two (X l.3896). -/
def CofiberBound : Prop :=
  ∃ (Dplus : DerivedCategory D.coordinates.Rep) (j : D.defect ⟶ Dplus)
    (boundary : Dplus ⟶ D.coordinates.unit⟦(1 : ℤ)⟧),
    Triangle.mk D.defectUnit j boundary ∈ distTriang (DerivedCategory D.coordinates.Rep) ∧
      Dplus.IsGE 2

/-- The rational `J`-invariants in perverse degree two vanish (X l.3896, 4923–4926). -/
def InvariantsVanish : Prop :=
  let H₂ := (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect
  let M := D.coordinates.forgetGrading.obj H₂
  ∀ v : M, v ∈ (Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) M).toSubmodule → v = 0

end DefectRealization

end ExoticS4.Annular

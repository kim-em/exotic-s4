module

public import ExoticS4.Lib.Annular.Defect

/-!
# The rational Hom comparison for the marked disk layer

The comparison on compact tests is induced by the specified winding-zero realization.
The cofiber of its adjunction unit supplies the single marked coefficient
(X l.5026–5044, 5155–5166, 5191–5204).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.DefectProjection

open CategoryTheory Pretriangulated
open scoped ExoticS4.Annular

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one} (P : DefectProjection D)

local notation "I" => ObjectProperty.ι D.coordinates.boundedFinite

/-- Realization on each compact Hom, natural in both classical arguments
(X l.5026–5032). -/
def realizeHom : ((I).op.prod I) ⋙ Functor.hom (DerivedCategory D.coordinates.Rep) ⟶
    (D.L.op.prod D.L) ⋙ Functor.hom C.DerivedRightModules where
  app _ := ↾fun f => D.L.map (ObjectProperty.homMk f)
  naturality _ _ g := by
    ext f
    simp [Functor.hom, ← Functor.map_comp]
    rfl

/-- Realization followed by the projection comparison, on all compact tests
(X l.5026–5032). -/
def projectedHom : ((I).op.prod I) ⋙ Functor.hom (DerivedCategory D.coordinates.Rep) ⟶
    ((I).op.prod (I ⋙ P.tensorWithDefect)) ⋙ Functor.hom (DerivedCategory D.coordinates.Rep) :=
  realizeHom ≫ P.compare.hom

/-- The map on the identity gives the unit into the projected realization
at each bounded finite label (X l.5031–5033). -/
def unitAt (Y : D.coordinates.Compact) :
    Y.obj ⟶ P.tensorWithDefect.obj Y.obj :=
  P.projectedHom.app (Opposite.op Y, Y) (𝟙 Y.obj)

/-- The projection comparison carries realization of any classical arrow to
postcomposition with the unit at its target (X l.5031–5033). -/
theorem projectedHom_eq {X Y : D.coordinates.Compact} (f : X.obj ⟶ Y.obj) :
    P.projectedHom.app (Opposite.op X, Y) f = f ≫ P.unitAt Y := by
  have h := P.projectedHom.naturality_apply
    (show (Opposite.op Y, Y) ⟶ (Opposite.op X, Y) from ((ObjectProperty.homMk f).op, 𝟙 Y))
    (𝟙 Y.obj)
  simpa [Functor.hom, unitAt] using h

/-- The unit is natural in the compact label. In particular the two
classical endpoint actions on the projected Hom agree with their images
under realization (X l.5195–5200). -/
theorem unitAt_natural {Y Z : D.coordinates.Compact} (g : Y.obj ⟶ Z.obj) :
    P.unitAt Y ≫ P.tensorWithDefect.map g = g ≫ P.unitAt Z := by
  have h := P.projectedHom.naturality_apply
    (show (Opposite.op Y, Y) ⟶ (Opposite.op Y, Z) from
      (𝟙 (Opposite.op Y), ObjectProperty.homMk g)) (𝟙 Y.obj)
  have h' : P.unitAt Y ≫ P.tensorWithDefect.map g =
      P.projectedHom.app (Opposite.op Y, Z) g := by
    simpa [Functor.hom, unitAt] using h.symm
  exact h'.trans (P.projectedHom_eq g)

/-- At the classical unit the comparison is precisely the adjunction unit
for the specified realization (X l.5031–5033). -/
theorem unitAt_trivial :
    P.unitAt ⟨D.coordinates.unit, D.unit_compact⟩ ≫ P.tensorUnitIso.hom = D.defectUnit := by
  let unit : D.coordinates.Compact := ⟨D.coordinates.unit, D.unit_compact⟩
  change P.compare.hom.app (Opposite.op unit, unit) (D.L.map (𝟙 unit)) ≫
    P.tensorUnitIso.hom = D.defectUnit
  simpa [DefectRealization.defectUnit, unit] using P.compareUnit unit (𝟙 _)

/-- On a compact pair, the cone comparison is exact on the annular Hom:
an arrow maps to zero in the marked Hom exactly when it comes from the
classical Hom. The displayed triangle is the tensor of the coefficient
triangle when the disk realization supplies the tensor-compatible unit
(X l.5031–5033, 5191–5194). -/
theorem markedHom_exact {X Y : D.coordinates.Compact}
    {E : DerivedCategory D.coordinates.Rep} {j : P.tensorWithDefect.obj Y.obj ⟶ E}
    {boundary : E ⟶ Y.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (P.unitAt Y) j boundary ∈ distTriang _)
    (f : D.L.obj X ⟶ D.L.obj Y) :
    P.compare.hom.app (Opposite.op X, Y) f ≫ j = 0 ↔
      ∃ a : X ⟶ Y, D.L.map a = f := by
  let T := Triangle.mk (P.unitAt Y) j boundary
  have h (a : X ⟶ Y) : P.compare.hom.app (Opposite.op X, Y) (D.L.map a) =
      a.hom ≫ P.unitAt Y := P.projectedHom_eq a.hom
  constructor
  · intro hf
    obtain ⟨a, ha⟩ := T.coyoneda_exact₂ hT (P.compare.hom.app (Opposite.op X, Y) f) hf
    refine ⟨ObjectProperty.homMk a, (P.compare.app (Opposite.op X, Y)).toEquiv.injective ?_⟩
    exact (h (ObjectProperty.homMk a)).trans ha.symm
  · rintro ⟨a, rfl⟩
    rw [h, Category.assoc, show P.unitAt Y ≫ j = 0 from comp_distTriang_mor_zero₁₂ T hT,
      Limits.comp_zero]

/-- At the unit label, the actual adjunction-unit cofiber supplies the marked
Hom triangle (X l.5031–5033). -/
theorem markedTriangle_trivial {E : DerivedCategory D.coordinates.Rep}
    (j : D.defect ⟶ E) (boundary : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧)
    (hT : Triangle.mk D.defectUnit j boundary ∈ distTriang _) :
    Triangle.mk (P.unitAt ⟨D.coordinates.unit, D.unit_compact⟩)
      (P.tensorUnitIso.hom ≫ j) boundary ∈ distTriang _ := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _
    (Iso.refl _) P.tensorUnitIso (Iso.refl _) ?_ ?_ ?_)
  · simpa using P.unitAt_trivial
  · simp
  · simp

end ExoticS4.Annular.DefectProjection

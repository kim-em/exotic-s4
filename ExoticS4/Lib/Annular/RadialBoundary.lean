module

public import ExoticS4.Lib.Annular.DefectBound
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The connecting line in the annular defect

The radial triangle is tested after forgetting to underlying vector spaces. Its
degree-one boundary is carried into the degree-two cohomology of the cofiber
of the annular realization unit (X lines 4673–4745, 5026–5047).
-/

@[expose] public noncomputable section

open CategoryTheory Matrix TauCeti Pretriangulated
open scoped TensorProduct WithConv

namespace ExoticS4.Annular

variable {k : Type} [Field k]

/-- The rotation torus is the second factor in the graded arc group (X lines 3868–3888). -/
def gradedRotationInclusion (k : Type) [Field k] : gradingTorus k ⟶ gradedArcPoints k :=
  TauCeti.GrpCat.semidirectProductInr
    (TauCeti.HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (gradingTorus k) (gradingAction k) (fun {_ _} f a x => gradingAction_natural k f a x)

/-- The universal value of the rotation parameter. -/
def universalRotation (k : Type) [Field k] : (LaurentPolynomial k)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := (LaurentPolynomial.T_add 1 (-1)).symm.trans (by simp)
  inv_val := (LaurentPolynomial.T_add (-1) 1).symm.trans (by simp)

/-- Pull a coordinate back to the actual rotation torus using its universal point. -/
def GradedArcCoordinates.rotationCoordinate (B : GradedArcCoordinates k) :
    B.coordinate →ₐ[k] LaurentPolynomial k :=
  let A := CommAlgCat.of k (LaurentPolynomial k)
  (B.points.inv.app A ((gradedRotationInclusion k).app A (universalRotation k))).ofConv

/-- Evaluate a coordinate at a constant projective arc with trivial rotation. -/
def GradedArcCoordinates.constantArcCoordinate (B : GradedArcCoordinates k)
    (g : HopfAlgebra.points (R := k) (H := ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
      (CommAlgCat.of k k)) : B.coordinate →ₐ[k] k :=
  let A := CommAlgCat.of k k
  (B.points.inv.app A ((gradedArcInclusion k).app A
    (HopfAlgebra.constantPositiveLoop k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k g))).ofConv

/-- The weight-one subspace of a rational graded arc representation. The equation is
evaluated at the universal rotation parameter, including over coefficient algebras. -/
def GradedArcCoordinates.weightOne (B : GradedArcCoordinates k) (M : B.Rep) :
    Submodule k M :=
  (TensorProduct.map LinearMap.id B.rotationCoordinate.toLinearMap ∘ₗ
    Comodule.coact (R := k) (C := B.coordinate) (M := M) -
    (TensorProduct.mk k M (LaurentPolynomial k)).flip (LaurentPolynomial.T 1)).ker

/-- The constant adjoint module on traceless matrices (X lines 4399–4402, 4721–4742). -/
abbrev TracelessMatrices (k : Type) [Field k] :=
  (Matrix.traceLinearMap (Fin 2) k k).ker

/-- The raising root vector in the constant adjoint module. -/
def upperAdjointRoot (k : Type) [Field k] : TracelessMatrices k :=
  ⟨Matrix.single 0 1 (1 : k), by simp⟩

/-- The marked root vector is nonzero. -/
theorem upperAdjointRoot_ne_zero (k : Type) [Field k] : upperAdjointRoot k ≠ 0 := by
  intro h
  have hz := congrArg (fun M : TracelessMatrices k => M.val 0 1) h
  simp [upperAdjointRoot] at hz

/-- Use the same standard derived localization for underlying vector spaces. -/
scoped instance instDerivedVectorSpaces (k : Type) [Field k] :
    HasDerivedCategory.{1} (ModuleCat k) := HasDerivedCategory.standard _

/-- Forget the coaction on the annular defect before testing the radial triangle. -/
def GradedArcCoordinates.forgetDerived (B : GradedArcCoordinates k) :
    DerivedCategory B.Rep ⥤ DerivedCategory (ModuleCat k) :=
  (forget₂ B.Rep (ModuleCat k)).mapDerivedCategory

/-- The canonical comparison between forgetting the coaction on cohomology and taking
cohomology after forgetting. It descends the comparison of the short complexes at each
degree through localization (X lines 4682–4684). -/
def GradedArcCoordinates.forgetHomology (B : GradedArcCoordinates k) (n : ℤ) :
    B.forgetDerived ⋙ DerivedCategory.homologyFunctor (ModuleCat k) n ≅
      DerivedCategory.homologyFunctor B.Rep n ⋙ forget₂ _ (ModuleCat k) := by
  let F := forget₂ B.Rep (ModuleCat k)
  let c := ComplexShape.up ℤ
  let E := F.mapHomologicalComplex c
  let S := HomologicalComplex.shortComplexFunctor B.Rep c n
  let S' := HomologicalComplex.shortComplexFunctor (ModuleCat k) c n
  let G := DerivedCategory.homologyFunctor (ModuleCat k) n
  let eS : E ⋙ S' ≅ S ⋙ F.mapShortComplex := Iso.refl _
  let eH : E ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) c n ≅
      HomologicalComplex.homologyFunctor B.Rep c n ⋙ F :=
    Functor.isoWhiskerLeft E (HomologicalComplex.homologyFunctorIso (ModuleCat k) c n) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eS _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S (ShortComplex.homologyFunctorIso F) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HomologicalComplex.homologyFunctorIso B.Rep c n).symm F
  exact (Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Q (C := B.Rep))
    (HomologicalComplex.quasiIso B.Rep c) (ModuleCat k)).preimageIso
      ((Functor.associator _ _ G).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors G ≪≫
        Functor.associator _ _ G ≪≫
        Functor.isoWhiskerLeft E (DerivedCategory.homologyFunctorFactors (ModuleCat k) n) ≪≫
        eH ≪≫
        Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors B.Rep n).symm F ≪≫
        Functor.associator _ _ F)

/-- The radial comparison triangles and their equivariant adjoint coefficient, before
identifying the image of the connecting map (X 4673–4745). The two triangles use
the same realization of the empty annular core. -/
structure RadialBoundaryData {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) where
  /-- The cofiber of the actual realization unit. -/
  Dplus : DerivedCategory D.coordinates.Rep
  /-- The canonical arrow from the defect in the specified unit triangle. -/
  toDplus : D.defect ⟶ Dplus
  /-- The third arrow of the annular unit triangle. -/
  unitBoundary : Dplus ⟶ D.coordinates.unit⟦(1 : ℤ)⟧
  unitTriangle : Triangle.mk D.defectUnit toDplus unitBoundary ∈ distTriang _
  /-- The radial right-adjoint value on the straight radial unit, with equivariance forgotten. -/
  radialDefect : DerivedCategory (ModuleCat k)
  /-- The comparison from the underlying restriction of the parallel right-adjoint value. -/
  compare : D.coordinates.forgetDerived.obj D.defect ⟶ radialDefect
  /-- The comparison cofiber of X lines 4673–4678. -/
  comparisonCone : DerivedCategory (ModuleCat k)
  /-- The arrow from the radial defect to the comparison cofiber. -/
  fromRadial : radialDefect ⟶ comparisonCone
  /-- The third arrow of the radial comparison triangle. -/
  radialBoundary : comparisonCone ⟶ (D.coordinates.forgetDerived.obj D.defect)⟦(1 : ℤ)⟧
  radialTriangle : Triangle.mk compare fromRadial radialBoundary ∈ distTriang _
  boundaryLine : Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat k) 1).obj
    comparisonCone) = 1
  /-- Identify the full rotation-weight-one piece of the same rational (H^2(D_+)). -/
  adjoint : D.coordinates.weightOne ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj
      Dplus) ≃ₗ[k] TracelessMatrices k
  /-- The identification intertwines the actual constant projective action with
  its action by matrix-algebra automorphisms. -/
  adjoint_equivariant : ∀ g (m : D.coordinates.weightOne
    ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus)),
    ∃ m' : D.coordinates.weightOne
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus),
      (m' : (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj Dplus) =
        Comodule.coactComponent (D.coordinates.constantArcCoordinate g).toLinearMap m.val ∧
      (adjoint m').val = ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k k) g
        (adjoint m).val

/-- The radial comparison with its connecting image identified as the upper root line
(X 4721–4745). -/
structure RadialBoundaryGeometry {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    extends RadialBoundaryData D where
  /-- The connecting map followed by (H^2(D) → H^2(D_+)) has image (kE_{12}). -/
  boundary_range : LinearMap.range
      ((DerivedCategory.HomologySequence.δ (Triangle.mk compare fromRadial radialBoundary) 1 2 ≫
          (DerivedCategory.homologyFunctor (ModuleCat k) 2).map
            (D.coordinates.forgetDerived.map toDplus) ≫
          (D.coordinates.forgetHomology 2).hom.app Dplus).hom) =
    (Submodule.span k {upperAdjointRoot k}).map
      ((D.coordinates.weightOne _).subtype.comp adjoint.symm.toLinearMap)

/-- The geometric radial triangles with the perverse bound on their specified
unit cofiber (X 4333–4338, 4673–4678). -/
structure RadialBoundary {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    extends RadialBoundaryGeometry D where
  cofiberBound : Dplus.IsGE 2

/-- Apply the finite Hom comparison to the very triangle on which the connecting
line and adjoint coordinates were calculated. All its maps keep their markings. -/
def RadialBoundaryGeometry.ofFiniteTests {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundaryGeometry D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n))) :
    RadialBoundary D :=
  ⟨R, D.isGE_of_unitComparison R.unitTriangle surj inj⟩

/-- The radial connecting map into the underlying degree-two unit cofiber. -/
def RadialBoundaryData.connecting {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundaryData D) : ((DerivedCategory.homologyFunctor (ModuleCat k) 1).obj
      R.comparisonCone) →ₗ[k] ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj
        R.Dplus) :=
  (DerivedCategory.HomologySequence.δ (Triangle.mk R.compare R.fromRadial R.radialBoundary) 1 2 ≫
    (DerivedCategory.homologyFunctor (ModuleCat k) 2).map
      (D.coordinates.forgetDerived.map R.toDplus) ≫
    (D.coordinates.forgetHomology 2).hom.app R.Dplus).hom

/-- The same connecting map after identifying its upper root image
(X 4721–4745). -/
abbrev RadialBoundary.connecting {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) := R.toRadialBoundaryData.connecting

/-- The connecting map hits the distinguished nonzero upper root, in the specified
adjoint coordinates (X lines 4721–4745). -/
theorem RadialBoundary.connecting_hits_upper {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D) :
    ∃ v, R.connecting v = (R.adjoint.symm (upperAdjointRoot k)).val ∧ R.connecting v ≠ 0 := by
  have hm : (R.adjoint.symm (upperAdjointRoot k)).val ∈ R.connecting.range := by
    rw [show R.connecting.range = _ from R.boundary_range]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hm
  refine ⟨v, hv, fun hz => ?_⟩
  exact upperAdjointRoot_ne_zero k (R.adjoint.symm.injective
    ((Subtype.ext (hv.symm.trans hz)).trans (map_zero R.adjoint.symm).symm))

/-- Forget the radial comparison, retaining the bound on the same annular cofiber. -/
theorem RadialBoundary.cofiber {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) : D.CofiberBound :=
  ⟨R.Dplus, R.toDplus, R.unitBoundary, R.unitTriangle, R.cofiberBound⟩

/-- The map into the actual unit cofiber induces an isomorphism in degree two.
This is the equivariant coefficient comparison used in the radial boundary argument
(X lines 4738–4745 and 5048–5053). -/
def RadialBoundaryData.degreeTwoIso {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundaryData D) :
    (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect ≅
      (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus := by
  let T := Triangle.mk D.defectUnit R.toDplus R.unitBoundary
  haveI unitLE : D.coordinates.unit.IsLE 0 := by
    dsimp [GradedArcCoordinates.unit]
    infer_instance
  have h2 := D.coordinates.unit.isZero_of_isLE 0 2 (by decide)
  have h3 := D.coordinates.unit.isZero_of_isLE 0 3 (by decide)
  haveI hm : Mono ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T R.unitTriangle 2).2
      (h2.eq_of_src _ _)
  haveI he : Epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T R.unitTriangle 2 3).2
      (h3.eq_of_tgt _ _)
  haveI := isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).map T.mor₂)
  exact asIso ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).map T.mor₂)

/-- The degree-two unit comparison after identifying the radial boundary line
(X 4738–4745). -/
abbrev RadialBoundary.degreeTwoIso {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) := R.toRadialBoundaryData.degreeTwoIso

end ExoticS4.Annular

module

public import ExoticS4.Lib.ArcGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.SemidirectProduct

/-!
# The grading torus of the winding-zero arc group

The even-quantum representations of X l.3868–3888 are rational
representations of the arc group extended by the grading torus. The torus
acts on arcs by `u ↦ a⁻¹u`, so the associated pullback on
functions has the coefficient weights of X l.3880–3882.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv

namespace ExoticS4.Annular

/-- The `A`-points of the grading torus are the units of `A`. -/
abbrev gradingTorus (k : Type) [Field k] : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)
  map_id _ := GrpCat.ext fun _ => Units.ext rfl
  map_comp _ _ := GrpCat.ext fun _ => Units.ext rfl

/-- Loop rotation by a homothety acts on the actual arc group functor. -/
def gradingAction (k : Type) [Field k] (A : CommAlgCat.{0} k) :
    (gradingTorus k).obj A →* MulAut
      ((TauCeti.HopfAlgebra.positiveLoopGroup k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :=
  (MulDistribMulAction.toMulAut (FormalCoordinate A)
    (WithConv (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k →ₐ[k] PowerSeries A))).comp
      FormalCoordinate.homothety

/-- Coefficient base change commutes with the homothety action. -/
theorem gradingAction_natural (k : Type) [Field k] {A B : CommAlgCat.{0} k}
    (f : A ⟶ B) (a : (gradingTorus k).obj A)
    (x : (TauCeti.HopfAlgebra.positiveLoopGroup k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :
    (TauCeti.HopfAlgebra.positiveLoopGroup k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f (gradingAction k A a x) =
    gradingAction k B ((gradingTorus k).map f a)
      ((TauCeti.HopfAlgebra.positiveLoopGroup k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f x) := by
  refine (FormalCoordinate.mapValue_mapAlgHom_smul f.hom (FormalCoordinate.homothety a) x).trans ?_
  refine congrArg (fun c : FormalCoordinate B =>
    c • (PowerSeries.mapAlgHom f.hom).mapValue x) (FormalCoordinate.ext ?_)
  ext n
  rw [FormalCoordinate.toPowerSeries_map, PowerSeries.coeff_map]
  simp only [FormalCoordinate.toPowerSeries_homothety, PowerSeries.coeff_smul]
  change f.hom ((Units.val (show Aˣ from a)) * PowerSeries.coeff n PowerSeries.X) =
    f.hom (Units.val (show Aˣ from a)) * PowerSeries.coeff n PowerSeries.X
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

/-- The group functor for even-quantum rational representations in winding zero
(X l.3868–3888). -/
def gradedArcPoints (k : Type) [Field k] : CommAlgCat.{0} k ⥤ GrpCat.{0} :=
  TauCeti.GrpCat.semidirectProductFunctor
    (TauCeti.HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (gradingTorus k) (gradingAction k) (fun {_ _} f a x => gradingAction_natural k f a x)

/-- The ungraded arc group inside the extension. -/
def gradedArcInclusion (k : Type) [Field k] :
    TauCeti.HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) ⟶
      gradedArcPoints k :=
  TauCeti.GrpCat.semidirectProductInl
    (TauCeti.HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (gradingTorus k) (gradingAction k) (fun {_ _} f a x => gradingAction_natural k f a x)

end ExoticS4.Annular

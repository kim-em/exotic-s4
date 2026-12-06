module

public import ExoticS4.Lib.Homological.DGCat.RelativeSkeletonLayers
public import ExoticS4.Lib.Homological.DGCat.RelativeRemainderBound
public import ExoticS4.Paper.Handles.CleavedCable
public import ExoticS4.Paper.Handles.CableVacuumTrace
public import ExoticS4.Paper.PageEstimate.Interfaces

/-!
# The outer relative tower of the pointed cleaved tensor

Apply the relative counit tower to the actual outer match modules of the
one-color model. The marked cable unit is read through the strict cable
comparison of X l.5857–5864 before entering this tensor (X l.6398–6449).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles

open DGCat Strict

variable {k : Type} [Field k] {R E J A : DGCat k}

/-- The relative skeletal stage of the given strict double bar, using its actual
match actions and the given inclusion of joint match jets (X l.6398–6449). -/
def cleavedRelativeSkeleton (F : DGFunctor A E)
    (polygon : Bimodule R E) (handle : Bimodule E (scalar k))
    (cable : J.LeftModule) (r : R.Obj) (j : J.Obj) (n : ℕ) : GComplex k :=
  F.relativeSkeleton ((innerCable handle cable).right j) (polygon.left r) n

/-- Every stage maps to the same cleaved tensor with the same cable coefficient
(X l.6446–6449). -/
def cleavedRelativeSkeletonIncl (F : DGFunctor A E)
    (polygon : Bimodule R E) (handle : Bimodule E (scalar k))
    (cable : J.LeftModule) (r : R.Obj) (j : J.Obj) (n : ℕ) :
    GComplex.Hom (cleavedRelativeSkeleton F polygon handle cable r j n)
      ((cleavedCable polygon handle cable).obj r j) :=
  F.relativeSkeletonIncl ((innerCable handle cable).right j) (polygon.left r) n

variable (D : StrictMonoidalDGCat k) (T : DGFunctor D.cat D.cat)

/-- Use the same end-collar identification as the strict cable trace comparison
(X l.5857–5864). -/
abbrev strictCableArrow (e : D.cat.Obj) :=
  D.cat.Hom (D.mul.obj (D.unitObj, e)) (D.mul.obj (T.obj e, D.unitObj))

/-- Read the marked cable coefficient through k9's strict trace comparison. The
map `glue` is the marked geometric read at the leg vacuum (X l.5860–5861, 5990–5996). -/
def cableUnitOfStrictCut (cable : J.LeftModule) (j : J.Obj)
    (glue : GComplex.Hom (cableCutHom D T) (cable.obj j))
    (x : (strictCableArrow D T D.unitObj).V) (hx : (strictCableArrow D T D.unitObj).d x = 0)
    (hd : x ∈ (strictCableArrow D T D.unitObj).deg 0 0) : (J.yoneda j).Hom cable :=
  let cast := D.cat.castHom (D.unit_mul D.unitObj) (D.mul_unit (T.obj D.unitObj))
  cableUnitOfTrace T D.unitObj (cast.f x) (cast.map_closed hx) (cast.map_mem_deg hd)
    cable j (glue.comp (traceToCableCut D T))

/-- The unit of the actual cable-leg action evaluates the original cut coefficient
at length zero. This uses the marked insertion statement of #646
(X l.5860–5861, 5990–5996). -/
theorem cableUnitOfStrictCut_id (cable : J.LeftModule) (j : J.Obj)
    (glue : GComplex.Hom (cableCutHom D T) (cable.obj j))
    (x : (strictCableArrow D T D.unitObj).V) (hx : (strictCableArrow D T D.unitObj).d x = 0)
    (hd : x ∈ (strictCableArrow D T D.unitObj).deg 0 0) :
    (((cableUnitOfStrictCut D T cable j glue x hx hd).app j).f (J.id j)) =
      glue.f ((DGBicat.twistedTraceInsert D.toDGBicat.tautologicalBimodule
        (cableSeamTwist D T) (cableVacuum D T) (cableVacuum D T) D.unitObj).f x) := by
  unfold cableUnitOfStrictCut
  rw [cableUnitOfTrace_id]
  exact cableVacuum_compare_insert D T glue D.unitObj x

end ExoticS4.Handles


namespace ExoticS4.PageCalculation

open DGCat GComplex

variable {k : Type} [Field k] {R J A : DGCat k} {N : R.RightModule}
  {cable : J.LeftModule} {legVac : J.Obj}

/-- Bound every tested induced term by iterating strictness on the same restricted
left coefficient (X l.6424–6445). -/
theorem CleavedPolygonModel.testedInduction_cohGE (C : CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hF : F.IsStrict) (r : R.Obj)
    (hM : ((Handles.innerCable C.handle cable).right legVac).CohGE 0)
    (hL : (F.restrictLeft (C.polygon.left r)).HasRelativeBound 0) (n : ℕ) :
    (F.relativeTestedInduction ((Handles.innerCable C.handle cable).right legVac)
      (C.polygon.left r) n).CohGE 0 := by
  let M := (Handles.innerCable C.handle cable).right legVac
  let L := C.polygon.left r
  have hR : ∀ i, (F.restrictLeft (F.relativeRemainder L i)).HasRelativeBound 0 := by
    intro i
    induction i with
    | zero => exact hL
    | succ i ih => exact F.relativeRemainder_hasRelativeBound hF _ ih
  exact (F.derivedChangeOfRings_cohGE_iff M _ 0).2
    (hR n (F.restrictRight M) (fun c => hM (F.obj c)))

/-- The actual strict double bar supplies the `CleavedBarBound` skeleta for all
lengths. The connectivity inputs are the tests on the placed left and right
coefficients with their specified match actions (X l.6424–6449). -/
def CleavedPolygonModel.toCleavedBarBound (C : CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (hM : ((Handles.innerCable C.handle cable).right legVac).CohGE 0)
    (hL : ∀ r, (F.restrictLeft (C.polygon.left r)).HasRelativeBound 0) : CleavedBarBound C where
  skeleta r := F.relativeSkeletonFiltration ((Handles.innerCable C.handle cable).right legVac)
    (C.polygon.left r) hsurj
  zero r := CohGE.of_quasiIsomorphic (F.relativeSkeleton_zero _ _)
    (C.testedInduction_cohGE F hF r hM (hL r) 0)
  layers r n := CohGE.of_quasiIsomorphic (F.relativeSkeleton_layer _ _ n)
    (C.testedInduction_cohGE F hF r hM (hL r) (n + 1))

end ExoticS4.PageCalculation

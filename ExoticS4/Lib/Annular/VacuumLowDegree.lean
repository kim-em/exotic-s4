module

public import ExoticS4.Lib.Annular.VacuumLifts

/-!
# The low-degree marked vacuum

Below the cofiber bound the restricted unit computes sections. In degree one,
shifting source and target together identifies the result with the first
rational cohomology group of the arcs (X 4337–4343, 4923–4926).
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory TauCeti

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] [CharZero k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one}

/-- The empty-cut comparison needs graded lift data only from degree two on.
Negative degrees vanish by orthogonality, and degree one by Lemma 7.9. -/
theorem RadialBoundary.vacuum_low_vanishes (R : RadialBoundary D) {n : ℤ} (hn : n < 2)
    (hne : n ≠ 0) : Subsingleton (D.vacuumSections n) := by
  let B := D.coordinates
  let U := vacuumScalar k (ArcGroup.PGL2Arc k)
  let V := (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 0).obj U
  have hunit : Subsingleton ((singleFunctor _ n).obj U ⟶ V) := by
    by_cases neg : n < 0
    · exact subsingleton_of_forall_eq 0 fun f => DerivedCategory.TStructure.t.zero f n 0 neg
    obtain rfl : n = 1 := by omega
    let F := shiftFunctor (DerivedCategory (ComoduleCat k (ArcGroup.PGL2Arc k))) (1 : ℤ)
    let s := ((singleFunctors (ComoduleCat k (ArcGroup.PGL2Arc k))).shiftIso
      1 0 1 (by decide)).app U
    let e := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
      (X := (singleFunctor _ 1).obj U) (Y := V)
    have := ModuleCat.subsingleton_of_isZero ((ArcGroup.cohomologyOfRankTwoArcs k).2 two_ne_zero 0)
    exact (e.trans (s.homFromEquiv.trans
      (vacuumConnectingEquiv (k := k) (H := ArcGroup.PGL2Arc k) 0))).injective.subsingleton
  have : Subsingleton ((singleFunctor _ n).obj U ⟶ B.arcRestriction.obj B.unit) :=
    B.restrictUnitIso.homToEquiv.injective.subsingleton
  exact (R.vacuumUnit_bijective n hn).2.subsingleton

end ExoticS4.Annular

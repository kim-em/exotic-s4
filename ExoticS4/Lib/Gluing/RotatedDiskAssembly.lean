module

public import ExoticS4.Lib.Gluing.Khovanov
public import ExoticS4.Lib.Gluing.PlacedDiskTurn

/-!
# Assembling the local gluing theory from signed turn readings

The two rounded boundary readings compute the matching-pair test of F
1539–1545 before full faithfulness has been proved on the perfect category.
For the ordinary marking we use the same signed spherical evaluator and the
actual split reading of each ball (F 1294–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.DiskTurnBallReadings

variable {k : Type} [Field k] {T : Gl2DiskTheory k}
  {turn : ∀ m, DGCat.DGFunctor (T.disk m) (T.disk m)}
  (D : DiskTurnBallReadings turn)

/-- The actual map on a matching Hom is computed by bending, then undoing
the turned bend on the very same rounded boundary (F 1539–1545). -/
theorem matching_map {m} (a b : Matching m) :
    ((turn m).map (T.web a) (T.web b)).mapH =
      ((D.bend a b).trans (D.turnedBend a b).symm).toLinearMap :=
  LinearMap.ext fun v => (D.turnedBend a b).injective
    ((D.turn_eq a b v).trans ((D.turnedBend a b).apply_symm_apply _).symm)

include D in
/-- Signed agreement on rounded boundary states supplies the matching part of
the disk constructor (F 1539–1545). -/
theorem matching_quasiIso {m} (a b : Matching m) :
    ((turn m).map (T.web a) (T.web b)).QuasiIso := by
  change Function.Bijective ((turn m).map (T.web a) (T.web b)).mapH
  rw [D.matching_map a b]
  exact ((D.bend a b).trans (D.turnedBend a b).symm).bijective

variable (r : ∀ m, CoherentDiskAlgebra.ReflectedMatchingReadings T (turn m))

/-- Build the disk algebra using its marked geometric turn and reflected
one-matching-end readings (F 1515–1545). -/
def disks : CoherentDiskAlgebra k T :=
  CoherentDiskAlgebra.ofReflectedMatchings T turn r (fun _ => D.matching_quasiIso)

/-- The evaluator on the assembled algebra uses the original signed movies
and product framing on each rounded boundary (F 1272–1302). -/
def evaluator : DiskBallEvaluator (D.disks r) := ⟨D⟩

/-- Reduction of the existence problem to physical disk and ball readings.
Use the full faithfulness from either the reflected matching test or the
joint collar placement. The independently obtained split tree must represent
this very ball. The
remaining signed isotopy, graft, shell and vacuum laws belong to the ordinary
ball evaluation (F 237–287, 1294–1302, 1539–1545). -/
def derived (ff : ∀ n, (turn n).IsQuasiFullyFaithful)
    (R : KhovanovBallReadings D.signed) (laws : KhovanovLasagnaLaws R)
    (grade : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
      (degree : Fin B.n → ℤ) (x : ∀ i, D.signed.linkHomology (B.link i)),
      (∀ i, x i ∈ D.signed.linkGrade (B.link i) (degree i)) →
      D.states B.link (PiTensorProduct.tprod k x) ∈
        D.signed.linkGrade (D.inputs B.link) (∑ i, degree i))
    (represents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
      R.represents B (D.toClosedDiskMovies.splitReading B (grade B))) :
    DerivedGluingTheory k where
  gl2 := T
  disks := ⟨turn, ff⟩
  lasagna := khovanovLasagnaTheory R laws
  marking := (show DiskBallEvaluator ⟨turn, ff⟩ from ⟨D⟩).markingOfKhovanov R laws grade represents

end ExoticS4.DiskTurnBallReadings

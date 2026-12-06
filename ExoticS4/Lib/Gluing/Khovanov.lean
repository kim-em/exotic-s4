/- Compatibility of the assembled gluing theory with the Khovanov lasagna evaluation (C5a). -/
module

public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Lasagna.Khovanov

/-!
# The signed Khovanov marking of the gluing theory

A closed-disk movie reads the exterior of the chosen split ball. When that
reading is certified for the geometric filling, its operation agrees with
the Khovanov lasagna evaluation on the same closed-link states.
-/

@[expose] public noncomputable section

namespace ExoticS4.DerivedGluingTheory

variable {k : Type} [Field k] {T : FunctorialGl2Theory k}
  (disks : CoherentDiskAlgebra k T.toGl2DiskTheory)
  (R : KhovanovBallReadings T) (L : KhovanovLasagnaLaws R)
  (marking : SignedBallMarking disks (khovanovLasagnaTheory R L))

/-- Assemble the derived gluing data with the lasagna theory of the same foam
disk and signed evaluator (F Theorem 1.1, lines 237–287, and lines 1287–1302). -/
def ofKhovanov : DerivedGluingTheory k where
  gl2 := T.toGl2DiskTheory
  disks := disks
  lasagna := khovanovLasagnaTheory R L
  marking := marking

@[simp] theorem ofKhovanov_lasagna :
    (ofKhovanov disks R L marking).lasagna = khovanovLasagnaTheory R L := rfl

end ExoticS4.DerivedGluingTheory

namespace ExoticS4

open scoped TensorProduct

variable {k : Type} [Field k] {T : Gl2DiskTheory k} {U : CoherentDiskAlgebra k T}

/-- The split reading specified by a closed disk evaluator (F l.1294–1302). -/
def ClosedDiskMovies.splitReading (D : ClosedDiskMovies T) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ)
    (grade : ∀ (degree : Fin B.n → ℤ) (x : ∀ i, D.signed.linkHomology (B.link i)),
      (∀ i, x i ∈ D.signed.linkGrade (B.link i) (degree i)) →
      D.states B.link (PiTensorProduct.tprod k x) ∈
        D.signed.linkGrade (D.inputs B.link) (∑ i, degree i)) : KhovanovBallReading D.signed B where
  incoming := D.inputs B.link
  shell := D.exterior B
  split := D.states B.link
  split_mem_grade := grade

/-- A disk evaluator that computes the chosen ball operation supplies the
marking with the identity on the computed closed-link states (F l.1294–1302). -/
def DiskBallEvaluator.markingOfKhovanov (D : DiskBallEvaluator U)
    (R : KhovanovBallReadings D.signed) (L : KhovanovLasagnaLaws R)
    (grade : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
      (degree : Fin B.n → ℤ) (x : ∀ i, D.signed.linkHomology (B.link i)),
      (∀ i, x i ∈ D.signed.linkGrade (B.link i) (degree i)) →
      D.states B.link (PiTensorProduct.tprod k x) ∈
        D.signed.linkGrade (D.inputs B.link) (∑ i, degree i))
    (represents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
      R.represents B (D.toClosedDiskMovies.splitReading B (grade B))) :
    SignedBallMarking U (khovanovLasagnaTheory R L) where
  evaluator := D
  label ℓ := LinearEquiv.refl k (D.signed.linkHomology ℓ)
  label_grade ℓ h := Submodule.map_id (D.signed.linkGrade ℓ h)
  ball_eq B := LinearMap.congr_fun (R.operation_eq_of_represents (represents B.geometry)) _

end ExoticS4

/- Compatibility of the assembled gluing theory with the Khovanov lasagna evaluation (C5a). -/
module

public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Lasagna.Khovanov

@[expose] public noncomputable section

namespace ExoticS4.DerivedGluingTheory

variable {k : Type} [Field k] {T : FunctorialGl2Theory k}
  (disks : CoherentDiskAlgebra k T.toGl2DiskTheory)
  (R : KhovanovBallReadings T) (L : KhovanovLasagnaLaws R)

/-- Assemble the derived gluing data with the lasagna theory of the same foam
disk and signed evaluator (F Theorem 1.1, lines 237–287, and lines 1287–1302). -/
def ofKhovanov : DerivedGluingTheory k where
  gl2 := T.toGl2DiskTheory
  disks := disks
  lasagna := khovanovLasagnaTheory R L

@[simp] theorem ofKhovanov_lasagna :
    (ofKhovanov disks R L).lasagna = khovanovLasagnaTheory R L := rfl

end ExoticS4.DerivedGluingTheory

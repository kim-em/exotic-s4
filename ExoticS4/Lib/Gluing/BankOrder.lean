/-
Koszul transport across the cut of a labelled filling (F l.199–209, 272–279, 1272–1283).
-/
module

public import ExoticS4.Lib.Gluing.Theory

/-!
# Input order in the cap pairing

When all inputs are on the positive side, the bank enumeration leaves
the signed marked pairing unchanged.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Metric

namespace Filling

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- A filling wholly on the positive side is already in cap-pairing order
(F l.272–279, X l.269–272). -/
theorem bankOrder_of_isPositive (F : Filling H X o c) (cut : Cut X) (h : F.IsPositive cut) :
    (F.bankOrder cut).val = Equiv.refl _ :=
  have mono : StrictMono (F.bankOrder cut).val := fun i j hij => by
    simpa [Function.comp_apply, bankPosition, h.2 _ _ (mem_closedBall_self zero_le_one)] using
      (F.bankOrder cut).property hij
  Equiv.ext fun _ => mono.apply_eq

end Filling

namespace MarkedCutCaps

variable {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {face : FaceTheory k o cut T}

/-- No change of order is needed when every label is already in the positive cap
(F l.272–279, X l.269–272). -/
theorem pairInOriginalOrder_of_isPositive (caps : MarkedCutCaps k L face)
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (degree : Fin F.n → ℤ) (hpos : F.IsPositive cut) :
    caps.pairInOriginalOrder F h lift degree = caps.pairInCutOrder F h lift := by
  simp [pairInOriginalOrder, F.bankOrder_of_isPositive cut hpos]

end MarkedCutCaps

end ExoticS4

/-
Koszul transport across the cut of a labelled filling (F l.199–209, 272–279, 1272–1283).
-/
module

public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Lasagna.SignedInputs
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Data.Finset.Sort

/-!
# Input order in the cap pairing

The two-sided bar pairs the positive cap before the negative cap. Reading the
labels in that order requires the signed change of enumeration.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Metric
open scoped BigOperators

namespace Filling

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Sort the positive bank first and retain the original order within either bank.
For a transverse cut the whole input ball is on the side of its center
(F l.692–701). -/
def bankPosition (F : Filling H X o c) (cut : Cut X) (i : Fin F.n) : ℕ :=
  if 0 < cut.f (F.chart i 0) then i.val else F.n + i.val

/-- The bank sort distinguishes all input charts by their original indices
(F l.199–206). -/
theorem bankPosition_injective (F : Filling H X o c) (cut : Cut X) :
    Function.Injective (F.bankPosition cut) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold bankPosition at h
  split_ifs at h <;> omega

/-- The enumeration that reads the positive cap before the negative cap,
with both internal orders retained (F l.203–206, 272–279). -/
def bankOrder (F : Filling H X o c) (cut : Cut X) :
    {e : Fin F.n ≃ Fin F.n // StrictMono (F.bankPosition cut ∘ e)} :=
  let positions := Finset.univ.image (F.bankPosition cut)
  let card : positions.card = F.n :=
    (Finset.card_image_of_injective _ (F.bankPosition_injective cut)).trans
      ((Finset.card_univ).trans (Fintype.card_fin _))
  let rank : Fin F.n ≃ positions :=
    Equiv.ofBijective
      (fun i => ⟨F.bankPosition cut i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun _ _ h => F.bankPosition_injective cut (congrArg Subtype.val h),
        fun x =>
          let ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
          ⟨i, Subtype.ext hi⟩⟩
  let sorted := positions.orderIsoOfFin card
  ⟨sorted.toEquiv.trans rank.symm, fun i j hij =>
    show ((rank (rank.symm (sorted i))).val) < ((rank (rank.symm (sorted j))).val) from
      (rank.apply_symm_apply _).symm ▸ (rank.apply_symm_apply _).symm ▸ sorted.strictMono hij⟩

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

open Lasagna.SignedInputs

variable {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {face : FaceTheory k o cut T}

/-- The length-zero pairing read in the original enumeration of homogeneous
labels of the given homological degrees (F l.203–206, 272–279). -/
def pairInOriginalOrder (caps : MarkedCutCaps k L face)
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (degree : Fin F.n → ℤ) : (DGCat.barTensor caps.pos caps.neg).H :=
  ((sign degree (Equiv.refl _) (F.bankOrder cut).val : ℤ) : k) • caps.pair F h lift

/-- No change of order is needed when every label is already in the positive cap
(F l.272–279, X l.269–272). -/
theorem pairInOriginalOrder_of_isPositive (caps : MarkedCutCaps k L face)
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (degree : Fin F.n → ℤ) (hpos : F.IsPositive cut) :
    caps.pairInOriginalOrder F h lift degree = caps.pair F h lift := by
  simp [pairInOriginalOrder, F.bankOrder_of_isPositive cut hpos]

/-- Extend the signed pairing to arbitrary labels by decomposing each into its
finite set of homogeneous components (F l.199–209, 275–280).
The chart, boundary links, exterior sheet and full lift are shared by all terms. -/
noncomputable def pairByHomologicalDegree (caps : MarkedCutCaps k L face)
    (grade : ∀ ℓ, ℤ → Submodule k (L.algebra.H ℓ))
    (internal : ∀ ℓ, DirectSum.IsInternal (grade ℓ))
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    (DGCat.barTensor caps.pos caps.neg).H := by
  classical
  let components := fun i : Fin F.n =>
    letI := (internal (F.link i)).chooseDecomposition
    DirectSum.decompose (grade (F.link i)) (F.label i)
  exact ∑ degree ∈ Fintype.piFinset (fun i => (components i).support),
    let G : Filling L.algebra.H X o (SurfaceData.empty X) :=
      { F with label := fun i => (components i (degree i)).val }
    caps.pairInOriginalOrder G ⟨h.balls_clear, h.sheet_transverse⟩ lift degree

end MarkedCutCaps

end ExoticS4

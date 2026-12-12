/- Removing the strands around a diagram (MWW Lemma 3.11, lines 586–601). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomBigon
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign

/-!
# Removing the strands around a diagram

After the removal of a pair at the bottom of the sweep, the rest of the braid lies between two
stacks of parallel strands (`padded`). Removing them is a change of cuts, whose inverse is its
transpose and which keeps the resolution of the braid (`unpad`).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  (s : C → Bool) (e : C ≃ B ⊕ Unit) (W : Diagram P k B)

/-- Removing the strands above and below a diagram. -/
def unpad : Cx.HEquiv (padded s e W).complex W.complex :=
  (Cx.HEquiv.ofIso
    (unitBelow (openSides s e) (stack (openSides s e) strandsDiagram W)).iso.symm).trans
    (Cx.HEquiv.ofIso (unitAbove (openSides s e) W).iso.symm)

omit [Fintype C] [DecidableEq C] in
/-- The inverse of the removal is its transpose. -/
theorem unpad_sign : TransposeSign (unpad s e W).hom.f (unpad s e W).inv.f (fun _ => 1) := by
  have h := (TransposeSign.recut_inverse
    (unitBelow (openSides s e) (stack (openSides s e) strandsDiagram W))).comp
      (TransposeSign.recut_inverse (unitAbove (openSides s e) W)) (t := fun _ => 1)
      fun _ _ _ => rfl
  intro i j σ τ
  exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))

omit [Fintype C] [DecidableEq C] in
/-- The removal keeps the resolution of the diagram. -/
theorem unpad_preserves : Preserves (fun i : ((Unit × W.complex.X.ι) × Unit) => i.1.2)
    (fun j : W.complex.X.ι => j) (unpad s e W).hom.f :=
  (preserves_recut_inverse (unitBelow (openSides s e) (stack (openSides s e) strandsDiagram W))
    (s := fun i : (Unit × W.complex.X.ι) => i.2) fun _ => rfl).comp
    (preserves_recut_inverse (unitAbove (openSides s e) W) fun _ => rfl)

end ExoticS4.Gl2.Tangle.SweepAround

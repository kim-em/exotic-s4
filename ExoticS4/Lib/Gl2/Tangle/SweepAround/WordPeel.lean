/- The last letter of a word (MWW (3.1), lines 410–441). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepWord

/-!
# The last letter of a word

The diagram of a word is the diagram of the word without its last letter, stacked above the
crossing of that letter (`frontPeel`, `backPeel`). This is a composite of changes of cuts, so its
inverse is its transpose (`frontPeel_sign`, `backPeel_sign`).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)

/-- The front diagram of a word ending in `x` is that of the rest of the word stacked above the
crossing of `x`. -/
def frontPeel (x : SweepLetter C) : (w : List (SweepLetter C)) →
    Cx.HEquiv (frontWord (P := P) (k := k) s (w ++ [x])).complex
      (stack s (frontWord s w) x.front).complex
  | [] => (Cx.HEquiv.ofIso (unitBelow s x.front).iso.symm).trans
      (Cx.HEquiv.ofIso (unitAbove s x.front).iso)
  | y :: w => ((below s y.front).mapHEquiv (frontPeel x w)).trans
      (Cx.HEquiv.ofIso (assoc s y.front (frontWord s w) x.front).iso.symm)

/-- The inverse of `frontPeel` is its transpose. -/
theorem frontPeel_sign (x : SweepLetter C) : (w : List (SweepLetter C)) →
    TransposeSign (frontPeel (P := P) (k := k) s x w).hom.f (frontPeel s x w).inv.f (fun _ => 1)
  | [] => by
    have h := (TransposeSign.recut_inverse (unitBelow s (x.front (P := P) (k := k)))).comp
      (TransposeSign.recut (unitAbove s x.front)) (t := fun _ => 1) fun _ _ _ => rfl
    intro i j σ τ
    exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))
  | y :: w => by
    have h := ((frontPeel_sign x w).map (below s y.front)).comp
      (TransposeSign.recut_inverse (assoc s y.front (frontWord s w) x.front))
      (t := fun _ => 1) fun _ _ _ => rfl
    intro i j σ τ
    exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))

/-- The back diagram of a word ending in `x` is that of the rest of the word stacked above the
crossing of `x`. -/
def backPeel (x : SweepLetter C) : (w : List (SweepLetter C)) →
    Cx.HEquiv (backWord (P := P) (k := k) s (w ++ [x])).complex
      (stack s (backWord s w) x.back).complex
  | [] => (Cx.HEquiv.ofIso (unitBelow s x.back).iso.symm).trans
      (Cx.HEquiv.ofIso (unitAbove s x.back).iso)
  | y :: w => ((below s y.back).mapHEquiv (backPeel x w)).trans
      (Cx.HEquiv.ofIso (assoc s y.back (backWord s w) x.back).iso.symm)

/-- The inverse of `backPeel` is its transpose. -/
theorem backPeel_sign (x : SweepLetter C) : (w : List (SweepLetter C)) →
    TransposeSign (backPeel (P := P) (k := k) s x w).hom.f (backPeel s x w).inv.f (fun _ => 1)
  | [] => by
    have h := (TransposeSign.recut_inverse (unitBelow s (x.back (P := P) (k := k)))).comp
      (TransposeSign.recut (unitAbove s x.back)) (t := fun _ => 1) fun _ _ _ => rfl
    intro i j σ τ
    exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))
  | y :: w => by
    have h := ((backPeel_sign x w).map (below s y.back)).comp
      (TransposeSign.recut_inverse (assoc s y.back (backWord s w) x.back))
      (t := fun _ => 1) fun _ _ _ => rfl
    intro i j σ τ
    exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))

end ExoticS4.Gl2.Tangle.SweepAround

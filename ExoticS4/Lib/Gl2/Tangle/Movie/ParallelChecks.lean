/- Parallel R2 uses of the movie placement and coefficient tools (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoParallel

/-!
# Parallel R2 integration examples

These examples use the explicit contraction of `TwoParallel`, not a chosen witness of
Reidemeister invariance. They place its maps in every presented closure exterior and
compute coefficient +1 on the matching-side inverse cancellation, using homotopy
invariance rather than assuming that round trip is definitionally the identity.

The parallel event syntax is owned separately. These are same-site inverse cancellations,
not the overlapping MM9 clip or a comparison with ETW's oriented normalization.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieTool
open CategoryTheory
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The exact diagram expression evaluated by the parallel contraction. -/
def parallelBigon : Diagram P k Bool :=
  Diagram.compose FoamCat.bigonPerm FoamCat.bigonEmb
    (.positive FoamCat.swapArcs false true Bool.false_ne_true)
    (.negative FoamCat.swapArcs false true Bool.false_ne_true)

/-- The chosen expression evaluates to the actual four-vertex parallel cube. -/
theorem parallelBigon_complex :
    (parallelBigon (P := P) (k := k)).complex = FoamCat.RII.parallelCx := rfl

/-- Place the explicit parallel equivalence in any presented exterior. -/
def placedParallel {C : Type} (H : DiagramContext P k Bool C) :
    Cx.HEquiv (H.plug parallelBigon).complex (H.plug ReidemeisterDiagram.r2Strands).complex :=
  H.mapHEquiv (X := parallelBigon) (Y := ReidemeisterDiagram.r2Strands)
    FoamCat.RII.parallelEquiv

/-- Example: a bent parallel insertion/removal clip cancels with its honest homotopy. -/
theorem bent_parallel_cancel {C E : Type} (X : FoamCat P k E)
    (θ : Equiv.Perm (Bool ⊕ E)) (f : C ↪ Bool ⊕ E) :
    Cx.Homotopic
      ((placedParallel (DiagramContext.bent X θ f)).inv ≫
        (placedParallel (DiagramContext.bent X θ f)).hom)
      (𝟙 ((DiagramContext.bent X θ f).plug ReidemeisterDiagram.r2Strands).complex) :=
  (placedParallel (DiagramContext.bent X θ f)).inv_hom

/-- Example: both constant-pigment matching coefficients are +1. The two differential
conditions are kernel computations on the one-term complex; no Hom bound is assumed. -/
theorem parallelCancellation_coefficient (s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      ((FoamCat.RII.parallelEquiv (P := P) (k := k)).inv ≫
        (FoamCat.RII.parallelEquiv (P := P) (k := k)).hom) = 1 :=
  (FoamCat.movieCoefficient_homotopic
    (FoamCat.RII.parallelEquiv (P := P) (k := k)).inv_hom () ()
      (fun _ => s) (fun _ => s) (fun _ => rfl) (fun _ => rfl)).trans
    (FoamCat.movieCoefficient_identity FoamCat.swapArcs 0 _ (fun _ _ => rfl))

end ExoticS4.Gl2.Tangle.MovieTool

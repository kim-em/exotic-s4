/- MM13 in the T1 chart (ETW Figure 12 and Lemma 4.18, l.2288–2320; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Detection
public import ExoticS4.Lib.Movie.FramedVocabulary

/-!
# Signed MM13 comparisons from the simple resolution

Use the endpoints and both crossing maps of `R10Comparison`. In the common T1
chart the left circle and right through strand are dualized. The opposite
shaded pigments `id : Bool → Bool` then read the same oriented pigment on
both strips. The downward test divides by the square of its common pigment
factor, and the upward test uses the undotted entry.

The framed evaluator's obligation is to supply these two individual signed
entries in the same endpoint coordinates. The theorems below lift them to
the entire crossing maps via the generated matching lattice, and cancel the
common endpoint transports. The geometric inputs are the red-completion
squares described in `blueprint/spikes/{T1,R10c}.md`.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM13
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- The coefficient measured in the downward T1 chart. -/
def downCoefficient (f : Cx.single ((FoamCat.twoArcs (P := P) (k := k)).shiftBy (-1)) 0 ⟶
    (FoamCat.twoArcs.shiftBy 1).negCrossing Bool.false_ne_true) : R :=
  (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * (f.f () false).val id id

/-- The corresponding undotted coefficient in the reverse chart. -/
def upCoefficient
    (f : (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
      Cx.single FoamCat.twoArcs 0) : R :=
  (f.f false ()).val id id

/-- The two actual downward shaded placements have the same phase, on both crossing terms. -/
theorem down_one (right : Bool) :
    downCoefficient (R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
      Bool.false_ne_true right) = 1 :=
  R10.downComparisonChain_coefficient right id Bool.false_ne_true

/-- The two actual upward shaded placements also have phase +1. -/
theorem up_one (right : Bool) :
    upCoefficient (R10.upComparisonChain (FoamCat.twoArcs (P := P) (k := k))
      Bool.false_ne_true right) = 1 :=
  R10.upComparisonChain_coefficient right id

section Framed

variable {Label : Type} {B : ExoticS4.Movie.DiagramBoundary Bool}
  {T : ExoticS4.Movie.LocalTemplates P k Label}
  {D E : ExoticS4.Movie.FramedDiagram P k B}
  {K L : Cx (FoamCat P k Bool)}
  (eval : ExoticS4.Movie.FramedMovie T D E → (K ⟶ L))
  (leftClip rightClip : ExoticS4.Movie.FramedMovie T D E)

/-- In the downward chart both transported readings must match the T1
coefficient of their signed references. The two entries detect the full maps. -/
theorem framed_down
    (s : K ≅ Cx.single ((FoamCat.twoArcs (P := P) (k := k)).shiftBy (-1)) 0)
    (t : L ≅ (FoamCat.twoArcs.shiftBy 1).negCrossing Bool.false_ne_true)
    (comparison : Movie.SignedEvaluatorComparison s t (eval leftClip) (eval rightClip)
      (R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true false)
      (R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true)
      (fun f g => downCoefficient f = downCoefficient g)) :
    eval leftClip = eval rightClip := by
  have h := R10.downComparisonChain_eq (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true
  refine Movie.SignedEvaluatorComparison.eq_of_eq (source := s) (target := t) ?_ h
  exact ⟨R10.downComparisonChain_of_coefficient _ (comparison.left.trans (down_one false)),
    (R10.downComparisonChain_of_coefficient _ (comparison.right.trans (down_one true))).trans h⟩

/-- In the upward chart the two undotted coefficient tests detect the full
signed readings, using the same evaluator comparison form as the downward chart. -/
theorem framed_up
    (s : K ≅ (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true)
    (t : L ≅ Cx.single FoamCat.twoArcs 0)
    (comparison : Movie.SignedEvaluatorComparison s t (eval leftClip) (eval rightClip)
      (R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true false)
      (R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true true)
      (fun f g => upCoefficient f = upCoefficient g)) :
    eval leftClip = eval rightClip := by
  have h := R10.upComparisonChain_eq (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true
  refine Movie.SignedEvaluatorComparison.eq_of_eq (source := s) (target := t) ?_ h
  exact ⟨R10.upComparisonChain_of_coefficient _ (comparison.left.trans (up_one false)),
    (R10.upComparisonChain_of_coefficient _ (comparison.right.trans (up_one true))).trans h⟩

end Framed
end ExoticS4.Gl2.Tangle.MovieMove.MM13

/- One level at the bottom of the sweep (MWW proof of Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomStep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PartialTrace
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Rotation
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalScalar
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign

/-!
# One level at the bottom of the sweep

In the closure of a pair of crossings around `X`, above a diagram `R` beside the closed strand,
closing that strand first gives the pair as a bigon around `X` above `R`
(`traceReordering`). Removing the pair (`bottomStep`) leaves `X` closed at the next strand beside
a strand on its own, above `R`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram MovieTool ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B B' : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
  (X R : Diagram P k B) (hc : s (closedStrand e) = !o)
  (hb : s (openStrand e (closedStrand e')) = o)

/-- The pair of crossings around `X`, beside the closed strand of `e`. -/
abbrev aroundPair : Diagram P k C :=
  Vertical.stack s (Vertical.stack s (strandCrossing (closedStrand_ne e (closedStrand e')) p)
    (beside e X)) (strandCrossing (closedStrand_ne e (closedStrand e')) !p)

/-- The exterior of the step: the closure above `R`. -/
abbrev levelContext : DiagramContext P k B Empty :=
  .close (Function.Embedding.ofIsEmpty (α := Empty)) (Vertical.above (openSides s e) R)

/-- One level: the closure of the pair around `X` above `R` beside the closed strand, to `X`
closed at the strand of `e'` beside a strand on its own, above `R`. -/
def bottomLevel : Cx.HEquiv (traceStack s e (aroundPair s e e' p X) R).complex
    (Diagram.close .ofIsEmpty (Vertical.stack (openSides s e)
      (beside e' (.close (closedCuts e') X)) R)).complex := by
  refine (Cx.HEquiv.ofIso (traceReordering s e (aroundPair s e e' p X) R).iso).trans ?_
  exact (levelContext s e R).mapHEquiv (bottomStep s e e' o p X hc hb)

/-- The inverse of a level is its transpose, with the sign of the cancellation. -/
theorem bottomLevel_sign : TransposeSign (bottomLevel s e e' o p X R hc hb).hom.f
    (bottomLevel s e e' o p X R hc hb).inv.f (fun i => FoamCat.RII.orientedSign
      (bottomState s e e' o p X hc hb ((levelContext s e R).localState
        (aroundStack s e (closedStrand e') p X)
        ((traceReordering s e (aroundPair s e e' p X) R).vertex i)))) := by
  have h₁ := TransposeSign.reordering (traceReordering s e (aroundPair s e e' p X) R)
  have h₂ := (bottomStep_sign s e e' o p X hc hb).map (levelContext s e R)
  have h := h₁.comp h₂ (preserves_reordering _ fun _ => rfl)
  intro i j σ τ
  exact (h i j σ τ).trans (congrArg (· * _) (one_mul _))

section Entry

variable (t : C → Bool) (x x' : Diagram P k C) (Y R' : Diagram P k B)

/-- The closure above `R`, with `R` the crossing `x'`, a diagram beside the closed strand and the
crossing `x`, is the closure of the pair `x`, `x'` around `Y` above that diagram: the crossing at
the bottom is carried around the closure to the top. -/
def levelEntry : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.stack t (beside e Y)
      (Vertical.stack t x' (Vertical.stack t (beside e R') x)))).complex ≅
    (traceStack t e (Vertical.stack t (Vertical.stack t x (beside e Y)) x') R').complex :=
  let c : DiagramContext P k C C → DiagramContext P k C Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  (c (Vertical.below t (beside e Y))).mapIso (Vertical.assoc t x' (beside e R') x).iso.symm ≪≫
    (c .hole).mapIso
      (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x).iso.symm ≪≫
    (rotateReordering t t _ _ _ fun b => b.elim).iso ≪≫
    (c (Vertical.below t x)).mapIso (Vertical.assoc t (beside e Y) x' (beside e R')).iso.symm ≪≫
    (c .hole).mapIso
      (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R')).iso.symm ≪≫
    (c (Vertical.above t (beside e R'))).mapIso (Vertical.assoc t x (beside e Y) x').iso.symm

omit [Fintype C] [DecidableEq C] in
private theorem recut_symm {D E : Diagram P k C} (r : CubeRecut D.complex E.complex) :
    TransposeSign r.iso.inv.f r.iso.hom.f fun _ => 1 :=
  TransposeSign.recut_inverse r

private theorem sign_one {M N K : Mat_ (FoamCat P k Empty)} {f : M ⟶ N} {f' : N ⟶ M}
    {g : N ⟶ K} {g' : K ⟶ N} (hf : TransposeSign f f' fun _ => 1)
    (hg : TransposeSign g g' fun _ => 1) : TransposeSign (f ≫ g) (g' ≫ f') fun _ => 1 := by
  have h := hf.comp hg (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))

omit [DecidableEq C] [Fintype B] [DecidableEq B] in
/-- The entry has the transpose of its inverse, with sign one. -/
theorem levelEntry_sign : TransposeSign (levelEntry e t x x' Y R').hom.f
    (levelEntry e t x x' Y R').inv.f fun _ => 1 := by
  let c : DiagramContext P k C C → DiagramContext P k C Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  have h₁ := (recut_symm (Vertical.assoc t x' (beside e R') x)).map
    (c (Vertical.below t (beside e Y)))
  have h₂ := (recut_symm
    (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x)).map (c .hole)
  have h₃ := TransposeSign.reordering (rotateReordering t t
    (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.stack t (beside e Y) (Vertical.stack t x' (beside e R'))) x
    fun b : Empty => b.elim)
  have h₄ := (recut_symm (Vertical.assoc t (beside e Y) x' (beside e R'))).map
    (c (Vertical.below t x))
  have h₅ := (recut_symm
    (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R'))).map (c .hole)
  have h₆ := (recut_symm (Vertical.assoc t x (beside e Y) x')).map
    (c (Vertical.above t (beside e R')))
  exact sign_one h₁ (sign_one h₂ (sign_one h₃ (sign_one h₄ (sign_one h₅ h₆))))

end Entry

end ExoticS4.Gl2.Tangle.SweepAround

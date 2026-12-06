/- The signed elementary foams in the placed MM15 cube (BN l.956–978, 1940–1945). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Placement
public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration

/-!
# The elementary matrices of the MM15 strip

Closing the internal cuts projects onto the admissible strip colourings. Thus
a local saddle with its unchanged neighbouring layers becomes the ordinary
saddle on the two named strip arcs.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory Equiv
open scoped Web
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

omit [Invertible (2 : R)] in
private theorem stack_saddle_left {E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (W : Web (Fin 3) E) (V : Web (Fin 3) F) (a b : E) :
    (stackWeb W V).proj ⬝ Web.tmul (W.saddleMat P a b) V.proj =
      (stackWeb W V).saddleMat P (.inl a) (.inl b) := by
  rw [Web.saddleMat_tmul_proj]
  exact (congrArg ((stackWeb W V).proj ⬝ ·)
    (Web.reglue_saddleMat (P := P) (W.tensor V) (sumComm _ _) (.inl a) (.inl b)).symm).trans
      (Web.reindex_saddleMat _ _ _ _)

omit [Invertible (2 : R)] in
private theorem saddle_right {E F : Type} [Fintype E] [Fintype F]
    (W : Web (Fin 3) E) (V : Web (Fin 3) F) (a b : F) :
    Web.tmul W.proj (V.saddleMat P a b) = (W.tensor V).saddleMat P (.inr a) (.inr b) := by
  simp only [Web.saddleMat, Web.proj, Web.tmul_diagonal]
  simp only [Web.tensor_adm, ← Web.chi_mul_chi, ← mul_assoc, and_assoc, Function.comp_apply]

omit [Invertible (2 : R)] in
private theorem stack_saddle_right {E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (W : Web (Fin 3) E) (V : Web (Fin 3) F) (a b : F) :
    (stackWeb W V).proj ⬝ Web.tmul W.proj (V.saddleMat P a b) =
      (stackWeb W V).saddleMat P (.inr a) (.inr b) := by
  rw [saddle_right]
  exact (congrArg ((stackWeb W V).proj ⬝ ·)
    (Web.reglue_saddleMat (P := P) (W.tensor V) (sumComm _ _) (.inr a) (.inr b)).symm).trans
      (Web.reindex_saddleMat _ _ _ _)

/-- An entry of the original saddle bundle, on the fixed arc type of the strip. -/
def placedSaddleEntry (negativeFirst after i j l m : Bool) :
    Matrix (StripArcs → Bool) (StripArcs → Bool) R :=
  fun σ τ => ((placedSaddle (P := P) (k := k) negativeFirst after).f
    (stripVertex negativeFirst after false i j) (stripVertex negativeFirst after true l m)).val
      (σ ∘ cast (congrArg FoamCat.E (placed_vertex negativeFirst after false i j)))
      (τ ∘ cast (congrArg FoamCat.E (placed_vertex negativeFirst after true l m)))

private abbrev stackComplex (K L : Cx (FoamCat P k (Fin 3))) :
    Cx (FoamCat P k (Fin 3)) :=
  FoamCat.compose (sumComm (Fin 3) (Fin 3)) stripBoundary K L

private def stackMotion {K K' L L' : Cx (FoamCat P k (Fin 3))}
    (f : K ⟶ K') (g : L ⟶ L') : stackComplex K L ⟶ stackComplex K' L' :=
  (Cx.map (FoamCat.reindex stripBoundary)).map
    ((Cx.map (FoamCat.reglue (sumComm (Fin 3) (Fin 3)))).map
      (FoamCat.tensor.tensorMap f g))

private theorem stackMotion_val {K K' L L' : Cx (FoamCat P k (Fin 3))}
    (f : K ⟶ K') (g : L ⟶ L') (p : K.X.ι × L.X.ι) (q : K'.X.ι × L'.X.ι) :
    ((stackMotion f g).f p q).val =
      (stackWeb (K.X.X p.1).web (L.X.X p.2).web).proj ⬝
        Web.tmul (f.f p.1 q.1).val (g.f p.2 q.2).val := rfl

private theorem placedSaddle_before (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst false =
      stackMotion (stackMotion (strip.saddleMap (site_ne true))
        (𝟙 (crossing false negativeFirst).complex))
        (𝟙 (crossing true (!negativeFirst)).complex) := rfl

private theorem placedSaddle_after (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst true =
      stackMotion (𝟙 (braid negativeFirst).complex) (strip.saddleMap (site_ne false)) := rfl

private theorem stackMotion_saddle_left {X : FoamCat P k (Fin 3)} {a b : X.E} (h : a ≠ b)
    (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι) :
    ((stackMotion (X.saddleMap h) (𝟙 K)).f ((), i) ((), i)).val =
      (stackWeb X.web (K.X.X i).web).saddleMat P (.inl a) (.inl b) := by
  rw [stackMotion_val, Cx.id_f, Mat_.id_apply_self, FoamCat.id_val]
  exact stack_saddle_left X.web (K.X.X i).web a b

private theorem stackMotion_saddle_right {X : FoamCat P k (Fin 3)} {a b : X.E} (h : a ≠ b)
    (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι) :
    ((stackMotion (𝟙 K) (X.saddleMap h)).f (i, ()) (i, ())).val =
      (stackWeb (K.X.X i).web X.web).saddleMat P (.inr a) (.inr b) := by
  rw [stackMotion_val, Cx.id_f, Mat_.id_apply_self, FoamCat.id_val]
  exact stack_saddle_right (K.X.X i).web X.web a b

private theorem stackMotion_saddle_first {X : FoamCat P k (Fin 3)} {a b : X.E} (h : a ≠ b)
    (K L : Cx (FoamCat P k (Fin 3))) (i : K.X.ι) (j : L.X.ι) :
    ((stackMotion (stackMotion (X.saddleMap h) (𝟙 K)) (𝟙 L)).f (((), i), j) (((), i), j)).val =
      (stackWeb (stackWeb X.web (K.X.X i).web) (L.X.X j).web).saddleMat P
        (.inl (.inl a)) (.inl (.inl b)) := by
  rw [stackMotion_val, stackMotion_saddle_left, Cx.id_f, Mat_.id_apply_self, FoamCat.id_val]
  exact stack_saddle_left (stackWeb X.web (K.X.X i).web) (L.X.X j).web (.inl a) (.inl b)

set_option maxHeartbeats 1800000 in
-- Reduce the dependent object types in all sixteen signed cube entries.
/-- Each actual vertex map in the front saddle bundle is the pure saddle on
the indicated pair of strip arcs, in both placements and crossing orders. -/
theorem placedSaddleEntry_diagonal (negativeFirst after i j : Bool) :
    placedSaddleEntry (P := P) (k := k) negativeFirst after i j i j =
      (placedWeb after false i j).saddleMat P (frontArcs after 0)
        (frontArcs after (siteArc (!after))) := by
  cases after <;> cases negativeFirst
  case false.false =>
    cases i <;> cases j <;> ext σ τ <;>
      simp only [placedSaddleEntry, placedSaddle_before, stripVertex]
    all_goals exact congrFun (congrFun (stackMotion_saddle_first (X := strip) (site_ne true)
      (crossing false false).complex (crossing true true).complex _ _) σ) τ
  case false.true =>
    cases i <;> cases j <;> ext σ τ <;>
      simp only [placedSaddleEntry, placedSaddle_before, stripVertex]
    all_goals exact congrFun (congrFun (stackMotion_saddle_first (X := strip) (site_ne true)
      (crossing false true).complex (crossing true false).complex _ _) σ) τ
  case true.false =>
    cases i <;> cases j <;> ext σ τ <;>
      simp only [placedSaddleEntry, placedSaddle_after, stripVertex]
    all_goals exact congrFun (congrFun (stackMotion_saddle_right (X := strip) (site_ne false)
      (braid false).complex _) σ) τ
  case true.true =>
    cases i <;> cases j <;> ext σ τ <;>
      simp only [placedSaddleEntry, placedSaddle_after, stripVertex]
    all_goals exact congrFun (congrFun (stackMotion_saddle_right (X := strip) (site_ne false)
      (braid true).complex _) σ) τ

end ExoticS4.Gl2.Tangle.MovieMove.MM15

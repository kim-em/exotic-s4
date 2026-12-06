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

private theorem stackComplex_web (K L : Cx (FoamCat P k (Fin 3)))
    (i : K.X.ι) (j : L.X.ι) :
    ((stackComplex K L).X.X (i, j)).web = stackWeb (K.X.X i).web (L.X.X j).web := rfl

private theorem stackD_val (K L : Cx (FoamCat P k (Fin 3)))
    (p q : K.X.ι × L.X.ι) :
    ((stackComplex K L).d p q).val =
      (stackWeb (K.X.X p.1).web (L.X.X p.2).web).proj ⬝
       (Web.tmul (K.d p.1 q.1).val
          ((𝟙 L.X : L.X ⟶ L.X) p.2 q.2).val +
        Web.tmul (K.sgn p.1 q.1).val (L.d p.2 q.2).val) := by
  rfl

omit [Invertible (2 : R)] in
private theorem tmul_zero_right {E E' F F' : Type} (M : Matrix (E → Bool) (E' → Bool) R) :
    Web.tmul M (0 : Matrix (F → Bool) (F' → Bool) R) = 0 :=
  Matrix.ext fun _ _ => mul_zero _

omit [Invertible (2 : R)] in
private theorem tmul_zero_left {E E' F F' : Type} (M : Matrix (F → Bool) (F' → Bool) R) :
    Web.tmul (0 : Matrix (E → Bool) (E' → Bool) R) M = 0 :=
  Matrix.ext fun _ _ => zero_mul _

private theorem self_d_zero (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι) : K.d i i = 0 :=
  Classical.byContradiction fun h => by have := K.d_deg i i h; omega

private theorem diag_sgn (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (negative : Bool) (h : (K.deg i).negOnePow = if negative then -1 else 1) :
    K.sgn i i = if negative then -𝟙 _ else 𝟙 _ := by
  cases negative <;> simp [Cx.sgn, h, Mat_.id_apply_self, Units.smul_def]

private theorem stackD_left (K L : Cx (FoamCat P k (Fin 3)))
    (i i' : K.X.ι) (j : L.X.ι) (a b : (K.X.X i).E)
    (g : ((K.X.X i').E → Bool) → (K.X.X i).E → Bool) (negative : Bool)
    (h : ∀ σ τ, (K.d i i').val σ τ =
      let M := (K.X.X i).web.saddleMat P a b σ (g τ)
      if negative then -M else M) (hz : L.d j j = 0)
    (σ : (K.X.X i).E ⊕ (L.X.X j).E → Bool)
    (τ : (K.X.X i').E ⊕ (L.X.X j).E → Bool) :
    ((stackComplex K L).d (i, j) (i', j)).val σ τ =
      let M := (stackWeb (K.X.X i).web (L.X.X j).web).saddleMat P (.inl a) (.inl b) σ
        (Sum.elim (g (τ ∘ Sum.inl)) (τ ∘ Sum.inr))
      if negative then -M else M := by
  have hs := congrFun (congrFun (stack_saddle_left (P := P)
    (K.X.X i).web (L.X.X j).web a b) σ) (Sum.elim (g (τ ∘ Sum.inl)) (τ ∘ Sum.inr))
  simp only [stackD_val, hz, FoamCat.zero_val, tmul_zero_right, add_zero,
    Mat_.id_apply_self, FoamCat.id_val, ← hs]
  cases negative <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, Web.tmul, h,
      neg_mul, mul_neg, Finset.sum_neg_distrib, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

private theorem stackD_right (K L : Cx (FoamCat P k (Fin 3)))
    (i : K.X.ι) (j j' : L.X.ι) (a b : (L.X.X j).E)
    (g : ((L.X.X j').E → Bool) → (L.X.X j).E → Bool) (negative : Bool)
    (h : ∀ σ τ, (L.d j j').val σ τ = (L.X.X j).web.saddleMat P a b σ (g τ))
    (hz : K.d i i = 0) (hs : K.sgn i i = if negative then -𝟙 _ else 𝟙 _)
    (σ : (K.X.X i).E ⊕ (L.X.X j).E → Bool)
    (τ : (K.X.X i).E ⊕ (L.X.X j').E → Bool) :
    ((stackComplex K L).d (i, j) (i, j')).val σ τ =
      let M := (stackWeb (K.X.X i).web (L.X.X j).web).saddleMat P (.inr a) (.inr b) σ
        (Sum.elim (τ ∘ Sum.inl) (g (τ ∘ Sum.inr)))
      if negative then -M else M := by
  have hc := congrFun (congrFun (stack_saddle_right (P := P)
    (K.X.X i).web (L.X.X j).web a b) σ) (Sum.elim (τ ∘ Sum.inl) (g (τ ∘ Sum.inr)))
  simp only [stackD_val, hz, hs, FoamCat.zero_val, tmul_zero_left, zero_add, ← hc]
  cases negative <;>
    simp only [Bool.false_eq_true, ↓reduceIte, FoamCat.id_val, FoamCat.neg_val,
      Matrix.mul_apply, Web.tmul, h, Matrix.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- A crossing differential of the actual strip, in its original arc labels. -/
def placedDifferentialEntry (negativeFirst after turned i j l m : Bool) :
    Matrix (StripArcs → Bool) (StripArcs → Bool) R :=
  let D := (saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))
  fun σ τ => (D.complex.d (stripVertex negativeFirst after turned i j)
    (stripVertex negativeFirst after turned l m)).val
      (σ ∘ cast (congrArg FoamCat.E (placed_vertex negativeFirst after turned i j)))
      (τ ∘ cast (congrArg FoamCat.E (placed_vertex negativeFirst after turned l m)))

private theorem sum_elim_comp {E F : Type} (τ : E ⊕ F → Bool) :
    Sum.elim (τ ∘ Sum.inl) (τ ∘ Sum.inr) = τ :=
  funext fun a => Sum.rec (fun _ => rfl) (fun _ => rfl) a

private abbrev flatLayer (after turned : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (Diagram.flat (if turned then front after else strip)).complex

private abbrev crossingLayer (site negative : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (crossing site negative).complex

local macro "firstBefore" p:ident k:ident s:ident u:ident n:term "," t:term "," j:term : tactic =>
  `(tactic| (
  let F := flatLayer (P := $p) (k := $k) false $t
  let K := crossingLayer (P := $p) (k := $k) false $n
  let L := crossingLayer (P := $p) (k := $k) true (!$n)
  have h :=
    stackD_left (stackComplex F K) L ((), false) ((), true) $j
      (Sum.inr (0 : Fin 3)) (Sum.inr (1 : Fin 3)) id false
      (fun σ τ => by
        simpa only [id_eq, sum_elim_comp, stackComplex_web] using
          stackD_right F K () false true (0 : Fin 3) (1 : Fin 3) id false (fun _ _ => rfl)
            (self_d_zero F ()) (diag_sgn F () false rfl) σ τ)
      (self_d_zero L $j) $s $u
  simp only [id_eq, sum_elim_comp, Bool.false_eq_true, ↓reduceIte] at h
  exact h))

local macro "firstAfter" p:ident k:ident s:ident u:ident n:term "," t:term "," j:term : tactic =>
  `(tactic| (
  let F := flatLayer (P := $p) (k := $k) true $t
  let K := crossingLayer (P := $p) (k := $k) false $n
  let L := crossingLayer (P := $p) (k := $k) true (!$n)
  have h :=
    stackD_left (stackComplex K L) F (false, $j) (true, $j) ()
      (Sum.inl (0 : Fin 3)) (Sum.inl (1 : Fin 3)) id false
      (fun σ τ => by
        simpa only [id_eq, sum_elim_comp, stackComplex_web] using
          stackD_left K L false true $j (0 : Fin 3) (1 : Fin 3) id false (fun _ _ => rfl)
            (self_d_zero L $j) σ τ)
      (self_d_zero F ()) $s $u
  simp only [id_eq, sum_elim_comp, Bool.false_eq_true, ↓reduceIte] at h
  exact h))

set_option maxHeartbeats 2000000 in
-- The crossing orders determine the dependent types of each vertex.
/-- The actual first crossing differential is the saddle on its strip arcs. -/
theorem placedDifferential_first (negativeFirst after turned j : Bool) :
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned false j true j =
      (placedWeb after turned false j).saddleMat P (crossingArcs after false 0)
        (crossingArcs after false 1) := by
  cases after <;> cases negativeFirst <;> cases turned <;> cases j <;>
    refine Matrix.ext fun σ τ => ?_
  · firstBefore P k σ τ false, false, false
  · firstBefore P k σ τ false, false, true
  · firstBefore P k σ τ false, true, false
  · firstBefore P k σ τ false, true, true
  · firstBefore P k σ τ true, false, false
  · firstBefore P k σ τ true, false, true
  · firstBefore P k σ τ true, true, false
  · firstBefore P k σ τ true, true, true
  · firstAfter P k σ τ false, false, false
  · firstAfter P k σ τ false, false, true
  · firstAfter P k σ τ false, true, false
  · firstAfter P k σ τ false, true, true
  · firstAfter P k σ τ true, false, false
  · firstAfter P k σ τ true, false, true
  · firstAfter P k σ τ true, true, false
  · firstAfter P k σ τ true, true, true

local macro "secondBefore" p:ident k:ident s:ident u:ident n:term "," t:term "," i:term ","
    neg:term : tactic => `(tactic| (
  let F := flatLayer (P := $p) (k := $k) false $t
  let K := crossingLayer (P := $p) (k := $k) false $n
  let L := crossingLayer (P := $p) (k := $k) true (!$n)
  have h :=
    stackD_right (stackComplex F K) L ((), $i) false true (0 : Fin 3) (2 : Fin 3) id $neg
      (fun _ _ => rfl) (self_d_zero _ _) (diag_sgn _ _ $neg (by
        first
        | rfl
        | change Int.negOnePow 1 = -1; decide
        | change Int.negOnePow (-1) = -1; decide)) $s $u
  simp only [id_eq, sum_elim_comp, Bool.false_eq_true, ↓reduceIte] at h
  exact h))

local macro "secondAfter" p:ident k:ident s:ident u:ident n:term "," t:term "," i:term ","
    neg:term : tactic => `(tactic| (
  let F := flatLayer (P := $p) (k := $k) true $t
  let K := crossingLayer (P := $p) (k := $k) false $n
  let L := crossingLayer (P := $p) (k := $k) true (!$n)
  have h :=
    stackD_left (stackComplex K L) F ($i, false) ($i, true) ()
      (Sum.inr (0 : Fin 3)) (Sum.inr (2 : Fin 3)) id $neg
      (fun σ τ => by
        simpa only [id_eq, sum_elim_comp, stackComplex_web] using
          stackD_right K L $i false true (0 : Fin 3) (2 : Fin 3) id $neg
            (fun _ _ => rfl) (self_d_zero _ _) (diag_sgn _ _ $neg (by
              first
              | rfl
              | change Int.negOnePow 1 = -1; decide
              | change Int.negOnePow (-1) = -1; decide)) σ τ)
      (self_d_zero _ _) $s $u
  simp only [id_eq, sum_elim_comp, Bool.false_eq_true, ↓reduceIte] at h
  exact h))

set_option maxHeartbeats 2000000 in
-- The Koszul sign is read inside the actual tensor complex.
/-- The actual second crossing carries the Koszul sign of the first crossing degree. -/
theorem placedDifferential_second (negativeFirst after turned i : Bool) :
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned i false i true =
      let M := (placedWeb after turned i false).saddleMat P (crossingArcs after true 0)
        (crossingArcs after true 2)
      if negativeFirst == i then -M else M := by
  cases after <;> cases negativeFirst <;> cases turned <;> cases i <;>
    refine Matrix.ext fun σ τ => ?_
  · secondBefore P k σ τ false, false, false, true
  · secondBefore P k σ τ false, false, true, false
  · secondBefore P k σ τ false, true, false, true
  · secondBefore P k σ τ false, true, true, false
  · secondBefore P k σ τ true, false, false, false
  · secondBefore P k σ τ true, false, true, true
  · secondBefore P k σ τ true, true, false, false
  · secondBefore P k σ τ true, true, true, true
  · secondAfter P k σ τ false, false, false, true
  · secondAfter P k σ τ false, false, true, false
  · secondAfter P k σ τ false, true, false, true
  · secondAfter P k σ τ false, true, true, false
  · secondAfter P k σ τ true, false, false, false
  · secondAfter P k σ τ true, false, true, true
  · secondAfter P k σ τ true, true, false, false
  · secondAfter P k σ τ true, true, true, true

end ExoticS4.Gl2.Tangle.MovieMove.MM15

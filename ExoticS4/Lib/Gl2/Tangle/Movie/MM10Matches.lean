/- The oriented resolutions in the isomorphisms of MM10 (ETW Lemma 4.16, l.2137–2142). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Through
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Word
public import ExoticS4.Lib.Gl2.Tangle.Movie.StateMap

/-!
# Oriented resolutions in the isomorphisms of MM10

Every isomorphism between words, exchanges and placed boxes used in MM10 matches the oriented
resolutions, with all coefficients equal to one. The oriented resolution of a crossing has degree
zero, so no sign appears.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM10
open CategoryTheory MovieTool Equiv ExoticS4.Movie.ExceptionalQuadruple ReferenceWord R3Input

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The oriented resolution of a two-strand crossing. -/
def pairIndex (positive : Bool) : (pairCrossing (P := P) (k := k) positive).complex.X.ι :=
  match positive with | true => true | false => false

/-- The oriented resolution of a three-strand crossing. -/
def localIndex (isFirst positive : Bool) :
    (localCrossing (P := P) (k := k) isFirst positive).complex.X.ι :=
  match isFirst, positive with
  | true, true | false, true => true
  | true, false | false, false => false

/-- The oriented resolution of a word. -/
def wordIndex : (w : List Signed) → (word (P := P) (k := k) w).complex.X.ι
  | [] => ()
  | x :: w => (crossingIndex x.1 x.2, wordIndex w)

theorem pair_degree (p : Bool) :
    (pairCrossing (P := P) (k := k) p).complex.deg (pairIndex p) = 0 := by
  cases p <;> rfl

theorem local_degree (a p : Bool) :
    (localCrossing (P := P) (k := k) a p).complex.deg (localIndex a p) = 0 := by
  cases a <;> cases p <;> rfl

theorem matches_stackIso {C : Type} (s : C → Bool) {D D' E E' : Diagram P k C}
    {e : D.complex ≅ D'.complex} {f : E.complex ≅ E'.complex} {i : D.complex.X.ι}
    {i' : D'.complex.X.ι} {j : E.complex.X.ι} {j' : E'.complex.X.ι} (he : Matches e i i')
    (hf : Matches f j j') : Matches (stackIso s e f) (i, j) (i', j') :=
  ((he.tensorIso hf).reglue _).reindex _

theorem matches_even (D E : Diagram P k (Fin 4)) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (eqToIso (congrArg Diagram.complex (placed_stack_even D E))) (i, j) (i, j) :=
  Matches.close (f := Placed.stackingBoundary) (g := Vertical.boundary even)
    (by ext c; fin_cases c <;> rfl) (.reglue (sumComm _ _) (D.tensor E)) (i, j)

theorem matches_pairs (D E : Diagram P k (Fin 4)) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (eqToIso (congrArg Diagram.complex (placed_stack D E))) (i, j) (i, j) :=
  Matches.close (f := Placed.stackingBoundary) (g := Vertical.boundary (Sum.elim even even ∘ pairs))
    (by ext c; fin_cases c <;> rfl) (.reglue (sumComm _ _) (D.tensor E)) (i, j)

theorem matches_local (D E : Diagram P k (Fin 3)) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (eqToIso (congrArg Diagram.complex (local_stack D E))) (i, j) (i, j) :=
  Matches.close (f := ReidemeisterThree.stackingBoundary) (g := Vertical.boundary localTop)
    (by ext c; fin_cases c <;> rfl) (.reglue (sumComm _ _) (D.tensor E)) (i, j)

theorem matches_leftCrossing (p : Bool) : Matches (leftCrossing (P := P) (k := k) p)
    (crossingIndex 0 p) (pairIndex p, ()) := by
  cases p <;> exact Matches.recut _ _

theorem matches_rightCrossing (p : Bool) : Matches (rightCrossing (P := P) (k := k) p)
    (crossingIndex 2 p) ((), pairIndex p) := by
  cases p <;> exact Matches.recut _ _

/-- A pair of resolutions of two diagrams side by side. -/
abbrev tensorIndex {C C' : Type} {D : Diagram P k C} {E : Diagram P k C'} (i : D.complex.X.ι)
    (j : E.complex.X.ι) : (D.tensor E).complex.X.ι := (i, j)

/-- The resolution of a web. -/
abbrev flatIndex {C : Type} (X : FoamCat P k C) : (Diagram.flat X).complex.X.ι := ()

theorem matches_reindex {C C' : Type} (s : C → Bool) (e : C' ≃ C) (D E : Diagram P k C)
    (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (Vertical.reindexRecut s e D E).iso (i, j) (i, j) :=
  Matches.recut (Vertical.reindexRecut s e D E) (i, j)

variable [Nontrivial R]

theorem matches_exchangeIso (p q : Bool) : Matches (exchangeIso (P := P) (k := k) p q)
    (crossingIndex 0 p, crossingIndex 2 q) (crossingIndex 2 q, crossingIndex 0 p) := by
  let w : FoamCat P k (Fin 2) := Vertical.strands
  have h₁ := matches_pairs (P := P) (k := k) (Placed.crossing 0 p) (Placed.crossing 2 q)
    (crossingIndex 0 p) (crossingIndex 2 q)
  have h₂ := matches_stackIso (Sum.elim even even ∘ pairs)
    (matches_leftCrossing (P := P) (k := k) p) (matches_rightCrossing q)
  have h₃ := matches_reindex (Sum.elim even even) pairs ((pairCrossing p).tensor (.flat w))
    (Diagram.tensor (.flat w) (pairCrossing q)) (tensorIndex (pairIndex p) (flatIndex w))
    (tensorIndex (flatIndex w) (pairIndex q))
  have h₄ := (Matches.distant even even (pairCrossing (P := P) (k := k) p) (pairCrossing q)
    (pairIndex p) (pairIndex q) (pair_degree q)).reindex pairs.toEmbedding
  have h₅ := matches_reindex (Sum.elim even even) pairs (Diagram.tensor (.flat w) (pairCrossing q))
    ((pairCrossing p).tensor (.flat w)) (tensorIndex (flatIndex w) (pairIndex q))
    (tensorIndex (pairIndex p) (flatIndex w))
  have h₆ := matches_stackIso (Sum.elim even even ∘ pairs)
    (matches_rightCrossing (P := P) (k := k) q) (matches_leftCrossing p)
  have h₇ := matches_pairs (P := P) (k := k) (Placed.crossing 2 q) (Placed.crossing 0 p)
    (crossingIndex 2 q) (crossingIndex 0 p)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.symm.trans (h₆.symm.trans h₇.symm)))))

omit [Nontrivial R] in
theorem matches_smoothing {σ τ : Perm (Fin 4)} (h : σ = τ) {a b : Fin 4} (hab : a ≠ b)
    (i : Bool) (e : (Diagram.positive (Placed.smoothing (P := P) (k := k) σ) a b hab).complex =
      (Diagram.positive (Placed.smoothing τ) a b hab).complex) : Matches (eqToIso e) i i := by
  subst h
  exact Matches.refl _ _

theorem matches_positiveSwap {l r : Fin 4} (h : l ≠ r) :
    Matches (positiveSwap (P := P) (k := k) h) true true :=
  (Matches.recut (FoamCat.saddleSwap ((Placed.smoothing (P := P) (k := k) (swap l r)).shiftBy (-1))
    (a := l) (b := r) h (-1)) true).trans (matches_smoothing (swap_comm l r) h.symm true _)

omit [Nontrivial R] in
theorem matches_negativeSwap {l r : Fin 4} (h : l ≠ r) :
    Matches (negativeSwap (P := P) (k := k) h) false false :=
  Matches.recut (FoamCat.saddleSwap (Placed.smoothing (P := P) (k := k) 1) (a := l) (b := r) h 0)
    false

omit [Nontrivial R] in
theorem matches_negativeLayer (turn : Bool) {l r : Fin 4} {a b : Fin 3} (hlr : l ≠ r) (hab : a ≠ b)
    (hl : diskCuts turn l = .inl a) (hr : diskCuts turn r = .inl b) :
    Matches (negativeLayer (P := P) (k := k) turn hlr hab hl hr) false (false, ()) :=
  Matches.recut ((diskBeside turn 1 1 0 (one_compatible turn)).crossingLeft (a := l) (b := r)
    (c := a) (d := b) hl hr hlr hab 0) false

omit [Nontrivial R] in
theorem matches_positiveLayer (turn : Bool) {l r : Fin 4} {a b : Fin 3} (hlr : l ≠ r) (hab : a ≠ b)
    (hl : diskCuts turn l = .inl a) (hr : diskCuts turn r = .inl b) :
    Matches (positiveLayer (P := P) (k := k) turn hlr hab hl hr) true (true, ()) :=
  Matches.recut ((diskBeside turn (swap l r) (swap a b) (-1)
    (swap_compatible turn hl hr)).crossingLeft (a := l) (b := r) (c := a) (d := b) hl hr hlr hab
      (-1)) true

theorem matches_layer (turn a p : Bool) : Matches (layer (P := P) (k := k) turn a p)
    (crossingIndex (diskSite turn a) p) (localIndex a p, ()) :=
  match turn, a, p with
  | false, true, false => matches_negativeLayer ..
  | false, true, true => matches_positiveLayer ..
  | false, false, false => (matches_negativeSwap _).trans (matches_negativeLayer ..)
  | false, false, true => (matches_positiveSwap _).trans (matches_positiveLayer ..)
  | true, true, false => (matches_negativeSwap _).trans (matches_negativeLayer ..)
  | true, true, true => (matches_positiveSwap _).trans (matches_positiveLayer ..)
  | true, false, false => matches_negativeLayer ..
  | true, false, true => matches_positiveLayer ..

omit [Nontrivial R] in
theorem matches_placeIso (turn : Bool) {D E : Diagram P k (Fin 3)} {e : D.complex ≅ E.complex}
    {i : D.complex.X.ι} {j : E.complex.X.ι} (h : Matches e i j) :
    Matches (placeIso turn e) (i, ()) (j, ()) :=
  (h.tensorIso (Matches.refl (Diagram.flat Vertical.strands).complex (flatIndex _))).reindex _

omit [Nontrivial R] in
theorem matches_stack_cast {s t : Fin 4 → Bool} (h : s = t) (D E : Diagram P k (Fin 4))
    (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (eqToIso (congrArg (fun s => (Vertical.stack s D E).complex) h)) (i, j) (i, j) := by
  subst h
  exact Matches.refl _ _

omit [Nontrivial R] in
private theorem eqToIso_trans_symm {K L M : Cx (FoamCat P k (Fin 4))} (p : K = L) (q : M = L) :
    eqToIso p ≪≫ (eqToIso q).symm = eqToIso (p.trans q.symm) := by
  subst p
  subst q
  exact Iso.trans_refl _

theorem matches_placeComposite (turn : Bool) (D E : Diagram P k (Fin 3)) (i : D.complex.X.ι)
    (j : E.complex.X.ι) :
    Matches (placeComposite turn D E) ((i, j), ()) ((i, ()), (j, ())) := by
  let w : FoamCat P k Unit := Vertical.strands
  let t : Unit → Bool := fun _ => turn
  have h₁ := ((Matches.refl (Vertical.stack (boxTop turn) D E).complex (i, j)).tensorIso
    (Matches.recut (Vertical.unitAbove t (.flat w)) (flatIndex w))).trans
      (Matches.interchange (boxTop turn) t D (.flat w) E (.flat w) i (flatIndex w) j (flatIndex w)
        rfl).symm
  have h₂ := matches_reindex (Sum.elim (boxTop turn) t) (diskCuts turn) (D.tensor (.flat w))
    (E.tensor (.flat w)) (tensorIndex i (flatIndex w)) (tensorIndex j (flatIndex w))
  have h₃ := (matches_stack_cast (even_disk turn) (place turn D) (place turn E)
    (tensorIndex i (flatIndex w)) (tensorIndex j (flatIndex w))).trans
      (matches_even (place turn D) (place turn E) (tensorIndex i (flatIndex w))
        (tensorIndex j (flatIndex w))).symm
  rw [eqToIso_trans_symm] at h₃
  exact (h₁.reindex (diskCuts turn).toEmbedding).trans (h₂.symm.trans h₃)

theorem matches_placeUpright (D E : Diagram P k (Fin 3)) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (placeUpright D E) ((i, j), ()) ((i, ()), (j, ())) :=
  (matches_placeIso false (matches_local D E i j)).trans (matches_placeComposite false D E i j)

theorem matches_placeTurned (D E : Diagram P k (Fin 3)) (i : D.complex.X.ι) (j : E.complex.X.ι)
    (h : D.complex.deg i = 0) :
    Matches (placeTurned D E) ((i, j), ()) ((j, ()), (i, ())) :=
  (matches_placeIso true ((matches_local D E i j).trans (Matches.turn localTop D E i j h))).trans
    (matches_placeComposite true E D j i)

omit [Nontrivial R] in
theorem matches_assoc (D E F : Diagram P k (Fin 4)) (i : D.complex.X.ι) (j : E.complex.X.ι)
    (l : F.complex.X.ι) : Matches (Vertical.assoc even D E F).iso ((i, j), l) (i, (j, l)) :=
  Matches.recut (Vertical.assoc even D E F) ((i, j), l)

theorem matches_wordAppend : (v w : List Signed) →
    Matches (wordAppend (P := P) (k := k) v w) (wordIndex (v ++ w)) (wordIndex v, wordIndex w)
  | [], w => Matches.recut (Vertical.unitAbove even (word w)) (wordIndex w)
  | x :: v, w => (matches_stackIso even (Matches.refl _ (crossingIndex x.1 x.2))
      (matches_wordAppend v w)).trans
    (matches_assoc (Placed.crossing x.1 x.2) (word v) (word w) (crossingIndex x.1 x.2)
      (wordIndex v) (wordIndex w)).symm

omit [Nontrivial R] in
theorem matches_wordSingle (x : Signed) :
    Matches (wordSingle (P := P) (k := k) x) (wordIndex [x]) (crossingIndex x.1 x.2) :=
  (Matches.recut (Vertical.unitBelow even (Placed.crossing x.1 x.2)) (crossingIndex x.1 x.2)).symm

theorem matches_placedStackIso {D D' E E' : Diagram P k (Fin 4)} {e : D.complex ≅ D'.complex}
    {f : E.complex ≅ E'.complex} {i : D.complex.X.ι} {i' : D'.complex.X.ι} {j : E.complex.X.ι}
    {j' : E'.complex.X.ι} (he : Matches e i i') (hf : Matches f j j') :
    Matches (placedStackIso e f) (i, j) (i', j') :=
  (matches_even D E i j).trans ((matches_stackIso even he hf).trans (matches_even D' E' i' j').symm)

omit [Nontrivial R] in
theorem matches_even_symm (D E : Diagram P k (Fin 4)) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    Matches (eqToIso (congrArg Diagram.complex (placed_stack_even D E).symm)) (i, j) (i, j) :=
  Matches.close (f := Vertical.boundary even) (g := Placed.stackingBoundary)
    (by ext c; fin_cases c <;> rfl) (.reglue (sumComm _ _) (D.tensor E)) (i, j)

omit [Nontrivial R] in
private theorem matches_nested {f g : Fin 4 ↪ Fin 4 ⊕ Fin 4} (h : f = g)
    (A B D : Diagram P k (Fin 4)) (i : A.complex.X.ι) (j : B.complex.X.ι) (l : D.complex.X.ι)
    (e : (Diagram.close f (.reglue (sumComm _ _)
        ((Diagram.close f (.reglue (sumComm _ _) (A.tensor B))).tensor D))).complex =
      (Diagram.close g (.reglue (sumComm _ _)
        ((Diagram.close g (.reglue (sumComm _ _) (A.tensor B))).tensor D))).complex) :
    Matches (eqToIso e) ((i, j), l) ((i, j), l) := by
  subst h
  exact Matches.refl _ _

theorem matches_wordTriple (x y z : Signed) : Matches (wordTriple (P := P) (k := k) x y z)
    (wordIndex [x, y, z])
    ((crossingIndex x.1 x.2, crossingIndex y.1 y.2), crossingIndex z.1 z.2) :=
  (matches_stackIso even (Matches.refl _ (crossingIndex x.1 x.2)) (matches_stackIso even
    (Matches.refl _ (crossingIndex y.1 y.2)) (matches_wordSingle z))).trans <|
  (matches_assoc (Placed.crossing x.1 x.2) (Placed.crossing y.1 y.2) (Placed.crossing z.1 z.2)
    (crossingIndex x.1 x.2) (crossingIndex y.1 y.2) (crossingIndex z.1 z.2)).symm.trans <|
  matches_nested (f := Vertical.boundary even) (g := Placed.stackingBoundary)
    (by ext c; fin_cases c <;> rfl) _ _ _ _ _ _ _

theorem matches_exchangeWord (p q : Bool) : Matches (exchangeWord (P := P) (k := k) p q)
    (wordIndex [(0, p), (2, q)]) (wordIndex [(2, q), (0, p)]) :=
  (matches_stackIso even (Matches.refl _ (crossingIndex 0 p)) (matches_wordSingle (2, q))).trans <|
  (matches_even_symm (Placed.crossing 0 p) (Placed.crossing 2 q) (crossingIndex 0 p)
    (crossingIndex 2 q)).trans <| (matches_exchangeIso p q).trans <|
  (matches_even (Placed.crossing 2 q) (Placed.crossing 0 p) (crossingIndex 2 q)
    (crossingIndex 0 p)).trans
  (matches_stackIso even (Matches.refl _ (crossingIndex 2 q)) (matches_wordSingle (0, p))).symm

theorem matches_uprightBox (a b c p q r : Bool) :
    Matches (uprightBox (P := P) (k := k) a b c p q r)
      (wordIndex [letter false a p, letter false b q, letter false c r])
      (((localIndex a p, localIndex b q), localIndex c r), ()) := by
  have h₁ := matches_placeUpright (P := P) (k := k) (localCrossing a p) (localCrossing b q)
    (localIndex a p) (localIndex b q)
  have h₂ := matches_placeUpright (P := P) (k := k)
    (ReidemeisterThree.stack (localCrossing a p) (localCrossing b q)) (localCrossing c r)
    (localIndex a p, localIndex b q) (localIndex c r)
  exact (matches_wordTriple _ _ _).trans ((matches_placedStackIso ((matches_placedStackIso
    (matches_layer false a p) (matches_layer false b q)).trans h₁.symm)
      (matches_layer false c r)).trans h₂.symm)

theorem matches_turnedBox (a b c p q r : Bool) :
    Matches (turnedBox (P := P) (k := k) a b c p q r)
      (wordIndex [letter true c r, letter true b q, letter true a p])
      (((localIndex a p, localIndex b q), localIndex c r), ()) := by
  have h₁ := matches_placeTurned (P := P) (k := k) (localCrossing a p) (localCrossing b q)
    (localIndex a p) (localIndex b q) (local_degree a p)
  have hd : (ReidemeisterThree.stack (localCrossing (P := P) (k := k) a p)
      (localCrossing b q)).complex.deg (localIndex a p, localIndex b q) = 0 :=
    (congrArg₂ (· + ·) (local_degree a p) (local_degree b q)).trans (add_zero 0)
  have h₂ := matches_placeTurned (P := P) (k := k)
    (ReidemeisterThree.stack (localCrossing a p) (localCrossing b q)) (localCrossing c r)
    (localIndex a p, localIndex b q) (localIndex c r) hd
  have h₃ := matches_even_symm (P := P) (k := k) (place true (localCrossing b q))
    (place true (localCrossing a p)) (tensorIndex (localIndex b q) (flatIndex _))
    (tensorIndex (localIndex a p) (flatIndex _))
  have h₄ := matches_even_symm (P := P) (k := k) (place true (localCrossing c r))
    (Vertical.stack even (place true (localCrossing b q)) (place true (localCrossing a p)))
    (tensorIndex (localIndex c r) (flatIndex _))
    (tensorIndex (localIndex b q) (flatIndex _), tensorIndex (localIndex a p) (flatIndex _))
  exact (matches_stackIso even (matches_layer true c r) (matches_stackIso even
    (matches_layer true b q) ((matches_wordSingle (letter true a p)).trans
      (matches_layer true a p)))).trans (h₄.trans ((matches_placedStackIso (Matches.refl _ _)
        (h₃.trans h₁.symm)).trans h₂.symm))

omit [Nontrivial R] in
theorem leftOriented_eq (p q r : Bool) : leftOriented (P := P) (k := k) p q r =
    ((localIndex true p, localIndex false q), localIndex true r) := by
  cases p <;> cases q <;> cases r <;> rfl

omit [Nontrivial R] in
theorem rightOriented_eq (p q r : Bool) : rightOriented (P := P) (k := k) p q r =
    ((localIndex false r, localIndex true q), localIndex false p) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem matches_leftBox (turn p q r : Bool) : Matches (leftBox (P := P) (k := k) turn p q r)
    (wordIndex (placedWord turn true (p, q, r))) (leftOriented p q r, ()) := by
  rw [leftOriented_eq]
  cases turn
  · exact matches_uprightBox true false true p q r
  · exact matches_turnedBox true false true p q r

theorem matches_rightBox (turn p q r : Bool) : Matches (rightBox (P := P) (k := k) turn p q r)
    (wordIndex (placedWord turn false (p, q, r))) (rightOriented p q r, ()) := by
  rw [rightOriented_eq]
  cases turn
  · exact matches_uprightBox false true false r q p
  · exact matches_turnedBox false true false r q p

end ExoticS4.Gl2.Tangle.Movie.MM10

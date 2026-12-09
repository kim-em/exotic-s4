/- The RIII moves at three neighbouring crossings of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordMatch

/-!
# RIII moves at three neighbouring crossings

In an RIII move of the sweep (MWW (3.1)) the moving strand passes an internal crossing. The two
external crossings and the internal one lie beside the other strands. The front and back maps are
those of a placed signed word, between changes of cuts with the same entries in both diagrams.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree Movie.MM6 Movie.MM10
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C S : Type} [Fintype S] [DecidableEq S]

theorem boundary_localTop : boundary localTop = stackingBoundary := by
  ext c
  fin_cases c <;> rfl

/-- Two stacks of three diagrams which keep the same outgoing ends. -/
def stacksIso {f g : Fin 3 ↪ Fin 3 ⊕ Fin 3} (h : f = g) (A₁ A₂ A₃ : Diagram P k (Fin 3)) :
    (Diagram.compose (sumComm _ _) f (.compose (sumComm _ _) f A₁ A₂) A₃).complex ≅
      (Diagram.compose (sumComm _ _) g (.compose (sumComm _ _) g A₁ A₂) A₃).complex :=
  eqToIso (by rw [h])

/-- Changing the outgoing ends to equal ones has the same entries at matched resolutions. -/
theorem stacksIso_sameEntries {f g : Fin 3 ↪ Fin 3 ⊕ Fin 3} (h : f = g)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k (Fin 3)} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') :
    SameEntries (((((((a₁.tensor a₂).reglue (sumComm _ _)).close f).tensor a₃).reglue
        (sumComm _ _)).close f))
      (((((((a₁.tensor a₂).reglue (sumComm _ _)).close g).tensor a₃).reglue
        (sumComm _ _)).close g))
      (stacksIso h A₁ A₂ A₃).hom.f (stacksIso h A₁' A₂' A₃').hom.f := by
  subst h
  exact SameEntries.id _

/-- A crossing of two neighbouring strands among three, beside the other strands. -/
def threeSite (e : C ≃ Fin 3 ⊕ S) (w p : Bool) : Diagram P k C := beside e (braidCrossing w p)

/-- Three neighbouring crossings beside parallel strands. -/
def siteWord (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (w p q r : Bool) : Diagram P k C :=
  Vertical.stack (Sum.elim localTop t ∘ e) (Vertical.stack (Sum.elim localTop t ∘ e)
    (threeSite e w p) (threeSite e (!w) q)) (threeSite e w r)

/-- The exterior of a signed word beside parallel strands. -/
def siteContext (e : C ≃ Fin 3 ⊕ S) : DiagramContext P k (Fin 3) C :=
  .close e.toEmbedding (.left .hole strandsDiagram)

/-- Three diagrams beside parallel strands form a placed stack. -/
def placedStack (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (A₁ A₂ A₃ : Diagram P k (Fin 3)) :
    (Vertical.stack (Sum.elim localTop t ∘ e) (Vertical.stack (Sum.elim localTop t ∘ e)
      (beside e A₁) (beside e A₂)) (beside e A₃)).complex ≅
      ((siteContext e).plug (ReidemeisterThree.stack (ReidemeisterThree.stack A₁ A₂) A₃)).complex :=
  besideStackThree e localTop t A₁ A₂ A₃ ≪≫ (siteContext e).mapIso
    (X := Vertical.stack localTop (Vertical.stack localTop A₁ A₂) A₃)
    (Y := ReidemeisterThree.stack (ReidemeisterThree.stack A₁ A₂) A₃)
    (stacksIso boundary_localTop A₁ A₂ A₃)

/-- Before the move, three neighbouring crossings form a placed signed word. -/
def sourceIso (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (p q r : Bool) :
    (siteWord (P := P) (k := k) e t false p q r).complex ≅
      ((siteContext e).plug (signedWord false p q r)).complex :=
  placedStack e t (braidCrossing false p) (braidCrossing true q) (braidCrossing false r)

/-- After the move, three neighbouring crossings form a placed signed word. -/
def targetIso (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (p q r : Bool) :
    (siteWord (P := P) (k := k) e t true p q r).complex ≅
      ((siteContext e).plug (signedWord true p q r)).complex :=
  placedStack e t (braidCrossing true p) (braidCrossing false q) (braidCrossing true r)

/-- The exterior of the front and back words is the same. -/
def siteContextMatch (e : C ≃ Fin 3 ⊕ S) :
    (siteContext (P := P) (k := k) e).Match (siteContext e) :=
  .close e.toEmbedding (.left .hole (.refl strandsDiagram))

/-- The front and back crossings before the move. -/
def siteSourceMatch (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    (siteWord (P := P) (k := k) e t false true true r).Match (siteWord e t false false false r) :=
  stackMatch _ (stackMatch _ (besideMatch e (crossingChange false true))
    (besideMatch e (crossingChange true true))) (besideMatch e (.refl _))

/-- The front and back crossings after the move. -/
def siteTargetMatch (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    (siteWord (P := P) (k := k) e t true r true true).Match (siteWord e t true r false false) :=
  stackMatch _ (stackMatch _ (besideMatch e (.refl _)) (besideMatch e (crossingChange false true)))
    (besideMatch e (crossingChange true true))

/-- Before the move, the change of cuts to the placed word has the same entries in the front and
back diagrams. -/
theorem sourceIso_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries (siteSourceMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (sourceIso e t true true r).hom.f (sourceIso e t false false r).hom.f := by
  rw [← sourceMatch_eq]
  have h₁ := besideStackThree_sameEntries e localTop t
    (crossingChange (P := P) (k := k) false true) (crossingChange true true)
    (.refl (braidCrossing false r)) (crossingChange_sameParity _ _) (.refl _)
  have h₂ := stacksIso_sameEntries boundary_localTop
    (crossingChange (P := P) (k := k) false true) (crossingChange true true)
    (.refl (braidCrossing false r))
  exact h₁.comp (h₂.map (siteContextMatch e))

/-- After the move, the change of cuts to the placed word has the same entries in the front and
back diagrams. -/
theorem targetIso_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries (siteTargetMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (targetIso e t r true true).hom.f (targetIso e t r false false).hom.f := by
  rw [← targetMatch_eq]
  have h₁ := besideStackThree_sameEntries e localTop t
    (.refl (braidCrossing (P := P) (k := k) true r)) (crossingChange false true)
    (crossingChange true true) (crossingChange_sameParity _ _) (crossingChange_sameParity _ _)
  have h₂ := stacksIso_sameEntries boundary_localTop
    (.refl (braidCrossing (P := P) (k := k) true r)) (crossingChange false true)
    (crossingChange true true)
  exact h₁.comp (h₂.map (siteContextMatch e))

/-- The front RIII map at three neighbouring crossings. -/
def frontMove (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex) :
    (siteWord (P := P) (k := k) e t false true true r).complex ⟶
      (siteWord e t true r true true).complex :=
  (sourceIso e t true true r).hom ≫ (siteContext e).map F ≫ (targetIso e t r true true).inv

/-- The back RIII map at three neighbouring crossings. -/
def backMove (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) :
    (siteWord (P := P) (k := k) e t false false false r).complex ⟶
      (siteWord e t true r false false).complex :=
  (sourceIso e t false false r).hom ≫ (siteContext e).map G ≫ (targetIso e t r false false).inv

/-- In the resolutions of the front diagram, the back RIII map at three neighbouring crossings is
the back map of the placed word between the changes of cuts of the front diagram. -/
theorem pullback_backMove (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) :
    (siteSourceMatch e t r).pullback (siteTargetMatch e t r) (backMove e t r G).f =
      FoamCat.forgetDegree.mapMat_.map (sourceIso e t true true r).hom.f ≫
        placedBack (siteContextMatch e) G ≫
          FoamCat.forgetDegree.mapMat_.map (targetIso e t r true true).inv.f := by
  have h₁ := sourceIso_sameEntries (P := P) (k := k) e t r
  have h₂ := (targetIso_sameEntries (P := P) (k := k) e t r).inv
  have c₂ := Diagram.Match.pullback_comp
    ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
    ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
    (siteTargetMatch e t r) ((siteContext e).map G).f (targetIso e t r false false).inv.f
  have c₁ := Diagram.Match.pullback_comp (siteSourceMatch e t r)
    ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
    (siteTargetMatch e t r) (sourceIso e t false false r).hom.f
    (((siteContext e).map G).f ≫ (targetIso e t r false false).inv.f)
  exact c₁.symm.trans (congrArg₂ (· ≫ ·) h₁ (c₂.symm.trans (congrArg (_ ≫ ·) h₂)))

end ExoticS4.Gl2.Tangle.SweepAround

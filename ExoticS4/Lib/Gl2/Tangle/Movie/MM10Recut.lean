/- Unified MM10 R3 step events, recut isomorphisms, and endpoint identifications. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10MixedCuts
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10TripleRecut

/-!
# MM10 recut chain isomorphisms and step events (`MM10Recut`)

Packages all eight R3 steps (`side : Bool`, `step : Fin 4`) uniformly, constructs explicit
finite recut chain isomorphisms connecting every step's incoming and outgoing 6-crossing
disk cuts with the measured stills `stillDiagram side stage`, identifies the common initial
and terminal endpoints between `side = false` and `side = true`, and proves that every
recut isomorphism and every R3 step equivalence evaluates to `+1` on the alternating
boundary line `ThroughTest` in both time directions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open CategoryTheory ReidemeisterThree MovieTool.R3Input MovieTool.R3Placement
open ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### `ThroughTest` composition helpers -/

/-- Entry evaluation for the inverse of a chain isomorphism. -/
theorem ThroughTest.entry_iso_symm {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (Φ : D.complex ≅ E.complex)
    (h : u.entry v Φ.hom.f = 1 ∧ v.entry u Φ.inv.f = 1) :
    v.entry u Φ.symm.hom.f = 1 ∧ u.entry v Φ.symm.inv.f = 1 :=
  ⟨h.2, h.1⟩

/-- Entry evaluation for the composite of two chain isomorphisms. -/
theorem ThroughTest.entry_iso_trans {D E F : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (w : ThroughTest F)
    (Φ : D.complex ≅ E.complex) (Ψ : E.complex ≅ F.complex)
    (h1 : u.entry v Φ.hom.f = 1 ∧ v.entry u Φ.inv.f = 1)
    (h2 : v.entry w Ψ.hom.f = 1 ∧ w.entry v Ψ.inv.f = 1) :
    u.entry w (Φ ≪≫ Ψ).hom.f = 1 ∧ w.entry u (Φ ≪≫ Ψ).inv.f = 1 :=
  ⟨by rw [Iso.trans_hom, Cx.comp_f, u.entry_comp v w, h1.1, h2.1, mul_one],
   by rw [Iso.trans_inv, Cx.comp_f, w.entry_comp v u, h2.2, h1.2, mul_one]⟩

/-- Entry evaluation for the identity chain isomorphism. -/
theorem ThroughTest.entry_iso_refl {D : Diagram P k (Fin 4)} (u : ThroughTest D) :
    u.entry u (Iso.refl D.complex).hom.f = 1 ∧ u.entry u (Iso.refl D.complex).inv.f = 1 :=
  ⟨u.entry_id, u.entry_id⟩

/-- Entry evaluation under stacking a fixed diagram above an isomorphism. -/
theorem ThroughTest.entry_stackLeft_iso {L D E : Diagram P k (Fin 4)}
    (uL : ThroughTest L) (uD : ThroughTest D) (uE : ThroughTest E)
    (Φ : D.complex ≅ E.complex)
    (h : uD.entry uE Φ.hom.f = 1 ∧ uE.entry uD Φ.inv.f = 1) :
    (uL.stack uD).entry (uL.stack uE) ((stackLeftContext L).mapIso Φ).hom.f = 1 ∧
      (uL.stack uE).entry (uL.stack uD) ((stackLeftContext L).mapIso Φ).inv.f = 1 :=
  ⟨(uL.entry_stackLeft uD uE Φ.hom).trans h.1, (uL.entry_stackLeft uE uD Φ.inv).trans h.2⟩

/-- Entry evaluation under stacking a fixed diagram below an isomorphism. -/
theorem ThroughTest.entry_stackRight_iso {D E L : Diagram P k (Fin 4)}
    (uD : ThroughTest D) (uE : ThroughTest E) (uL : ThroughTest L)
    (Φ : D.complex ≅ E.complex)
    (h : uD.entry uE Φ.hom.f = 1 ∧ uE.entry uD Φ.inv.f = 1) :
    (uD.stack uL).entry (uE.stack uL) ((stackRightContext L).mapIso Φ).hom.f = 1 ∧
      (uE.stack uL).entry (uD.stack uL) ((stackRightContext L).mapIso Φ).inv.f = 1 :=
  ⟨(uD.entry_stackRight uE uL Φ.hom).trans h.1, (uE.entry_stackRight uD uL Φ.inv).trans h.2⟩

/-! ### Reusable 6-layer reassociation and exchange combinators -/

/-- Left-associated six-layer four-strand stack (matching `Placed.sixLayers`). -/
abbrev sixStack (L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)) : Diagram P k (Fin 4) :=
  Placed.stack (Placed.stack (Placed.stack (Placed.stack
    (Placed.stack L0 L1) L2) L3) L4) L5

/-- Left-associated six-layer `ThroughTest` (matching `stillTest`). -/
abbrev sixTest {L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)}
    (u0 : ThroughTest L0) (u1 : ThroughTest L1) (u2 : ThroughTest L2)
    (u3 : ThroughTest L3) (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    ThroughTest (sixStack L0 L1 L2 L3 L4 L5) :=
  ((((u0.stack u1).stack u2).stack u3).stack u4).stack u5

/-- Reassociate `(((X ⋆ A) ⋆ B) ⋆ C)` into `(X ⋆ ((A ⋆ B) ⋆ C))`. -/
def pushLeft3Iso (X A B C : Diagram P k (Fin 4)) :
    (Placed.stack (Placed.stack (Placed.stack X A) B) C).complex ≅
      (Placed.stack X (Placed.stack (Placed.stack A B) C)).complex :=
  (stackRightContext C).mapIso (stackAssoc X A B).iso ≪≫
    (stackAssoc X (Placed.stack A B) C).iso

theorem pushLeft3Iso_entry {X A B C : Diagram P k (Fin 4)}
    (uX : ThroughTest X) (uA : ThroughTest A) (uB : ThroughTest B) (uC : ThroughTest C) :
    (((uX.stack uA).stack uB).stack uC).entry (uX.stack ((uA.stack uB).stack uC))
        (pushLeft3Iso X A B C).hom.f = 1 ∧
      (uX.stack ((uA.stack uB).stack uC)).entry (((uX.stack uA).stack uB).stack uC)
        (pushLeft3Iso X A B C).inv.f = 1 :=
  ThroughTest.entry_iso_trans _ _ _ _ _
    (ThroughTest.entry_stackRight_iso _ _ uC _ (stackAssoc_entry uX uA uB))
    (stackAssoc_entry uX (uA.stack uB) uC)

/-- Swap the last two crossings `(0, p)` and `(2, q)` below an arbitrary upper diagram `X`. -/
def swapTailIso (X : Diagram P k (Fin 4)) (p q : Bool) :
    (Placed.stack (Placed.stack X (Placed.crossing 0 p)) (Placed.crossing 2 q)).complex ≅
      (Placed.stack (Placed.stack X (Placed.crossing 2 q)) (Placed.crossing 0 p)).complex :=
  (stackAssoc X (Placed.crossing 0 p) (Placed.crossing 2 q)).iso ≪≫
    (stackLeftContext X).mapIso (stackExchangeIso p q) ≪≫
    (stackAssoc X (Placed.crossing 2 q) (Placed.crossing 0 p)).iso.symm

theorem swapTailIso_entry {X : Diagram P k (Fin 4)} (uX : ThroughTest X) (p q : Bool) :
    ((uX.stack (crossingTest 0 p)).stack (crossingTest 2 q)).entry
        ((uX.stack (crossingTest 2 q)).stack (crossingTest 0 p))
        (swapTailIso X p q).hom.f = 1 ∧
      ((uX.stack (crossingTest 2 q)).stack (crossingTest 0 p)).entry
        ((uX.stack (crossingTest 0 p)).stack (crossingTest 2 q))
        (swapTailIso X p q).inv.f = 1 :=
  ThroughTest.entry_iso_trans _ _ _ _ _
    (stackAssoc_entry uX (crossingTest 0 p) (crossingTest 2 q))
    (ThroughTest.entry_iso_trans _ _ _ _ _
      (ThroughTest.entry_stackLeft_iso uX _ _ _ (stackExchangeIso_entry p q))
      (ThroughTest.entry_iso_symm _ _ _
        (stackAssoc_entry uX (crossingTest 2 q) (crossingTest 0 p))))

/-- Reassociate a 6-layer stack for `offset = 1`: `(((L0 ⋆ ((L1 ⋆ L2) ⋆ L3)) ⋆ L4) ⋆ L5)`. -/
def reassocOffset1 (L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)) :
    (sixStack L0 L1 L2 L3 L4 L5).complex ≅
      (Placed.stack (Placed.stack (Placed.stack L0
        (Placed.stack (Placed.stack L1 L2) L3)) L4) L5).complex :=
  (stackRightContext L5).mapIso ((stackRightContext L4).mapIso (pushLeft3Iso L0 L1 L2 L3))

theorem reassocOffset1_entry {L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)}
    (u0 : ThroughTest L0) (u1 : ThroughTest L1) (u2 : ThroughTest L2)
    (u3 : ThroughTest L3) (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    (sixTest u0 u1 u2 u3 u4 u5).entry
        (((u0.stack ((u1.stack u2).stack u3)).stack u4).stack u5)
        (reassocOffset1 L0 L1 L2 L3 L4 L5).hom.f = 1 ∧
      (((u0.stack ((u1.stack u2).stack u3)).stack u4).stack u5).entry
        (sixTest u0 u1 u2 u3 u4 u5)
        (reassocOffset1 L0 L1 L2 L3 L4 L5).inv.f = 1 :=
  ThroughTest.entry_stackRight_iso _ _ u5 _
    (ThroughTest.entry_stackRight_iso _ _ u4 _ (pushLeft3Iso_entry u0 u1 u2 u3))

/-- Reassociate a 6-layer stack for `offset = 2`: `((L0 ⋆ (L1 ⋆ ((L2 ⋆ L3) ⋆ L4))) ⋆ L5)`. -/
def reassocOffset2 (L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)) :
    (sixStack L0 L1 L2 L3 L4 L5).complex ≅
      (Placed.stack (Placed.stack L0 (Placed.stack L1
        (Placed.stack (Placed.stack L2 L3) L4))) L5).complex :=
  (stackRightContext L5).mapIso
    (pushLeft3Iso (Placed.stack L0 L1) L2 L3 L4 ≪≫
      (stackAssoc L0 L1 (Placed.stack (Placed.stack L2 L3) L4)).iso)

theorem reassocOffset2_entry {L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)}
    (u0 : ThroughTest L0) (u1 : ThroughTest L1) (u2 : ThroughTest L2)
    (u3 : ThroughTest L3) (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    (sixTest u0 u1 u2 u3 u4 u5).entry
        ((u0.stack (u1.stack ((u2.stack u3).stack u4))).stack u5)
        (reassocOffset2 L0 L1 L2 L3 L4 L5).hom.f = 1 ∧
      ((u0.stack (u1.stack ((u2.stack u3).stack u4))).stack u5).entry
        (sixTest u0 u1 u2 u3 u4 u5)
        (reassocOffset2 L0 L1 L2 L3 L4 L5).inv.f = 1 :=
  ThroughTest.entry_stackRight_iso _ _ u5 _
    (ThroughTest.entry_iso_trans _ _ _ _ _
      (pushLeft3Iso_entry (u0.stack u1) u2 u3 u4)
      (stackAssoc_entry u0 u1 ((u2.stack u3).stack u4)))

/-- Reassociate a 6-layer stack for `offset = 3`: `(L0 ⋆ (L1 ⋆ (L2 ⋆ ((L3 ⋆ L4) ⋆ L5))))`. -/
def reassocOffset3 (L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)) :
    (sixStack L0 L1 L2 L3 L4 L5).complex ≅
      (Placed.stack L0 (Placed.stack L1 (Placed.stack L2
        (Placed.stack (Placed.stack L3 L4) L5)))).complex :=
  pushLeft3Iso (Placed.stack (Placed.stack L0 L1) L2) L3 L4 L5 ≪≫
    (stackAssoc (Placed.stack L0 L1) L2 (Placed.stack (Placed.stack L3 L4) L5)).iso ≪≫
    (stackAssoc L0 L1 (Placed.stack L2 (Placed.stack (Placed.stack L3 L4) L5))).iso

theorem reassocOffset3_entry {L0 L1 L2 L3 L4 L5 : Diagram P k (Fin 4)}
    (u0 : ThroughTest L0) (u1 : ThroughTest L1) (u2 : ThroughTest L2)
    (u3 : ThroughTest L3) (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    (sixTest u0 u1 u2 u3 u4 u5).entry
        (u0.stack (u1.stack (u2.stack ((u3.stack u4).stack u5))))
        (reassocOffset3 L0 L1 L2 L3 L4 L5).hom.f = 1 ∧
      (u0.stack (u1.stack (u2.stack ((u3.stack u4).stack u5)))).entry
        (sixTest u0 u1 u2 u3 u4 u5)
        (reassocOffset3 L0 L1 L2 L3 L4 L5).inv.f = 1 :=
  ThroughTest.entry_iso_trans _ _ _ _ _
    (pushLeft3Iso_entry ((u0.stack u1).stack u2) u3 u4 u5)
    (ThroughTest.entry_iso_trans _ _ _ _ _
      (stackAssoc_entry (u0.stack u1) u2 ((u3.stack u4).stack u5))
      (stackAssoc_entry u0 u1 (u2.stack ((u3.stack u4).stack u5))))

/-- Swap positions `(0, 1)` in a 6-layer stack. -/
def sixSwap0 (p q : Bool) (L2 L3 L4 L5 : Diagram P k (Fin 4)) :
    (sixStack (Placed.crossing 0 p) (Placed.crossing 2 q) L2 L3 L4 L5).complex ≅
      (sixStack (Placed.crossing 2 q) (Placed.crossing 0 p) L2 L3 L4 L5).complex :=
  (stackRightContext L5).mapIso ((stackRightContext L4).mapIso
    ((stackRightContext L3).mapIso ((stackRightContext L2).mapIso (stackExchangeIso p q))))

theorem sixSwap0_entry (p q : Bool) {L2 L3 L4 L5 : Diagram P k (Fin 4)}
    (u2 : ThroughTest L2) (u3 : ThroughTest L3) (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    (sixTest (crossingTest 0 p) (crossingTest 2 q) u2 u3 u4 u5).entry
        (sixTest (crossingTest 2 q) (crossingTest 0 p) u2 u3 u4 u5)
        (sixSwap0 p q L2 L3 L4 L5).hom.f = 1 ∧
      (sixTest (crossingTest 2 q) (crossingTest 0 p) u2 u3 u4 u5).entry
        (sixTest (crossingTest 0 p) (crossingTest 2 q) u2 u3 u4 u5)
        (sixSwap0 p q L2 L3 L4 L5).inv.f = 1 :=
  ThroughTest.entry_stackRight_iso _ _ u5 _
    (ThroughTest.entry_stackRight_iso _ _ u4 _
      (ThroughTest.entry_stackRight_iso _ _ u3 _
        (ThroughTest.entry_stackRight_iso _ _ u2 _ (stackExchangeIso_entry p q))))

/-- Swap positions `(1, 2)` in a 6-layer stack. -/
def sixSwap1 (L0 : Diagram P k (Fin 4)) (p q : Bool) (L3 L4 L5 : Diagram P k (Fin 4)) :
    (sixStack L0 (Placed.crossing 0 p) (Placed.crossing 2 q) L3 L4 L5).complex ≅
      (sixStack L0 (Placed.crossing 2 q) (Placed.crossing 0 p) L3 L4 L5).complex :=
  (stackRightContext L5).mapIso ((stackRightContext L4).mapIso
    ((stackRightContext L3).mapIso (swapTailIso L0 p q)))

theorem sixSwap1_entry {L0 : Diagram P k (Fin 4)} (u0 : ThroughTest L0) (p q : Bool)
    {L3 L4 L5 : Diagram P k (Fin 4)}
    (u3 : ThroughTest L3) (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    (sixTest u0 (crossingTest 0 p) (crossingTest 2 q) u3 u4 u5).entry
        (sixTest u0 (crossingTest 2 q) (crossingTest 0 p) u3 u4 u5)
        (sixSwap1 L0 p q L3 L4 L5).hom.f = 1 ∧
      (sixTest u0 (crossingTest 2 q) (crossingTest 0 p) u3 u4 u5).entry
        (sixTest u0 (crossingTest 0 p) (crossingTest 2 q) u3 u4 u5)
        (sixSwap1 L0 p q L3 L4 L5).inv.f = 1 :=
  ThroughTest.entry_stackRight_iso _ _ u5 _
    (ThroughTest.entry_stackRight_iso _ _ u4 _
      (ThroughTest.entry_stackRight_iso _ _ u3 _ (swapTailIso_entry u0 p q)))

/-- Swap positions `(2, 3)` in a 6-layer stack. -/
def sixSwap2 (L0 L1 : Diagram P k (Fin 4)) (p q : Bool) (L4 L5 : Diagram P k (Fin 4)) :
    (sixStack L0 L1 (Placed.crossing 0 p) (Placed.crossing 2 q) L4 L5).complex ≅
      (sixStack L0 L1 (Placed.crossing 2 q) (Placed.crossing 0 p) L4 L5).complex :=
  (stackRightContext L5).mapIso ((stackRightContext L4).mapIso
    (swapTailIso (Placed.stack L0 L1) p q))

theorem sixSwap2_entry {L0 L1 : Diagram P k (Fin 4)} (u0 : ThroughTest L0) (u1 : ThroughTest L1)
    (p q : Bool) {L4 L5 : Diagram P k (Fin 4)} (u4 : ThroughTest L4) (u5 : ThroughTest L5) :
    (sixTest u0 u1 (crossingTest 0 p) (crossingTest 2 q) u4 u5).entry
        (sixTest u0 u1 (crossingTest 2 q) (crossingTest 0 p) u4 u5)
        (sixSwap2 L0 L1 p q L4 L5).hom.f = 1 ∧
      (sixTest u0 u1 (crossingTest 2 q) (crossingTest 0 p) u4 u5).entry
        (sixTest u0 u1 (crossingTest 0 p) (crossingTest 2 q) u4 u5)
        (sixSwap2 L0 L1 p q L4 L5).inv.f = 1 :=
  ThroughTest.entry_stackRight_iso _ _ u5 _
    (ThroughTest.entry_stackRight_iso _ _ u4 _ (swapTailIso_entry (u0.stack u1) p q))

/-- Swap positions `(3, 4)` in a 6-layer stack. -/
def sixSwap3 (L0 L1 L2 : Diagram P k (Fin 4)) (p q : Bool) (L5 : Diagram P k (Fin 4)) :
    (sixStack L0 L1 L2 (Placed.crossing 0 p) (Placed.crossing 2 q) L5).complex ≅
      (sixStack L0 L1 L2 (Placed.crossing 2 q) (Placed.crossing 0 p) L5).complex :=
  (stackRightContext L5).mapIso (swapTailIso (Placed.stack (Placed.stack L0 L1) L2) p q)

theorem sixSwap3_entry {L0 L1 L2 : Diagram P k (Fin 4)}
    (u0 : ThroughTest L0) (u1 : ThroughTest L1) (u2 : ThroughTest L2)
    (p q : Bool) {L5 : Diagram P k (Fin 4)} (u5 : ThroughTest L5) :
    (sixTest u0 u1 u2 (crossingTest 0 p) (crossingTest 2 q) u5).entry
        (sixTest u0 u1 u2 (crossingTest 2 q) (crossingTest 0 p) u5)
        (sixSwap3 L0 L1 L2 p q L5).hom.f = 1 ∧
      (sixTest u0 u1 u2 (crossingTest 2 q) (crossingTest 0 p) u5).entry
        (sixTest u0 u1 u2 (crossingTest 0 p) (crossingTest 2 q) u5)
        (sixSwap3 L0 L1 L2 p q L5).inv.f = 1 :=
  ThroughTest.entry_stackRight_iso _ _ u5 _ (swapTailIso_entry ((u0.stack u1).stack u2) p q)

/-- Swap positions `(4, 5)` in a 6-layer stack. -/
def sixSwap4 (L0 L1 L2 L3 : Diagram P k (Fin 4)) (p q : Bool) :
    (sixStack L0 L1 L2 L3 (Placed.crossing 0 p) (Placed.crossing 2 q)).complex ≅
      (sixStack L0 L1 L2 L3 (Placed.crossing 2 q) (Placed.crossing 0 p)).complex :=
  swapTailIso (Placed.stack (Placed.stack (Placed.stack L0 L1) L2) L3) p q

theorem sixSwap4_entry {L0 L1 L2 L3 : Diagram P k (Fin 4)}
    (u0 : ThroughTest L0) (u1 : ThroughTest L1) (u2 : ThroughTest L2) (u3 : ThroughTest L3)
    (p q : Bool) :
    (sixTest u0 u1 u2 u3 (crossingTest 0 p) (crossingTest 2 q)).entry
        (sixTest u0 u1 u2 u3 (crossingTest 2 q) (crossingTest 0 p))
        (sixSwap4 L0 L1 L2 L3 p q).hom.f = 1 ∧
      (sixTest u0 u1 u2 u3 (crossingTest 2 q) (crossingTest 0 p)).entry
        (sixTest u0 u1 u2 u3 (crossingTest 0 p) (crossingTest 2 q))
        (sixSwap4 L0 L1 L2 L3 p q).inv.f = 1 :=
  swapTailIso_entry (((u0.stack u1).stack u2).stack u3) p q

/-- Bridge two equal 4-strand diagrams into a chain isomorphism without unfolding
`Diagram.complex` during definitional equality checks. -/
def diagramEqIso (D E : Diagram P k (Fin 4)) (h : D = E) : D.complex ≅ E.complex :=
  eqToIso (congrArg Diagram.complex h)

/-- `ThroughTest` evaluation on `diagramEqIso`. -/
theorem entry_diagramEqIso (D E : Diagram P k (Fin 4)) (h : D = E)
    (u : ThroughTest D) (v : ThroughTest E) (huv : h ▸ u = v) :
    u.entry v (diagramEqIso D E h).hom.f = 1 ∧ v.entry u (diagramEqIso D E h).inv.f = 1 := by
  subst h; subst huv
  exact ThroughTest.entry_iso_refl u

/-- Transport a chain isomorphism across diagram equalities on both ends. -/
def diagramIsoCast (D E : Diagram P k (Fin 4)) {D' E' : Diagram P k (Fin 4)}
    (hD : D = D') (hE : E = E') (Φ : D'.complex ≅ E'.complex) :
    D.complex ≅ E.complex :=
  diagramEqIso D D' hD ≪≫ Φ ≪≫ (diagramEqIso E E' hE).symm

/-- `ThroughTest` evaluation is preserved under `diagramIsoCast`. -/
theorem entry_diagramIsoCast (D E : Diagram P k (Fin 4)) {D' E' : Diagram P k (Fin 4)}
    (hD : D = D') (hE : E = E')
    (u : ThroughTest D) (u' : ThroughTest D')
    (v : ThroughTest E) (v' : ThroughTest E')
    (hu : hD ▸ u = u') (hv : hE ▸ v = v')
    (Φ : D'.complex ≅ E'.complex)
    (h : u'.entry v' Φ.hom.f = 1 ∧ v'.entry u' Φ.inv.f = 1) :
    u.entry v (diagramIsoCast D E hD hE Φ).hom.f = 1 ∧
      v.entry u (diagramIsoCast D E hD hE Φ).inv.f = 1 := by
  subst hD; subst hE; subst hu; subst hv
  simpa only [diagramIsoCast, diagramEqIso, eqToIso_refl, Iso.refl_symm,
    Iso.refl_trans, Iso.trans_refl] using h

/-- Transport a `Cx.HEquiv` across diagram equalities on both ends without unfolding
`Diagram.complex`. -/
def diagramHEquivCast (D E : Diagram P k (Fin 4)) {D' E' : Diagram P k (Fin 4)}
    (hD : D = D') (hE : E = E') (e : Cx.HEquiv D'.complex E'.complex) :
    Cx.HEquiv D.complex E.complex :=
  (Cx.HEquiv.ofIso (diagramEqIso D D' hD)).trans
    (e.trans (Cx.HEquiv.ofIso (diagramEqIso E E' hE).symm))

/-- `ThroughTest` evaluation is preserved under `diagramHEquivCast`. -/
theorem entry_diagramHEquivCast (D E : Diagram P k (Fin 4)) {D' E' : Diagram P k (Fin 4)}
    (hD : D = D') (hE : E = E')
    (u : ThroughTest D) (v : ThroughTest E)
    (e : Cx.HEquiv D'.complex E'.complex)
    (h : (hD ▸ u).entry (hE ▸ v) e.hom.f = 1 ∧ (hE ▸ v).entry (hD ▸ u) e.inv.f = 1) :
    u.entry v (diagramHEquivCast D E hD hE e).hom.f = 1 ∧
      v.entry u (diagramHEquivCast D E hD hE e).inv.f = 1 := by
  subst hD; subst hE
  simpa only [diagramHEquivCast, diagramEqIso, eqToIso_refl, Iso.refl_symm,
    Cx.HEquiv.ofIso, Cx.HEquiv.trans, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id] using h

/-! ### Stills in physical movie order and unified R3 step events -/

/-- The measured 6-crossing still at physical stage `stage : Fin 5` on `side : Bool`. -/
def stillDiagram (side : Bool) (stage : Fin 5) : Diagram P k (Fin 4) :=
  Placed.diagram side (physicalStage side stage)

/-- Alternating-boundary `ThroughTest` on `stillDiagram side stage`. -/
def stillDiagramTest (side : Bool) (stage : Fin 5) :
    ThroughTest (stillDiagram (P := P) (k := k) side stage) :=
  stillTest side (physicalStage side stage)

/-- Local 3-strand signed R3 primitive for step `step` on `side`. -/
def stepPrimitive (side : Bool) (step : Fin 4) (left : Bool) : Diagram P k (Fin 3) :=
  triplePrimitive left
    (signs (omitted side step)).1
    (signs (omitted side step)).2.1
    (signs (omitted side step)).2.2

/-- Actual 6-crossing R3 cut diagram for step `step` on `side`. -/
def stepCut (side : Bool) (step : Fin 4) (left : Bool) : Diagram P k (Fin 4) :=
  (exterior side step).plug (stepPrimitive side step left)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- On every nonuniform step, `stepCut` agrees with `mixedCutDiagram`. -/
theorem stepCut_eq_mixed (side : Bool) (step : Fin 4)
    (h : step ≠ uniformStep side) (left : Bool) :
    stepCut (P := P) (k := k) side step left = mixedCutDiagram side step left := by
  cases left <;>
    exact congrArg (fun x : Bool × Bool × Bool =>
        (exterior (P := P) (k := k) side step).plug (triplePrimitive _ x.1 x.2.1 x.2.2))
      (mixed_reference_signs side step h)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- At the uniform step, `stepCut` uses the all-negative primitive `(false, false, false)`. -/
theorem stepCut_eq_uniform (side : Bool) (left : Bool) :
    stepCut (P := P) (k := k) side (uniformStep side) left =
      (exterior side (uniformStep side)).plug (triplePrimitive left false false false) :=
  congrArg (fun x : Bool × Bool × Bool =>
      (exterior (P := P) (k := k) side (uniformStep side)).plug
        (triplePrimitive left x.1 x.2.1 x.2.2))
    (uniform_reading side).2.2

/-- Unified R3 chain equivalence for step `step : Fin 4` on `side : Bool`, selecting
`uniformEquiv` (or its inverse) at the uniform step and `mixedCutEvent` at the six
nonuniform steps. -/
def stepEquiv (side : Bool) (step : Fin 4) :
    Cx.HEquiv (stepCut (P := P) (k := k) side step (startsLeft step)).complex
      (stepCut side step (!(startsLeft step))).complex :=
  if h : step = uniformStep side then
    match side with
    | false =>
        diagramHEquivCast
          (stepCut false step (startsLeft step))
          (stepCut false step (!(startsLeft step)))
          (by subst h; exact stepCut_eq_uniform false true)
          (by subst h; exact stepCut_eq_uniform false false)
          (uniformEquiv false)
    | true =>
        diagramHEquivCast
          (stepCut true step (startsLeft step))
          (stepCut true step (!(startsLeft step)))
          (by subst h; exact stepCut_eq_uniform true false)
          (by subst h; exact stepCut_eq_uniform true true)
          (uniformEquiv true).symm
  else
    diagramHEquivCast
      (stepCut side step (startsLeft step))
      (stepCut side step (!(startsLeft step)))
      (stepCut_eq_mixed side step h (startsLeft step))
      (stepCut_eq_mixed side step h (!(startsLeft step)))
      (mixedCutEvent side step h)

/-- Alternating-boundary `ThroughTest` on a single physical layer. -/
def layerTest (x : Layer) : ThroughTest (layerDiagram (P := P) (k := k) x) :=
  crossingTest x.1 (positiveSign x.2)

/-- Single upper exterior stacking step matching `exterior`. -/
abbrev topCtx (x : Layer) (H : Exterior P k) : Exterior P k :=
  .close Placed.stackingBoundary (.reglue (Equiv.sumComm _ _) (.right (layerDiagram x) H))

/-- Single lower exterior stacking step matching `exterior`. -/
abbrev bottomCtx (H : Exterior P k) (x : Layer) : Exterior P k :=
  .close Placed.stackingBoundary (.reglue (Equiv.sumComm _ _) (.left H (layerDiagram x)))

/-- Fold `ThroughTest.stack` over the upper exterior layers of a stacked diagram. -/
def foldAboveTest : ∀ (xs : List Layer) {D : Diagram P k (Fin 4)},
    ThroughTest D →
    ThroughTest (xs.foldr (fun x K => Placed.stack (layerDiagram (P := P) (k := k) x) K) D)
  | [], _, u => u
  | x :: xs, _, u => (layerTest x).stack (foldAboveTest xs u)

/-- Fold `ThroughTest.stack` over the lower exterior layers of a stacked diagram. -/
def foldBelowTest : ∀ {D : Diagram P k (Fin 4)}, ThroughTest D → (xs : List Layer) →
    ThroughTest (xs.foldl (fun K x => Placed.stack K (layerDiagram (P := P) (k := k) x)) D)
  | _, u, [] => u
  | _, u, x :: xs => foldBelowTest (u.stack (layerTest x)) xs

/-- Fold `ThroughTest.stack` over the upper exterior layers directly on the plugged context. -/
def foldAbovePlugTest : ∀ (xs : List Layer) {H : Exterior P k} {X : Diagram P k (Fin 3)},
    ThroughTest (H.plug X) → ThroughTest ((xs.foldr topCtx H).plug X)
  | [], _, _, u => u
  | x :: xs, _, _, u => (layerTest x).stack (foldAbovePlugTest xs u)

/-- Fold `ThroughTest.stack` over the lower exterior layers directly on the plugged context. -/
def foldBelowPlugTest : ∀ {H : Exterior P k} {X : Diagram P k (Fin 3)},
    ThroughTest (H.plug X) → (xs : List Layer) → ThroughTest ((xs.foldl bottomCtx H).plug X)
  | _, _, u, [] => u
  | H, _, u, x :: xs => foldBelowPlugTest (H := bottomCtx H x) (u.stack (layerTest x)) xs

/-- Map a chain isomorphism from a plugged context to a stacked diagram through upper layers. -/
def mapAbovePlugIso : ∀ (xs : List Layer) {H : Exterior P k} {X : Diagram P k (Fin 3)}
    {E : Diagram P k (Fin 4)},
    ((H.plug X).complex ≅ E.complex) →
    (((xs.foldr topCtx H).plug X).complex ≅
      (xs.foldr (fun x K => Placed.stack (layerDiagram (P := P) (k := k) x) K) E).complex)
  | [], _, _, _, Φ => Φ
  | x :: xs, _, _, _, Φ => (stackLeftContext (layerDiagram x)).mapIso (mapAbovePlugIso xs Φ)

/-- Map a chain isomorphism from a plugged context to a stacked diagram through lower layers. -/
def mapBelowPlugIso : ∀ {H : Exterior P k} {X : Diagram P k (Fin 3)}
    {E : Diagram P k (Fin 4)},
    ((H.plug X).complex ≅ E.complex) → (xs : List Layer) →
    (((xs.foldl bottomCtx H).plug X).complex ≅
      (xs.foldl (fun K x => Placed.stack K (layerDiagram (P := P) (k := k) x)) E).complex)
  | _, _, _, Φ, [] => Φ
  | H, _, _, Φ, x :: xs =>
      mapBelowPlugIso (H := bottomCtx H x) ((stackRightContext (layerDiagram x)).mapIso Φ) xs

theorem entry_mapAbovePlugIso (xs : List Layer) {H : Exterior P k} {X : Diagram P k (Fin 3)}
    {E : Diagram P k (Fin 4)}
    (uD : ThroughTest (H.plug X)) (uE : ThroughTest E) (Φ : (H.plug X).complex ≅ E.complex)
    (h : uD.entry uE Φ.hom.f = 1 ∧ uE.entry uD Φ.inv.f = 1) :
    (foldAbovePlugTest xs uD).entry (foldAboveTest xs uE) (mapAbovePlugIso xs Φ).hom.f = 1 ∧
      (foldAboveTest xs uE).entry (foldAbovePlugTest xs uD) (mapAbovePlugIso xs Φ).inv.f = 1 := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ThroughTest.entry_stackLeft_iso (layerTest x) _ _ _ ih

theorem entry_mapBelowPlugIso {H : Exterior P k} {X : Diagram P k (Fin 3)}
    {E : Diagram P k (Fin 4)}
    (uD : ThroughTest (H.plug X)) (uE : ThroughTest E) (Φ : (H.plug X).complex ≅ E.complex)
    (xs : List Layer) (h : uD.entry uE Φ.hom.f = 1 ∧ uE.entry uD Φ.inv.f = 1) :
    (foldBelowPlugTest uD xs).entry (foldBelowTest uE xs) (mapBelowPlugIso Φ xs).hom.f = 1 ∧
      (foldBelowTest uE xs).entry (foldBelowPlugTest uD xs) (mapBelowPlugIso Φ xs).inv.f = 1 := by
  induction xs generalizing H E with
  | nil => exact h
  | cons x xs ih =>
      exact ih (H := bottomCtx H x) (uD.stack (layerTest x)) (uE.stack (layerTest x))
        ((stackRightContext (layerDiagram x)).mapIso Φ)
        (ThroughTest.entry_stackRight_iso uD uE (layerTest x) Φ h)

/-- Alternating-boundary `ThroughTest` on the 6-crossing step cut `stepCut side step left`. -/
def stepCutTest (side : Bool) (step : Fin 4) (left : Bool) :
    ThroughTest (stepCut (P := P) (k := k) side step left) :=
  foldBelowPlugTest
    (foldAbovePlugTest (above side step)
      (diskThroughTest (turned side step) left
        (signs (omitted side step)).1
        (signs (omitted side step)).2.1
        (signs (omitted side step)).2.2))
    (below side step)

/-- Fold all-oriented spectator indices through upper exterior layers. -/
def foldAboveSpec : ∀ (xs : List Layer) {H : Exterior P k},
    Spectators H → Spectators (xs.foldr topCtx H)
  | [], _, s => s
  | x :: xs, _, s => ((layerTest x).index, foldAboveSpec xs s)

/-- Fold all-oriented spectator indices through lower exterior layers. -/
def foldBelowSpec : ∀ {H : Exterior P k}, Spectators H → (xs : List Layer) →
    Spectators (xs.foldl bottomCtx H)
  | _, s, [] => s
  | H, s, x :: xs => foldBelowSpec (H := bottomCtx H x) (s, (layerTest x).index) xs

/-- All-oriented spectator resolution tuple for `exterior side step`. -/
def exteriorSpectators (side : Bool) (step : Fin 4) :
    Spectators (exterior (P := P) (k := k) side step) :=
  foldBelowSpec (foldAboveSpec (above side step) (((), ()) :
    Spectators (diskContext (P := P) (k := k) (turned side step)))) (below side step)

private theorem foldAbovePlugTest_index (xs : List Layer) {H : Exterior P k}
    {X : Diagram P k (Fin 3)} (u : ThroughTest (H.plug X))
    (i : X.complex.X.ι) (s : Spectators H) (hu : u.index = vertex (X := X) H i s) :
    (foldAbovePlugTest xs u).index =
      vertex (X := X) (xs.foldr topCtx H) i (foldAboveSpec xs s) := by
  induction xs with
  | nil => exact hu
  | cons x xs ih => exact Prod.ext rfl ih

private theorem foldBelowPlugTest_index {H : Exterior P k} {X : Diagram P k (Fin 3)}
    (u : ThroughTest (H.plug X)) (xs : List Layer)
    (i : X.complex.X.ι) (s : Spectators H) (hu : u.index = vertex (X := X) H i s) :
    (foldBelowPlugTest u xs).index =
      vertex (X := X) (xs.foldl bottomCtx H) i (foldBelowSpec s xs) := by
  induction xs generalizing H with
  | nil => exact hu
  | cons x xs ih =>
      exact ih (H := bottomCtx H x) (u.stack (layerTest x))
        (s, (layerTest x).index) (Prod.ext hu rfl)

private theorem stepCutTest_index_true (side : Bool) (step : Fin 4) :
    (stepCutTest (P := P) (k := k) side step true).index =
      vertex (X := stepPrimitive side step true) (exterior side step)
        (leftOriented (signs (omitted side step)).1
          (signs (omitted side step)).2.1 (signs (omitted side step)).2.2)
        (exteriorSpectators side step) :=
  foldBelowPlugTest_index _ (below side step) _ _
    (foldAbovePlugTest_index (above side step) _ _ _
      (diskThroughTest_index_true (turned side step) _ _ _))

private theorem stepCutTest_index_false (side : Bool) (step : Fin 4) :
    (stepCutTest (P := P) (k := k) side step false).index =
      vertex (X := stepPrimitive side step false) (exterior side step)
        (rightOriented (signs (omitted side step)).1
          (signs (omitted side step)).2.1 (signs (omitted side step)).2.2)
        (exteriorSpectators side step) :=
  foldBelowPlugTest_index _ (below side step) _ _
    (foldAbovePlugTest_index (above side step) _ _ _
      (diskThroughTest_index_false (turned side step) _ _ _))

private theorem entry_of_productBlock_eq {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X)
    {i : D.complex.X.ι} {j : E.complex.X.ι}
    (hi : u.index = i) (hj : v.index = j) (h : ProductBlock (f i j)) :
    u.entry v f = 1 := by
  subst hi; subst hj
  obtain ⟨e, he⟩ := h
  exact u.entry_cylinder v f e he

private theorem stepCut_transport_index_true {H : Exterior P k} {t : Bool × Bool × Bool}
    {p q r : Bool} (ht : t = (p, q, r))
    (u : ThroughTest (H.plug (triplePrimitive true t.1 t.2.1 t.2.2)))
    (s : Spectators H)
    (hu : u.index = vertex (X := triplePrimitive true t.1 t.2.1 t.2.2) H
      (leftOriented t.1 t.2.1 t.2.2) s) :
    ((congrArg (fun x : Bool × Bool × Bool => H.plug (triplePrimitive true x.1 x.2.1 x.2.2)) ht) ▸
      u).index = vertex (X := leftSigned p q r) H (leftOriented p q r) s := by
  subst ht; exact hu

private theorem stepCut_transport_index_false {H : Exterior P k} {t : Bool × Bool × Bool}
    {p q r : Bool} (ht : t = (p, q, r))
    (u : ThroughTest (H.plug (triplePrimitive false t.1 t.2.1 t.2.2)))
    (s : Spectators H)
    (hu : u.index = vertex (X := triplePrimitive false t.1 t.2.1 t.2.2) H
      (rightOriented t.1 t.2.1 t.2.2) s) :
    ((congrArg (fun x : Bool × Bool × Bool => H.plug (triplePrimitive false x.1 x.2.1 x.2.2)) ht) ▸
      u).index = vertex (X := rightSigned p q r) H (rightOriented p q r) s := by
  subst ht; exact hu

private theorem mixedCutEvent_eq_zero (side : Bool) (h : (0 : Fin 4) ≠ uniformStep side) :
    mixedCutEvent (P := P) (k := k) side 0 h = mixedCutEquiv side 0 h := rfl

private theorem mixedCutEvent_eq_one (side : Bool) (h : (1 : Fin 4) ≠ uniformStep side) :
    mixedCutEvent (P := P) (k := k) side 1 h = (mixedCutEquiv side 1 h).symm := rfl

private theorem mixedCutEvent_eq_two (side : Bool) (h : (2 : Fin 4) ≠ uniformStep side) :
    mixedCutEvent (P := P) (k := k) side 2 h = mixedCutEquiv side 2 h := rfl

private theorem mixedCutEvent_eq_three (side : Bool) (h : (3 : Fin 4) ≠ uniformStep side) :
    mixedCutEvent (P := P) (k := k) side 3 h = (mixedCutEquiv side 3 h).symm := rfl

private theorem mixedCutEvent_entry_true (side : Bool) (step : Fin 4)
    (h : step ≠ uniformStep side) (hs : startsLeft step = true)
    (u : ThroughTest (mixedCutDiagram (P := P) (k := k) side step true))
    (v : ThroughTest (mixedCutDiagram (P := P) (k := k) side step false))
    (hu : u.index = vertex (X := leftSigned true (mixedMiddleSign side step) false)
      (exterior side step) (leftOriented true (mixedMiddleSign side step) false)
      (exteriorSpectators side step))
    (hv : v.index = vertex (X := rightSigned true (mixedMiddleSign side step) false)
      (exterior side step) (rightOriented true (mixedMiddleSign side step) false)
      (exteriorSpectators side step)) :
    (congrArg (mixedCutDiagram (P := P) (k := k) side step) hs.symm ▸ u).entry
        (congrArg (fun b => mixedCutDiagram (P := P) (k := k) side step (!b)) hs.symm ▸ v)
        (mixedCutEvent side step h).hom.f = 1 ∧
      (congrArg (fun b => mixedCutDiagram (P := P) (k := k) side step (!b)) hs.symm ▸ v).entry
        (congrArg (mixedCutDiagram (P := P) (k := k) side step) hs.symm ▸ u)
        (mixedCutEvent side step h).inv.f = 1 := by
  fin_cases step
  · have hb := mixed_blocks_at_cut (P := P) (k := k) side 0 h (exteriorSpectators side 0)
    change u.entry v (mixedCutEvent side 0 h).hom.f = 1 ∧
      v.entry u (mixedCutEvent side 0 h).inv.f = 1
    rw [mixedCutEvent_eq_zero]
    exact ⟨entry_of_productBlock_eq u v _ hu hv hb.1,
      entry_of_productBlock_eq v u _ hv hu hb.2⟩
  · cases hs
  · have hb := mixed_blocks_at_cut (P := P) (k := k) side 2 h (exteriorSpectators side 2)
    change u.entry v (mixedCutEvent side 2 h).hom.f = 1 ∧
      v.entry u (mixedCutEvent side 2 h).inv.f = 1
    rw [mixedCutEvent_eq_two]
    exact ⟨entry_of_productBlock_eq u v _ hu hv hb.1,
      entry_of_productBlock_eq v u _ hv hu hb.2⟩
  · cases hs

private theorem mixedCutEvent_entry_false (side : Bool) (step : Fin 4)
    (h : step ≠ uniformStep side) (hs : startsLeft step = false)
    (u : ThroughTest (mixedCutDiagram (P := P) (k := k) side step false))
    (v : ThroughTest (mixedCutDiagram (P := P) (k := k) side step true))
    (hu : u.index = vertex (X := rightSigned true (mixedMiddleSign side step) false)
      (exterior side step) (rightOriented true (mixedMiddleSign side step) false)
      (exteriorSpectators side step))
    (hv : v.index = vertex (X := leftSigned true (mixedMiddleSign side step) false)
      (exterior side step) (leftOriented true (mixedMiddleSign side step) false)
      (exteriorSpectators side step)) :
    (congrArg (mixedCutDiagram (P := P) (k := k) side step) hs.symm ▸ u).entry
        (congrArg (fun b => mixedCutDiagram (P := P) (k := k) side step (!b)) hs.symm ▸ v)
        (mixedCutEvent side step h).hom.f = 1 ∧
      (congrArg (fun b => mixedCutDiagram (P := P) (k := k) side step (!b)) hs.symm ▸ v).entry
        (congrArg (mixedCutDiagram (P := P) (k := k) side step) hs.symm ▸ u)
        (mixedCutEvent side step h).inv.f = 1 := by
  fin_cases step
  · cases hs
  · have hb := mixed_blocks_at_cut (P := P) (k := k) side 1 h (exteriorSpectators side 1)
    change u.entry v (mixedCutEvent side 1 h).hom.f = 1 ∧
      v.entry u (mixedCutEvent side 1 h).inv.f = 1
    rw [mixedCutEvent_eq_one]
    exact ⟨entry_of_productBlock_eq u v _ hu hv hb.2,
      entry_of_productBlock_eq v u _ hv hu hb.1⟩
  · cases hs
  · have hb := mixed_blocks_at_cut (P := P) (k := k) side 3 h (exteriorSpectators side 3)
    change u.entry v (mixedCutEvent side 3 h).hom.f = 1 ∧
      v.entry u (mixedCutEvent side 3 h).inv.f = 1
    rw [mixedCutEvent_eq_three]
    exact ⟨entry_of_productBlock_eq u v _ hu hv hb.2,
      entry_of_productBlock_eq v u _ hv hu hb.1⟩

private theorem uniformEquiv_entry (side : Bool)
    (u : ThroughTest ((exterior (P := P) (k := k) side (uniformStep side)).plug
      (leftSigned false false false)))
    (v : ThroughTest ((exterior (P := P) (k := k) side (uniformStep side)).plug
      (rightSigned false false false)))
    (hu : u.index = vertex (X := leftSigned false false false)
      (exterior side (uniformStep side)) (leftOriented false false false)
      (exteriorSpectators side (uniformStep side)))
    (hv : v.index = vertex (X := rightSigned false false false)
      (exterior side (uniformStep side)) (rightOriented false false false)
      (exteriorSpectators side (uniformStep side))) :
    u.entry v (uniformEquiv side).hom.f = 1 ∧
      v.entry u (uniformEquiv side).inv.f = 1 :=
  let hb := uniform_blocks_at_cut (P := P) (k := k) side
    (exteriorSpectators side (uniformStep side))
  ⟨entry_of_productBlock_eq u v _ hu hv hb.1,
   entry_of_productBlock_eq v u _ hv hu hb.2⟩

/-- Every one of the eight R3 step equivalences evaluates to `+1` on `ThroughTest` in both
forward and reverse time directions. -/
theorem stepEquiv_entry (side : Bool) (step : Fin 4) :
    let u := stepCutTest (P := P) (k := k) side step (startsLeft step)
    let v := stepCutTest (P := P) (k := k) side step (!(startsLeft step))
    u.entry v (stepEquiv side step).hom.f = 1 ∧ v.entry u (stepEquiv side step).inv.f = 1 := by
  dsimp only [stepEquiv]
  split_ifs with h
  · subst h
    cases side
    · refine entry_diagramHEquivCast _ _ _ _ _ _ _ ?_
      exact uniformEquiv_entry false _ _
        (stepCut_transport_index_true (P := P) (k := k) (uniform_reading false).2.2
          (stepCutTest false (uniformStep false) true)
          (exteriorSpectators false (uniformStep false))
          (stepCutTest_index_true false (uniformStep false)))
        (stepCut_transport_index_false (P := P) (k := k) (uniform_reading false).2.2
          (stepCutTest false (uniformStep false) false)
          (exteriorSpectators false (uniformStep false))
          (stepCutTest_index_false false (uniformStep false)))
    · refine entry_diagramHEquivCast _ _ _ _ _ _ _ ?_
      have hU := uniformEquiv_entry true _ _
        (stepCut_transport_index_true (P := P) (k := k) (uniform_reading true).2.2
          (stepCutTest true (uniformStep true) true)
          (exteriorSpectators true (uniformStep true))
          (stepCutTest_index_true true (uniformStep true)))
        (stepCut_transport_index_false (P := P) (k := k) (uniform_reading true).2.2
          (stepCutTest true (uniformStep true) false)
          (exteriorSpectators true (uniformStep true))
          (stepCutTest_index_false true (uniformStep true)))
      exact ⟨hU.2, hU.1⟩
  · refine entry_diagramHEquivCast _ _ _ _ _ _ _ ?_
    fin_cases step
    · exact mixedCutEvent_entry_true side 0 h rfl _ _
        (stepCut_transport_index_true (P := P) (k := k) (mixed_reference_signs side 0 h)
          (stepCutTest side 0 true) (exteriorSpectators side 0) (stepCutTest_index_true side 0))
        (stepCut_transport_index_false (P := P) (k := k) (mixed_reference_signs side 0 h)
          (stepCutTest side 0 false) (exteriorSpectators side 0) (stepCutTest_index_false side 0))
    · exact mixedCutEvent_entry_false side 1 h rfl _ _
        (stepCut_transport_index_false (P := P) (k := k) (mixed_reference_signs side 1 h)
          (stepCutTest side 1 false) (exteriorSpectators side 1) (stepCutTest_index_false side 1))
        (stepCut_transport_index_true (P := P) (k := k) (mixed_reference_signs side 1 h)
          (stepCutTest side 1 true) (exteriorSpectators side 1) (stepCutTest_index_true side 1))
    · exact mixedCutEvent_entry_true side 2 h rfl _ _
        (stepCut_transport_index_true (P := P) (k := k) (mixed_reference_signs side 2 h)
          (stepCutTest side 2 true) (exteriorSpectators side 2) (stepCutTest_index_true side 2))
        (stepCut_transport_index_false (P := P) (k := k) (mixed_reference_signs side 2 h)
          (stepCutTest side 2 false) (exteriorSpectators side 2) (stepCutTest_index_false side 2))
    · exact mixedCutEvent_entry_false side 3 h rfl _ _
        (stepCut_transport_index_false (P := P) (k := k) (mixed_reference_signs side 3 h)
          (stepCutTest side 3 false) (exteriorSpectators side 3) (stepCutTest_index_false side 3))
        (stepCut_transport_index_true (P := P) (k := k) (mixed_reference_signs side 3 h)
          (stepCutTest side 3 true) (exteriorSpectators side 3) (stepCutTest_index_true side 3))

/-! ### Step-cut to 6-layer stack recut isomorphisms -/

/-- Stacked 6-crossing diagram with the active triple grouped inside the exterior folds. -/
abbrev groupedDiagram (side : Bool) (step : Fin 4) (left : Bool) : Diagram P k (Fin 4) :=
  (below side step).foldl (fun K x => Placed.stack K (layerDiagram x))
    ((above side step).foldr (fun x K => Placed.stack (layerDiagram x) K)
      (tripleLayers (turned side step) left
        (signs (omitted side step)).1
        (signs (omitted side step)).2.1
        (signs (omitted side step)).2.2))

/-- Alternating-boundary `ThroughTest` on `groupedDiagram side step left`. -/
def groupedTest (side : Bool) (step : Fin 4) (left : Bool) :
    ThroughTest (groupedDiagram (P := P) (k := k) side step left) :=
  foldBelowTest
    (foldAboveTest (above side step)
      (tripleLayersTest (turned side step) left
        (signs (omitted side step)).1
        (signs (omitted side step)).2.1
        (signs (omitted side step)).2.2))
    (below side step)

/-- Expand the active R3 disk inside `exterior side step` into three placed crossing layers. -/
def stepCutToGroupedIso (side : Bool) (step : Fin 4) (left : Bool) :
    (stepCut (P := P) (k := k) side step left).complex ≅
      (groupedDiagram side step left).complex :=
  mapBelowPlugIso
    (mapAbovePlugIso (above side step)
      (tripleIso (turned side step) left
        (signs (omitted side step)).1
        (signs (omitted side step)).2.1
        (signs (omitted side step)).2.2))
    (below side step)

theorem stepCutToGroupedIso_entry (side : Bool) (step : Fin 4) (left : Bool) :
    let u := stepCutTest (P := P) (k := k) side step left
    let v := groupedTest (P := P) (k := k) side step left
    u.entry v (stepCutToGroupedIso side step left).hom.f = 1 ∧
      v.entry u (stepCutToGroupedIso side step left).inv.f = 1 :=
  entry_mapBelowPlugIso
    (H := (above side step).foldr topCtx (diskContext (turned side step)))
    _ _ _ (below side step)
    (entry_mapAbovePlugIso (above side step) _ _ _
      (tripleIso_entry (turned side step) left _ _ _))

/-- Incoming recut isomorphism from the measured still `stillDiagram side step.castSucc`
to the step cut `stepCut side step (startsLeft step)`. -/
def preRecutIso (side : Bool) (step : Fin 4) :
    (stillDiagram (P := P) (k := k) side step.castSucc).complex ≅
      (stepCut side step (startsLeft step)).complex :=
  let c (a : Fin 3) (s : Bool) := Placed.crossing (P := P) (k := k) a s
  match side, step with
  | false, ⟨0, _⟩ =>
      diagramIsoCast (stillDiagram false 0) (groupedDiagram false 0 true) rfl rfl
        (reassocOffset1 (c 2 false) (c 0 true) (c 1 false)
          (c 0 false) (c 2 true) (c 1 false)) ≪≫
        (stepCutToGroupedIso false 0 true).symm
  | false, ⟨1, _⟩ =>
      diagramIsoCast (stillDiagram false 1) (groupedDiagram false 1 false) rfl rfl
        (reassocOffset3 (c 2 false) (c 1 false) (c 0 false)
          (c 1 true) (c 2 true) (c 1 false)) ≪≫
        (stepCutToGroupedIso false 1 false).symm
  | false, ⟨2, _⟩ =>
      diagramIsoCast (stillDiagram false 2) (groupedDiagram false 2 true) rfl rfl
        (sixSwap2 (c 2 false) (c 1 false) false false (c 1 true) (c 2 true)) ≪≫
        (stepCutToGroupedIso false 2 true).symm
  | false, ⟨3, _⟩ =>
      diagramIsoCast (stillDiagram false 3) (groupedDiagram false 3 false) rfl rfl
        (reassocOffset2 (c 1 false) (c 2 false) (c 1 false)
          (c 0 false) (c 1 true) (c 2 true)) ≪≫
        (stepCutToGroupedIso false 3 false).symm
  | true, ⟨0, _⟩ =>
      diagramIsoCast (stillDiagram true 0) (groupedDiagram true 0 true) rfl rfl
        (sixSwap3 (c 0 true) (c 2 false) (c 1 false) false true (c 1 false) ≪≫
          reassocOffset1 (c 0 true) (c 2 false) (c 1 false)
            (c 2 true) (c 0 false) (c 1 false)) ≪≫
        (stepCutToGroupedIso true 0 true).symm
  | true, ⟨1, _⟩ =>
      diagramIsoCast (stillDiagram true 1) (groupedDiagram true 1 false) rfl rfl
        (reassocOffset3 (c 0 true) (c 1 true) (c 2 false)
          (c 1 false) (c 0 false) (c 1 false)) ≪≫
        (stepCutToGroupedIso true 1 false).symm
  | true, ⟨2, _⟩ =>
      diagramEqIso (stillDiagram true 2) (groupedDiagram true 2 true) rfl ≪≫
        (stepCutToGroupedIso true 2 true).symm
  | true, ⟨3, _⟩ =>
      diagramIsoCast (stillDiagram true 3) (groupedDiagram true 3 false) rfl rfl
        (reassocOffset2 (c 1 false) (c 0 true) (c 1 true)
          (c 2 false) (c 1 false) (c 0 false)) ≪≫
        (stepCutToGroupedIso true 3 false).symm

/-- Outgoing recut isomorphism on `side = false`. -/
def postRecutIsoFalse (step : Fin 4) :
    (stepCut (P := P) (k := k) false step (!(startsLeft step))).complex ≅
      (stillDiagram false step.succ).complex :=
  let c (a : Fin 3) (s : Bool) := Placed.crossing (P := P) (k := k) a s
  match step with
  | ⟨0, _⟩ =>
      stepCutToGroupedIso false 0 false ≪≫
        diagramIsoCast (groupedDiagram false 0 false) (stillDiagram false 1) rfl rfl
          (reassocOffset1 (c 2 false) (c 1 false) (c 0 false)
            (c 1 true) (c 2 true) (c 1 false)).symm
  | ⟨1, _⟩ =>
      stepCutToGroupedIso false 1 true ≪≫
        diagramIsoCast (groupedDiagram false 1 true) (stillDiagram false 2) rfl rfl
          (reassocOffset3 (c 2 false) (c 1 false) (c 0 false)
            (c 2 false) (c 1 true) (c 2 true)).symm
  | ⟨2, _⟩ =>
      stepCutToGroupedIso false 2 false ≪≫
        diagramEqIso (groupedDiagram false 2 false) (stillDiagram false 3) rfl
  | ⟨3, _⟩ =>
      stepCutToGroupedIso false 3 true ≪≫
        diagramIsoCast (groupedDiagram false 3 true) (stillDiagram false 4) rfl rfl
          ((reassocOffset2 (c 1 false) (c 2 false) (c 0 true)
            (c 1 false) (c 0 false) (c 2 true)).symm ≪≫
            (sixSwap1 (c 1 false) true false (c 1 false) (c 0 false) (c 2 true)).symm)

/-- Outgoing recut isomorphism on `side = true`. -/
def postRecutIsoTrue (step : Fin 4) :
    (stepCut (P := P) (k := k) true step (!(startsLeft step))).complex ≅
      (stillDiagram true step.succ).complex :=
  let c (a : Fin 3) (s : Bool) := Placed.crossing (P := P) (k := k) a s
  match step with
  | ⟨0, _⟩ =>
      stepCutToGroupedIso true 0 false ≪≫
        diagramIsoCast (groupedDiagram true 0 false) (stillDiagram true 1) rfl rfl
          (reassocOffset1 (c 0 true) (c 1 true) (c 2 false)
            (c 1 false) (c 0 false) (c 1 false)).symm
  | ⟨1, _⟩ =>
      stepCutToGroupedIso true 1 true ≪≫
        diagramIsoCast (groupedDiagram true 1 true) (stillDiagram true 2) rfl rfl
          ((reassocOffset3 (c 0 true) (c 1 true) (c 2 false)
            (c 0 false) (c 1 false) (c 0 false)).symm ≪≫
            (sixSwap2 (c 0 true) (c 1 true) false false (c 1 false) (c 0 false)).symm)
  | ⟨2, _⟩ =>
      stepCutToGroupedIso true 2 false ≪≫
        diagramIsoCast (groupedDiagram true 2 false) (stillDiagram true 3) rfl rfl
          (Iso.refl (sixStack (c 1 false) (c 0 true) (c 1 true)
            (c 2 false) (c 1 false) (c 0 false)).complex)
  | ⟨3, _⟩ =>
      stepCutToGroupedIso true 3 true ≪≫
        diagramIsoCast (groupedDiagram true 3 true) (stillDiagram true 4) rfl rfl
          (reassocOffset2 (c 1 false) (c 0 true) (c 2 false)
            (c 1 false) (c 2 true) (c 0 false)).symm

/-- Outgoing recut isomorphism from the step cut `stepCut side step (!(startsLeft step))`
to the measured still `stillDiagram side step.succ`. -/
def postRecutIso (side : Bool) (step : Fin 4) :
    (stepCut (P := P) (k := k) side step (!(startsLeft step))).complex ≅
      (stillDiagram side step.succ).complex :=
  match side with
  | false => postRecutIsoFalse step
  | true => postRecutIsoTrue step

/-- Common initial endpoint identification between `side = false` and `side = true`
(exchanging the top two disjoint crossings `(2, 1)` and `(0, 4)`). -/
def initialEndIso :
    (stillDiagram (P := P) (k := k) false 0).complex ≅ (stillDiagram true 0).complex :=
  let c (a : Fin 3) (s : Bool) := Placed.crossing (P := P) (k := k) a s
  diagramIsoCast (stillDiagram false 0) (stillDiagram true 0) rfl rfl
    (sixSwap0 true false (c 1 false) (c 0 false) (c 2 true) (c 1 false)).symm

/-- Common terminal endpoint identification between `side = false` and `side = true`
(exchanging the bottom two disjoint crossings `(0, 1)` and `(2, 4)`). -/
def terminalEndIso :
    (stillDiagram (P := P) (k := k) false 4).complex ≅ (stillDiagram true 4).complex :=
  let c (a : Fin 3) (s : Bool) := Placed.crossing (P := P) (k := k) a s
  diagramIsoCast (stillDiagram false 4) (stillDiagram true 4) rfl rfl
    (sixSwap4 (c 1 false) (c 0 true) (c 2 false) (c 1 false) false true)

/-- Every incoming recut isomorphism evaluates to `+1` on `ThroughTest` in both directions. -/
theorem preRecutIso_entry (side : Bool) (step : Fin 4) :
    let u := stillDiagramTest (P := P) (k := k) side step.castSucc
    let v := stepCutTest (P := P) (k := k) side step (startsLeft step)
    u.entry v (preRecutIso side step).hom.f = 1 ∧
      v.entry u (preRecutIso side step).inv.f = 1 := by
  let t (a : Fin 3) (s : Bool) := crossingTest (P := P) (k := k) a s
  cases side <;> fin_cases step
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 0 true) _ _ _
      (entry_diagramIsoCast (stillDiagram false 0) (groupedDiagram false 0 true)
        rfl rfl _ _ _ _ rfl rfl _
        (reassocOffset1_entry (t 2 false) (t 0 true) (t 1 false)
          (t 0 false) (t 2 true) (t 1 false)))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry false 0 true))
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 1 false) _ _ _
      (entry_diagramIsoCast (stillDiagram false 1) (groupedDiagram false 1 false)
        rfl rfl _ _ _ _ rfl rfl _
        (reassocOffset3_entry (t 2 false) (t 1 false) (t 0 false)
          (t 1 true) (t 2 true) (t 1 false)))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry false 1 false))
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 2 true) _ _ _
      (entry_diagramIsoCast (stillDiagram false 2) (groupedDiagram false 2 true)
        rfl rfl _ _ _ _ rfl rfl _
        (sixSwap2_entry (t 2 false) (t 1 false) false false (t 1 true) (t 2 true)))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry false 2 true))
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 3 false) _ _ _
      (entry_diagramIsoCast (stillDiagram false 3) (groupedDiagram false 3 false)
        rfl rfl _ _ _ _ rfl rfl _
        (reassocOffset2_entry (t 1 false) (t 2 false) (t 1 false)
          (t 0 false) (t 1 true) (t 2 true)))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry false 3 false))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 0 true) _ _ _
      (entry_diagramIsoCast (stillDiagram true 0) (groupedDiagram true 0 true)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_trans _ _ _ _ _
          (sixSwap3_entry (t 0 true) (t 2 false) (t 1 false) false true (t 1 false))
          (reassocOffset1_entry (t 0 true) (t 2 false) (t 1 false)
            (t 2 true) (t 0 false) (t 1 false))))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry true 0 true))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 1 false) _ _ _
      (entry_diagramIsoCast (stillDiagram true 1) (groupedDiagram true 1 false)
        rfl rfl _ _ _ _ rfl rfl _
        (reassocOffset3_entry (t 0 true) (t 1 true) (t 2 false)
          (t 1 false) (t 0 false) (t 1 false)))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry true 1 false))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 2 true) _ _ _
      (entry_diagramEqIso (stillDiagram true 2) (groupedDiagram true 2 true) rfl _ _ rfl)
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry true 2 true))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 3 false) _ _ _
      (entry_diagramIsoCast (stillDiagram true 3) (groupedDiagram true 3 false)
        rfl rfl _ _ _ _ rfl rfl _
        (reassocOffset2_entry (t 1 false) (t 0 true) (t 1 true)
          (t 2 false) (t 1 false) (t 0 false)))
      (ThroughTest.entry_iso_symm _ _ _ (stepCutToGroupedIso_entry true 3 false))

/-- Every outgoing recut isomorphism evaluates to `+1` on `ThroughTest` in both directions. -/
theorem postRecutIso_entry (side : Bool) (step : Fin 4) :
    let u := stepCutTest (P := P) (k := k) side step (!(startsLeft step))
    let v := stillDiagramTest (P := P) (k := k) side step.succ
    u.entry v (postRecutIso side step).hom.f = 1 ∧
      v.entry u (postRecutIso side step).inv.f = 1 := by
  let t (a : Fin 3) (s : Bool) := crossingTest (P := P) (k := k) a s
  cases side <;> fin_cases step
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 0 false) _ _ _
      (stepCutToGroupedIso_entry false 0 false)
      (entry_diagramIsoCast (groupedDiagram false 0 false) (stillDiagram false 1)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_symm _ _ _
          (reassocOffset1_entry (t 2 false) (t 1 false) (t 0 false)
            (t 1 true) (t 2 true) (t 1 false))))
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 1 true) _ _ _
      (stepCutToGroupedIso_entry false 1 true)
      (entry_diagramIsoCast (groupedDiagram false 1 true) (stillDiagram false 2)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_symm _ _ _
          (reassocOffset3_entry (t 2 false) (t 1 false) (t 0 false)
            (t 2 false) (t 1 true) (t 2 true))))
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 2 false) _ _ _
      (stepCutToGroupedIso_entry false 2 false)
      (entry_diagramEqIso (groupedDiagram false 2 false) (stillDiagram false 3) rfl _ _ rfl)
  · exact ThroughTest.entry_iso_trans _ (groupedTest false 3 true) _ _ _
      (stepCutToGroupedIso_entry false 3 true)
      (entry_diagramIsoCast (groupedDiagram false 3 true) (stillDiagram false 4)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_trans _ _ _ _ _
          (ThroughTest.entry_iso_symm _ _ _
            (reassocOffset2_entry (t 1 false) (t 2 false) (t 0 true)
              (t 1 false) (t 0 false) (t 2 true)))
          (ThroughTest.entry_iso_symm _ _ _
            (sixSwap1_entry (t 1 false) true false (t 1 false) (t 0 false) (t 2 true)))))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 0 false) _ _ _
      (stepCutToGroupedIso_entry true 0 false)
      (entry_diagramIsoCast (groupedDiagram true 0 false) (stillDiagram true 1)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_symm _ _ _
          (reassocOffset1_entry (t 0 true) (t 1 true) (t 2 false)
            (t 1 false) (t 0 false) (t 1 false))))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 1 true) _ _ _
      (stepCutToGroupedIso_entry true 1 true)
      (entry_diagramIsoCast (groupedDiagram true 1 true) (stillDiagram true 2)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_trans _ _ _ _ _
          (ThroughTest.entry_iso_symm _ _ _
            (reassocOffset3_entry (t 0 true) (t 1 true) (t 2 false)
              (t 0 false) (t 1 false) (t 0 false)))
          (ThroughTest.entry_iso_symm _ _ _
            (sixSwap2_entry (t 0 true) (t 1 true) false false (t 1 false) (t 0 false)))))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 2 false) _ _ _
      (stepCutToGroupedIso_entry true 2 false)
      (entry_diagramIsoCast (groupedDiagram true 2 false) (stillDiagram true 3)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_refl
          (sixTest (t 1 false) (t 0 true) (t 1 true) (t 2 false) (t 1 false) (t 0 false))))
  · exact ThroughTest.entry_iso_trans _ (groupedTest true 3 true) _ _ _
      (stepCutToGroupedIso_entry true 3 true)
      (entry_diagramIsoCast (groupedDiagram true 3 true) (stillDiagram true 4)
        rfl rfl _ _ _ _ rfl rfl _
        (ThroughTest.entry_iso_symm _ _ _
          (reassocOffset2_entry (t 1 false) (t 0 true) (t 2 false)
            (t 1 false) (t 2 true) (t 0 false))))

/-- The common initial endpoint exchange evaluates to `+1` on `ThroughTest` in both directions. -/
theorem initialEndIso_entry :
    let u := stillDiagramTest (P := P) (k := k) false 0
    let v := stillDiagramTest (P := P) (k := k) true 0
    u.entry v (initialEndIso (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (initialEndIso (P := P) (k := k)).inv.f = 1 :=
  let t (a : Fin 3) (s : Bool) := crossingTest (P := P) (k := k) a s
  entry_diagramIsoCast (stillDiagram false 0) (stillDiagram true 0) rfl rfl _ _ _ _ rfl rfl _
    (ThroughTest.entry_iso_symm _ _ _
      (sixSwap0_entry true false (t 1 false) (t 0 false) (t 2 true) (t 1 false)))

/-- The common terminal endpoint exchange evaluates to `+1` on `ThroughTest` in both directions. -/
theorem terminalEndIso_entry :
    let u := stillDiagramTest (P := P) (k := k) false 4
    let v := stillDiagramTest (P := P) (k := k) true 4
    u.entry v (terminalEndIso (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (terminalEndIso (P := P) (k := k)).inv.f = 1 :=
  let t (a : Fin 3) (s : Bool) := crossingTest (P := P) (k := k) a s
  entry_diagramIsoCast (stillDiagram false 4) (stillDiagram true 4) rfl rfl _ _ _ _ rfl rfl _
    (sixSwap4_entry (t 1 false) (t 0 true) (t 2 false) (t 1 false) false true)

end ExoticS4.Gl2.Tangle.Movie.MM10

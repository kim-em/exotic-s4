module

public import ExoticS4.Paper.PageVacuumCone
public import ExoticS4.Lib.Annular.PerverseDG
public import ExoticS4.Lib.Strict.LowerWidthQuotient

/-! # The Verdier quotient for a single two-word test on the generating tuples

F 3151–3164. Embed the signed ordinary arrows in the finite pretriangulated
hull. Take the thick closure of their cones over all marked tuples. The
result below is in this quotient before idempotent completion.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open CategoryTheory Pretriangulated TauCeti

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts)

/-- The finite pretriangulated hull of the ordinary tuple category,
including the internal shifts (F 3151–3153). -/
abbrev tupleHull :=
  (DGTwistedObject.oneSided k (DGCat.InternalTranslate C.ordinary)).FullSubcategory

/-- A tuple as a one-term twisted complex with the indicated internal shift (F 3151–3153). -/
def hullTuple (a : S.Tuple) (q : ℤ := 0) : C.tupleHull :=
  let t : DGCat.InternalTranslate C.ordinary := ⟨C.tuple a, q⟩
  let m := (DGAdditiveClosure.embedding k).obj ((DGShiftClosure.ι k).obj t)
  ⟨DGHomotopyCategory.of k (DGTwistedObject.ofObj k m),
    (DGTwistedObject.oneSided_of_iff _).2 (DGTwistedObject.isOneSided_ofObj _)⟩

/-- Embed an ordinary neutral cycle at a tuple and its internal translates
(F 302–310, 3151–3153). -/
def hullOfCycle (a : S.Tuple) (q : ℤ)
    (u : (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle) :
    C.hullTuple a q ⟶ C.hullTuple a q :=
  let f := DGCat.InternalTranslate.homOfZeroCycle u.val.val u.val.property u.property q
  ObjectProperty.homMk ((DGTwistedObject.embedding k).mapDGHomotopyCategory.map
    ((DGAdditiveClosure.embedding k).mapDGHomotopyCategory.map
      ((DGShiftClosure.ι k).mapDGHomotopyCategory.map f)))

/-- The tested endomorphism in the source of the quotient, obtained by
applying the three inclusions to the ordinary signed chain (F 3151–3153). -/
def hullJointArrow (a : S.Tuple) (w v : loops.Words) : C.hullTuple a ⟶ C.hullTuple a :=
  C.hullOfCycle a 0 (C.jointOrdinaryCycle a w v)

/-- All cones of this expression on the given geometric generators
(F 3151–3153). -/
def jointConeGenerators (w v : loops.Words) : ObjectProperty C.tupleHull :=
  fun Z => ∃ (a : S.Tuple) (i : C.hullTuple a ⟶ Z) (p : Z ⟶ (C.hullTuple a)⟦1⟧),
    Triangle.mk (C.hullJointArrow a w v) i p ∈ distTriang C.tupleHull

/-- The Verdier quotient by these cones inverts the signed denominator on
every generating tuple (F 3151–3153). The proof uses the distinguished
triangle in the finite hull and the quotient functor's universal property. -/
theorem hullJointArrow_isIso (a : S.Tuple) (w v : loops.Words) :
    let P := Strict.LowerWidth.thick (C.jointConeGenerators w v)
    IsIso (P.trW.Q.map (C.hullJointArrow a w v)) := by
  let P := Strict.LowerWidth.thick (C.jointConeGenerators w v)
  obtain ⟨Z, i, p, h⟩ := distinguished_cocone_triangle (C.hullJointArrow a w v)
  exact Localization.inverts P.trW.Q P.trW _ (ObjectProperty.trW.mk P h
    (Strict.LowerWidth.le_thick (C.jointConeGenerators w v) (i := Z) ⟨a, i, p, h⟩))

end ExoticS4.DetectionPageSewing

/- Hom comparison along placed braid cancellations (F l.1257–1262, 1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CommonBraidHom
public import ExoticS4.Lib.Gl2.Tangle.MatchingLee
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation

/-!
# Hom comparison for presented braid cancellation movies

A cancellation may require changing cuts between two successive Reidemeister
clips. Each such change records a finite recut with compatible signed edges.
One can therefore compute the Hom comparison from the placed clips and their
reverse maps. The mixed-sign step uses the two indexed Gaussian contractions and a
comparison of their reduced differentials. A geometric braid still requires
a reading of its doubled exterior as such a sequence.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {P : Pigments R} {C : Type}

set_option maxHeartbeats 1600000 in
-- Generating the indexed recursor checks the reduced Gaussian endpoint types.
/-- A sequence of pair removals, signed RIII moves in either direction,
and finite recuts at the exact signed diagram endpoints (F l.1257–1262,
1346–1350). -/
inductive BraidReduction : Diagram P k C → Diagram P k C → Type _
  | nil (D : Diagram P k C) : BraidReduction D D
  | cancelPair {E : Diagram P k C} (H : DiagramContext P k Bool C) (parallel : Bool) :
      BraidReduction (H.plug ReidemeisterDiagram.r2Strands) E →
      BraidReduction (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
        else ReidemeisterDiagram.antiparallelBigon)) E
  | moveThird {E : Diagram P k C} (H : DiagramContext P k (Fin 3) C)
      (positive forward : Bool) :
      BraidReduction (H.plug (if forward then ReidemeisterThree.right positive
        else ReidemeisterThree.left positive)) E →
      BraidReduction (H.plug (if forward then ReidemeisterThree.left positive
        else ReidemeisterThree.right positive)) E
  | moveMixed {E : Diagram P k C} (H : DiagramContext P k (Fin 3) C)
      (p q forward : Bool)
      (bridge : ReidemeisterThree.mixedReducedComplex (P := P) (k := k) true p q ≅
        ReidemeisterThree.mixedReducedComplex false (!p) q) :
      BraidReduction (H.plug (if forward then ReidemeisterThree.signedWord false (!p) q p
        else ReidemeisterThree.signedWord true p q (!p))) E →
      BraidReduction (H.plug (if forward then ReidemeisterThree.signedWord true p q (!p)
        else ReidemeisterThree.signedWord false (!p) q p)) E
  | recut {D E F : Diagram P k C} : MovieTool.Recut D E → BraidReduction E F → BraidReduction D F

namespace BraidReduction

variable {D E F G : Diagram P k C}

open ReidemeisterThree in
/-- Assemble a mixed-sign RIII bridge from the reduced comparison and the
actual Gaussian equivalences (F l.1272–1283, 1348–1350). -/
def mixedEquiv (p q : Bool)
    (bridge : mixedReducedComplex (P := P) (k := k) true p q ≅
      mixedReducedComplex false (!p) q) :
    Cx.HEquiv (signedWord (P := P) (k := k) true p q (!p)).complex
      (signedWord false (!p) q p).complex :=
  let reverse : Cx.HEquiv (signedWord false (!p) q p).complex
      (mixedReducedComplex (P := P) (k := k) false (!p) q) := by
    simpa only [Bool.not_not] using mixedReductionEquiv (P := P) (k := k) false (!p) q
  (mixedReductionEquiv true p q).trans ((Cx.HEquiv.ofIso bridge).trans reverse.symm)

/-- Evaluate the placed clips and recuts and compose their inverses in reverse
order (F l.1257–1262, 1346–1350). -/
def equiv {D E : Diagram P k C} : BraidReduction D E → Cx.HEquiv D.complex E.complex
  | .nil D => .refl D.complex
  | .cancelPair H parallel tail => (H.cancelBraidPair parallel).trans tail.equiv
  | .moveThird H positive true tail =>
      (H.mapHEquiv (ReidemeisterThree.uniformEquiv positive)).trans tail.equiv
  | .moveThird H positive false tail =>
      (H.mapHEquiv (ReidemeisterThree.uniformEquiv positive).symm).trans tail.equiv
  | .moveMixed H p q true bridge tail => (H.mapHEquiv (mixedEquiv p q bridge)).trans tail.equiv
  | .moveMixed H p q false bridge tail =>
      (H.mapHEquiv (mixedEquiv p q bridge).symm).trans tail.equiv
  | .recut r tail => (Cx.HEquiv.ofIso r.iso).trans tail.equiv

/-- Append a second sequence at the exact shared diagram endpoint
(F l.1348–1350, 1355–1359). -/
def append {D E F : Diagram P k C} : BraidReduction D E → BraidReduction E F → BraidReduction D F
  | .nil _, tail => tail
  | .cancelPair H parallel rest, tail => .cancelPair H parallel (rest.append tail)
  | .moveThird H positive forward rest, tail => .moveThird H positive forward (rest.append tail)
  | .moveMixed H p q forward bridge rest, tail =>
      .moveMixed H p q forward bridge (rest.append tail)
  | .recut r rest, tail => .recut r (rest.append tail)

/-- Concatenation evaluates to the composite of both forward maps (F l.1348–1350). -/
theorem append_hom (m : BraidReduction D E) (n : BraidReduction E F) :
    (m.append n).equiv.hom = m.equiv.hom ≫ n.equiv.hom := by
  induction m with
  | nil => exact (Category.id_comp _).symm
  | cancelPair _ _ _ ih | recut _ _ ih =>
    simp only [append, equiv, Cx.HEquiv.trans, ih, Category.assoc]
  | moveThird _ _ forward _ ih | moveMixed _ _ _ forward _ _ ih =>
    cases forward <;> simp only [append, equiv, Cx.HEquiv.trans, ih, Category.assoc]

/-- Count the vertex choices in a diagram expression (F l.1272–1283). -/
private theorem card_vertices {C' : Type} (X : Diagram P k C') :
    Fintype.card X.complex.X.ι = 2 ^ X.crossings := by
  induction X with
  | flat => exact Fintype.card_unit
  | positive | negative => exact Fintype.card_bool
  | tensor X Y hx hy =>
    change Fintype.card (X.complex.X.ι × Y.complex.X.ι) = 2 ^ (X.crossings + Y.crossings)
    rw [Fintype.card_prod, hx, hy, pow_add]
  | reglue _ _ ih | close _ _ ih => exact ih

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem crossings_inContext {C' : Type} (H : DiagramContext P k C' C)
    (X Y : Diagram P k C') :
    (H.plug X).crossings + Y.crossings = (H.plug Y).crossings + X.crossings := by
  induction H with
  | hole => exact Nat.add_comm _ _
  | left _ _ ih | right _ _ ih => simp only [DiagramContext.plug, Diagram.crossings]; omega
  | reglue _ _ ih | close _ _ ih => exact ih

private theorem crossings_recut (r : MovieTool.Recut D E) : D.crossings = E.crossings := by
  induction r with
  | identity => rfl
  | cube r =>
    exact (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
      ((card_vertices _).symm.trans ((Fintype.card_congr r.vertex).trans (card_vertices _)))
  | reverse _ ih => exact ih.symm
  | «then» _ _ ih hi => exact ih.trans hi
  | inContext H _ ih =>
    exact Nat.add_right_cancel ((crossings_inContext H _ _).trans
      (congrArg (fun n => (H.plug _).crossings + n) ih))

/-- The number of inverse crossing pairs removed by the sequence
(F l.1257–1262, 1346–1350). -/
def pairs {D E : Diagram P k C} : BraidReduction D E → ℕ
  | .nil _ => 0
  | .cancelPair _ _ tail => tail.pairs + 1
  | .moveThird _ _ _ tail | .moveMixed _ _ _ _ _ tail | .recut _ tail => tail.pairs

/-- Each pair removal deletes exactly two crossing leaves, while RIII and
finite recuts preserve the crossing count (F l.1257–1262, 1346–1350). -/
theorem crossings_eq (r : BraidReduction D E) :
    D.crossings = E.crossings + 2 * r.pairs := by
  induction r with
  | nil => exact (Nat.add_zero _).symm
  | cancelPair H parallel _ ih =>
    have h := crossings_inContext H
      (if parallel then ReidemeisterDiagram.parallelBigon
        else ReidemeisterDiagram.antiparallelBigon) ReidemeisterDiagram.r2Strands
    have hc : (if parallel then ReidemeisterDiagram.parallelBigon (P := P) (k := k)
      else ReidemeisterDiagram.antiparallelBigon).crossings = 2 := by
      cases parallel <;> rfl
    rw [hc, show (ReidemeisterDiagram.r2Strands (P := P) (k := k)).crossings = 0 from rfl,
      add_zero] at h
    simp only [pairs]
    omega
  | moveThird H positive forward _ ih =>
    have h := crossings_inContext H
      (if forward then ReidemeisterThree.left positive else ReidemeisterThree.right positive)
      (if forward then ReidemeisterThree.right positive else ReidemeisterThree.left positive)
    simp only [pairs]
    cases forward <;> cases positive <;> exact (Nat.add_right_cancel h).trans ih
  | moveMixed H p q forward _ _ ih =>
    have h := crossings_inContext H
      (if forward then ReidemeisterThree.signedWord true p q (!p)
        else ReidemeisterThree.signedWord false (!p) q p)
      (if forward then ReidemeisterThree.signedWord false (!p) q p
        else ReidemeisterThree.signedWord true p q (!p))
    simp only [pairs]
    cases forward <;> cases p <;> cases q <;> exact (Nat.add_right_cancel h).trans ih
  | recut r _ ih => exact (crossings_recut r).trans ih

/-- The all-quantum Hom retract after reducing each presented endpoint to a
crossingless diagram (F l.1346–1350). -/
def homRetract (left : BraidReduction D E) (right : BraidReduction F G)
    (hE : E.crossings = 0) (hG : G.crossings = 0) :
    GComplex.DeformationRetract (FoamCat.homComplex D.complex F.complex)
      (FoamCat.homComplex E.complex G.complex) :=
  FoamCat.homDeformationRetract left.equiv right.equiv
    (E.deg_eq_zero_of_crossings_eq_zero hE) (G.deg_eq_zero_of_crossings_eq_zero hG)

variable [Fintype C] [DecidableEq C] {a b : Arc P k C}

/-- The reduced comparison when the recorded final recuts are to the flat
matching objects themselves (F l.1257–1262, 1346–1350, 1383). -/
def matchingHomRetract (hT : Transcendental k P.teeVal)
    (left : BraidReduction D (.flat (MatchingModel.obj P a 0)))
    (right : BraidReduction E (.flat (MatchingModel.obj P b 0))) :
    GComplex.DeformationRetract (FoamCat.Reduced.homComplex D.complex E.complex)
      (Arc₀.homComplex hT a b) :=
  MatchingModel.homDeformationRetract hT left.equiv right.equiv

/-- A marked Lee homotopy lifts over the equivariant parameter when both
endpoint comparisons are given by placed reductions and their final matching
recuts. Each quantum shift is retained in those recuts (F l.1346–1354). -/
theorem homotopic_of_lee {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    {n m : ℤ} (left : BraidReduction D (.flat (MatchingModel.obj P a n)))
    (right : BraidReduction E (.flat (MatchingModel.obj P b m))) {f g : D.complex ⟶ E.complex}
    (h : Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
      ((Cx.map (FoamCat.readSpecialization P φ)).map g)) :
    Cx.Homotopic f g :=
  MatchingModel.homotopic_of_lee P φ hT hLee hScalar a b n m left.equiv right.equiv f g h

end BraidReduction
end ExoticS4.Gl2.Tangle

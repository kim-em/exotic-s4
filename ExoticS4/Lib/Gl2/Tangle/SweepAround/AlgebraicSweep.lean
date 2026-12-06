/- Signed sweep-around and the GM.4 collar-turn handoff (F lines 1756–1762). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SignedAssembly
public import ExoticS4.Lib.Gl2.Tangle.ForgetDegree
public import ExoticS4.Lib.Movie.CollarTurn

/-!
# Algebraic sweep-around

The signed comparison for an almost-braid presentation specifies the two
transfer representatives, their entry formulas and the actual reverse reading.
The common presentation uses supported matrices so corresponding intermediate
webs may carry different quantum shifts. Equality of the two supported matrices
implies equality of the original homogeneous chain maps by faithfulness.
The geometric conjugacy of MWW Proposition 3.2 then transports the result to
the original presentation in the same evaluator.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- The signed clips and common matrix presentation used for an almost-braid
transfer (MWW (3.1), lines 410–441, and Theorem 3.3, lines 709–752).
The equations are for the given evaluator and include both end decorations. -/
structure SignedAlmostBraidComparison (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)) where
  /-- The chosen front representative, with its signed movie homotopy. -/
  front : S.right.complex ⟶ S.left.complex
  /-- The normalized back representative and the inverse used to reverse it. -/
  back : Cx.HEquiv S.right.complex S.left.complex
  /-- The actual front movie evaluates to the chosen front representative. -/
  reads_front : Cx.Homotopic (S.front.map eventMap) front
  /-- The actual back movie evaluates to the chosen back representative. -/
  reads_back : Cx.Homotopic (S.back.map eventMap) back.hom
  /-- The reversed back movie evaluates to the computed inverse. -/
  reads_reverse : Cx.Homotopic (S.undoBack.map eventMap) back.inv
  /-- The common web summands after the entrance clips. -/
  source : Mat_ (SupportedCat P k Empty)
  /-- The common web summands before the exit clips. -/
  target : Mat_ (SupportedCat P k Empty)
  /-- External grade in the front source. -/
  frontSourceGrade : source.ι → ℤ
  /-- External grade in the front target. -/
  frontTargetGrade : target.ι → ℤ
  /-- External grade in the back source. -/
  backSourceGrade : source.ι → ℤ
  /-- External grade in the back target. -/
  backTargetGrade : target.ι → ℤ
  /-- The RIII comparison in common coordinates, including its signed agreement. -/
  middle : FilteredComparison frontSourceGrade backSourceGrade frontTargetGrade backTargetGrade
  /-- The normalized front entrance, including the R1 decoration. -/
  entrance : FoamCat.forgetDegree.mapMat_.obj S.right.complex.X ⟶ source
  /-- The normalized front exit, including the R1 decoration. -/
  exit : target ⟶ FoamCat.forgetDegree.mapMat_.obj S.left.complex.X
  /-- The number of spectator crossings in the retained half of an exterior state. -/
  halfSize : ℕ
  /-- Read the retained half-state in physical turnback bits at the source. -/
  sourceHalf : source.ι → Fin halfSize → Bool
  /-- Read the retained half-state in physical turnback bits at the target. -/
  targetHalf : target.ι → Fin halfSize → Bool
  /-- Entrance support lies in external grade zero in both diagrams. -/
  entrance_zero : ∀ i j, entrance i j ≠ 0 → frontSourceGrade j = 0 ∧ backSourceGrade j = 0
  /-- Exit support lies in external grade zero in both diagrams. -/
  exit_zero : ∀ j l, exit j l ≠ 0 → frontTargetGrade j = 0 ∧ backTargetGrade j = 0
  /-- Nonzero RIII paths preserve the retained half of the exterior resolution. -/
  preserves_half : Preserves sourceHalf targetHalf middle.front
  /-- The front entry formula after absorbing the R1 endpoint transport. -/
  front_entries : FoamCat.forgetDegree.mapMat_.map front.f = (entrance ≫ middle.front) ≫ exit
  /-- The back entry formula with both RII signs after the same transport. -/
  back_entries : FoamCat.forgetDegree.mapMat_.map back.hom.f =
    (signedEntrance entrance sourceHalf ≫ middle.back) ≫ signedExit exit targetHalf

namespace SignedAlmostBraidComparison

variable {S : TransferPair Event}
  {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}

private theorem forgetDegree_mat_injective {V W : Mat_ (FoamCat P k Empty)} :
    Function.Injective (FoamCat.forgetDegree.mapMat_.map (X := V) (Y := W)) :=
  fun f g h => Mat_.hom_ext f g fun i j => FoamCat.hom_ext (congrArg (fun m => (m i j).val) h)

/-- MWW Theorem 3.3 gives strict equality of the two chosen representatives. -/
theorem front_eq_back (H : SignedAlmostBraidComparison S eventMap) : H.front = H.back.hom :=
  Cx.hom_ext (forgetDegree_mat_injective
    (H.front_entries.trans ((signed_sweep_sandwich_eq H.middle H.entrance H.exit
      H.sourceHalf H.targetHalf H.entrance_zero H.exit_zero H.preserves_half).trans
      H.back_entries.symm)))

/-- The actual front and back movies use the same signed homotopy class. -/
theorem front_back_homotopic (H : SignedAlmostBraidComparison S eventMap) :
    Cx.Homotopic (S.front.map eventMap) (S.back.map eventMap) :=
  H.reads_front.trans ((Cx.Homotopic.of_eq H.front_eq_back).trans H.reads_back.symm)

/-- The specified back and reversed back movies cancel with sign +1
(MWW Corollary 3.4, lines 438–450). -/
theorem back_reverse_homotopic (H : SignedAlmostBraidComparison S eventMap) :
    Cx.Homotopic (S.back.map eventMap ≫ S.undoBack.map eventMap) (𝟙 S.right.complex) :=
  (H.reads_back.comp_left (S.undoBack.map eventMap)).trans
    ((H.reads_reverse.comp_right H.back.hom).trans H.back.hom_inv)

/-- The almost-braid sweep loop gives the positive identity. -/
theorem identityLaw (H : SignedAlmostBraidComparison S eventMap) : S.IdentityLaw eventMap :=
  S.identityLaw_of_front_back eventMap H.front_back_homotopic H.back_reverse_homotopic

end SignedAlmostBraidComparison

/-- MWW Proposition 3.2 and Corollary 3.4. The signed geometric hypothesis
identifies the original sweep with its almost-braid conjugate in the given
evaluator. The comparison for the almost-braid reading supplies the local
signed matrix and reverse-reading data. -/
theorem algebraic_sweepAround (S almostBraid : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (H : SignedAlmostBraidComparison almostBraid eventMap)
    (endpoint : Cx.HEquiv S.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (S.loop.map eventMap)
      (endpoint.hom ≫ almostBraid.loop.map eventMap ≫ endpoint.inv)) :
    S.IdentityLaw eventMap :=
  identity_of_conjugacy endpoint _ _ realizes_conjugacy H.identityLaw

end ExoticS4.Gl2.Tangle.SweepAround

namespace ExoticS4.Movie

open CategoryTheory ExoticS4.Gl2.Tangle

variable {R : Type} [CommRing R] {P : ExoticS4.Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- The leftover collar turn evaluates to the identity (F lines 1756–1762).
The geometric comparison identifies the actual fixed-link collar reading with
the signed sweep, including the boundary framing shifts. Both readings use
the same evaluator as the GM.4 collar-turn consumer. -/
theorem leftoverCollarTurn_eval_eq_id
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D : Diagram P k Empty} (turn : Gl2.Tangle.Movie Event D D)
    (sweep almostBraid : SweepAround.TransferPair Event)
    (endpoint : Cx.HEquiv D.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (H : SweepAround.SignedAlmostBraidComparison almostBraid eventMap)
    (braidEndpoint : Cx.HEquiv sweep.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (sweep.loop.map eventMap)
      (braidEndpoint.hom ≫ almostBraid.loop.map eventMap ≫ braidEndpoint.inv)) :
    Cx.Homotopic (turn.map eventMap) (𝟙 D.complex) :=
  collarTurn_eval_eq_id eventMap turn sweep endpoint realizes_sweep
    (SweepAround.algebraic_sweepAround sweep almostBraid eventMap H braidEndpoint
      realizes_conjugacy)

end ExoticS4.Movie

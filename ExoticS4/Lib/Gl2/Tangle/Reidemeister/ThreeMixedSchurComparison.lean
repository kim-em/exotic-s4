/- Exact mixed R3 Schur comparison and chain maps (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedOrdinaryComparison

/-!
# Mixed signed R3 Schur coefficients

The remaining entries are products of two signed saddles with the undotted
cap or cup and the inverse Gaussian pivot. The cap or cup cancels one pigment
factor. The pivot sign cancels the subtraction in Gaussian elimination.
The degree-zero length-two matching carries a negative cylinder between
the two reductions. The all-oriented matching carries the positive cylinder.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private noncomputable def mixedPosCapEdge (w p : Bool) (i : Fin 5) :
    signedCubeObject (P := P) (k := k) w p true (!p) (mixedCommonBits w p true i) ⟶
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  match p with
  | false => signedCubeArrow w false true true (mixedCommonBits w false true i)
      ((true, true), false) ≫ circleProjection w 0
  | true => signedCubeArrow w true true false (mixedCommonBits w true true i)
      ((false, true), true) ≫ circleProjection w 0

private theorem mixedPosCapEdge_actual (w p : Bool) (i : Fin 5) :
    (signedDeloopedComplex (P := P) (k := k) w p true (!p)).d
        (mixedCommonExpandedIndex w p true i) (signedSplitCircleIndex w p true (!p) true) =
      eqToHom (mixedCommonIndex_obj w p true i) ≫ mixedPosCapEdge w p i ≫
        eqToHom (mixedCircle_obj w p true true).symm := by
  rw [signedDelooped_d_apply]
  change (signedDeloopVertexIso w p true (!p)
        (signedIndex w p true (!p) (mixedCommonBits w p true i))).inv
      (mixedCommonExpandedIndex w p true i).2 PUnit.unit ≫
      (signedWord w p true (!p)).complex.d
        (signedIndex w p true (!p) (mixedCommonBits w p true i))
        (signedCircleIndex w p true (!p)) ≫
      (signedDeloopVertexIso w p true (!p) (signedCircleIndex w p true (!p))).hom PUnit.unit
        (signedSplitCircleIndex w p true (!p) true).2 = _
  erw [signedPlainIndex_inv, signedSplitCircleIndex_cap]
  cases p <;> simp [mixedPosCapEdge, signedCubeArrow, Category.assoc] <;> rfl

private theorem mixedPosIncomingEdge_actual (w p : Bool) (j : Fin 5) :
    (signedDeloopedComplex (P := P) (k := k) w p true (!p)).d
        (mixedIncomingIndex w p true) (mixedCommonExpandedIndex w p true j) =
      eqToHom (mixedIncoming_obj w p true) ≫
        signedCubeArrow w p true (!p) (mixedIncomingBits p true) (mixedCommonBits w p true j) ≫
          eqToHom (mixedCommonIndex_obj w p true j).symm := by
  rw [signedDelooped_d_apply]
  change (signedDeloopVertexIso w p true (!p)
        (signedIndex w p true (!p) (mixedIncomingBits p true))).inv
      (mixedIncomingIndex w p true).2 PUnit.unit ≫
    (signedWord w p true (!p)).complex.d
      (signedIndex w p true (!p) (mixedIncomingBits p true))
      (signedIndex w p true (!p) (mixedCommonBits w p true j)) ≫
    (signedDeloopVertexIso w p true (!p)
        (signedIndex w p true (!p) (mixedCommonBits w p true j))).hom
      PUnit.unit (mixedCommonExpandedIndex w p true j).2 = _
  erw [signedPlainIndex_inv, signedPlainIndex_hom]
  simp [signedCubeArrow, Category.assoc]

private theorem mixedPosSchur_actual (w p : Bool) (i j : Fin 5) :
    (mixedReducedCylinder (P := P) (k := k) w p true i).hom ≫
      (signedDeloopedComplex w p true (!p)).d (mixedCommonExpandedIndex w p true i)
        (signedSplitCircleIndex w p true (!p) true) ≫
      (mixedIncomingIso w p true).inv ≫
      (signedDeloopedComplex w p true (!p)).d (mixedIncomingIndex w p true)
        (mixedCommonExpandedIndex w p true j) ≫
      (mixedReducedCylinder w p true j).inv =
    (mixedCommonCylinder w p true i).hom ≫ mixedPosCapEdge w p i ≫
      (mixedIncomingLocalIso w p true).inv ≫
      signedCubeArrow w p true (!p) (mixedIncomingBits p true) (mixedCommonBits w p true j) ≫
      (mixedCommonCylinder w p true j).inv := by
  rw [mixedPosCapEdge_actual, mixedPosIncomingEdge_actual]
  simp [mixedReducedCylinder, mixedIncomingIso, Category.assoc]

private theorem mixedCubeMatrix_diagonal (w p q : Bool) (a b : (Bool × Bool) × Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) a b =
      Matrix.diagonal (fun σ => signedCubeMatrix (P := P) (k := k) w p q (!p) a b σ σ) := by
  rw [mixedCubeMatrix_eq_edgeMatrix]
  unfold mixedEdgeMatrix
  split
  next he => simp [he]
  next u v neg he =>
    cases neg <;> ext σ τ <;> by_cases h : σ = τ <;> simp [he, h]

private theorem mixedMiddleCap_inv_apply (w p : Bool) (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (mixedMiddleCapIso (P := P) (k := k) w p).inv.val σ τ =
      -Web.chi (τ = firstExpand w σ) := by
  change (mixedMiddleCap (P := P) (k := k) w p).val.transpose σ τ = _
  rw [mixedMiddleCap_val, Matrix.transpose_apply, positiveFirstMatrix_apply, eq_firstExpand_iff]

private theorem mixedPosCapEdge_val (w p : Bool) (i : Fin 5) :
    (mixedPosCapEdge (P := P) (k := k) w p i).val =
      signedCubeMatrix (P :=
    P) (k := k) w p true (!p) (mixedCommonBits w p true i) ((!p, true), p) ⬝
        (circleProjection w 0).val := by
  cases p <;> simp [mixedPosCapEdge, FoamCat.comp_val, signedCubeArrow_val]

private theorem mixedPosSchur_val (w p : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    ((mixedReducedCylinder (P := P) (k := k) w p true i).hom ≫
      (signedDeloopedComplex w p true (!p)).d (mixedCommonExpandedIndex w p true i)
        (signedSplitCircleIndex w p true (!p) true) ≫
      (mixedIncomingIso w p true).inv ≫
      (signedDeloopedComplex w p true (!p)).d (mixedIncomingIndex w p true)
        (mixedCommonExpandedIndex w p true j) ≫
      (mixedReducedCylinder w p true j).inv).val σ τ =
    let s := mixedCommonExpand w p true i σ
    let t := mixedCommonExpand w p true j τ
    signedCubeMatrix (P := P) (k := k) w p true (!p)
        (mixedCommonBits w p true i) ((!p, true), p) s s *
      ((circleProjection (P := P) (k := k) w 0).val s σ *
        ((mixedMiddleCapIso (P := P) (k := k) w p).inv.val σ t *
          signedCubeMatrix (P := P) (k := k) w p true (!p)
            (mixedIncomingBits p true) (mixedCommonBits w p true j) t t)) := by
  rw [mixedPosSchur_actual]
  rw [show ((mixedCommonCylinder (P := P) (k := k) w p true i).hom ≫ mixedPosCapEdge w p i ≫
      (mixedIncomingLocalIso w p true).inv ≫
      signedCubeArrow w p true (!p) (mixedIncomingBits p true) (mixedCommonBits w p true j) ≫
      (mixedCommonCylinder w p true j).inv) =
    (mixedCommonCylinder w p true i).hom ≫
      (mixedPosCapEdge w p i ≫ (mixedIncomingLocalIso w p true).inv ≫
        signedCubeArrow w p true (!p) (mixedIncomingBits p true) (mixedCommonBits w p true j)) ≫
      (mixedCommonCylinder w p true j).inv from by simp only [Category.assoc]]
  rw [mixedCommonCylinder_transport_apply]
  simp only [FoamCat.comp_val, mixedPosCapEdge_val, signedCubeArrow_val, Matrix.mul_assoc]
  have he (p : Bool) : (mixedIncomingLocalIso (P := P) (k := k) w p true).inv.val =
      (mixedMiddleCapIso (P := P) (k := k) w p).inv.val := by cases p <;> rfl
  rw [he]
  let s := mixedCommonExpand w p true i σ
  let t := mixedCommonExpand w p true j τ
  nth_rw 1 [
    mixedCubeMatrix_diagonal w p true (mixedCommonBits w p true i) ((!p, true), p)]
  nth_rw 1 [
    mixedCubeMatrix_diagonal w p true (mixedIncomingBits p true) (mixedCommonBits w p true j)]
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  erw [Finset.sum_eq_single σ]
  · rw [Matrix.mul_diagonal]
  · intro z _ hz
    simp [circleProjection_apply, mixedCommonExpand_boundary, Web.chi, Ne.symm hz]
  · simp

private noncomputable def mixedNegCupEdge (w p : Bool) (j : Fin 5) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      signedCubeObject w p false (!p) (mixedCommonBits w p false j) :=
  match p with
  | false => circleInclusion w 0 ≫
      signedCubeArrow w false false true ((true, false), false) (mixedCommonBits w false false j)
  | true => circleInclusion w 0 ≫
      signedCubeArrow w true false false ((false, false), true) (mixedCommonBits w true false j)

private theorem mixedNegCupEdge_actual (w p : Bool) (j : Fin 5) :
    (signedDeloopedComplex (P := P) (k := k) w p false (!p)).d
        (signedSplitCircleIndex w p false (!p) false) (mixedCommonExpandedIndex w p false j) =
      eqToHom (mixedCircle_obj w p false false) ≫ mixedNegCupEdge w p j ≫
        eqToHom (mixedCommonIndex_obj w p false j).symm := by
  rw [signedDelooped_d_apply]
  change (signedDeloopVertexIso w p false (!p) (signedCircleIndex w p false (!p))).inv
      (signedSplitCircleIndex w p false (!p) false).2 PUnit.unit ≫
      (signedWord w p false (!p)).complex.d (signedCircleIndex w p false (!p))
        (signedIndex w p false (!p) (mixedCommonBits w p false j)) ≫
      (signedDeloopVertexIso w p false (!p)
        (signedIndex w p false (!p) (mixedCommonBits w p false j))).hom PUnit.unit
          (mixedCommonExpandedIndex w p false j).2 = _
  erw [signedSplitCircleIndex_cup, signedPlainIndex_hom]
  cases p <;> simp [mixedNegCupEdge, signedCubeArrow, Category.assoc] <;> rfl

private theorem mixedNegOutgoingEdge_actual (w p : Bool) (i : Fin 5) :
    (signedDeloopedComplex (P := P) (k := k) w p false (!p)).d
        (mixedCommonExpandedIndex w p false i) (mixedOutgoingIndex w p false) =
      eqToHom (mixedCommonIndex_obj w p false i) ≫
        signedCubeArrow w p false (!p) (mixedCommonBits w p false i) (mixedOutgoingBits p false) ≫
          eqToHom (mixedOutgoing_obj w p false).symm := by
  rw [signedDelooped_d_apply]
  change (signedDeloopVertexIso w p false (!p)
        (signedIndex w p false (!p) (mixedCommonBits w p false i))).inv
      (mixedCommonExpandedIndex w p false i).2 PUnit.unit ≫
    (signedWord w p false (!p)).complex.d
      (signedIndex w p false (!p) (mixedCommonBits w p false i))
      (signedIndex w p false (!p) (mixedOutgoingBits p false)) ≫
    (signedDeloopVertexIso w p false (!p)
      (signedIndex w p false (!p) (mixedOutgoingBits p false))).hom
        PUnit.unit (mixedOutgoingIndex w p false).2 = _
  erw [signedPlainIndex_inv, signedPlainIndex_hom]
  simp [signedCubeArrow, Category.assoc]

private theorem mixedNegSchur_actual (w p : Bool) (i j : Fin 5) :
    (mixedReducedCylinder (P := P) (k := k) w p false i).hom ≫
      (signedDeloopedComplex w p false (!p)).d (mixedCommonExpandedIndex w p false i)
        (mixedOutgoingIndex w p false) ≫
      (mixedOutgoingIso w p false).inv ≫
      (signedDeloopedComplex w p false (!p)).d (signedSplitCircleIndex w p false (!p) false)
        (mixedCommonExpandedIndex w p false j) ≫
      (mixedReducedCylinder w p false j).inv =
    (mixedCommonCylinder w p false i).hom ≫
      signedCubeArrow w p false (!p) (mixedCommonBits w p false i) (mixedOutgoingBits p false) ≫
        (mixedOutgoingLocalIso w p false).inv ≫ mixedNegCupEdge w p j ≫
          (mixedCommonCylinder w p false j).inv := by
  rw [mixedNegOutgoingEdge_actual, mixedNegCupEdge_actual]
  simp [mixedReducedCylinder, mixedOutgoingIso, Category.assoc]

private theorem mixedMiddleCup_inv_apply (w p : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    (mixedMiddleCupIso (P := P) (k := k) w p).inv.val σ τ =
      -Web.chi (σ = firstExpand w τ) := by
  change (mixedMiddleCup (P := P) (k := k) w p).val.transpose σ τ = _
  rw [mixedMiddleCup_val, Matrix.transpose_apply, negativeSecondMatrix_apply, eq_firstExpand_iff]

private theorem mixedNegCupEdge_val (w p : Bool) (j : Fin 5) :
    (mixedNegCupEdge (P := P) (k := k) w p j).val =
      (circleInclusion w 0).val ⬝
        signedCubeMatrix (P := P) (k := k) w p false (!p) ((!p, false), p)
      (mixedCommonBits w p false j) := by
  cases p <;> simp [mixedNegCupEdge, FoamCat.comp_val, signedCubeArrow_val]

private theorem mixedNegSchur_val (w p : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    ((mixedReducedCylinder (P := P) (k := k) w p false i).hom ≫
      (signedDeloopedComplex w p false (!p)).d (mixedCommonExpandedIndex w p false i)
        (mixedOutgoingIndex w p false) ≫
      (mixedOutgoingIso w p false).inv ≫
      (signedDeloopedComplex w p false (!p)).d (signedSplitCircleIndex w p false (!p) false)
        (mixedCommonExpandedIndex w p false j) ≫
      (mixedReducedCylinder w p false j).inv).val σ τ =
    let s := mixedCommonExpand w p false i σ
    let t := mixedCommonExpand w p false j τ
    signedCubeMatrix (P := P) (k := k) w p false (!p)
        (mixedCommonBits w p false i) (mixedOutgoingBits p false) s s *
      ((mixedMiddleCupIso (P := P) (k := k) w p).inv.val s τ *
        ((circleInclusion (P := P) (k := k) w 0).val τ t *
          signedCubeMatrix (P := P) (k := k) w p false (!p)
            ((!p, false), p) (mixedCommonBits w p false j) t t)) := by
  rw [mixedNegSchur_actual]
  rw [show ((mixedCommonCylinder (P := P) (k := k) w p false i).hom ≫
      signedCubeArrow w p false (!p) (mixedCommonBits w p false i) (mixedOutgoingBits p false) ≫
        (mixedOutgoingLocalIso w p false).inv ≫ mixedNegCupEdge w p j ≫
          (mixedCommonCylinder w p false j).inv) =
    (mixedCommonCylinder w p false i).hom ≫
      (signedCubeArrow w p false (!p) (mixedCommonBits w p false i) (mixedOutgoingBits p false) ≫
        (mixedOutgoingLocalIso w p false).inv ≫ mixedNegCupEdge w p j) ≫
          (mixedCommonCylinder w p false j).inv from by simp only [Category.assoc]]
  rw [mixedCommonCylinder_transport_apply]
  simp only [FoamCat.comp_val, mixedNegCupEdge_val, signedCubeArrow_val]
  have he (p : Bool) : (mixedOutgoingLocalIso (P := P) (k := k) w p false).inv.val =
      (mixedMiddleCupIso (P := P) (k := k) w p).inv.val := by cases p <;> rfl
  rw [he]
  nth_rw 1 [
    mixedCubeMatrix_diagonal w p false (mixedCommonBits w p false i) (mixedOutgoingBits p false)]
  nth_rw 1 [
    mixedCubeMatrix_diagonal w p false ((!p, false), p) (mixedCommonBits w p false j)]
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  erw [Finset.sum_eq_single τ]
  · rw [Matrix.mul_diagonal]
  · intro z _ hz
    simp [Matrix.mul_diagonal, circleInclusion_apply, mixedCommonExpand_boundary, Web.chi,
      Ne.symm hz]
  · simp


private def mixedOwnCorner (w p q : Bool) (i j : Fin 5) : Prop :=
  if q then i = (if w then 3 else 2) ∧ j = mixedDegreeZeroTurnbacks (if w then p else !p) true
  else i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧ j = (if w then 3 else 2)

private instance (w p q : Bool) (i j : Fin 5) : Decidable (mixedOwnCorner w p q i j) := by
  cases q <;> unfold mixedOwnCorner <;> dsimp <;> infer_instance

private def mixedSchurCode (w p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) : Option (Bool ×
      Bool) :=
  let a := mixedCommonBits w p q i
  let b := mixedCommonBits w p q j
  let s := mixedFiniteEncoding w p q i σ
  let t := mixedFiniteEncoding w p q j σ
  let circ := ((!p, q), p)
  if q then
    match mixedEdgeSpec w p q a circ, mixedEdgeSpec w p q (mixedIncomingBits p q) b with
    | some (u, v, neg), some (u', v', neg') =>
      if s u = s v ∧ t = firstExpand w σ ∧ t u' = t v' then some (neg != neg', t u') else none
    | _, _ => none
  else
    match mixedEdgeSpec w p q a (mixedOutgoingBits p q), mixedEdgeSpec w p q circ b with
    | some (u, v, neg), some (u', v', neg') =>
      if s = firstExpand w σ ∧ s u = s v ∧ t u' = t v' then some (neg != neg', s u) else none
    | _, _ => none

private def mixedRetainedCode (w p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) : Option (Bool
      × Bool) :=
  if mixedOwnCorner w p q i j then mixedSchurCode w p q i j σ else mixedOrdinaryCode w p q i j σ

/-- Conjugation by the signed cylinder changes an edge when exactly one end is negated. -/
def mixedComparisonNeg (p q : Bool) (i j : Fin 5) : Bool :=
  (i == mixedDegreeZeroTurnbacks p q) != (j == mixedDegreeZeroTurnbacks p q)

private theorem mixedRetainedCode_signed_compare (p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) :
    mixedRetainedCode true p q i j σ =
      (mixedRetainedCode false (!p) q i j σ).map
        (fun t => (t.1 != mixedComparisonNeg p q i j, t.2)) := by
  decide +revert

private theorem mixedOwnCorner_no_ordinary_edge (w p q : Bool) (i j : Fin 5)
    (h : mixedOwnCorner w p q i j) :
    mixedEdgeSpec w p q (mixedCommonBits w p q i) (mixedCommonBits w p q j) = none := by
  decide +revert

private theorem circleAdm_iff (w : Bool) (s : Arcs → Bool) :
    (resolution w true false true).Adm s ↔
      ∀ a : Arcs, (∀ i : Fin 3, (if i = 2 then Sum.inr i else .inl (.inl i)) ≠ a) →
        s (successor w true false true a) = s a := by
  simp [Web.Adm, resolution_out, resolution_next, Set.mem_range]

private theorem firstExpandAdm_iff (w : Bool) (s : Arcs → Bool) :
    (resolution w true true true).Adm s ↔
      ∀ a : Arcs, (∀ i : Fin 3, (if i = 2 then Sum.inr i else .inl (.inl i)) ≠ a) →
        s (successor w true true true a) = s a := by
  simp [Web.Adm, resolution_out, resolution_next, Set.mem_range]

private theorem mixedPosCircleValid (w p : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    let s := mixedFiniteEncoding w p true i σ
    ((mixedEdgeSpec w p true (mixedCommonBits w p true i) ((!p, true), p)).map
      (fun (u, v, _) => decide (s u = s v →
        (∀ a : Arcs, (∀ i : Fin 3, (if i = 2 then Sum.inr i else .inl (.inl i)) ≠ a) →
          s (successor w true false true a) = s a) ∧ s u = s (.inl (.inl 2))))).getD true =
      true := by
  decide +revert

private theorem mixedNegCircleValid (w p : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    let s := mixedFiniteEncoding w p false i σ
    ((mixedEdgeSpec w p false ((!p, false), p) (mixedCommonBits w p false i)).map
      (fun (u, v, _) => decide (s u = s v →
        (∀ a : Arcs, (∀ i : Fin 3, (if i = 2 then Sum.inr i else .inl (.inl i)) ≠ a) →
          s (successor w true false true a) = s a) ∧ s u = s (.inl (.inl 2))))).getD true =
      true := by
  decide +revert

private theorem mixedPosIncomingValid (w p : Bool) (j : Fin 5) (σ : Fin 3 → Bool) :
    let t := mixedFiniteEncoding w p true j σ
    ((mixedEdgeSpec w p true (mixedIncomingBits p true) (mixedCommonBits w p true j)).map
      (fun (u, v, _) => decide (t = firstExpand w σ → t u = t v →
        ∀ a : Arcs, (∀ i : Fin 3, (if i = 2 then Sum.inr i else .inl (.inl i)) ≠ a) →
          t (successor w true true true a) = t a))).getD true = true := by
  decide +revert

private theorem mixedIncomingMask (p : Bool) :
    let b := mixedIncomingBits p true
    ((smoothingIndex p b.1.1, smoothingIndex true b.1.2),
      smoothingIndex (!p) b.2) = ((true, true), true) := by
  decide +revert

private theorem mixedNegativeCircleMask (p : Bool) :
    let b := ((!p, false), p)
    ((smoothingIndex p b.1.1, smoothingIndex false b.1.2),
      smoothingIndex (!p) b.2) = ((true, false), true) := by
  decide +revert

private theorem mixedCubeMatrix_diag_none (w p q : Bool) (a b : (Bool × Bool) × Bool)
    (s : Arcs → Bool) (he : mixedEdgeSpec w p q a b = none) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) a b s s = 0 := by
  rw [mixedCubeMatrix_eq_edgeMatrix]
  simp [mixedEdgeMatrix, he]

private theorem mixedCubeMatrix_diag_some (w p q : Bool) (a b : (Bool × Bool) × Bool)
    (s : Arcs → Bool) (u v : Arcs) (neg : Bool) (he : mixedEdgeSpec w p q a b = some (u, v, neg)) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) a b s s =
      Web.chi ((resolution w (smoothingIndex p a.1.1) (smoothingIndex q a.1.2)
        (smoothingIndex (!p) a.2)).Adm s ∧ s u = s v) *
        mixedCodeScalar P (some (neg, s u)) := by
  rw [mixedCubeMatrix_eq_edgeMatrix]
  cases neg <;> simp [mixedEdgeMatrix, he, mixedCodeScalar]

omit [Invertible (2 : R)] in
private theorem mixedCap_cancel (neg neg' c d : Bool) :
    -(mixedCodeScalar P (some (neg, c)) *
        ((↑(P.r c)⁻¹ : R) * (-1 * mixedCodeScalar P (some (neg', d))))) =
      mixedCodeScalar P (some (neg != neg', d)) := by
  have hu : (P.r c : R) * ↑(P.r c)⁻¹ = 1 := Units.mul_inv _
  cases neg <;> cases neg' <;> simp [mixedCodeScalar, ← mul_assoc, hu]

omit [Invertible (2 : R)] in
private theorem mixedCup_cancel (neg neg' c d : Bool) :
    -(mixedCodeScalar P (some (neg, c)) *
        (-1 * ((↑(P.r d)⁻¹ : R) * mixedCodeScalar P (some (neg', d))))) =
      mixedCodeScalar P (some (neg != neg', c)) := by
  have hu : (↑(P.r d)⁻¹ : R) * ↑(P.r d) = 1 := Units.inv_mul _
  cases neg <;> cases neg' <;> simp [mixedCodeScalar, hu]

private theorem mixedPosSchur_diag_code (w p : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) :
    -((mixedReducedCylinder (P := P) (k := k) w p true i).hom ≫
      (signedDeloopedComplex w p true (!p)).d (mixedCommonExpandedIndex w p true i)
        (signedSplitCircleIndex w p true (!p) true) ≫
      (mixedIncomingIso w p true).inv ≫
      (signedDeloopedComplex w p true (!p)).d (mixedIncomingIndex w p true)
        (mixedCommonExpandedIndex w p true j) ≫
      (mixedReducedCylinder w p true j).inv).val σ σ =
    mixedCodeScalar P (mixedSchurCode w p true i j σ) := by
  classical
  rw [mixedPosSchur_val]
  simp only [mixedSchurCode, ↓reduceIte, mixedFiniteEncoding_eq]
  simp only [mixedMiddleCap_inv_apply, circleProjection_apply, mixedCommonExpand_boundary,
      and_true]
  cases h₁ : mixedEdgeSpec w p true (mixedCommonBits w p true i) ((!p, true), p) with
  | none => simp [mixedCubeMatrix_diag_none _ _ _ _ _ _ h₁, mixedCodeScalar]
  | some e =>
    rcases e with ⟨u,v,neg⟩
    cases h₂ : mixedEdgeSpec w p true (mixedIncomingBits p true) (mixedCommonBits w p true j) with
    | none => simp [mixedCubeMatrix_diag_none _ _ _ _ _ _ h₂, mixedCodeScalar]
    | some e' =>
      rcases e' with ⟨u',v',neg'⟩
      let s := mixedCommonExpand w p true i σ
      let t := mixedCommonExpand w p true j σ
      rw [mixedCubeMatrix_diag_some _ _ _ _ _ _ _ _ _ h₁,
        mixedCubeMatrix_diag_some _ _ _ _ _ _ _ _ _ h₂]
      have ha : (resolution w (smoothingIndex p (mixedCommonBits w p true i).1.1)
          (smoothingIndex true (mixedCommonBits w p true i).1.2)
          (smoothingIndex (!p) (mixedCommonBits w p true i).2)).Adm s :=
        mixedCommonExpand_adm w p true i σ
      by_cases hs : s u = s v
      · by_cases ht : t = firstExpand w σ
        · by_cases ht' : t u' = t v'
          · have hc : (resolution w true false true).Adm s ∧ s u = s (.inl (.inl 2)) := by
              have hv := mixedPosCircleValid w p i σ
              simp only [h₁, Option.map_some, Option.getD_some, decide_eq_true_eq,
                ← circleAdm_iff, mixedFiniteEncoding_eq] at hv
              exact hv hs
            have hb : (resolution w true true true).Adm t := by
              have hv := mixedPosIncomingValid w p j σ
              simp only [h₂, Option.map_some, Option.getD_some, decide_eq_true_eq,
                ← firstExpandAdm_iff, mixedFiniteEncoding_eq] at hv
              exact hv ht ht'
            have hm :=
    congrArg (fun b : (Bool × Bool) × Bool => (resolution w b.1.1 b.1.2 b.2).Adm t)
              (mixedIncomingMask p)
            rw [← hm] at hb
            change (resolution w (smoothingIndex p (mixedIncomingBits p true).1.1)
              (smoothingIndex true (mixedIncomingBits p true).1.2)
              (smoothingIndex (!p) (mixedIncomingBits p true).2)).Adm t at hb
            have ha' := And.intro ha hs
            have hb' := And.intro hb ht'
            simp only [← show s = mixedCommonExpand w p true i σ from rfl,
              ← show t = mixedCommonExpand w p true j σ from rfl]
            rw [Web.chi_pos ha', Web.chi_pos hb', Web.chi_pos hc.1, Web.chi_pos ht, ← hc.2]
            rw [ite_eq_left (And.intro hs (And.intro ht ht'))]
            simp only [one_mul]
            exact mixedCap_cancel (P := P) neg neg' (s u) (t u')
          · simp [t, ht', Web.chi, mixedCodeScalar]
        · simp [t, ht, Web.chi, mixedCodeScalar]
      · simp [s, hs, Web.chi, mixedCodeScalar]

private theorem mixedNegSchur_diag_code (w p : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) :
    -((mixedReducedCylinder (P := P) (k := k) w p false i).hom ≫
      (signedDeloopedComplex w p false (!p)).d (mixedCommonExpandedIndex w p false i)
        (mixedOutgoingIndex w p false) ≫
      (mixedOutgoingIso w p false).inv ≫
      (signedDeloopedComplex w p false (!p)).d (signedSplitCircleIndex w p false (!p) false)
        (mixedCommonExpandedIndex w p false j) ≫
      (mixedReducedCylinder w p false j).inv).val σ σ =
    mixedCodeScalar P (mixedSchurCode w p false i j σ) := by
  classical
  rw [mixedNegSchur_val]
  simp only [mixedSchurCode, Bool.false_eq_true, ↓reduceIte, mixedFiniteEncoding_eq]
  simp only [mixedMiddleCup_inv_apply, circleInclusion_apply, mixedCommonExpand_boundary, and_true]
  cases h₁ : mixedEdgeSpec w p false (mixedCommonBits w p false i) (mixedOutgoingBits p false) with
  | none => simp [mixedCubeMatrix_diag_none _ _ _ _ _ _ h₁, mixedCodeScalar]
  | some e =>
    rcases e with ⟨u,v,neg⟩
    cases h₂ : mixedEdgeSpec w p false ((!p, false), p) (mixedCommonBits w p false j) with
    | none => simp [mixedCubeMatrix_diag_none _ _ _ _ _ _ h₂, mixedCodeScalar]
    | some e' =>
      rcases e' with ⟨u',v',neg'⟩
      let s := mixedCommonExpand w p false i σ
      let t := mixedCommonExpand w p false j σ
      rw [mixedCubeMatrix_diag_some _ _ _ _ _ _ _ _ _ h₁,
        mixedCubeMatrix_diag_some _ _ _ _ _ _ _ _ _ h₂]
      have ha : (resolution w (smoothingIndex p (mixedCommonBits w p false i).1.1)
          (smoothingIndex false (mixedCommonBits w p false i).1.2)
          (smoothingIndex (!p) (mixedCommonBits w p false i).2)).Adm s :=
        mixedCommonExpand_adm w p false i σ
      by_cases hs : s = firstExpand w σ
      · by_cases hs' : s u = s v
        · by_cases ht : t u' = t v'
          · have hc : (resolution w true false true).Adm t ∧ t u' = t (.inl (.inl 2)) := by
              have hv := mixedNegCircleValid w p j σ
              simp only [h₂, Option.map_some, Option.getD_some, decide_eq_true_eq,
                ← circleAdm_iff, mixedFiniteEncoding_eq] at hv
              exact hv ht
            have hm :=
    congrArg (fun b : (Bool × Bool) × Bool => (resolution w b.1.1 b.1.2 b.2).Adm t)
              (mixedNegativeCircleMask p)
            have hb : (resolution w (smoothingIndex p !p) (smoothingIndex false false)
                (smoothingIndex (!p) p)).Adm t := hm.mpr hc.1
            have ha' := And.intro ha hs'
            have hb' := And.intro hb ht
            simp only [← show s = mixedCommonExpand w p false i σ from rfl,
              ← show t = mixedCommonExpand w p false j σ from rfl]
            rw [Web.chi_pos ha', Web.chi_pos hb', Web.chi_pos hc.1, Web.chi_pos hs, ← hc.2]
            rw [ite_eq_left (And.intro hs (And.intro hs' ht))]
            simp only [one_mul]
            exact mixedCup_cancel (P := P) neg neg' (s u) (t u')
          · simp [t, ht, Web.chi, mixedCodeScalar]
        · simp [s, hs', Web.chi, mixedCodeScalar]
      · simp [s, hs, Web.chi, mixedCodeScalar]

private theorem mixedSub_val {A B : FoamCat P k (Fin 3)} (f g : A ⟶ B) :
    (f - g).val = f.val - g.val := by
  simp only [sub_eq_add_neg, FoamCat.add_val, FoamCat.neg_val]

private theorem mixedReducedDiff_diag_code (w p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) :
    (mixedReducedDiff (P := P) (k := k) w p q i j).val σ σ =
      mixedCodeScalar P (mixedRetainedCode w p q i j σ) := by
  by_cases h : mixedOwnCorner w p q i j
  · simp only [mixedRetainedCode, h, ite_true]
    have he := mixedOwnCorner_no_ordinary_edge w p q i j h
    cases q
    · rw [mixedReducedDiff, mixedReduced_d_negativeMiddle]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, mixedSub_val, Matrix.sub_apply,
        Category.assoc]
      rw [mixedExpandedEntry_common_coeff, mixedCubeMatrix_eq_edgeMatrix]
      simp only [mixedEdgeMatrix, he, Matrix.zero_apply, zero_sub]
      exact mixedNegSchur_diag_code w p i j σ
    · rw [mixedReducedDiff, mixedReduced_d_positiveMiddle]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, mixedSub_val, Matrix.sub_apply,
        Category.assoc]
      rw [mixedExpandedEntry_common_coeff, mixedCubeMatrix_eq_edgeMatrix]
      simp only [mixedEdgeMatrix, he, Matrix.zero_apply, zero_sub]
      exact mixedPosSchur_diag_code w p i j σ
  · simp only [mixedRetainedCode, h, ite_false]
    have hn : if q then ¬ (i = (if w then 3 else 2) ∧
      j = mixedDegreeZeroTurnbacks (if w then p else !p) true)
      else ¬ (i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧
      j = (if w then 3 else 2)) := by
      cases q <;> simpa [mixedOwnCorner] using h
    rw [mixedReducedDiff_off_corner _ _ _ _ _ hn, mixedCubeMatrix_common_diag_code]

omit [Invertible (2 : R)] in
private theorem mixedCodeScalar_map_neg (neg : Bool) (c : Option (Bool × Bool)) :
    mixedCodeScalar P (c.map (fun t => (t.1 != neg, t.2))) =
      (bif neg then -mixedCodeScalar P c else mixedCodeScalar P c) := by
  rcases c with _ | ⟨b, d⟩
  · cases neg <;> simp [mixedCodeScalar]
  · cases neg <;> cases b <;> simp [mixedCodeScalar]

/-- The actual differentials agree after conjugation by the signed cylinders. -/
theorem mixedReducedDiff_signed_compare (p q : Bool) (i j : Fin 5) :
    (mixedReducedDiff (P := P) (k := k) true p q i j).val =
      bif mixedComparisonNeg p q i j then
        -(mixedReducedDiff (P := P) (k := k) false (!p) q i j).val
      else (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    rw [show (bif mixedComparisonNeg p q i j then
        -(mixedReducedDiff (P := P) (k := k) false (!p) q i j).val
      else (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val) σ σ =
      bif mixedComparisonNeg p q i j then
        -(mixedReducedDiff (P := P) (k := k) false (!p) q i j).val σ σ
      else (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val σ σ from by
        cases mixedComparisonNeg p q i j <;> rfl]
    rw [mixedReducedDiff_diag_code, mixedReducedDiff_diag_code,
      mixedRetainedCode_signed_compare, mixedCodeScalar_map_neg]
  · rw [normalHom_offDiagonal (mixedReducedDiff true p q i j) σ τ h]
    cases mixedComparisonNeg p q i j <;>
      simp [normalHom_offDiagonal (mixedReducedDiff (P := P) (k := k) false (!p) q i j) σ τ h]


private def mixedChart (i : Fin 5) (n : ℤ) : FoamCat P k (Fin 3) :=
  ⟨Fin 3, normalWeb i, n⟩

private def mixedSignIso {A B : FoamCat P k (Fin 3)} (neg : Bool) (e : A ≅ B) : A ≅ B :=
  if neg then
    { hom := -e.hom
      inv := -e.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  else e

private theorem mixedChart_comm {i j : Fin 5} {s t u v : ℤ}
    (hs : s = u) (ht : t = v)
    (f : mixedChart (P := P) (k := k) i s ⟶ mixedChart j t)
    (g : mixedChart (P := P) (k := k) i u ⟶ mixedChart j v)
    (ni nj : Bool) (h : f.val = bif ni != nj then -g.val else g.val) :
    f ≫ (mixedSignIso nj (eqToIso (congrArg (mixedChart j) ht))).hom =
      (mixedSignIso ni (eqToIso (congrArg (mixedChart i) hs))).hom ≫ g := by
  subst u
  subst v
  cases ni <;> cases nj <;>
    apply FoamCat.hom_ext <;>
    simp [mixedSignIso, Preadditive.comp_neg, Preadditive.neg_comp, FoamCat.neg_val, h] at *

/-- The two retained cylinders with the sign on the length-two matching. -/
def mixedSignedTermwiseComparison (p q : Bool) (i : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) true p q).X.X (mixedCommonIndex true p q i) ≅
      (mixedReducedComplex false (!p) q).X.X (mixedCommonIndex false (!p) q i) :=
  let e := eqToIso
    (congrArg (fun n => (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)))
      (mixedCommonDegree_eq p q i).symm)
  (mixedReducedCylinder true p q i).symm ≪≫
    (if i == mixedDegreeZeroTurnbacks p q then
      { hom := -e.hom
        inv := -e.inv
        hom_inv_id := by simp
        inv_hom_id := by simp }
    else e) ≪≫ mixedReducedCylinder false (!p) q i

/-- The cylinder sign leaves the all-oriented coordinate unchanged. -/
theorem mixedSignedTermwiseComparison_oriented (p q : Bool) :
    mixedSignedTermwiseComparison (P := P) (k := k) p q 4 = mixedTermwiseComparison p q 4 := by
  have h : ((4 : Fin 5) == mixedDegreeZeroTurnbacks p q) = false := by decide +revert
  simp [mixedSignedTermwiseComparison, mixedTermwiseComparison, h]

private theorem mixed_transport_comm {A : Type*} [Category A]
    {L₁ L₂ R₁ R₂ X₁ X₂ Y₁ Y₂ : A}
    (l₁ : L₁ ≅ X₁) (l₂ : L₂ ≅ X₂) (r₁ : R₁ ≅ Y₁) (r₂ : R₂ ≅ Y₂)
    (c₁ : L₁ ≅ R₁) (c₂ : L₂ ≅ R₂) (d : X₁ ⟶ X₂) (e : Y₁ ⟶ Y₂)
    (h : (l₁.hom ≫ d ≫ l₂.inv) ≫ c₂.hom = c₁.hom ≫ r₁.hom ≫ e ≫ r₂.inv) :
    d ≫ (l₂.symm ≪≫ c₂ ≪≫ r₂).hom = (l₁.symm ≪≫ c₁ ≪≫ r₁).hom ≫ e := by
  have he := congrArg (fun f => l₁.inv ≫ f ≫ r₂.hom) h
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using he

private theorem mixedSignedTermwiseComparison_comm (p q : Bool) (i j : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) true p q).d (mixedCommonIndex true p q i)
      (mixedCommonIndex true p q j) ≫ (mixedSignedTermwiseComparison p q j).hom =
    (mixedSignedTermwiseComparison p q i).hom ≫ (mixedReducedComplex false (!p) q).d
      (mixedCommonIndex false (!p) q i) (mixedCommonIndex false (!p) q j) := by
  exact mixed_transport_comm (mixedReducedCylinder true p q i) (mixedReducedCylinder true p q j)
    (mixedReducedCylinder false (!p) q i) (mixedReducedCylinder false (!p) q j) _ _ _ _
    (mixedChart_comm (mixedCommonDegree_eq p q i).symm (mixedCommonDegree_eq p q j).symm
      (mixedReducedDiff true p q i j) (mixedReducedDiff false (!p) q i j)
      (i == mixedDegreeZeroTurnbacks p q) (j == mixedDegreeZeroTurnbacks p q)
      (mixedReducedDiff_signed_compare p q i j))

/-- The five common coordinates enumerate each signed Gaussian complement. -/
def mixedReducedCoordinates (w p q : Bool) :
    Fin 5 ≃ (mixedReducedComplex (P := P) (k := k) w p q).X.ι :=
  Equiv.ofBijective (mixedCommonIndex w p q) (mixedCommonIndex_bijective w p q)

/-- Each Gaussian complement, reindexed on its five common labels. -/
def mixedCoordinatesComplex (w p q : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.reindex (mixedReducedComplex w p q) (Fin 5) (mixedReducedCoordinates w p q)

/-- The two indexed reductions are chain isomorphic by the signed cylinders. -/
def mixedCoordinatesIso (p q : Bool) :
    mixedCoordinatesComplex (P := P) (k := k) true p q ≅
      mixedCoordinatesComplex false (!p) q :=
  Cx.coordinateIso _ _ (Equiv.refl (Fin 5)) (mixedSignedTermwiseComparison p q)
    (by
      intro i
      change (mixedReducedComplex (P := P) (k := k) false (!p) q).deg
        (mixedCommonIndex false (!p) q i) =
          (mixedReducedComplex (P := P) (k := k) true p q).deg (mixedCommonIndex true p q i)
      rw [mixedCommonIndex_deg, mixedCommonIndex_deg, mixedCommonDegree_eq])
    (by
      intro i j
      exact mixedSignedTermwiseComparison_comm p q i j)

/-- The actual five-term signed Gaussian complements are chain isomorphic. -/
def mixedReducedIso (p q : Bool) : mixedReducedComplex (P := P) (k := k) true p q ≅
    mixedReducedComplex false (!p) q :=
  (Cx.reindexIso (mixedReducedComplex true p q) (Fin 5) (mixedReducedCoordinates true p q)).symm ≪≫
    mixedCoordinatesIso p q ≪≫
    Cx.reindexIso (mixedReducedComplex false (!p) q) (Fin 5) (mixedReducedCoordinates false (!p) q)

/-- Both mixed braid R3 maps and their inverse homotopies. -/
def mixedEquiv (p q : Bool) :
    Cx.HEquiv (signedWord (P := P) (k := k) true p q (!p)).complex
      (signedWord false (!p) q (!!p)).complex :=
  (mixedReductionEquiv true p q).trans
    ((Cx.HEquiv.ofIso (mixedReducedIso p q)).trans (mixedReductionEquiv false (!p) q).symm)

end ExoticS4.Gl2.Tangle.ReidemeisterThree

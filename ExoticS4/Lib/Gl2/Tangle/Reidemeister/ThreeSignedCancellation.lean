/- Indexed mixed R3 cancellation coordinates (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedFirstPivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedLastPivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeCancellation

/-!
# Indexed mixed R3 contractions

Ordinary and circle summands carry explicit equality transports. The circle
components under these transports are the named cap projection and cup
inclusion on the common nine-arc presentation. Two Gaussian eliminations
then retain the actual Schur differentials and give explicit homotopy
equivalences to five-term complexes.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- An ordinary signed resolution retains its singleton family under delooping. -/
theorem signedDeloopedVertex_plain (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι)
    (h : i ≠ signedCircleIndex w p q r) :
    signedDeloopedVertex w p q r i =
      (Mat_.embedding (FoamCat P k (Fin 3))).obj ((signedWord w p q r).complex.X.X i) :=
  ite_eq_right h

/-- The actual summand at an ordinary signed resolution. -/
def signedPlainIndex (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι)
    (h : i ≠ signedCircleIndex w p q r) :
    (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι :=
  ⟨i, cast (congrArg Mat_.ι (signedDeloopedVertex_plain w p q r i h)).symm PUnit.unit⟩

/-- The circle vertex splits into the two stated quantum shifts. -/
theorem signedDeloopedVertex_circle (w p q r : Bool) :
    signedDeloopedVertex (P := P) (k := k) w p q r (signedCircleIndex w p q r) =
      (⟨Fin 3, smoothing w true, signedCircleShift p r⟩ :
        FoamCat P k (Fin 3)).circlePair :=
  ite_eq_left rfl

/-- The actual signed cube index of either circle summand after delooping. -/
def signedSplitCircleIndex (w p q r b : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι :=
  ⟨signedCircleIndex w p q r,
    cast (congrArg Mat_.ι (signedDeloopedVertex_circle w p q r)).symm b⟩

private theorem signed_eqToHom_apply {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (h : M = N) (j : N.ι) :
    (eqToHom h) (cast (congrArg Mat_.ι h).symm j) j = eqToHom (object_cast h j) := by
  cases h
  simp only [eqToHom_refl, cast_eq, Mat_.id_apply_self]

private theorem signed_eqToHom_apply_rev {A : Type*} [Category A] [Preadditive A]
    {M N : Mat_ A} (h : M = N) (j : N.ι) :
    (eqToHom h.symm) j (cast (congrArg Mat_.ι h).symm j) =
      eqToHom (object_cast h j).symm := by
  cases h
  simp only [eqToHom_refl, cast_eq, Mat_.id_apply_self]

private theorem signed_comp_eqToHom_apply {A : Type*} [Category A] [Preadditive A]
    {M N Q : Mat_ A} (h : M = N) (f : Q ⟶ N) (i : Q.ι) (j : N.ι) :
    (f ≫ eqToHom h.symm) i (cast (congrArg Mat_.ι h).symm j) =
      f i j ≫ eqToHom (object_cast h j).symm := by
  cases h
  simp only [eqToHom_refl, Category.comp_id, cast_eq]

private theorem signed_eqToHom_comp_apply {A : Type*} [Category A] [Preadditive A]
    {M N Q : Mat_ A} (h : M = N) (f : N ⟶ Q) (i : N.ι) (j : Q.ι) :
    (eqToHom h ≫ f) (cast (congrArg Mat_.ι h).symm i) j =
      eqToHom (object_cast h i) ≫ f i j := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, cast_eq]

/-- The ordinary inclusion is the object equality cylinder. -/
theorem signedPlainIndex_inv (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι)
    (h : i ≠ signedCircleIndex w p q r) :
    (signedDeloopVertexIso w p q r i).inv (signedPlainIndex w p q r i h).2 PUnit.unit =
      eqToHom (object_cast (signedDeloopedVertex_plain w p q r i h) PUnit.unit) := by
  simp only [signedDeloopVertexIso, dite_eq_right h]
  exact signed_eqToHom_apply (signedDeloopedVertex_plain w p q r i h) PUnit.unit

/-- The ordinary projection is the reverse equality cylinder. -/
theorem signedPlainIndex_hom (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι)
    (h : i ≠ signedCircleIndex w p q r) :
    (signedDeloopVertexIso w p q r i).hom PUnit.unit (signedPlainIndex w p q r i h).2 =
      eqToHom (object_cast (signedDeloopedVertex_plain w p q r i h) PUnit.unit).symm := by
  simp only [signedDeloopVertexIso, dite_eq_right h]
  exact signed_eqToHom_apply_rev (signedDeloopedVertex_plain w p q r i h) PUnit.unit

/-- The cap component at the actual circle vertex, before transporting its target index. -/
theorem signedCircleDelooping_cap (w p q r : Bool) :
    ((Mat_.embedding (FoamCat P k (Fin 3))).mapIso
        (eqToIso (signedCircleIndex_obj (P := P) (k := k) w p q r)) ≪≫
        circleDelooping w (signedCircleShift p r)).hom PUnit.unit true =
      eqToHom (signedCircleIndex_obj w p q r) ≫ circleProjection w (signedCircleShift p r) := by
  simp [circleDelooping, circleProjection, Iso.trans_hom,
    Mat_.comp_apply, Mat_.embedding, FoamCat.delooping]

/-- The cup component at the actual circle vertex, before transporting its source index. -/
theorem signedCircleDelooping_cup (w p q r : Bool) :
    ((Mat_.embedding (FoamCat P k (Fin 3))).mapIso
        (eqToIso (signedCircleIndex_obj (P := P) (k := k) w p q r)) ≪≫
        circleDelooping w (signedCircleShift p r)).inv false PUnit.unit =
      circleInclusion w (signedCircleShift p r) ≫
        eqToHom (signedCircleIndex_obj w p q r).symm := by
  simp [circleDelooping, circleInclusion, Iso.trans_inv,
    Mat_.comp_apply, Mat_.embedding, FoamCat.delooping]

/-- The actual cap entry in the expanded matrix, including both object transports. -/
theorem signedSplitCircleIndex_cap (w p q r : Bool) :
    (signedDeloopVertexIso (P := P) (k := k) w p q r (signedCircleIndex w p q r)).hom
        PUnit.unit (signedSplitCircleIndex w p q r true).2 =
      (eqToHom (signedCircleIndex_obj w p q r) ≫ circleProjection w (signedCircleShift p r)) ≫
        eqToHom (object_cast (signedDeloopedVertex_circle w p q r) true).symm := by
  simp only [signedDeloopVertexIso, dite_true, signedSplitCircleIndex, Iso.trans_hom,
    eqToIso.hom, ← Category.assoc]
  erw [signed_comp_eqToHom_apply (signedDeloopedVertex_circle w p q r)]
  simp only [← Iso.trans_hom, signedCircleDelooping_cap]

set_option maxHeartbeats 800000 in
-- Normalizing the dependent circle index and its inverse transports takes additional reduction.
/-- The actual cup entry in the expanded matrix, including both object transports. -/
theorem signedSplitCircleIndex_cup (w p q r : Bool) :
    (signedDeloopVertexIso (P := P) (k := k) w p q r (signedCircleIndex w p q r)).inv
        (signedSplitCircleIndex w p q r false).2 PUnit.unit =
      eqToHom (object_cast (signedDeloopedVertex_circle w p q r) false) ≫
        (circleInclusion w (signedCircleShift p r) ≫
          eqToHom (signedCircleIndex_obj w p q r).symm) := by
  let e := (Mat_.embedding (FoamCat P k (Fin 3))).mapIso
    (eqToIso (signedCircleIndex_obj (P := P) (k := k) w p q r)) ≪≫
      circleDelooping w (signedCircleShift p r)
  calc
    _ = eqToHom (object_cast (signedDeloopedVertex_circle w p q r) false) ≫
        e.inv false PUnit.unit := by
      simp only [signedDeloopVertexIso, dite_true, signedSplitCircleIndex, Iso.trans_inv,
        eqToIso.inv, Category.assoc]
      exact signed_eqToHom_comp_apply (signedDeloopedVertex_circle w p q r)
        e.inv false PUnit.unit
    _ = _ := by rw [signedCircleDelooping_cup]


/-- Source bits for the incoming mixed pivot. The middle sign selects the middle or outer edge. -/
def mixedIncomingBits (p q : Bool) : (Bool × Bool) × Bool :=
  ((q && !p, false), q && p)

/-- Target bits for the outgoing mixed pivot. -/
def mixedOutgoingBits (p q : Bool) : (Bool × Bool) × Bool :=
  ((q || !p, true), q || p)

/-- The incoming source is an ordinary resolution. -/
theorem mixedIncoming_ne_circle (w p q : Bool) :
    signedIndex (P := P) (k := k) w p q (!p) (mixedIncomingBits p q) ≠
      signedCircleIndex w p q (!p) := by
  intro h
  have hi := (signedIndex w p q (!p)).injective h
  cases p <;> cases q <;> contradiction

/-- The outgoing target is an ordinary resolution. -/
theorem mixedOutgoing_ne_circle (w p q : Bool) :
    signedIndex (P := P) (k := k) w p q (!p) (mixedOutgoingBits p q) ≠
      signedCircleIndex w p q (!p) := by
  intro h
  have hi := (signedIndex w p q (!p)).injective h
  cases p <;> cases q <;> contradiction

/-- The ordinary term used as source of the incoming mixed pivot. -/
def mixedIncomingIndex (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι :=
  signedPlainIndex w p q (!p) (signedIndex w p q (!p) (mixedIncomingBits p q))
    (mixedIncoming_ne_circle w p q)

/-- The ordinary term used as target of the outgoing mixed pivot. -/
def mixedOutgoingIndex (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι :=
  signedPlainIndex w p q (!p) (signedIndex w p q (!p) (mixedOutgoingBits p q))
    (mixedOutgoing_ne_circle w p q)

/-- The incoming source carries its original nine-arc object. -/
theorem mixedIncoming_obj (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.X (mixedIncomingIndex w p q) =
      signedCubeObject w p q (!p) (mixedIncomingBits p q) :=
  (object_cast (signedDeloopedVertex_plain w p q (!p) _
    (mixedIncoming_ne_circle w p q)) PUnit.unit).trans (signedIndex_obj w p q (!p) _ _ _)

/-- The outgoing target carries its original nine-arc object. -/
theorem mixedOutgoing_obj (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.X (mixedOutgoingIndex w p q) =
      signedCubeObject w p q (!p) (mixedOutgoingBits p q) :=
  (object_cast (signedDeloopedVertex_plain w p q (!p) _
    (mixedOutgoing_ne_circle w p q)) PUnit.unit).trans (signedIndex_obj w p q (!p) _ _ _)

/-- The split mixed circle has quantum shifts minus one and one. -/
theorem mixedCircle_obj (w p q b : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.X
        (signedSplitCircleIndex w p q (!p) b) =
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).circlePair.X b := by
  cases p <;> exact object_cast (signedDeloopedVertex_circle w _ q _) b

/-- Choose the actual incoming cap for the two local signs. -/
def mixedIncomingLocalIso (w p q : Bool) :
    signedCubeObject (P := P) (k := k) w p q (!p) (mixedIncomingBits p q) ≅
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  match p, q with
  | false, false => mixedFirstCapIso w
  | false, true => mixedMiddleCapIso w false
  | true, false => mixedLastCapIso w false
  | true, true => mixedMiddleCapIso w true

/-- Choose the actual outgoing cup for the two local signs. -/
def mixedOutgoingLocalIso (w p q : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      signedCubeObject w p q (!p) (mixedOutgoingBits p q) :=
  match p, q with
  | false, false => mixedMiddleCupIso w false
  | false, true => mixedLastCupIso w true
  | true, false => mixedMiddleCupIso w true
  | true, true => mixedFirstCupIso w

/-- The incoming mixed pivot at the actual expanded indices. -/
def mixedIncomingIso (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.X (mixedIncomingIndex w p q) ≅
      (signedDeloopedComplex w p q (!p)).X.X (signedSplitCircleIndex w p q (!p) true) :=
  eqToIso (mixedIncoming_obj w p q) ≪≫ mixedIncomingLocalIso w p q ≪≫
    (eqToIso (mixedCircle_obj w p q true)).symm

/-- The outgoing mixed pivot at the actual expanded indices. -/
def mixedOutgoingIso (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.X
        (signedSplitCircleIndex w p q (!p) false) ≅
      (signedDeloopedComplex w p q (!p)).X.X (mixedOutgoingIndex w p q) :=
  eqToIso (mixedCircle_obj w p q false) ≪≫ mixedOutgoingLocalIso w p q ≪≫
    (eqToIso (mixedOutgoing_obj w p q)).symm

set_option maxHeartbeats 1400000 in
-- Each sign case compares equality transports through two dependent index families.
/-- The two maps of the incoming pivot use the actual differential entry. -/
theorem mixedIncoming_entry (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d (mixedIncomingIndex w p q)
      (signedSplitCircleIndex w p q (!p) true) = (mixedIncomingIso w p q).hom := by
  rw [signedDelooped_d_apply]
  change (signedDeloopVertexIso w p q (!p) (signedIndex _ _ _ _ (mixedIncomingBits p q))).inv
      (mixedIncomingIndex w p q).2 PUnit.unit ≫
      (signedWord w p q (!p)).complex.d (signedIndex _ _ _ _ (mixedIncomingBits p q))
        (signedCircleIndex w p q (!p)) ≫
      (signedDeloopVertexIso w p q (!p) (signedCircleIndex w p q (!p))).hom PUnit.unit
        (signedSplitCircleIndex w p q (!p) true).2 = _
  erw [signedPlainIndex_inv, signedSplitCircleIndex_cap]
  cases p <;> cases q <;>
    simp only [mixedIncomingIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      mixedIncomingLocalIso, mixedFirstCapIso, mixedMiddleCapIso,
      mixedLastCapIso, mixedFirstCap, mixedMiddleCap, mixedLastCap, signedCubeArrow,
      Category.assoc, eqToHom_trans_assoc] <;> rfl

private theorem mixedOutgoing_transport (w p q : Bool) :
    eqToHom (object_cast (signedDeloopedVertex_plain (P := P) (k := k) w p q (!p) _
        (mixedOutgoing_ne_circle w p q)) PUnit.unit).symm =
      eqToHom (signedIndex_obj w p q (!p) (mixedOutgoingBits p q).1.1
        (mixedOutgoingBits p q).1.2 (mixedOutgoingBits p q).2) ≫
          eqToHom (mixedOutgoing_obj w p q).symm := by
  rw [eqToHom_trans]

set_option maxHeartbeats 1400000 in
-- Each sign case compares equality transports through two dependent index families.
/-- The two maps of the outgoing pivot use the actual differential entry. -/
theorem mixedOutgoing_entry (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d
      (signedSplitCircleIndex w p q (!p) false) (mixedOutgoingIndex w p q) =
        (mixedOutgoingIso w p q).hom := by
  rw [signedDelooped_d_apply]
  change (signedDeloopVertexIso w p q (!p) (signedCircleIndex w p q (!p))).inv
      (signedSplitCircleIndex w p q (!p) false).2 PUnit.unit ≫
      (signedWord w p q (!p)).complex.d (signedCircleIndex w p q (!p))
        (signedIndex _ _ _ _ (mixedOutgoingBits p q)) ≫
      (signedDeloopVertexIso w p q (!p) (signedIndex _ _ _ _ (mixedOutgoingBits p q))).hom
        PUnit.unit (mixedOutgoingIndex w p q).2 = _
  erw [signedSplitCircleIndex_cup, signedPlainIndex_hom, mixedOutgoing_transport w p q]
  cases p <;> cases q <;>
    simp only [mixedOutgoingIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      mixedOutgoingLocalIso, mixedFirstCupIso, mixedMiddleCupIso,
      mixedLastCupIso, mixedFirstCup, mixedMiddleCup, mixedLastCup, signedCubeArrow,
      Category.assoc] <;> rfl


/-- The incoming ordinary term has homological degree minus one. -/
theorem mixedIncoming_deg (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).deg (mixedIncomingIndex w p q) = -1 := by
  cases p <;> cases q <;> exact signedIndex_deg w _ _ _ _ _ _

/-- The two mixed circle summands are both in degree zero. -/
theorem mixedCircle_deg (w p q b : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).deg
      (signedSplitCircleIndex w p q (!p) b) = 0 :=
  signedCircleIndex_deg_mixed w p q (!p) (by cases p <;> decide)

/-- The outgoing ordinary term has homological degree one. -/
theorem mixedOutgoing_deg (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).deg (mixedOutgoingIndex w p q) = 1 := by
  cases p <;> cases q <;> exact signedIndex_deg w _ _ _ _ _ _

/-- Two summands at distinct homological degrees have distinct indices. -/
theorem index_ne_of_distinct_degrees {A : Type*} [Category A] [Preadditive A]
    {K : Cx A} {i j : K.X.ι} {m n : ℤ}
    (hi : K.deg i = m) (hj : K.deg j = n) (hmn : m ≠ n) : i ≠ j :=
  fun h => hmn (hi.symm.trans ((congrArg K.deg h).trans hj))

/-- The incoming mixed pivot connects distinct terms. -/
theorem mixedIncoming_ne_target (w p q : Bool) :
    mixedIncomingIndex (P := P) (k := k) w p q ≠
      signedSplitCircleIndex w p q (!p) true :=
  index_ne_of_distinct_degrees (mixedIncoming_deg w p q) (mixedCircle_deg w p q true) (by decide)

/-- The two circle summands have distinct Bool labels. -/
theorem signedSplitCircleIndex_injective (w p q r : Bool) :
    Function.Injective (signedSplitCircleIndex (P := P) (k := k) w p q r) :=
  fun _ _ h => (cast_inj _).mp (sigma_mk_injective h)

/-- First eliminate the incoming mixed pivot. -/
def mixedFirstCancellation (w p q : Bool) :
    Cx.SplitPivot (signedDeloopedComplex (P := P) (k := k) w p q (!p)) :=
  Cx.entryPivot _ (mixedIncomingIndex w p q) (signedSplitCircleIndex w p q (!p) true)
    (mixedIncoming_ne_target w p q)
    (by rw [mixedCircle_deg, mixedIncoming_deg]; omega)
    (mixedIncomingIso w p q) (mixedIncoming_entry w p q)

/-- The seven-term first reduction retains the actual Schur differential. -/
def mixedOnceReduced (w p q : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (mixedFirstCancellation w p q).complex

/-- The cup summand survives the incoming cancellation. -/
def mixedReducedSource (w p q : Bool) : (mixedOnceReduced (P := P) (k := k) w p q).X.ι :=
  ⟨signedSplitCircleIndex w p q (!p) false,
    index_ne_of_distinct_degrees (mixedCircle_deg w p q false)
      (mixedIncoming_deg w p q) (by decide),
    fun h => Bool.false_ne_true (signedSplitCircleIndex_injective w p q (!p) h)⟩

/-- The outgoing ordinary term survives the incoming cancellation. -/
def mixedReducedTarget (w p q : Bool) : (mixedOnceReduced (P := P) (k := k) w p q).X.ι :=
  ⟨mixedOutgoingIndex w p q,
    index_ne_of_distinct_degrees (mixedOutgoing_deg w p q) (mixedIncoming_deg w p q) (by decide),
    index_ne_of_distinct_degrees (mixedOutgoing_deg w p q) (mixedCircle_deg w p q true) (by decide)⟩

/-- There is no differential between the two degree-zero circle summands. -/
theorem mixedCircle_entry_zero (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d
      (signedSplitCircleIndex w p q (!p) false) (signedSplitCircleIndex w p q (!p) true) = 0 := by
  by_contra h
  have hd := (signedDeloopedComplex w p q (!p)).d_deg _ _ h
  rw [mixedCircle_deg, mixedCircle_deg] at hd
  omega

/-- The incoming Schur correction vanishes on the outgoing pivot entry. -/
theorem mixedReduced_entry (w p q : Bool) :
    (mixedOnceReduced (P := P) (k := k) w p q).d
      (mixedReducedSource w p q) (mixedReducedTarget w p q) = (mixedOutgoingIso w p q).hom := by
  refine (Cx.entryPivot_d _ (mixedIncomingIndex w p q) (signedSplitCircleIndex w p q (!p) true)
    (mixedIncoming_ne_target w p q)
    (by rw [mixedCircle_deg, mixedIncoming_deg]; omega)
    (mixedIncomingIso w p q) (mixedIncoming_entry w p q)
    (mixedReducedSource w p q) (mixedReducedTarget w p q)).trans ?_
  change (signedDeloopedComplex w p q (!p)).d
      (signedSplitCircleIndex w p q (!p) false) (mixedOutgoingIndex w p q) -
      (signedDeloopedComplex w p q (!p)).d
        (signedSplitCircleIndex w p q (!p) false) (signedSplitCircleIndex w p q (!p) true) ≫
      (mixedIncomingIso w p q).inv ≫
        (signedDeloopedComplex w p q (!p)).d (mixedIncomingIndex w p q)
          (mixedOutgoingIndex w p q) = _
  rw [mixedCircle_entry_zero, Limits.zero_comp, sub_zero]
  exact mixedOutgoing_entry w p q

/-- The actual second pivot source still has degree zero. -/
theorem mixedReducedSource_deg (w p q : Bool) :
    (mixedOnceReduced (P := P) (k := k) w p q).deg (mixedReducedSource w p q) = 0 :=
  mixedCircle_deg w p q false

/-- The actual second pivot target still has degree one. -/
theorem mixedReducedTarget_deg (w p q : Bool) :
    (mixedOnceReduced (P := P) (k := k) w p q).deg (mixedReducedTarget w p q) = 1 :=
  mixedOutgoing_deg w p q

/-- The outgoing mixed pivot connects distinct surviving terms. -/
theorem mixedReducedSource_ne_target (w p q : Bool) :
    mixedReducedSource (P := P) (k := k) w p q ≠ mixedReducedTarget w p q :=
  index_ne_of_distinct_degrees (mixedReducedSource_deg w p q) (mixedReducedTarget_deg w p q) (by decide)

/-- Cancel the outgoing mixed pivot after the first contraction. -/
def mixedSecondCancellation (w p q : Bool) :
    Cx.SplitPivot (mixedOnceReduced (P := P) (k := k) w p q) :=
  Cx.entryPivot _ (mixedReducedSource w p q) (mixedReducedTarget w p q)
    (mixedReducedSource_ne_target w p q)
    (by rw [mixedReducedSource_deg, mixedReducedTarget_deg]; omega)
    (mixedOutgoingIso w p q) (mixedReduced_entry w p q)

/-- The twice-reduced mixed word with its actual differential. -/
def mixedReducedComplex (w p q : Bool) : Cx (FoamCat P k (Fin 3)) :=
  (mixedSecondCancellation w p q).complex

/-- The explicit two-pivot homotopy equivalence for either mixed word (F l.1272–1283). -/
def mixedReductionEquiv (w p q : Bool) :
    Cx.HEquiv (signedWord (P := P) (k := k) w p q (!p)).complex (mixedReducedComplex w p q) :=
  (Cx.HEquiv.ofIso (signedDeloopIso w p q (!p))).trans
    ((mixedFirstCancellation w p q).homotopyEquiv.trans
      (mixedSecondCancellation w p q).homotopyEquiv)

/-- The incoming cancellation leaves seven terms. -/
theorem mixedOnceReduced_card (w p q : Bool) :
    Fintype.card (mixedOnceReduced (P := P) (k := k) w p q).X.ι = 7 :=
  (MatIndex.complement_card (signedDeloopedComplex w p q (!p)).X
    (mixedIncomingIndex w p q) (signedSplitCircleIndex w p q (!p) true)
    (mixedIncoming_ne_target w p q)).trans (by rw [signedDelooped_card])

/-- The two actual mixed cancellations leave five terms. -/
theorem mixedReducedComplex_card (w p q : Bool) :
    Fintype.card (mixedReducedComplex (P := P) (k := k) w p q).X.ι = 5 :=
  (MatIndex.complement_card (mixedOnceReduced w p q).X
    (mixedReducedSource w p q) (mixedReducedTarget w p q)
    (mixedReducedSource_ne_target w p q)).trans (by rw [mixedOnceReduced_card])

/-- The first mixed differential is the entrywise signed Schur complement. -/
theorem mixedOnceReduced_d (w p q : Bool)
    (i j : (mixedOnceReduced (P := P) (k := k) w p q).X.ι) :
    (mixedOnceReduced w p q).d i j =
      (signedDeloopedComplex w p q (!p)).d i.val j.val -
        (signedDeloopedComplex w p q (!p)).d i.val (signedSplitCircleIndex w p q (!p) true) ≫
          (mixedIncomingIso w p q).inv ≫
            (signedDeloopedComplex w p q (!p)).d (mixedIncomingIndex w p q) j.val :=
  Cx.entryPivot_d _ _ _ (mixedIncoming_ne_target w p q)
    (by rw [mixedCircle_deg, mixedIncoming_deg]; omega)
    (mixedIncomingIso w p q) (mixedIncoming_entry w p q) i j

/-- The second mixed reduction likewise retains its full Schur correction. -/
theorem mixedReducedComplex_d (w p q : Bool)
    (i j : (mixedReducedComplex (P := P) (k := k) w p q).X.ι) :
    (mixedReducedComplex w p q).d i j =
      (mixedOnceReduced w p q).d i.val j.val -
        (mixedOnceReduced w p q).d i.val (mixedReducedTarget w p q) ≫
          (mixedOutgoingIso w p q).inv ≫
            (mixedOnceReduced w p q).d (mixedReducedSource w p q) j.val :=
  Cx.entryPivot_d _ _ _ (mixedReducedSource_ne_target w p q)
    (by rw [mixedReducedSource_deg, mixedReducedTarget_deg]; omega)
    (mixedOutgoingIso w p q) (mixedReduced_entry w p q) i j

end ExoticS4.Gl2.Tangle.ReidemeisterThree

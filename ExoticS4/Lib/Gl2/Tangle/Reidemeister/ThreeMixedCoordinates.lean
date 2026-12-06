/- Coordinates of the mixed reduced R3 braid complexes (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveEntries

/-!
# Common coordinates for the mixed R3 reductions

The coordinates use the two length-two matchings, the two single turnbacks,
and the all-oriented term, in the same matching order as `normalWeb`.
The retained indices are selected in the actual two Gaussian complements.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

/-- The surviving bits for a positive middle crossing, ordered as `normalWeb`. -/
def mixedPositiveCommonBits (w p : Bool) : Fin 5 → (Bool × Bool) × Bool :=
  match w, p with
  | true, true => ![((false, false), false), ((true, false), true), ((true, false), false),
      ((false, true), false), ((true, true), false)]
  | true, false => ![((true, false), true), ((false, false), false), ((false, false), true),
      ((false, true), false), ((false, true), true)]
  | false, true => ![((true, false), true), ((false, false), false), ((false, true), false),
      ((true, false), false), ((true, true), false)]
  | false, false => ![((false, false), false), ((true, false), true), ((false, true), false),
      ((false, false), true), ((false, true), true)]

/-- Reversing all three signs complements the bits at a fixed geometric smoothing. -/
def mixedCommonBits (w p q : Bool) (i : Fin 5) : (Bool × Bool) × Bool :=
  bif q then mixedPositiveCommonBits w p i else
    let b := mixedPositiveCommonBits w (!p) i
    ((!b.1.1, !b.1.2), !b.2)

/-- The five coordinates avoid both pivot pairs and the split circle. -/
theorem mixedCommonBits_avoids (w p q : Bool) (i : Fin 5) :
    mixedCommonBits w p q i ≠ mixedIncomingBits p q ∧
      mixedCommonBits w p q i ≠ ((!p, q), p) ∧
      mixedCommonBits w p q i ≠ mixedOutgoingBits p q := by
  decide +revert

/-- The five named vertices are distinct on each word. -/
theorem mixedCommonBits_injective (w p q : Bool) :
    Function.Injective (mixedCommonBits w p q) := by
  decide +revert

/-- Coordinate four is the all-oriented resolution in both words. -/
theorem mixedCommonBits_oriented (w p q : Bool) :
    mixedCommonBits w p q 4 = ((p, q), !p) := by
  decide +revert

/-- The degree of a retained coordinate is the sum of its original crossing degrees. -/
def mixedCommonDegree (w p q : Bool) (i : Fin 5) : ℤ :=
  let b := mixedCommonBits w p q i
  (crossingDegree p b.1.1 + crossingDegree q b.1.2) + crossingDegree (!p) b.2

/-- Across the two mixed words the common coordinates have the same degree. -/
theorem mixedCommonDegree_eq (p q : Bool) (i : Fin 5) :
    mixedCommonDegree false (!p) q i = mixedCommonDegree true p q i := by
  decide +revert

/-- The length-two matching in degree zero in the left mixed word. -/
def mixedDegreeZeroTurnbacks (p q : Bool) : Fin 5 :=
  if p = q then 1 else 0

/-- The all-oriented term and one length-two matching are the two degree-zero terms. -/
theorem mixedCommonDegree_zero_iff (p q : Bool) (i : Fin 5) :
    mixedCommonDegree true p q i = 0 ↔
      i = 4 ∨ i = mixedDegreeZeroTurnbacks p q := by
  decide +revert

/-- In the left word, the only supported degree pairs are a length-two
matching and the two turnbacks, or the turnbacks and the pair in degree zero. -/
theorem mixedCommonDegree_step (p q : Bool) (i j : Fin 5) :
    mixedCommonDegree true p q j = mixedCommonDegree true p q i + 1 ↔
      let a : Fin 5 := if p then 0 else 1
      let b : Fin 5 := if p then 1 else 0
      if q then (i = a ∧ (j = 2 ∨ j = 3)) ∨
          ((i = 2 ∨ i = 3) ∧ (j = b ∨ j = 4))
      else ((i = a ∨ i = 4) ∧ (j = 2 ∨ j = 3)) ∨
          ((i = 2 ∨ i = 3) ∧ j = b) := by
  decide +revert

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- A common coordinate comes from an ordinary vertex in the signed cube. -/
theorem mixedCommon_ne_circle (w p q : Bool) (i : Fin 5) :
    signedIndex (P := P) (k := k) w p q (!p) (mixedCommonBits w p q i) ≠
      signedCircleIndex w p q (!p) := by
  intro h
  exact (mixedCommonBits_avoids w p q i).2.1 ((signedIndex w p q (!p)).injective
    (by simpa only [signedCircleIndex, Bool.not_not] using h))

/-- The corresponding ordinary summand in the nine-term expansion. -/
def mixedCommonExpandedIndex (w p q : Bool) (i : Fin 5) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι :=
  signedPlainIndex w p q (!p) (signedIndex w p q (!p) (mixedCommonBits w p q i))
    (mixedCommon_ne_circle w p q i)

/-- The ordinary summand survives the two actual cancellations. -/
theorem mixedCommonExpanded_survives (w p q : Bool) (i : Fin 5) :
    mixedCommonExpandedIndex (P := P) (k := k) w p q i ≠ mixedIncomingIndex w p q ∧
      mixedCommonExpandedIndex (P := P) (k := k) w p q i ≠ signedSplitCircleIndex w p q (!p) true ∧
      mixedCommonExpandedIndex (P := P) (k := k) w p q i ≠ signedSplitCircleIndex w p q (!p) false ∧
      mixedCommonExpandedIndex (P := P) (k := k) w p q i ≠ mixedOutgoingIndex w p q :=
  ⟨fun h => (mixedCommonBits_avoids w p q i).1
      ((signedIndex w p q (!p)).injective (congrArg Sigma.fst h)),
    fun h => mixedCommon_ne_circle w p q i (congrArg Sigma.fst h),
    fun h => mixedCommon_ne_circle w p q i (congrArg Sigma.fst h),
    fun h => (mixedCommonBits_avoids w p q i).2.2
      ((signedIndex w p q (!p)).injective (congrArg Sigma.fst h))⟩

/-- A named coordinate inside the actual twice-reduced complex. -/
def mixedCommonIndex (w p q : Bool) (i : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) w p q).X.ι :=
  let h := mixedCommonExpanded_survives (P := P) (k := k) w p q i
  ⟨⟨mixedCommonExpandedIndex w p q i, h.1, h.2.1⟩,
    fun he => h.2.2.1 (congrArg Subtype.val he),
    fun he => h.2.2.2 (congrArg Subtype.val he)⟩

/-- No retained coordinate is repeated in the reduced complex. -/
theorem mixedCommonIndex_injective (w p q : Bool) :
    Function.Injective (mixedCommonIndex (P := P) (k := k) w p q) :=
  fun _ _ h => mixedCommonBits_injective w p q
    ((signedIndex w p q (!p)).injective (congrArg (fun j => j.val.val.1) h))

/-- The five named coordinates enumerate the entire actual reduction. -/
theorem mixedCommonIndex_bijective (w p q : Bool) :
    Function.Bijective (mixedCommonIndex (P := P) (k := k) w p q) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨mixedCommonIndex_injective w p q,
      (Fintype.card_fin 5).trans (mixedReducedComplex_card w p q).symm⟩

/-- The retained object's web and quantum shift come from the actual cube. -/
theorem mixedCommonIndex_obj (w p q : Bool) (i : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) w p q).X.X (mixedCommonIndex w p q i) =
      signedCubeObject w p q (!p) (mixedCommonBits w p q i) :=
  (object_cast (signedDeloopedVertex_plain w p q (!p) _
    (mixedCommon_ne_circle w p q i)) PUnit.unit).trans (signedIndex_obj w p q (!p) _ _ _)

/-- Gaussian reduction retains the homological degree of each named coordinate. -/
theorem mixedCommonIndex_deg (w p q : Bool) (i : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) w p q).deg (mixedCommonIndex w p q i) =
      mixedCommonDegree w p q i :=
  signedIndex_deg w p q (!p) _ _ _

/-- Every actual indexed differential entry outside the supported degree pairs vanishes. -/
theorem mixedReduced_d_zero (w p q : Bool) (i j : Fin 5)
    (h : mixedCommonDegree w p q j ≠ mixedCommonDegree w p q i + 1) :
    (mixedReducedComplex (P := P) (k := k) w p q).d (mixedCommonIndex w p q i)
      (mixedCommonIndex w p q j) = 0 := by
  by_contra hn
  have hd := (mixedReducedComplex (P := P) (k := k) w p q).d_deg _ _ hn
  rw [mixedCommonIndex_deg, mixedCommonIndex_deg] at hd
  exact h hd

private theorem commonDegree_nonpos (w p : Bool) (i : Fin 5) :
    mixedCommonDegree w p true i ≤ 0 := by
  decide +revert

private theorem commonDegree_nonneg (w p : Bool) (i : Fin 5) :
    0 ≤ mixedCommonDegree w p false i := by
  decide +revert

/-- With a positive middle crossing, surviving differential entries can use
the incoming Schur correction. None can use the outgoing one. -/
theorem mixedReduced_d_positiveMiddle (w p : Bool) (i j : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) w p true).d
        (mixedCommonIndex w p true i) (mixedCommonIndex w p true j) =
      (signedDeloopedComplex w p true (!p)).d
          (mixedCommonExpandedIndex w p true i) (mixedCommonExpandedIndex w p true j) -
        (signedDeloopedComplex w p true (!p)).d (mixedCommonExpandedIndex w p true i)
            (signedSplitCircleIndex w p true (!p) true) ≫
          (mixedIncomingIso w p true).inv ≫
            (signedDeloopedComplex w p true (!p)).d (mixedIncomingIndex w p true)
              (mixedCommonExpandedIndex w p true j) := by
  rw [mixedReducedComplex_d]
  have hz : (mixedOnceReduced (P := P) (k := k) w p true).d
      (mixedReducedSource w p true) (mixedCommonIndex w p true j).val = 0 := by
    by_contra hn
    have hd := (mixedOnceReduced w p true).d_deg _ _ hn
    rw [mixedReducedSource_deg] at hd
    change (mixedReducedComplex w p true).deg (mixedCommonIndex w p true j) = 0 + 1 at hd
    rw [mixedCommonIndex_deg] at hd
    have hb := commonDegree_nonpos w p j
    omega
  rw [hz, Limits.comp_zero, Limits.comp_zero, sub_zero, mixedOnceReduced_d]
  rfl

/-- With a negative middle crossing, a retained source cannot contribute to
the incoming Schur correction. -/
theorem mixedOnceReduced_d_negativeMiddle (w p : Bool) (i : Fin 5)
    (j : (mixedOnceReduced (P := P) (k := k) w p false).X.ι) :
    (mixedOnceReduced (P := P) (k := k) w p false).d (mixedCommonIndex w p false i).val j =
      (signedDeloopedComplex w p false (!p)).d (mixedCommonExpandedIndex w p false i) j.val := by
  rw [mixedOnceReduced_d]
  have hz : (signedDeloopedComplex (P := P) (k := k) w p false (!p)).d
      (mixedCommonExpandedIndex w p false i) (signedSplitCircleIndex w p false (!p) true) = 0 := by
    by_contra hn
    have hd := (signedDeloopedComplex w p false (!p)).d_deg _ _ hn
    rw [mixedCircle_deg] at hd
    change 0 = (mixedReducedComplex w p false).deg (mixedCommonIndex w p false i) + 1 at hd
    rw [mixedCommonIndex_deg] at hd
    have hb := commonDegree_nonneg w p i
    omega
  change _ - (signedDeloopedComplex w p false (!p)).d (mixedCommonExpandedIndex w p false i)
      (signedSplitCircleIndex w p false (!p) true) ≫ _ = _
  rw [hz, Limits.zero_comp, sub_zero]
  rfl

/-- With a negative middle crossing, the second contraction corrects the
original entries using only the outgoing pivot. -/
theorem mixedReduced_d_negativeMiddle (w p : Bool) (i j : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) w p false).d
        (mixedCommonIndex w p false i) (mixedCommonIndex w p false j) =
      (signedDeloopedComplex w p false (!p)).d
          (mixedCommonExpandedIndex w p false i) (mixedCommonExpandedIndex w p false j) -
        (signedDeloopedComplex w p false (!p)).d (mixedCommonExpandedIndex w p false i)
            (mixedReducedTarget w p false).val ≫
          (mixedOutgoingIso w p false).inv ≫
            (signedDeloopedComplex w p false (!p)).d (mixedReducedSource w p false).val
              (mixedCommonExpandedIndex w p false j) := by
  have hout : (mixedOnceReduced (P := P) (k := k) w p false).d (mixedReducedSource w p false)
      (mixedCommonIndex w p false j).val =
      (signedDeloopedComplex w p false (!p)).d (mixedReducedSource w p false).val
        (mixedCommonExpandedIndex w p false j) := by
    rw [mixedOnceReduced_d]
    simp only [mixedReducedSource, mixedCircle_entry_zero, Limits.zero_comp, sub_zero]
    rfl
  rw [mixedReducedComplex_d, mixedOnceReduced_d_negativeMiddle,
    mixedOnceReduced_d_negativeMiddle, hout]
  rfl

/-- The geometric smoothing mask at a mixed common coordinate. -/
def mixedCommonMask (w p q : Bool) (i : Fin 5) : (Bool × Bool) × Bool :=
  let b := mixedCommonBits w p q i
  ((smoothingIndex p b.1.1, smoothingIndex q b.1.2), smoothingIndex (!p) b.2)

/-- The all-oriented survivor has shift zero. -/
theorem mixedCommonDegree_oriented (w p q : Bool) : mixedCommonDegree w p q 4 = 0 := by
  decide +revert

/-- The only departure from the ordinary common cylinders is an outer turnback
at the upper occurrence of the repeated generator. -/
theorem mixedCommonMask_cases (w p q : Bool) (i : Fin 5) :
    mixedCommonMask w p q i = ((!(normalBits w i).1.1, !(normalBits w i).1.2),
      !(normalBits w i).2) ∨
      (mixedCommonMask w p q i = ((true, false), false) ∧
        i = (if w then 3 else 2)) := by
  decide +revert

/-- Extend boundary colours through the actual ordinary mixed smoothing. -/
def mixedCommonExpand (w p q : Bool) (i : Fin 5) (σ : Fin 3 → Bool) : Arcs → Bool :=
  if mixedCommonMask w p q i =
      ((!(normalBits w i).1.1, !(normalBits w i).1.2), !(normalBits w i).2)
  then normalExpand w i σ else secondExpand w σ

/-- Both mixed encodings retain all three boundary colours. -/
theorem mixedCommonExpand_boundary (w p q : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    boundary (mixedCommonExpand w p q i σ) = σ := by
  unfold mixedCommonExpand
  split
  · funext c
    simpa only [Web.bdOut, normalResolution, resolution_out, boundary] using
      congrFun (normalExpand_boundary w i σ) c
  · exact boundary_secondExpand w σ

/-- The state encoded from the boundary is admissible in each retained mixed web. -/
theorem mixedCommonExpand_adm (w p q : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    let b := mixedCommonMask w p q i
    (resolution w b.1.1 b.1.2 b.2).Adm (mixedCommonExpand w p q i σ) := by
  intro b
  unfold mixedCommonExpand
  split
  next hm =>
    change b = _ at hm
    rw [hm]
    exact normalExpand_adm w i σ
  next hm =>
    have hb := ((mixedCommonMask_cases w p q i).resolve_left hm).1
    change b = _ at hb
    rw [hb]
    exact secondExpand_adm w σ

/-- The canonical matching for the repeated generator's turnback. -/
theorem mixedUpperTurnback_web (w : Bool) :
    normalWeb (if w then 3 else 2) = smoothing w true := by
  cases w <;> rfl

/-- Simultaneously shift a mixed R3 cylinder without changing its two matrices. -/
def mixedShiftCylinder {X Y : FoamCat P k (Fin 3)} (e : X ≅ Y) (n : ℤ) :
    X.shiftBy n ≅ Y.shiftBy n where
  hom := ⟨e.hom.val, e.hom.property.of_eq (by dsimp [FoamCat.shiftBy]; ring)⟩
  inv := ⟨e.inv.val, e.inv.property.of_eq (by dsimp [FoamCat.shiftBy]; ring)⟩
  hom_inv_id := FoamCat.hom_ext (congrArg (fun f : X ⟶ X => f.val) e.hom_inv_id)
  inv_hom_id := FoamCat.hom_ext (congrArg (fun f : Y ⟶ Y => f.val) e.inv_hom_id)

/-- The coefficient-one cylinder for the upper turnback is the negative of the
second positive pivot cylinder, shifted simultaneously at its source and target. -/
def mixedUpperTurnbackCylinder (w : Bool) (n : ℤ) :
    (⟨Fin 3, smoothing w true, n⟩ : FoamCat P k (Fin 3)) ≅
      (⟨Arcs, resolution w true false false, n⟩ : FoamCat P k (Fin 3)) := by
  let X : FoamCat P k (Fin 3) := (⟨Fin 3, smoothing w true, -2⟩ : FoamCat P k (Fin 3)).shiftBy 1
  let Y := (word (P := P) (k := k) w true).complex.X.X (vertex w true false true true)
  let e : X.shiftBy (n + 1) ≅ Y.shiftBy (n + 1) :=
    mixedShiftCylinder (positiveSecondPivotIso (P := P) (k := k) w) (n + 1)
  have hn : -2 + 1 + (n + 1) = n := by omega
  have hsrc : (⟨Fin 3, smoothing w true, n⟩ : FoamCat P k (Fin 3)) = X.shiftBy (n + 1) :=
    congrArg (fun z => (⟨Fin 3, smoothing w true, z⟩ : FoamCat P k (Fin 3))) hn.symm
  have htgt := congrArg (fun X => X.shiftBy (n + 1))
    (resolution_obj (P := P) (k := k) w true false true true)
  have htgt' : Y.shiftBy (n + 1) =
      (⟨Arcs, resolution w true false false, n⟩ : FoamCat P k (Fin 3)) :=
    htgt.trans (congrArg (fun z => (⟨Arcs, resolution w true false false, z⟩ :
      FoamCat P k (Fin 3))) (by change (-1 + 0 + 0) + (n + 1) = n; omega))
  let eNeg : X.shiftBy (n + 1) ≅ Y.shiftBy (n + 1) :=
    { hom := -e.hom
      inv := -e.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  exact eqToIso hsrc ≪≫ eNeg ≪≫ eqToIso htgt'

private theorem transport_hom_val {X X' Y Y' : FoamCat P k (Fin 3)}
    (hx : X' = X) (hy : Y = Y') (f : X ⟶ Y) (σ : X'.E → Bool) (τ : Y'.E → Bool) :
    (eqToHom hx ≫ f ≫ eqToHom hy).val σ τ =
      f.val (σ ∘ cast (congrArg FoamCat.E hx).symm) (τ ∘ cast (congrArg FoamCat.E hy)) := by
  cases hx
  cases hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem comp_cast_same {E : Type*} (σ : E → Bool) (h : E = E) :
    σ ∘ cast h = σ := rfl

set_option maxHeartbeats 1200000 in
-- Both braid words require reducing the transported pivot on their dependent arc types.
/-- The upper turnback cylinder has coefficient one on its encoded state. -/
theorem mixedUpperTurnbackCylinder_hom_apply (w : Bool) (n : ℤ)
    (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (mixedUpperTurnbackCylinder (P := P) (k := k) w n).hom.val σ τ =
      Web.chi (τ = secondExpand w σ) := by
  cases w <;>
    simp only [mixedUpperTurnbackCylinder, Iso.trans_hom, eqToIso.hom, transport_hom_val,
      FoamCat.neg_val, mixedShiftCylinder, comp_cast_same, Matrix.neg_apply]
  · change -(positiveSecondMatrix (P := P) (k := k) false σ τ) = _
    rw [positiveSecondMatrix_apply, neg_neg, eq_secondExpand_iff]
  · change -(positiveSecondMatrix (P := P) (k := k) true σ τ) = _
    rw [positiveSecondMatrix_apply, neg_neg, eq_secondExpand_iff]

/-- A six-subdivision cylinder for an ordinary geometric mask, or the upper
turnback cylinder when the repeated generator occurs at the other height. -/
def mixedCommonCylinder (w p q : Bool) (i : Fin 5) :
    (⟨Fin 3, normalWeb i, mixedCommonDegree w p q i⟩ : FoamCat P k (Fin 3)) ≅
      signedCubeObject w p q (!p) (mixedCommonBits w p q i) := by
  let mask := mixedCommonMask w p q i
  let n := mixedCommonDegree w p q i
  let obj := fun b : (Bool × Bool) × Bool =>
    (⟨Arcs, resolution w b.1.1 b.1.2 b.2, n⟩ : FoamCat P k (Fin 3))
  change (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ≅ obj mask
  by_cases h : mask = ((!(normalBits w i).1.1, !(normalBits w i).1.2), !(normalBits w i).2)
  · let e := normalCylinder (P := P) (k := k) w i n
    have hobj := congrArg obj (Eq.symm h)
    change (⟨Arcs, normalResolution w i, n⟩ : FoamCat P k (Fin 3)) = obj mask at hobj
    exact e ≪≫ eqToIso hobj
  · obtain ⟨hmask, hi⟩ := (mixedCommonMask_cases w p q i).resolve_left h
    have hweb : normalWeb i = smoothing w true :=
      (congrArg normalWeb hi).trans (mixedUpperTurnback_web w)
    have hsrc := congrArg (fun W => (⟨Fin 3, W, n⟩ : FoamCat P k (Fin 3))) hweb
    have htgt := congrArg obj (Eq.symm hmask)
    change (⟨Arcs, resolution w true false false, n⟩ : FoamCat P k (Fin 3)) = obj mask at htgt
    let e := mixedUpperTurnbackCylinder (P := P) (k := k) w n
    exact eqToIso hsrc ≪≫ e ≪≫ eqToIso htgt

/-- The forward common cylinder reads the actual nine-arc state with coefficient one. -/
theorem mixedCommonCylinder_hom_apply (w p q : Bool) (i : Fin 5)
    (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (mixedCommonCylinder (P := P) (k := k) w p q i).hom.val σ τ =
      Web.chi (τ = mixedCommonExpand w p q i σ) := by
  by_cases h : mixedCommonMask w p q i =
      ((!(normalBits w i).1.1, !(normalBits w i).1.2), !(normalBits w i).2)
  · simp only [mixedCommonCylinder, mixedCommonExpand, h, dite_true, ite_true, id_eq,
      Iso.trans_hom, eqToIso.hom]
    have he := transport_hom_val
      (rfl : (⟨Fin 3, normalWeb i, mixedCommonDegree w p q i⟩ : FoamCat P k (Fin 3)) = _)
      (congrArg (fun b : (Bool × Bool) × Bool => (⟨Arcs, resolution w b.1.1 b.1.2 b.2,
        mixedCommonDegree w p q i⟩ : FoamCat P k (Fin 3))) h.symm)
      (normalCylinder (P := P) (k := k) w i (mixedCommonDegree w p q i)).hom σ τ
    simpa only [eqToHom_refl, Category.id_comp, comp_cast_same,
      normalCylinder_hom_apply] using he
  · simp only [mixedCommonCylinder, mixedCommonExpand, h, dite_false, ite_false, id_eq,
      Iso.trans_hom, eqToIso.hom, transport_hom_val, comp_cast_same,
      mixedUpperTurnbackCylinder_hom_apply]

/-- The inverse common cylinder has the transposed coefficient-one matrix. -/
theorem mixedCommonCylinder_inv_apply (w p q : Bool) (i : Fin 5)
    (τ : Arcs → Bool) (σ : Fin 3 → Bool) :
    (mixedCommonCylinder (P := P) (k := k) w p q i).inv.val τ σ =
      Web.chi (τ = mixedCommonExpand w p q i σ) := by
  let e := mixedCommonCylinder (P := P) (k := k) w p q i
  let rev := FoamCat.reverseCylinder (by rfl) e.hom
  have hins : Function.Injective (mixedCommonExpand w p q i) := fun _ _ h =>
    (mixedCommonExpand_boundary w p q i _).symm.trans
      ((congrArg boundary h).trans (mixedCommonExpand_boundary w p q i _))
  have hrev : e.hom ≫ rev = 𝟙 _ := by
    apply FoamCat.hom_ext
    ext a b
    change (e.hom.val ⬝ e.hom.val.transpose) a b = (normalWeb i).proj a b
    rw [Matrix.mul_apply]
    erw [Finset.sum_eq_single (mixedCommonExpand w p q i a)]
    · simp only [Matrix.transpose_apply, e, mixedCommonCylinder_hom_apply]
      by_cases h : a = b
      · subst b
        simp [Web.chi, Web.proj_apply_self, normalWeb_adm]
      · have henc : mixedCommonExpand w p q i a ≠ mixedCommonExpand w p q i b :=
          fun hab => h (hins hab)
        simp [Web.chi, Web.proj_apply_ne _ h, henc]
    · intro b' _ hb'
      simp [e, mixedCommonCylinder_hom_apply, Web.chi, hb']
    · simp
  have heq : e.inv = rev :=
    (cancel_epi e.hom).mp (e.hom_inv_id.trans hrev.symm)
  change e.inv.val τ σ = _
  rw [heq]
  exact mixedCommonCylinder_hom_apply w p q i σ τ

/-- Conjugation by the common cylinders evaluates an actual arrow at its two
encoded boundary states. -/
theorem mixedCommonCylinder_transport_apply (w p q : Bool) (i j : Fin 5)
    (f : signedCubeObject (P := P) (k := k) w p q (!p) (mixedCommonBits w p q i) ⟶
      signedCubeObject w p q (!p) (mixedCommonBits w p q j)) (σ τ : Fin 3 → Bool) :
    ((mixedCommonCylinder w p q i).hom ≫ f ≫ (mixedCommonCylinder w p q j).inv).val σ τ =
      f.val (mixedCommonExpand w p q i σ) (mixedCommonExpand w p q j τ) := by
  rw [FoamCat.comp_val, Matrix.mul_apply]
  erw [Finset.sum_eq_single (mixedCommonExpand w p q i σ)]
  · rw [FoamCat.comp_val, Matrix.mul_apply]
    erw [Finset.sum_eq_single (mixedCommonExpand w p q j τ)]
    · simp [mixedCommonCylinder_hom_apply, mixedCommonCylinder_inv_apply, Web.chi]
    · intro b _ hb
      simp [mixedCommonCylinder_inv_apply, Web.chi, hb]
    · simp
  · intro a _ ha
    simp [mixedCommonCylinder_hom_apply, Web.chi, ha]
  · simp

/-- The canonical cylinder ends at the actual five-term Gaussian complement. -/
def mixedReducedCylinder (w p q : Bool) (i : Fin 5) :
    (⟨Fin 3, normalWeb i, mixedCommonDegree w p q i⟩ : FoamCat P k (Fin 3)) ≅
      (mixedReducedComplex w p q).X.X (mixedCommonIndex w p q i) :=
  mixedCommonCylinder w p q i ≪≫ (eqToIso (mixedCommonIndex_obj w p q i)).symm

/-- The retained objects on the two words agree in degree and have explicit
matching cylinders. Commutation with the reduced differential is a separate claim. -/
def mixedTermwiseComparison (p q : Bool) (i : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) true p q).X.X (mixedCommonIndex true p q i) ≅
      (mixedReducedComplex false (!p) q).X.X (mixedCommonIndex false (!p) q i) :=
  (mixedReducedCylinder true p q i).symm ≪≫
    eqToIso (congrArg (fun n => (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)))
      (mixedCommonDegree_eq p q i).symm) ≪≫ mixedReducedCylinder false (!p) q i

end ExoticS4.Gl2.Tangle.ReidemeisterThree

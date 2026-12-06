/- The nontrivial Schur entries of mixed R3 (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCoordinates
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCubeSupport

/-!
# Mixed R3 Schur support

The mixed coordinate degrees leave only one correction per sign. The cube
edge test then restricts the remaining correction to one entry of each word.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- The possible incoming correction joins an outer turnback to the length-two
matching in degree zero when the middle crossing is positive. -/
theorem mixedPositiveSchur_support (w p : Bool) (i j : Fin 5) :
    (SignedCubeStep (mixedCommonBits w p true i) ((!p, true), p) ∧
      SignedCubeStep (mixedIncomingBits p true) (mixedCommonBits w p true j)) ↔
      i = (if w then 3 else 2) ∧
        j = mixedDegreeZeroTurnbacks (if w then p else !p) true := by
  decide +revert

/-- The possible outgoing correction begins at the length-two matching in
degree zero and ends at an outer turnback when the middle crossing is negative. -/
theorem mixedNegativeSchur_support (w p : Bool) (i j : Fin 5) :
    (SignedCubeStep (mixedCommonBits w p false i) (mixedOutgoingBits p false) ∧
      SignedCubeStep ((!p, false), p) (mixedCommonBits w p false j)) ↔
      i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧
        j = (if w then 3 else 2) := by
  decide +revert

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem mixedExpanded_d_zero (w p q : Bool)
    (a b : (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι)
    (u v : (Bool × Bool) × Bool)
    (ha : a.1 = signedIndex w p q (!p) u) (hb : b.1 = signedIndex w p q (!p) v)
    (h : ¬ SignedCubeStep u v) :
    (signedDeloopedComplex w p q (!p)).d a b = 0 := by
  rw [signedDelooped_d_apply]
  have hz : (signedWord (P := P) (k := k) w p q (!p)).complex.d a.1 b.1 = 0 := by
    rw [ha, hb]
    exact mixedCube_d_zero_of_no_step w p q u v h
  rw [hz, Limits.zero_comp, Limits.comp_zero]

/-- A positive middle crossing has one possible Schur entry in the common coordinates. -/
theorem mixedReduced_positiveMiddle_offCorner (w p : Bool) (i j : Fin 5)
    (h : ¬ (i = (if w then 3 else 2) ∧
      j = mixedDegreeZeroTurnbacks (if w then p else !p) true)) :
    (mixedReducedComplex (P := P) (k := k) w p true).d
        (mixedCommonIndex w p true i) (mixedCommonIndex w p true j) =
      (signedDeloopedComplex w p true (!p)).d
        (mixedCommonExpandedIndex w p true i) (mixedCommonExpandedIndex w p true j) := by
  rw [mixedReduced_d_positiveMiddle]
  by_cases hi : SignedCubeStep (mixedCommonBits w p true i) ((!p, true), p)
  · have hj : ¬ SignedCubeStep (mixedIncomingBits p true) (mixedCommonBits w p true j) :=
      fun he => h ((mixedPositiveSchur_support w p i j).mp ⟨hi, he⟩)
    have hz := mixedExpanded_d_zero (P := P) (k := k) w p true
      (mixedIncomingIndex w p true) (mixedCommonExpandedIndex w p true j)
      _ _ rfl rfl hj
    rw [hz, Limits.comp_zero, Limits.comp_zero, sub_zero]
  · have hz := mixedExpanded_d_zero (P := P) (k := k) w p true
      (mixedCommonExpandedIndex w p true i) (signedSplitCircleIndex w p true (!p) true)
      _ _ rfl rfl (by simpa only [Bool.not_not] using hi)
    rw [hz, Limits.zero_comp, sub_zero]

/-- A negative middle crossing has the transposed exceptional support. -/
theorem mixedReduced_negativeMiddle_offCorner (w p : Bool) (i j : Fin 5)
    (h : ¬ (i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧
      j = (if w then 3 else 2))) :
    (mixedReducedComplex (P := P) (k := k) w p false).d
        (mixedCommonIndex w p false i) (mixedCommonIndex w p false j) =
      (signedDeloopedComplex w p false (!p)).d
        (mixedCommonExpandedIndex w p false i) (mixedCommonExpandedIndex w p false j) := by
  rw [mixedReduced_d_negativeMiddle]
  by_cases hi : SignedCubeStep (mixedCommonBits w p false i) (mixedOutgoingBits p false)
  · have hj : ¬ SignedCubeStep ((!p, false), p) (mixedCommonBits w p false j) :=
      fun he => h ((mixedNegativeSchur_support w p i j).mp ⟨hi, he⟩)
    have hz := mixedExpanded_d_zero (P := P) (k := k) w p false
      (mixedReducedSource w p false).val (mixedCommonExpandedIndex w p false j)
      _ _ rfl rfl (by simpa only [Bool.not_not] using hj)
    rw [hz, Limits.comp_zero, Limits.comp_zero, sub_zero]
  · have hz := mixedExpanded_d_zero (P := P) (k := k) w p false
      (mixedCommonExpandedIndex w p false i) (mixedReducedTarget w p false).val
      _ _ rfl rfl hi
    rw [hz, Limits.zero_comp, sub_zero]

end ExoticS4.Gl2.Tangle.ReidemeisterThree

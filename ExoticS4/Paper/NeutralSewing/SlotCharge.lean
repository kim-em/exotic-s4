module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The charge relation at one slot

The two incidences of a slot are distinct positions. The two neighboring match
variables are measured in one polygon frame. X l.2763–2790 and l.2881–2898.
-/

@[expose] public section

namespace ExoticS4.NeutralSewing

/-- Coordinates `(u, w)` in the basis of primitive sections and fibers.
An element represents the even physical charge `2(u, w)`. -/
abbrev EvenCharge := ℤ × ℤ

/-- Left and right incidence offsets followed by the left and right match charges.
Incidence offsets are measured in units of two. -/
abbrev SlotData := ℤ × ℤ × EvenCharge × EvenCharge

/-- The difference of the two slot transpositions, with the mates incorporated in
the two offset maps (X l.2770–2774). -/
def slotRelation (left right : EvenCharge →+ ℤ) : EvenCharge →+ SlotData :=
  left.prod ((-right).prod ((AddMonoidHom.id EvenCharge).prod (-AddMonoidHom.id EvenCharge)))

/-- One-slot version of the match quotient in X l.2767–2774. -/
abbrev SlotCharge (left right : EvenCharge →+ ℤ) :=
  SlotData ⧸ (slotRelation left right).range

/-- Left absorption of `v` adds its left offset and increases the left match charge. -/
def leftFace (left : EvenCharge →+ ℤ) (n : SlotData) (v : EvenCharge) : SlotData :=
  n + (left v, 0, v, 0)

/-- Right absorption of `v` adds its right offset and increases the right match charge. -/
def rightFace (right : EvenCharge →+ ℤ) (n : SlotData) (v : EvenCharge) : SlotData :=
  n + (0, right v, 0, v)

/-- The two end faces have the same charge in the match quotient, even when they
have different unbalanced incidence and match coordinates (X l.2887–2898). -/
theorem faces_same_charge (left right : EvenCharge →+ ℤ) (n : SlotData) (v : EvenCharge) :
    (QuotientAddGroup.mk' (slotRelation left right).range) (leftFace left n v) =
      (QuotientAddGroup.mk' (slotRelation left right).range) (rightFace right n v) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨v, ?_⟩
  simp [slotRelation, leftFace, rightFace, add_sub_add_left_eq_sub, Prod.sub_def]

/-- If the two offset functionals jointly detect all slot charges, a pure match
label survives in the quotient unless both of its entries vanish (X l.2786–2789). -/
theorem match_class_eq_zero_iff (left right : EvenCharge →+ ℤ)
    (detect : ∀ v, left v = 0 → right v = 0 → v = 0) (a b : EvenCharge) :
    (QuotientAddGroup.mk' (slotRelation left right).range) (0, 0, a, b) = 0 ↔
      a = 0 ∧ b = 0 := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    have hz : v = 0 := detect v (congrArg Prod.fst hv)
      (neg_eq_zero.mp (congrArg (fun x : SlotData => x.2.1) hv))
    simpa [hz, Prod.ext_iff] using hv.symm
  · rintro ⟨rfl, rfl⟩
    exact (slotRelation left right).range.zero_mem

/-- The mark on each side of slot `0|6` is the other side's fiber
(X l.535–539, 583–590). Choose the mate signs as positive coordinate readings. -/
def seamZeroOffset : EvenCharge →+ ℤ := AddMonoidHom.fst ℤ ℤ

/-- The companion offset along the regular fiber of seam 6, in the same slot frame
(X l.535–539, 583–590). -/
def seamSixOffset : EvenCharge →+ ℤ := AddMonoidHom.snd ℤ ℤ

/-- In the physical slot `0|6`, putting the even seam-0 fiber entry on the left
can give two vacuum matches; putting it on the right leaves two nonzero matches
and a nonzero seam-6 offset. The two results nevertheless have the same quotient
charge (X l.2881–2898). -/
theorem seamZeroSix_fiber_faces :
    let v : EvenCharge := (0, 1)
    let n : SlotData := (0, 0, -v, 0)
    leftFace seamZeroOffset n v = 0 ∧
      rightFace seamSixOffset n v ≠ 0 ∧
      (QuotientAddGroup.mk' (slotRelation seamZeroOffset seamSixOffset).range)
        (rightFace seamSixOffset n v) = 0 := by
  dsimp only
  have hleft : leftFace seamZeroOffset (0, 0, -(0, 1), 0) (0, 1) = 0 := by
    decide
  exact ⟨hleft, by decide, (faces_same_charge seamZeroOffset seamSixOffset _ _).symm.trans
    (by simp only [hleft, map_zero])⟩

end ExoticS4.NeutralSewing

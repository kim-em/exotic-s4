module

public import ExoticS4.Paper.AnnularClosure
public import ExoticS4.Paper.PlanarHom.BlueEndpointMotion

/-!
# The endpoint braid of the bent annular boundary

For the meridional cut in X l.3982–3993 and 4030–4033, read the source list
first and the oppositely oriented target list in reverse order. Equal core
windings supply a balanced blue boundary. The existing smooth braid motion
then puts its incoming arrows in even slots.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Gl2.Tangle Movie

/-- Read the source list, then reverse the order and blue arrows of the
target list (X l.4030–4033). -/
def bentCoreWord (P Q : List Bool) : List Bool :=
  P ++ Q.reverse.map Bool.not

private theorem coreWinding_map_not (P : List Bool) :
    coreWinding (P.map Bool.not) = -coreWinding P := by
  induction P with
  | nil => simp [coreWinding]
  | cons b P ih => cases b <;> simp [coreWinding] at ih ⊢ <;> omega

/-- The signed count on the bent boundary is source winding minus target
winding (X l.3863–3866, 4030–4033). -/
theorem coreWinding_bentCoreWord (P Q : List Bool) :
    coreWinding (bentCoreWord P Q) = coreWinding P - coreWinding Q := by
  calc
    coreWinding (bentCoreWord P Q) = coreWinding P + coreWinding (Q.reverse.map Bool.not) := by
      simp [bentCoreWord, coreWinding]
    _ = coreWinding P - coreWinding Q := by
      rw [coreWinding_map_not]
      simp [coreWinding, List.map_reverse, sub_eq_add_neg]

private theorem coreWinding_eq_count (P : List Bool) :
    coreWinding P = 2 * (P.count true : ℤ) - P.length := by
  induction P with
  | nil => simp [coreWinding]
  | cons b P ih => cases b <;> simp [coreWinding] at ih ⊢ <;> omega

/-- A length-indexed reading of the two bent lists (X l.4030–4033). -/
def bentCoreVector (P Q : List Bool) {m : ℕ}
    (hlen : P.length + Q.length = 2 * m) : List.Vector Bool (2 * m) :=
  ⟨bentCoreWord P Q, by simpa [bentCoreWord] using hlen⟩

/-- Construct the marked disk boundary at the annular cut. The checkerboard
labels are attached to the cyclic slots independently of the blue arrows
(X l.3982–3993, 4030–4033). -/
def bentCoreBoundary (P Q : List Bool) {m : ℕ} (hlen : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) : DiagramBoundary (Fin m) where
  count := m
  order := DiagramBoundary.interleaveSlots m
  out_even c := by
    change (2 * c.val) % 2 = 0
    omega
  in_odd c := by
    change (2 * c.val + 1) % 2 = 1
    omega
  blueIn i := List.Vector.get (bentCoreVector P Q hlen) (DiagramBoundary.interleaveSlots m i)
  blue_balanced := by
    simp only [Equiv.apply_symm_apply]
    rw [← List.Vector.count_toList true]
    change (bentCoreWord P Q).count true = m
    have hc := coreWinding_eq_count (bentCoreWord P Q)
    have hz := coreWinding_bentCoreWord P Q
    have hl : (bentCoreWord P Q).length = 2 * m := by simpa [bentCoreWord] using hlen
    omega

/-- Read the blue orientation at an actual cyclic slot before braiding
(X l.4030–4033). -/
theorem bentCoreBoundary_incoming (P Q : List Bool) {m : ℕ}
    (hlen : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    (i : Fin (2 * m)) :
    (bentCoreBoundary P Q hlen hw).incoming i ↔ (bentCoreVector P Q hlen).get i = true := by
  change (bentCoreVector P Q hlen).get
      ((DiagramBoundary.interleaveSlots m) ((DiagramBoundary.interleaveSlots m).symm i)) =
    true ↔ _
  exact ((DiagramBoundary.interleaveSlots m).apply_symm_apply i).symm ▸ Iff.rfl

/-- For a nonempty bent boundary, a finite braid and its smooth motion
transport the blue orientations into alternating slots (X l.3982–3993).
The endpoint comparison uses the same word that determines the motion. -/
theorem exists_bentCoreBraid (P Q : List Bool) {m n : ℕ}
    (hlen : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    (hn : 2 * m = n + 1) :
    ∃ w : List (BraidLetter (Fin n)), ∀ i : Fin (2 * m),
      let j := finCongr hn i
      ((bentCoreBoundary P Q hlen hw).incoming i ↔
        (BraidLetter.endpointPermutation w j).val % 2 = 0) ∧
      BraidLetter.wordMotion w (w.length : ℝ) (BraidLetter.slot j) =
        BraidLetter.slot (BraidLetter.endpointPermutation w j) := by
  obtain ⟨w, hw⟩ := (bentCoreBoundary P Q hlen hw).exists_alternatingWord hn
  exact ⟨w, fun i ↦ ⟨hw i, BraidLetter.wordMotion_end w le_rfl _⟩⟩

end ExoticS4

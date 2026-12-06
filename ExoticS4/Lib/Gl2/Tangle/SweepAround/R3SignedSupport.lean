/- The finite support test for MWW's signed Reidemeister III sweep clips. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedDelooping
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3Support

/-! # The four entries to check in any signed RIII sweep map

MWW (3.3)–(3.4) orders the crossings top to bottom on both sides. The
moving strand in the `212 → 121` clip meets the first two crossings on the
source and the last two on the target (lines 604–611). Reversing the three
signs carries the internal crossing from the last to the first position.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- In the actual signed cube coordinates, Lemma 3.12 (lines 672–683)
is equivalent to the vanishing of four specified entries. The hypotheses
apply to any degree-zero chain map, including a modified representative. -/
theorem signedSweepFiltered_iff (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f ↔
    (∀ (i j : (Bool × Bool) × Bool),
      (i = ((false, false), true) ∧
        (j = ((false, false), true) ∨ j = ((false, true), false))) ∨
      ((i = ((false, true), true) ∨ i = ((true, false), true)) ∧ j = ((false, true), true)) →
      F.f (signedIndex false p q r i) (signedIndex true r q p j) = 0) := by
  let deg (a b c : Bool) (i : (Bool × Bool) × Bool) :=
    crossingDegree a i.1.1 + crossingDegree b i.1.2 + crossingDegree c i.2
  let Bad (i j : (Bool × Bool) × Bool) :=
    (i = ((false, false), true) ∧
      (j = ((false, false), true) ∨ j = ((false, true), false))) ∨
    ((i = ((false, true), true) ∨ i = ((true, false), true)) ∧ j = ((false, true), true))
  have hBad : ∀ (p q r : Bool) (i j : (Bool × Bool) × Bool),
      (deg r q p j = deg p q r i ∧
        ¬ sweepExternalDegree false p q r i ≤ sweepExternalDegree true r q p j) ↔
        Bad i j := by
    rintro p q r ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩
    dsimp only [deg, Bad]
    cases p <;> cases q <;> cases r <;> decide +revert
  constructor
  · intro hf i j hb
    by_contra hn
    have hle := hf _ _ hn
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hle
    exact ((hBad p q r i j).mpr hb).2 hle
  · intro hf i j h
    obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (signedIndex false p q r).surjective i
    obtain ⟨⟨⟨d, e⟩, f⟩, rfl⟩ := (signedIndex true r q p).surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    by_contra hle
    have hd := F.deg _ _ h
    rw [signedIndex_deg, signedIndex_deg, add_zero] at hd
    exact h (hf _ _ ((hBad p q r _ _).mp ⟨hd, hle⟩))

end ExoticS4.Gl2.Tangle.ReidemeisterThree

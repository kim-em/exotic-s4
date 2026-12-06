/- Internal filtration of the signed cubes in MWW Lemma 3.12 (lines 674–683). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePivots
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PivotFiltration
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedSupport

/-!
# Internal grading of the signed Reidemeister III cubes

A cube differential can increase a crossing bit or leave it fixed. In particular
it respects the internal cohomological grading. On degree-zero chain maps that
grading gives the same support condition as MWW's external homological grading.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open SweepAround (Filtered)
open MovieTool.R3Input (leftSigned rightSigned)

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The cohomological degree of the last crossing on `212` and the first on `121`. -/
def signedSweepInternalGrade (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) : ℤ :=
  let b := (signedIndex w p q r).symm i
  if w then crossingDegree p b.1.1 else crossingDegree r b.2

/-- Delooping leaves the internal grade attached to the original vertex. -/
def signedDeloopedSweepGrade (w p q r : Bool)
    (i : (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι) : ℤ :=
  signedSweepInternalGrade w p q r i.1

private theorem first_pos_d_back :
    (first (P := P) (k := k) true).complex.d true false = 0 := rfl

private theorem first_neg_d_back :
    (first (P := P) (k := k) false).complex.d true false = 0 := rfl

private theorem second_pos_d_back :
    (second (P := P) (k := k) true).complex.d true false = 0 := rfl

private theorem second_neg_d_back :
    (second (P := P) (k := k) false).complex.d true false = 0 := rfl

private theorem stack_d_zero_of_left (D E : Diagram P k (Fin 3))
    (i j : D.complex.X.ι × E.complex.X.ι) (hij : i.1 ≠ j.1)
    (hd : D.complex.d i.1 j.1 = 0) : (stack D E).complex.d i j = 0 := by
  simp only [stack_d_apply, tensor_d_apply, Cx.sgn, hd,
    Mat_.id_apply_of_ne D.complex.X i.1 j.1 hij, smul_zero, Pairing.map_zero_left,
    add_zero, Functor.map_zero]

private theorem stack_d_zero_of_right (D E : Diagram P k (Fin 3))
    (i j : D.complex.X.ι × E.complex.X.ι) (hij : i.2 ≠ j.2)
    (hd : E.complex.d i.2 j.2 = 0) : (stack D E).complex.d i j = 0 := by
  simp only [stack_d_apply, tensor_d_apply, hd,
    Mat_.id_apply_of_ne E.complex.X i.2 j.2 hij, Pairing.map_zero_right,
    add_zero, Functor.map_zero]

private theorem signedCube_d_internal_zero (w p q r a b c d e f : Bool)
    (h : (if w then a = true ∧ d = false else c = true ∧ f = false)) :
    (signedWord (P := P) (k := k) w p q r).complex.d
      (signedIndex w p q r ((a, b), c)) (signedIndex w p q r ((d, e), f)) = 0 := by
  cases w
  · change c = true ∧ f = false at h
    obtain ⟨rfl, rfl⟩ := h
    cases p <;> cases q <;> cases r
    all_goals
      dsimp only [signedWord, signedIndex, signedVertex, Equiv.ofBijective,
        Equiv.coe_fn_mk, cond, rightSigned]
    all_goals
      apply stack_d_zero_of_right _ _ _ _ (show (true : Bool) ≠ false by decide)
      first | exact second_pos_d_back | exact second_neg_d_back
  · change a = true ∧ d = false at h
    obtain ⟨rfl, rfl⟩ := h
    cases p <;> cases q <;> cases r
    all_goals
      dsimp only [signedWord, signedIndex, signedVertex, Equiv.ofBijective,
        Equiv.coe_fn_mk, cond, leftSigned]
    all_goals
      apply stack_d_zero_of_left _ _ _ _ (show (true, b) ≠ (false, e) by simp)
      apply stack_d_zero_of_left _ _ _ _ (show (true : Bool) ≠ false by decide)
      first | exact first_pos_d_back | exact first_neg_d_back

/-- The signed cube differential preserves the internal filtration before any cancellations. -/
theorem signedCube_d_internal_filtered (w p q r : Bool) :
    Filtered (signedSweepInternalGrade (P := P) (k := k) w p q r)
      (signedSweepInternalGrade w p q r) (signedWord w p q r).complex.d := by
  intro i j hn
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (signedIndex w p q r).surjective i
  obtain ⟨⟨⟨d, e⟩, f⟩, rfl⟩ := (signedIndex w p q r).surjective j
  by_contra h
  apply hn
  apply signedCube_d_internal_zero
  simp only [signedSweepInternalGrade, Equiv.symm_apply_apply] at h
  exact (show ∀ w p r a c d f : Bool,
    ¬ (if w then crossingDegree p a else crossingDegree r c) ≤
        (if w then crossingDegree p d else crossingDegree r f) →
      (if w then a = true ∧ d = false else c = true ∧ f = false) from by decide)
    w p r a c d f h

/-- The conjugated differential still respects the same grading on split terms. -/
theorem signedDelooped_d_internal_filtered (w p q r : Bool) :
    Filtered (signedDeloopedSweepGrade (P := P) (k := k) w p q r)
      (signedDeloopedSweepGrade w p q r) (signedDeloopedComplex w p q r).d := by
  intro i j hn
  apply signedCube_d_internal_filtered w p q r i.1 j.1
  intro hz
  exact hn (by simp only [signedDelooped_d_apply, hz, Limits.comp_zero, Limits.zero_comp])

/-- Expanding the circle term is filtered in the internal grade. -/
theorem signedDeloopHom_internal_filtered (w p q r : Bool) :
    Filtered (signedSweepInternalGrade (P := P) (k := k) w p q r)
      (signedDeloopedSweepGrade w p q r) (signedDeloopIso w p q r).hom.f := by
  intro i j hn
  by_cases h : i = j.1
  · exact h ▸ le_rfl
  · exact (hn (by simp only [signedDeloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
      dite_eq_right h])).elim

/-- Recombining the circle term is filtered in the internal grade. -/
theorem signedDeloopInv_internal_filtered (w p q r : Bool) :
    Filtered (signedDeloopedSweepGrade (P := P) (k := k) w p q r)
      (signedSweepInternalGrade w p q r) (signedDeloopIso w p q r).inv.f := by
  intro i j hn
  by_cases h : i.1 = j
  · exact h ▸ le_rfl
  · exact (hn (by simp only [signedDeloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
      dite_eq_right h])).elim

/-- For a chain map, internal cohomological filtration implies MWW external
homological filtration (MWW 677–678). -/
theorem signedSweepFiltered_of_internal (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex)
    (hf : Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f) :
    Filtered (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f := by
  intro i j hn
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (signedIndex false p q r).surjective i
  obtain ⟨⟨⟨d, e⟩, f⟩, rfl⟩ := (signedIndex true r q p).surjective j
  have hd := F.deg _ _ hn
  have hi := hf _ _ hn
  simp only [signedIndex_deg, add_zero] at hd
  simp only [signedSweepInternalGrade, Equiv.symm_apply_apply, Bool.false_eq_true,
    ite_false, ite_true] at hi
  simp only [Function.comp_apply, Equiv.symm_apply_apply, sweepExternalDegree,
    Bool.false_eq_true, ite_false, ite_true]
  omega

end ExoticS4.Gl2.Tangle.ReidemeisterThree

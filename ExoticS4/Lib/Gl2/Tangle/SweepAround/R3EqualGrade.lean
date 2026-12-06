/- Corresponding web entries in MWW Proposition 3.13 (lines 686–694). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedSupport
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Signs

/-!
# Common resolution coordinates for front and back RIII

The web labels record parallel or turnback smoothings in crossing order.
They identify the underlying webs of the two passages even when the resolved
summands have different homological and quantum shifts. At equal external
grade, a degree-zero map can contribute at twelve pairs of these labels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Three smoothing labels in crossing order. True marks the turnback smoothing. -/
abbrev SweepResolution := (Bool × Bool) × Bool

/-- Convert smoothing labels into the resolution bits in a signed cube. -/
def sweepResolutionBits (p q r : Bool) (x : SweepResolution) : (Bool × Bool) × Bool :=
  ((smoothingIndex p x.1.1, smoothingIndex q x.1.2), smoothingIndex r x.2)

/-- The actual cube index of a specified resolution. -/
def sweepResolutionIndex (w p q r : Bool) (x : SweepResolution) :
    (signedWord (P := P) (k := k) w p q r).complex.X.ι :=
  signedIndex w p q r (sweepResolutionBits p q r x)

private theorem smoothingIndex_smoothingIndex (p x : Bool) :
    smoothingIndex p (smoothingIndex p x) = x := by
  cases p <;> cases x <;> rfl

/-- Smoothing labels enumerate every actual cube summand exactly once. -/
theorem sweepResolutionIndex_bijective (w p q r : Bool) :
    Function.Bijective (sweepResolutionIndex (P := P) (k := k) w p q r) := by
  have h : Function.Involutive (sweepResolutionBits p q r) := by
    rintro ⟨⟨a, b⟩, c⟩
    simp only [sweepResolutionBits, smoothingIndex_smoothingIndex]
  exact (signedIndex w p q r).bijective.comp h.bijective

/-- Corresponding front and back labels have the same nine-arc web, with the shift
specified by the signed cube (MWW Definition 3.7 and the remark, lines 481–491). -/
theorem sweepResolutionIndex_obj (w p q r : Bool) (x : SweepResolution) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X (sweepResolutionIndex w p q r x) =
      ⟨Arcs, resolution w x.1.1 x.1.2 x.2,
        (signedWord (P := P) (k := k) w p q r).complex.deg (sweepResolutionIndex w p q r x)⟩ := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  simp only [sweepResolutionIndex, sweepResolutionBits, signedIndex_obj, signedIndex_deg,
    smoothingIndex_smoothingIndex]

/-- MWW external homological degree in the common resolution labels. -/
def sweepResolutionExternalGrade (w p q r : Bool) (x : SweepResolution) : ℤ :=
  sweepExternalDegree w p q r (sweepResolutionBits p q r x)

/-- The two external crossings contribute opposite degrees when both signs reverse. -/
theorem sweepResolutionExternalGrade_rev (w s r : Bool) (x : SweepResolution) :
    (if w then sweepResolutionExternalGrade true r (!s) (!s) x
      else sweepResolutionExternalGrade false (!s) (!s) r x) =
    -(if w then sweepResolutionExternalGrade true r s s x
      else sweepResolutionExternalGrade false s s r x) := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  cases w <;> cases s <;> decide +revert

/-- A pair can contribute to the equal-grade part if its internal smoothing and
the number of external turnbacks agree. The internal crossing moves from last
on `212` to first on `121` (MWW lines 604–611, 686–694). -/
def sweepEqualGradePair (x y : SweepResolution) : Prop :=
  x.2 = y.1.1 ∧ x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat

instance (x y : SweepResolution) : Decidable (sweepEqualGradePair x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The same twelve pairs can contribute for every sign choice. -/
theorem sweepEqualGradePair_card :
    Fintype.card {x : SweepResolution × SweepResolution // sweepEqualGradePair x.1 x.2} = 12 := by
  decide

/-- The two grading conditions of an equal-grade degree-zero entry give precisely
the sign-independent smoothing criterion. -/
theorem sweepEqualGradePair_iff (s r : Bool) (x y : SweepResolution) :
    ((signedWord (P := P) (k := k) true r s s).complex.deg
          (sweepResolutionIndex true r s s y) =
        (signedWord (P := P) (k := k) false s s r).complex.deg
          (sweepResolutionIndex false s s r x) ∧
      sweepResolutionExternalGrade false s s r x = sweepResolutionExternalGrade true r s s y) ↔
    sweepEqualGradePair x y := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨d, e⟩, f⟩ := y
  simp only [sweepResolutionIndex, sweepResolutionBits, signedIndex_deg]
  decide +revert

/-- Evaluate the actual foam entry in the common nine-arc coordinates, including
the dependent transports of the original cube indices. -/
def sweepResolutionEntry (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    Matrix (Arcs → Bool) (Arcs → Bool) R :=
  let e := Equiv.cast (congrArg FoamCat.E
    (sweepResolutionIndex_obj (P := P) (k := k) false s s r x))
  let f := Equiv.cast (congrArg FoamCat.E
    (sweepResolutionIndex_obj (P := P) (k := k) true r s s y))
  fun σ τ => (F.f (sweepResolutionIndex false s s r x)
    (sweepResolutionIndex true r s s y)).val (σ ∘ e) (τ ∘ f)

private theorem sweepResolutionEntry_eq_zero (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution)
    (h : F.f (sweepResolutionIndex false s s r x) (sweepResolutionIndex true r s s y) = 0) :
    sweepResolutionEntry s r F x y = 0 := by
  funext σ τ
  simp only [sweepResolutionEntry, h, FoamCat.zero_val, Matrix.zero_apply]

/-- Evaluate the external-grade-preserving part of a sweep map in the common
resolution coordinates. -/
def sweepEqualGradeEntry (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    Matrix (Arcs → Bool) (Arcs → Bool) R :=
  if sweepResolutionExternalGrade false s s r x = sweepResolutionExternalGrade true r s s y
  then sweepResolutionEntry s r F x y else 0

private theorem sweepEqualGradeEntry_eq (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    sweepEqualGradeEntry s r F x y =
      if sweepEqualGradePair x y then sweepResolutionEntry s r F x y else 0 := by
  have hpair := sweepEqualGradePair_iff (P := P) (k := k) s r x y
  by_cases hp : sweepEqualGradePair x y
  · rw [sweepEqualGradeEntry, ite_eq_left (hpair.mpr hp).2, ite_eq_left hp]
  · rw [ite_eq_right hp, sweepEqualGradeEntry]
    split
    · rename_i hg
      apply sweepResolutionEntry_eq_zero
      by_contra hn
      have hd := (F.deg _ _ hn).trans (add_zero _)
      exact hp (hpair.mp ⟨hd, hg⟩)
    · rfl

/-- For maps expressed in the same signed convention, the comparison of MWW
Proposition 3.13 (lines 686–694) reduces to twelve pairs of smoothing labels. -/
theorem sweepEqualGradeEntry_comparison_iff (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex)
    (G : (signedWord (P := P) (k := k) false (!s) (!s) r).complex ⟶
      (signedWord true r (!s) (!s)).complex) :
    (∀ x y, sweepEqualGradeEntry s r F x y = sweepEqualGradeEntry (!s) r G x y) ↔
      (∀ x y, sweepEqualGradePair x y →
        sweepResolutionEntry s r F x y = sweepResolutionEntry (!s) r G x y) := by
  constructor
  · intro h x y hp
    simpa only [sweepEqualGradeEntry_eq, ite_eq_left hp] using h x y
  · intro h x y
    simp only [sweepEqualGradeEntry_eq]
    split
    · exact h x y ‹_›
    · rfl

/-- The phase of the first external turnbacks at the two ends, in the order
of MWW (3.3)–(3.4), lines 604–667. -/
def sweepExternalPhase (x y : SweepResolution) : R :=
  SweepAround.riiSign (x.1.1.toNat + y.1.2.toNat)

/-- The signed local comparison needed in MWW Proposition 3.13 reduces to
the same twelve raw coefficient pairs. The finite sign check gives the
equations on the right in the shaded presentation
(`blueprint/spikes/K7-r3-signs.md`, MWW lines 686–694). -/
theorem sweepEqualGradeEntry_signed_comparison_iff (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex)
    (G : (signedWord (P := P) (k := k) false (!s) (!s) r).complex ⟶
      (signedWord true r (!s) (!s)).complex) :
    (∀ x y, sweepEqualGradeEntry s r F x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry (!s) r G x y) ↔
    (∀ x y, sweepEqualGradePair x y → sweepResolutionEntry s r F x y =
      sweepExternalPhase (R := R) x y • sweepResolutionEntry (!s) r G x y) :=
  ⟨fun h x y hp => by simpa only [sweepEqualGradeEntry_eq, ite_eq_left hp] using h x y,
    fun h x y => if hp : sweepEqualGradePair x y then
      by simpa only [sweepEqualGradeEntry_eq, ite_eq_left hp] using h x y hp
    else by simp only [sweepEqualGradeEntry_eq, ite_eq_right hp, smul_zero]⟩

end ExoticS4.Gl2.Tangle.ReidemeisterThree

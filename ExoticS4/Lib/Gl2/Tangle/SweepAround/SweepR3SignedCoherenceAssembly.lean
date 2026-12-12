/-
Unified sweep-around signed Reidemeister III coherence assembly (Paper F §4; MWW §3.5–3.6,
(3.3)–(3.4), Lemma 3.11, Lemma 3.12, Proposition 3.13, Corollary 3.14).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3Support
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedSupport
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3EqualGrade
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3HalfStatePhase
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientData
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientCoordinates
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientMatching
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientUnits
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3TransportedDifferential
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedFiltration
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3MixedSupport
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3NegativePivot
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3NegativeSupport
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedComparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3HomotopyObstruction

/-!
# Sweep-Around Signed Reidemeister III Coherence Assembly

Pure-library assembly unifying all fifteen signed Reidemeister III sweep-around leaf modules
(`Paper F §4`, Morrison–Walker–Wedrich §3.5–3.6, (3.3)–(3.4), Lemmas 3.11–3.12, Proposition 3.13):

1. **R3 Support, Signed Support, Equal-Grade & Half-State Phase Package**
   (`R3Support`, `R3SignedSupport`, `R3EqualGrade`, `R3HalfStatePhase`):
   - Exact negation bridge between `sweepExternalDegree` and `positiveSweepExternalDegree`,
     sign-specific degree bounds, involutive `sweepResolutionBitsEquiv` /
     `sweepResolutionIndexEquiv`, and uniform sign coordinate identifications.
   - Explicit four-entry characterization of `signedSweepFiltered_iff`, resolution-coordinate
     reformulation, algebraic closure under chain-map linear combinations (`cxHomZero`, `cxHomAdd`,
     `cxHomNeg`, `cxHomSub`, `cxHomZsmul`), and four-entry vanishing for `positiveInv`.
   - Decomposition of the twelve `sweepEqualGradePair` pairs by internal smoothing (`6 + 6`) and
     external turnback count (`2 + 8 + 2`), linearity of `sweepResolutionEntry` and
     `sweepEqualGradeEntry`, active-pair crossing invariance of `sweepExternalPhase`, and
     spectator-invariant half-state sign factorization (`R3SupportPhasePackage`).

2. **Coloured Coefficient Coordinates, Matching & Units Package**
   (`R3CoefficientData`, `R3CoefficientCoordinates`, `R3CoefficientMatching`,
   `R3CoefficientUnits`):
   - Gaussian-integer (`Coeff = Zsqrtd (-1)`) pigment algebra, `pigmentHom` phase/half-state
     factorization, `quantumUnit` scaling laws, explicit evaluation of `circleFactor` via
     `circleCup_factor`, and exact delooping cup/cap duality sums (`= 1` for opposite dots, `= 0`
     for equal dots).
   - Boundary-bit equivalence `bitEquiv`, circle-bit independence on non-circle resolutions,
     colour-extension determination of `sweepResolutionEntry`, matching-cylinder transport
     extensionality, relative cycle bounds (`1 ≤ card ≤ 3`), parallel identity matching (`3`
     cycles), boundary-colouring constancy of `matchingEntry` at `(parallelState, parallelState)`,
     and vanishing off the undotted quantum-degree line (`R3CoefficientMatchingUnitsPackage`).

3. **Transported Differential, Signed Filtration & Mixed Support Package**
   (`R3TransportedDifferential`, `R3SignedFiltration`, `R3MixedSupport`):
   - Four-stage `d² = 0` bridge: exact `d² = 0` in `Coeff = Zsqrtd (-1)` (`differential`),
     lifted through `pigmentHom P`, then through `differentialWeight_eq` to `differentialValue`,
     and finally through `matchingDifferential_apply` to `matchingDifferential`, together with
     self-vanishing, circle-to-circle vanishing, and quantum-exponent classification (`0, 1, 2`).
   - Exact degree balance `signedSweepInternalGrade - sweepExternalDegree = deg`, establishing the
     full two-way equivalence `signedSweepFiltered_iff_internal`, four-entry internal filtration
     test, `gradePart` coincidence between internal and external gradings, and bilateral
     delooping conjugation stability.
   - Linearity, homotopy functoriality, homotopy idempotence, internal filtration, four-entry
     vanishing, and matching-entry weight expansion for `mixedSweepRepresentative`
     (`R3TransportedFiltrationMixedPackage`).

4. **Negative Pivot, Negative Support, Signed Comparison & Homotopy Obstruction Package**
   (`R3NegativePivot`, `R3NegativeSupport`, `R3SignedComparison`, `R3HomotopyObstruction`):
   - Adapted all-negative source pivot cancellation, internal filtration, four-entry vanishing,
     matching-entry weight expansion, and full homotopy equivalence `negativeSweepHEquiv` with
     `negativeSweepInv` as filtered inverse.
   - Symmetric, spectator-padded half-state, second-active-crossing, internal-filtration, and
     four-entry versions of MWW Proposition 3.13 (`sweepEqualGradeEntry_eq_phase_smul`), explicit
     evaluation at `parallel` (`+1`) and `circleResolution` (`-1`), and canonical comparisons for
     BOTH internal crossing signs `r = true` (`positiveInv` vs mixed) and `r = false` (mixed vs
     `negativeSweepInv`).
   - Negative-degree vanishing for `matchingArc`, homotopy rigidity and invertibility of the
     retained `110 → 101` component of `positiveInv`, and the complete positive RIII grading
     dichotomy theorem (`R3NegativeComparisonObstructionPackage`).

5. **Master Sweep-Around Signed R3 Coherence Assembly**:
   - `sweepR3SignedCoherence_support_phase_master`,
     `sweepR3SignedCoherence_coefficients_differential_master`,
     `sweepR3SignedCoherence_four_signs_and_obstruction_master`,
     `SweepR3SignedCoherenceCertificate`, and `sweepR3SignedCoherence_full_assembly` unifying all
     fifteen leaf modules into a single signed RIII sweep-around coherence interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.SweepAround.SweepR3SignedCoherenceAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.SweepAround
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
open scoped Web

/-!
### Section 1: R3 Support, Signed Support, Equal-Grade & Half-State Phase Package
-/

section SupportAndPhase

/-! #### Chain-map linear operations (helper algebra on `Cx.Hom`) -/

section CxHomAlgebra

variable {A : Type*} [Category A] [Preadditive A] {K L : Cx A}

/-- The zero chain map between two finite complexes. -/
def cxHomZero (K L : Cx A) : K ⟶ L where
  f := 0
  deg := IsHomog.zero
  comm := by rw [Limits.comp_zero, Limits.zero_comp]

/-- Sum of two chain maps between finite complexes. -/
def cxHomAdd (F G : K ⟶ L) : K ⟶ L where
  f := F.f + G.f
  deg := F.deg.add G.deg
  comm := by rw [Preadditive.comp_add, Preadditive.add_comp, F.comm, G.comm]

/-- Negation of a chain map between finite complexes. -/
def cxHomNeg (F : K ⟶ L) : K ⟶ L where
  f := -F.f
  deg := F.deg.neg
  comm := by rw [Preadditive.comp_neg, Preadditive.neg_comp, F.comm]

/-- Difference of two chain maps between finite complexes. -/
def cxHomSub (F G : K ⟶ L) : K ⟶ L where
  f := F.f - G.f
  deg := F.deg.sub G.deg
  comm := by rw [Preadditive.comp_sub, Preadditive.sub_comp, F.comm, G.comm]

/-- Integer scalar multiple of a chain map between finite complexes. -/
def cxHomZsmul (n : ℤ) (F : K ⟶ L) : K ⟶ L where
  f := n • F.f
  deg := fun i j h => F.deg i j (fun hz => h (by
    change n • F.f i j = 0
    rw [hz, smul_zero]))
  comm := by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, F.comm]

@[simp] theorem cxHomZero_f : (cxHomZero K L).f = 0 := rfl

@[simp] theorem cxHomAdd_f (F G : K ⟶ L) : (cxHomAdd F G).f = F.f + G.f := rfl

@[simp] theorem cxHomNeg_f (F : K ⟶ L) : (cxHomNeg F).f = -F.f := rfl

@[simp] theorem cxHomSub_f (F G : K ⟶ L) : (cxHomSub F G).f = F.f - G.f := rfl

@[simp] theorem cxHomZsmul_f (n : ℤ) (F : K ⟶ L) : (cxHomZsmul n F).f = n • F.f := rfl

/-- Composition distributes over `cxHomZero` on both sides. -/
theorem comp_cxHomZero {M : Cx A} (H : M ⟶ K) : H ≫ cxHomZero K L = cxHomZero M L :=
  Cx.hom_ext Limits.comp_zero

/-- Right composition distributes over `cxHomZero`. -/
theorem cxHomZero_comp {N : Cx A} (H : L ⟶ N) : cxHomZero K L ≫ H = cxHomZero K N :=
  Cx.hom_ext Limits.zero_comp

/-- Left composition distributes over `cxHomAdd`. -/
theorem comp_cxHomAdd {M : Cx A} (H : M ⟶ K) (F G : K ⟶ L) :
    H ≫ cxHomAdd F G = cxHomAdd (H ≫ F) (H ≫ G) :=
  Cx.hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- Right composition distributes over `cxHomAdd`. -/
theorem cxHomAdd_comp {N : Cx A} (F G : K ⟶ L) (H : L ⟶ N) :
    cxHomAdd F G ≫ H = cxHomAdd (F ≫ H) (G ≫ H) :=
  Cx.hom_ext (Preadditive.add_comp _ _ _ _ _ _)

/-- Left composition distributes over `cxHomNeg`. -/
theorem comp_cxHomNeg {M : Cx A} (H : M ⟶ K) (F : K ⟶ L) :
    H ≫ cxHomNeg F = cxHomNeg (H ≫ F) :=
  Cx.hom_ext (Preadditive.comp_neg _ _)

/-- Right composition distributes over `cxHomNeg`. -/
theorem cxHomNeg_comp {N : Cx A} (F : K ⟶ L) (H : L ⟶ N) :
    cxHomNeg F ≫ H = cxHomNeg (F ≫ H) :=
  Cx.hom_ext (Preadditive.neg_comp _ _)

/-- Left composition distributes over `cxHomSub`. -/
theorem comp_cxHomSub {M : Cx A} (H : M ⟶ K) (F G : K ⟶ L) :
    H ≫ cxHomSub F G = cxHomSub (H ≫ F) (H ≫ G) :=
  Cx.hom_ext (Preadditive.comp_sub _ _ _)

/-- Right composition distributes over `cxHomSub`. -/
theorem cxHomSub_comp {N : Cx A} (F G : K ⟶ L) (H : L ⟶ N) :
    cxHomSub F G ≫ H = cxHomSub (F ≫ H) (G ≫ H) :=
  Cx.hom_ext (Preadditive.sub_comp _ _ _)

/-- Left composition commutes with `cxHomZsmul`. -/
theorem comp_cxHomZsmul {M : Cx A} (H : M ⟶ K) (n : ℤ) (F : K ⟶ L) :
    H ≫ cxHomZsmul n F = cxHomZsmul n (H ≫ F) :=
  Cx.hom_ext (Preadditive.comp_zsmul _ _ _)

/-- Right composition commutes with `cxHomZsmul`. -/
theorem cxHomZsmul_comp {N : Cx A} (n : ℤ) (F : K ⟶ L) (H : L ⟶ N) :
    cxHomZsmul n F ≫ H = cxHomZsmul n (F ≫ H) :=
  Cx.hom_ext (Preadditive.zsmul_comp _ _ _)

end CxHomAlgebra

/-! #### External degree, resolution coordinates, and signed four-entry support -/

/-- On the all-positive `212` word, MWW's external homological degree `sweepExternalDegree` is the
exact negation of `positiveSweepExternalDegree`. -/
theorem sweepExternalDegree_positive_false_eq_neg {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (i : (Bool × Bool) × Bool) :
    sweepExternalDegree false true true true i =
      -positiveSweepExternalDegree (P := P) (k := k) false i := rfl

/-- On the all-positive `121` word, MWW's external homological degree `sweepExternalDegree` is the
exact negation of `positiveSweepExternalDegree`. -/
theorem sweepExternalDegree_positive_true_eq_neg {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (i : (Bool × Bool) × Bool) :
    sweepExternalDegree true true true true i =
      -positiveSweepExternalDegree (P := P) (k := k) true i := rfl

/-- The external homological degree of any signed RIII cube vertex always lies in `[-2, 2]`. -/
theorem sweepExternalDegree_bounds (w a b c : Bool) (i : (Bool × Bool) × Bool) :
    -2 ≤ sweepExternalDegree w a b c i ∧ sweepExternalDegree w a b c i ≤ 2 := by
  rcases i with ⟨⟨x, y⟩, z⟩
  cases w <;> cases a <;> cases b <;> cases c <;> decide +revert

/-- When both external crossings are positive, the MWW external degree lies in `[0, 2]`;
when both external crossings are negative, it lies in `[-2, 0]`. -/
theorem sweepExternalDegree_sign_bounds (w r : Bool) (i : (Bool × Bool) × Bool) :
    (0 ≤ (if w then sweepExternalDegree true r true true i
        else sweepExternalDegree false true true r i) ∧
      (if w then sweepExternalDegree true r true true i
        else sweepExternalDegree false true true r i) ≤ 2) ∧
    (-2 ≤ (if w then sweepExternalDegree true r false false i
        else sweepExternalDegree false false false r i) ∧
      (if w then sweepExternalDegree true r false false i
        else sweepExternalDegree false false false r i) ≤ 0) := by
  rcases i with ⟨⟨x, y⟩, z⟩
  cases w <;> cases r <;> decide +revert

/-- Converting between smoothing labels and cube bits is an involution for every sign triple. -/
theorem sweepResolutionBits_involutive (p q r : Bool) :
    Function.Involutive (sweepResolutionBits p q r) := by
  rintro ⟨⟨a, b⟩, c⟩
  cases p <;> cases q <;> cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- The self-inverse equivalence between physical smoothing labels and signed cube bits. -/
def sweepResolutionBitsEquiv (p q r : Bool) : SweepResolution ≃ (Bool × Bool) × Bool :=
  (sweepResolutionBits_involutive p q r).toPerm

@[simp] theorem sweepResolutionBitsEquiv_apply (p q r : Bool) (x : SweepResolution) :
    sweepResolutionBitsEquiv p q r x = sweepResolutionBits p q r x := rfl

@[simp] theorem sweepResolutionBitsEquiv_symm_apply (p q r : Bool) (b : (Bool × Bool) × Bool) :
    (sweepResolutionBitsEquiv p q r).symm b = sweepResolutionBits p q r b := rfl

/-- The equivalence identifying physical smoothing labels with cube summands of `signedWord`. -/
def sweepResolutionIndexEquiv {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (w p q r : Bool) :
    SweepResolution ≃ (signedWord (P := P) (k := k) w p q r).complex.X.ι :=
  (sweepResolutionBitsEquiv p q r).trans (signedIndex w p q r)

@[simp] theorem sweepResolutionIndexEquiv_apply {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (w p q r : Bool) (x : SweepResolution) :
    sweepResolutionIndexEquiv (P := P) (k := k) w p q r x =
      sweepResolutionIndex w p q r x := rfl

/-- Reversing both external crossing signs negates the external grade on both words `212` and
`121`. -/
theorem sweepResolutionExternalGrade_rev_both (s r : Bool) (x : SweepResolution) :
    sweepResolutionExternalGrade false (!s) (!s) r x =
      -sweepResolutionExternalGrade false s s r x ∧
    sweepResolutionExternalGrade true r (!s) (!s) x =
      -sweepResolutionExternalGrade true r s s x :=
  ⟨by simpa only [Bool.false_eq_true, ite_false] using sweepResolutionExternalGrade_rev false s r x,
   by simpa only [ite_true] using sweepResolutionExternalGrade_rev true s r x⟩

/-- The all-parallel resolution `((false, false), false)` always has external grade `0`, whereas
`circleResolution` has external grade `+1` for positive external crossings and `-1` for negative
external crossings. -/
theorem sweepResolutionExternalGrade_parallel_and_circle (w s r : Bool) :
    sweepResolutionExternalGrade w s s r ((false, false), false) = 0 ∧
    sweepResolutionExternalGrade w r s s ((false, false), false) = 0 ∧
    (if w then sweepResolutionExternalGrade true r s s circleResolution
      else sweepResolutionExternalGrade false s s r circleResolution) =
      if s then 1 else -1 := by
  cases w <;> cases s <;> cases r <;> decide

/-- On uniform positive `212` and `121` cubes, `signedIndex` and its inverse are the identity. -/
theorem signedIndex_uniform_true_identities {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (b : (Bool × Bool) × Bool) :
    signedIndex (P := P) (k := k) false true true true b = b ∧
    (signedIndex (P := P) (k := k) false true true true).symm b = b ∧
    signedIndex (P := P) (k := k) true true true true b = b ∧
    (signedIndex (P := P) (k := k) true true true true).symm b = b :=
  ⟨rfl, (signedIndex (P := P) (k := k) false true true true).symm_apply_eq.mpr rfl,
   rfl, (signedIndex (P := P) (k := k) true true true true).symm_apply_eq.mpr rfl⟩

/-- On uniform negative `212` and `121` cubes, `signedIndex` and its inverse are the identity. -/
theorem signedIndex_uniform_false_identities {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (b : (Bool × Bool) × Bool) :
    signedIndex (P := P) (k := k) false false false false b = b ∧
    (signedIndex (P := P) (k := k) false false false false).symm b = b ∧
    signedIndex (P := P) (k := k) true false false false b = b ∧
    (signedIndex (P := P) (k := k) true false false false).symm b = b :=
  ⟨rfl, (signedIndex (P := P) (k := k) false false false false).symm_apply_eq.mpr rfl,
   rfl, (signedIndex (P := P) (k := k) true false false false).symm_apply_eq.mpr rfl⟩

/-- Explicit four-conjunct reformulation of `signedSweepFiltered_iff`: a signed RIII chain map is
externally filtered if and only if the four forbidden cube entries vanish. -/
theorem signedSweepFiltered_four_entries_iff {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f ↔
    F.f (signedIndex false p q r ((false, false), true))
        (signedIndex true r q p ((false, false), true)) = 0 ∧
    F.f (signedIndex false p q r ((false, false), true))
        (signedIndex true r q p ((false, true), false)) = 0 ∧
    F.f (signedIndex false p q r ((false, true), true))
        (signedIndex true r q p ((false, true), true)) = 0 ∧
    F.f (signedIndex false p q r ((true, false), true))
        (signedIndex true r q p ((false, true), true)) = 0 := by
  rw [signedSweepFiltered_iff]
  constructor
  · intro h
    exact ⟨h _ _ (Or.inl ⟨rfl, Or.inl rfl⟩), h _ _ (Or.inl ⟨rfl, Or.inr rfl⟩),
      h _ _ (Or.inr ⟨Or.inl rfl, rfl⟩), h _ _ (Or.inr ⟨Or.inr rfl, rfl⟩)⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ i j (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩)
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

/-- External filtration of a signed RIII chain map expressed directly in physical resolution
coordinates `sweepResolutionIndex` and `sweepResolutionExternalGrade`. -/
theorem signedSweepFiltered_in_resolution_iff {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f ↔
    ∀ x y : SweepResolution,
      F.f (sweepResolutionIndex false p q r x) (sweepResolutionIndex true r q p y) ≠ 0 →
      sweepResolutionExternalGrade false p q r x ≤ sweepResolutionExternalGrade true r q p y := by
  constructor
  · intro hF x y hne
    have hle := hF (sweepResolutionIndex false p q r x) (sweepResolutionIndex true r q p y) hne
    simpa only [sweepResolutionIndex, sweepResolutionExternalGrade, Function.comp_apply,
      Equiv.symm_apply_apply] using hle
  · intro h i j hne
    obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective (P := P) (k := k) false p q r).surjective i
    obtain ⟨y, rfl⟩ := (sweepResolutionIndex_bijective (P := P) (k := k) true r q p).surjective j
    simpa only [sweepResolutionIndex, sweepResolutionExternalGrade, Function.comp_apply,
      Equiv.symm_apply_apply] using h x y hne

/-- External filtration is closed under zero, addition, negation, subtraction, and integer scalar
multiplication of signed RIII chain maps. -/
theorem signedSweepFiltered_linear_closure {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (p q r : Bool) (n : ℤ)
    {F G : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex}
    (hF : SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f)
    (hG : SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) G.f) :
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm)
      (cxHomZero (signedWord (P := P) (k := k) false p q r).complex
        (signedWord true r q p).complex).f ∧
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) (cxHomAdd F G).f ∧
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) (cxHomNeg F).f ∧
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) (cxHomSub F G).f ∧
    SweepAround.Filtered
      (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) (cxHomZsmul n F).f := by
  rw [signedSweepFiltered_four_entries_iff] at hF hG
  rcases hF with ⟨hF₁, hF₂, hF₃, hF₄⟩
  rcases hG with ⟨hG₁, hG₂, hG₃, hG₄⟩
  refine ⟨fun _ _ h => (h rfl).elim, ?_, ?_, ?_, ?_⟩
  · rw [signedSweepFiltered_four_entries_iff]
    exact ⟨by change F.f _ _ + G.f _ _ = 0; rw [hF₁, hG₁, add_zero],
      by change F.f _ _ + G.f _ _ = 0; rw [hF₂, hG₂, add_zero],
      by change F.f _ _ + G.f _ _ = 0; rw [hF₃, hG₃, add_zero],
      by change F.f _ _ + G.f _ _ = 0; rw [hF₄, hG₄, add_zero]⟩
  · rw [signedSweepFiltered_four_entries_iff]
    exact ⟨by change -(F.f _ _) = 0; rw [hF₁, neg_zero],
      by change -(F.f _ _) = 0; rw [hF₂, neg_zero],
      by change -(F.f _ _) = 0; rw [hF₃, neg_zero],
      by change -(F.f _ _) = 0; rw [hF₄, neg_zero]⟩
  · rw [signedSweepFiltered_four_entries_iff]
    exact ⟨by change F.f _ _ - G.f _ _ = 0; rw [hF₁, hG₁, sub_zero],
      by change F.f _ _ - G.f _ _ = 0; rw [hF₂, hG₂, sub_zero],
      by change F.f _ _ - G.f _ _ = 0; rw [hF₃, hG₃, sub_zero],
      by change F.f _ _ - G.f _ _ = 0; rw [hF₄, hG₄, sub_zero]⟩
  · rw [signedSweepFiltered_four_entries_iff]
    exact ⟨by change n • F.f _ _ = 0; rw [hF₁, smul_zero],
      by change n • F.f _ _ = 0; rw [hF₂, smul_zero],
      by change n • F.f _ _ = 0; rw [hF₃, smul_zero],
      by change n • F.f _ _ = 0; rw [hF₄, smul_zero]⟩

/-- Expressing `positiveInv_sweep_filtered` in the signed-cube coordinate system
`sweepExternalDegree ∘ signedIndex.symm`. -/
theorem positiveInv_signedSweepFiltered {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    SweepAround.Filtered
      (sweepExternalDegree false true true true ∘
        (signedIndex (P := P) (k := k) false true true true).symm)
      (sweepExternalDegree true true true true ∘
        (signedIndex (P := P) (k := k) true true true true).symm)
      (positiveInv (P := P) (k := k)).f := by
  intro i j hne
  simp only [Function.comp_apply,
    (signedIndex_uniform_true_identities (P := P) (k := k) i).2.1,
    (signedIndex_uniform_true_identities (P := P) (k := k) j).2.2.2]
  exact positiveInv_sweep_filtered i j hne

/-- The four forbidden signed-cube entries vanish on `positiveInv`. -/
theorem positiveInv_four_entries_zero {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    (positiveInv (P := P) (k := k)).f ((false, false), true) ((false, false), true) = 0 ∧
    (positiveInv (P := P) (k := k)).f ((false, false), true) ((false, true), false) = 0 ∧
    (positiveInv (P := P) (k := k)).f ((false, true), true) ((false, true), true) = 0 ∧
    (positiveInv (P := P) (k := k)).f ((true, false), true) ((false, true), true) = 0 := by
  have h := (signedSweepFiltered_four_entries_iff (P := P) (k := k) true true true
    positiveInv).mp positiveInv_signedSweepFiltered
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Every retained diagonal component of `positiveInv` is an isomorphism in `FoamCat`, with
explicit inverse `(positiveInvRetainedIso i).inv`. -/
theorem positiveInv_retained_comp_inv {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (i : Fin 5) :
    (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true i) ≫
      (positiveInvRetainedIso i).inv = 𝟙 _ := by
  rw [positiveInv_retained_iso_hom, Iso.hom_inv_id]

/-- Over a nontrivial ring, all five retained diagonal components of `positiveInv` are nonzero. -/
theorem positiveInv_retained_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (i : Fin 5) :
    (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true i) ≠ 0 := by
  intro hz
  have hid : (𝟙 ((word (P := P) (k := k) false true).complex.X.X (normalVertex false i))) = 0 := by
    calc
      _ = (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true i) ≫
            (positiveInvRetainedIso i).inv := (positiveInv_retained_comp_inv i).symm
      _ = 0 := by rw [hz, Limits.zero_comp]
  have h1 : (1 : R) = 0 := by
    have hv := congrArg (fun f : (word (P := P) (k := k) false true).complex.X.X
        (normalVertex false i) ⟶ _ => f.val (fun _ => false) (fun _ => false)) hid
    simpa only [FoamCat.id_val, FoamCat.zero_val, Web.proj, Matrix.diagonal_apply_eq,
      Web.chi_pos (show ((word (P := P) (k := k) false true).complex.X.X
        (normalVertex false i)).web.Adm (fun _ => false) from fun _ _ => rfl),
      Matrix.zero_apply] using hv
  exact one_ne_zero h1

/-! #### Twelve equal-grade pairs, linearity, and spectator-invariant half-state phase -/

/-- Both the all-parallel resolution and the circle resolution form equal-grade pairs with
themselves. -/
theorem sweepEqualGradePair_distinguished_self :
    sweepEqualGradePair ((false, false), false) ((false, false), false) ∧
    sweepEqualGradePair circleResolution circleResolution :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Equal-grade pairs partition into `6 + 6` by internal smoothing and into `2 + 8 + 2` by
external turnback count (`2 + 8 + 2 = 12`). -/
theorem sweepEqualGradePair_partitions :
    Fintype.card {p : SweepResolution × SweepResolution //
      sweepEqualGradePair p.1 p.2 ∧ p.1.2 = false} = 6 ∧
    Fintype.card {p : SweepResolution × SweepResolution //
      sweepEqualGradePair p.1 p.2 ∧ p.1.2 = true} = 6 ∧
    Fintype.card {p : SweepResolution × SweepResolution //
      sweepEqualGradePair p.1 p.2 ∧ p.1.1.1.toNat + p.1.1.2.toNat = 0} = 2 ∧
    Fintype.card {p : SweepResolution × SweepResolution //
      sweepEqualGradePair p.1 p.2 ∧ p.1.1.1.toNat + p.1.1.2.toNat = 1} = 8 ∧
    Fintype.card {p : SweepResolution × SweepResolution //
      sweepEqualGradePair p.1 p.2 ∧ p.1.1.1.toNat + p.1.1.2.toNat = 2} = 2 := by
  decide

/-- On any equal-grade pair, `sweepEqualGradeEntry` equals `sweepResolutionEntry`. -/
theorem sweepEqualGradeEntry_of_pair {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex)
    {x y : SweepResolution} (hp : sweepEqualGradePair x y) :
    sweepEqualGradeEntry s r F x y = sweepResolutionEntry s r F x y := by
  have hg := ((sweepEqualGradePair_iff (P := P) (k := k) s r x y).mpr hp).2
  rw [sweepEqualGradeEntry, ite_eq_left hg]

/-- Off the twelve equal-grade pairs, `sweepEqualGradeEntry` vanishes identically for every
degree-zero chain map `F`. -/
theorem sweepEqualGradeEntry_of_not_pair {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex)
    {x y : SweepResolution} (hp : ¬ sweepEqualGradePair x y) :
    sweepEqualGradeEntry s r F x y = 0 := by
  rw [sweepEqualGradeEntry]
  split
  · rename_i hg
    funext σ τ
    have hz : F.f (sweepResolutionIndex false s s r x)
        (sweepResolutionIndex true r s s y) = 0 := by
      by_contra hn
      have hd := (F.deg _ _ hn).trans (add_zero _)
      exact hp ((sweepEqualGradePair_iff (P := P) (k := k) s r x y).mp ⟨hd, hg⟩)
    simp only [sweepResolutionEntry, hz, FoamCat.zero_val, Matrix.zero_apply]
  · rfl

/-- Linearity of `sweepResolutionEntry` under `cxHomZero`, `cxHomAdd`, `cxHomNeg`, `cxHomSub`,
and `cxHomZsmul`. -/
theorem sweepResolutionEntry_linear {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool) (n : ℤ)
    (F G : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    sweepResolutionEntry s r
        (cxHomZero (signedWord (P := P) (k := k) false s s r).complex
          (signedWord true r s s).complex) x y = 0 ∧
    sweepResolutionEntry s r (cxHomAdd F G) x y =
      sweepResolutionEntry s r F x y + sweepResolutionEntry s r G x y ∧
    sweepResolutionEntry s r (cxHomNeg F) x y = -sweepResolutionEntry s r F x y ∧
    sweepResolutionEntry s r (cxHomSub F G) x y =
      sweepResolutionEntry s r F x y - sweepResolutionEntry s r G x y ∧
    sweepResolutionEntry s r (cxHomZsmul n F) x y = n • sweepResolutionEntry s r F x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext σ τ; rfl
  · funext σ τ; rfl
  · funext σ τ; rfl
  · funext σ τ; rfl
  · funext σ τ; rfl

/-- Linearity of `sweepEqualGradeEntry` under `cxHomZero`, `cxHomAdd`, `cxHomNeg`, `cxHomSub`,
and `cxHomZsmul`. -/
theorem sweepEqualGradeEntry_linear {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool) (n : ℤ)
    (F G : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    sweepEqualGradeEntry s r
        (cxHomZero (signedWord (P := P) (k := k) false s s r).complex
          (signedWord true r s s).complex) x y = 0 ∧
    sweepEqualGradeEntry s r (cxHomAdd F G) x y =
      sweepEqualGradeEntry s r F x y + sweepEqualGradeEntry s r G x y ∧
    sweepEqualGradeEntry s r (cxHomNeg F) x y = -sweepEqualGradeEntry s r F x y ∧
    sweepEqualGradeEntry s r (cxHomSub F G) x y =
      sweepEqualGradeEntry s r F x y - sweepEqualGradeEntry s r G x y ∧
    sweepEqualGradeEntry s r (cxHomZsmul n F) x y = n • sweepEqualGradeEntry s r F x y := by
  have hlin := sweepResolutionEntry_linear s r n F G x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sweepEqualGradeEntry; split_ifs <;> simp [hlin.1]
  · unfold sweepEqualGradeEntry; split_ifs <;> simp [hlin.2.1]
  · unfold sweepEqualGradeEntry; split_ifs <;> simp [hlin.2.2.1]
  · unfold sweepEqualGradeEntry; split_ifs <;> simp [hlin.2.2.2.1]
  · unfold sweepEqualGradeEntry; split_ifs <;> simp [hlin.2.2.2.2]

/-- The local RIII phase squares to `1` over any commutative ring. -/
theorem sweepExternalPhase_sq {R : Type*} [CommRing R] (x y : SweepResolution) :
    sweepExternalPhase (R := R) x y * sweepExternalPhase (R := R) x y = 1 :=
  riiSign_sq (R := R) (x.1.1.toNat + y.1.2.toNat)

/-- The local RIII phase as a self-inverse unit in `Rˣ`. -/
def sweepExternalPhaseUnit {R : Type*} [CommRing R] (x y : SweepResolution) : Rˣ where
  val := sweepExternalPhase (R := R) x y
  inv := sweepExternalPhase (R := R) x y
  val_inv := sweepExternalPhase_sq x y
  inv_val := sweepExternalPhase_sq x y

/-- The local RIII phase always takes values in `{1, -1}`, equals `+1` at `parallel`, and equals
`-1` at `circleResolution`. -/
theorem sweepExternalPhase_values {R : Type*} [CommRing R] (x y : SweepResolution) :
    (sweepExternalPhase (R := R) x y = 1 ∨ sweepExternalPhase (R := R) x y = -1) ∧
    sweepExternalPhase (R := R) ((false, false), false) ((false, false), false) = 1 ∧
    sweepExternalPhase (R := R) circleResolution circleResolution = -1 := by
  refine ⟨?_, by simp [sweepExternalPhase, riiSign],
    by simp [sweepExternalPhase, circleResolution, riiSign]⟩
  rcases x with ⟨⟨a, _⟩, _⟩
  rcases y with ⟨⟨_, e⟩, _⟩
  cases a <;> cases e <;> simp [sweepExternalPhase, riiSign]

/-- On any equal-grade pair, measuring the second external crossing (`x.1.2` and `y.2`) produces
the exact same phase as measuring the first external crossing (`x.1.1` and `y.1.2`). -/
theorem sweepExternalPhase_eq_second_active {R : Type*} [CommRing R]
    {x y : SweepResolution} (hp : sweepEqualGradePair x y) :
    sweepExternalPhase (R := R) x y = riiSign (R := R) (x.1.2.toNat + y.2.toNat) := by
  have hz : riiSign (R := ℤ) (x.1.1.toNat + y.1.2.toNat) =
      riiSign (R := ℤ) (x.1.2.toNat + y.2.toNat) :=
    riiSign_active_pair hp.2
  have hc := congrArg (Int.cast (R := R)) hz
  simpa only [sweepExternalPhase, riiSign, Int.cast_pow, Int.cast_neg, Int.cast_one] using hc

/-- On any equal-grade pair, the local RIII phase also factors through the spectator-padded
half-state RII signs of the second external crossings `(x.1.2, y.2)`. -/
theorem sweepExternalPhase_eq_halfSign_second {R : Type*} [CommRing R] {n : ℕ}
    {x y : SweepResolution} (hp : sweepEqualGradePair x y) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) :
    sweepExternalPhase (R := R) x y =
      riiSign (halfTurnbackCount (Fin.snoc rest x.1.2 ∘ sourceOrder)) *
        riiSign (halfTurnbackCount (Fin.snoc rest y.2 ∘ targetOrder)) := by
  let x' : SweepResolution := ((x.1.2, x.1.1), x.2)
  let y' : SweepResolution := ((y.1.1, y.2), y.1.2)
  exact (sweepExternalPhase_eq_second_active (R := R) hp).trans
    (sweepExternalPhase_eq_halfSign (R := R) x' y' rest sourceOrder targetOrder)

/-- Multiplying the local RIII phase by the product of the two spectator-padded half-state RII
signs yields `+1`, independently of the spectator state and endpoint permutations. -/
theorem sweepExternalPhase_halfSign_cancel {R : Type*} [CommRing R] {n : ℕ}
    (x y : SweepResolution) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) :
    sweepExternalPhase (R := R) x y *
      (riiSign (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
        riiSign (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))) = 1 := by
  rw [← sweepExternalPhase_eq_halfSign (R := R) x y rest sourceOrder targetOrder]
  exact sweepExternalPhase_sq x y

/-- The product of source and target half-turnback signs is invariant under arbitrary changes of
spectator half-state (even of different arities `n` and `m`) and endpoint orderings. -/
theorem halfSign_product_spectator_invariant {R : Type*} [CommRing R] {n m : ℕ}
    (x y : SweepResolution) (rest₁ : Fin n → Bool) (rest₂ : Fin m → Bool)
    (s₁ t₁ : Equiv.Perm (Fin (n + 1))) (s₂ t₂ : Equiv.Perm (Fin (m + 1))) :
    riiSign (R := R) (halfTurnbackCount (Fin.snoc rest₁ x.1.1 ∘ s₁)) *
      riiSign (R := R) (halfTurnbackCount (Fin.snoc rest₁ y.1.2 ∘ t₁)) =
    riiSign (R := R) (halfTurnbackCount (Fin.snoc rest₂ x.1.1 ∘ s₂)) *
      riiSign (R := R) (halfTurnbackCount (Fin.snoc rest₂ y.1.2 ∘ t₂)) :=
  (sweepExternalPhase_eq_halfSign (R := R) x y rest₁ s₁ t₁).symm.trans
    (sweepExternalPhase_eq_halfSign (R := R) x y rest₂ s₂ t₂)

/-- Because `sweepExternalPhase` is involutive, the signed equal-grade comparison is symmetric
between the `s` and `!s` passages. -/
theorem sweepEqualGradeEntry_signed_comparison_symm {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex)
    (G : (signedWord (P := P) (k := k) false (!s) (!s) r).complex ⟶
      (signedWord true r (!s) (!s)).complex) :
    (∀ x y, sweepEqualGradeEntry s r F x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry (!s) r G x y) ↔
    (∀ x y, sweepEqualGradeEntry (!s) r G x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry s r F x y) := by
  constructor
  · intro h x y; rw [h x y, smul_smul, sweepExternalPhase_sq, one_smul]
  · intro h x y; rw [h x y, smul_smul, sweepExternalPhase_sq, one_smul]

/-- The twelve-pair signed comparison expressed directly via spectator-padded half-state RII signs
from `R3HalfStatePhase`. -/
theorem sweepEqualGradeEntry_signed_comparison_halfSign_iff {R : Type*} [CommRing R]
    {P : Pigments R} {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {n : ℕ} (s r : Bool) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1)))
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex)
    (G : (signedWord (P := P) (k := k) false (!s) (!s) r).complex ⟶
      (signedWord true r (!s) (!s)).complex) :
    (∀ x y, sweepEqualGradeEntry s r F x y =
      (riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))) •
        sweepEqualGradeEntry (!s) r G x y) ↔
    (∀ x y, sweepEqualGradePair x y →
      sweepResolutionEntry s r F x y =
        (riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
          riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))) •
          sweepResolutionEntry (!s) r G x y) := by
  have heq : ∀ x y,
      riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder)) =
      sweepExternalPhase (R := R) x y :=
    fun x y => (sweepExternalPhase_eq_halfSign (R := R) x y rest sourceOrder targetOrder).symm
  simp only [heq]
  exact sweepEqualGradeEntry_signed_comparison_iff s r F G

/-- Bundled Section 1 package unifying `R3Support`, `R3SignedSupport`, `R3EqualGrade`, and
`R3HalfStatePhase` for fixed spectator half-state `rest` and endpoint permutations. -/
structure R3SupportPhasePackage {R : Type} [CommRing R] (P : Pigments R)
    (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (n : ℕ) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) where
  /-- The self-inverse phase unit attached to each pair of resolutions. -/
  phaseUnit : SweepResolution → SweepResolution → Rˣ
  /-- The phase unit agrees with `sweepExternalPhase`. -/
  phaseUnit_val : ∀ x y, (phaseUnit x y : R) = sweepExternalPhase (R := R) x y
  /-- MWW external degree negates cohomological degree on both all-positive words. -/
  positive_degree_neg :
    (∀ i, sweepExternalDegree false true true true i =
      -positiveSweepExternalDegree (P := P) (k := k) false i) ∧
    (∀ i, sweepExternalDegree true true true true i =
      -positiveSweepExternalDegree (P := P) (k := k) true i)
  /-- `positiveInv` is filtered in MWW external homological degree. -/
  positiveInv_filtered :
    SweepAround.Filtered
      (sweepExternalDegree false true true true ∘
        (signedIndex (P := P) (k := k) false true true true).symm)
      (sweepExternalDegree true true true true ∘
        (signedIndex (P := P) (k := k) true true true true).symm)
      (positiveInv (P := P) (k := k)).f
  /-- All four forbidden signed-cube entries vanish on `positiveInv`. -/
  positiveInv_four_zero :
    (positiveInv (P := P) (k := k)).f ((false, false), true) ((false, false), true) = 0 ∧
    (positiveInv (P := P) (k := k)).f ((false, false), true) ((false, true), false) = 0 ∧
    (positiveInv (P := P) (k := k)).f ((false, true), true) ((false, true), true) = 0 ∧
    (positiveInv (P := P) (k := k)).f ((true, false), true) ((false, true), true) = 0
  /-- Exactly twelve resolution pairs can contribute at equal external grade. -/
  equalGrade_card :
    Fintype.card {x : SweepResolution × SweepResolution // sweepEqualGradePair x.1 x.2} = 12
  /-- The local RIII phase factors through spectator-padded RII half-state signs. -/
  phase_halfSign : ∀ x y,
    sweepExternalPhase (R := R) x y =
      riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))
  /-- On every equal-grade pair, the second external crossing yields the same phase. -/
  phase_second_active : ∀ x y, sweepEqualGradePair x y →
    sweepExternalPhase (R := R) x y = riiSign (R := R) (x.1.2.toNat + y.2.toNat)

/-- Canonical constructor for `R3SupportPhasePackage`. -/
def r3SupportPhasePackage {R : Type} [CommRing R] (P : Pigments R)
    (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {n : ℕ} (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) :
    R3SupportPhasePackage P k n rest sourceOrder targetOrder where
  phaseUnit := sweepExternalPhaseUnit (R := R)
  phaseUnit_val := fun _ _ => rfl
  positive_degree_neg :=
    ⟨sweepExternalDegree_positive_false_eq_neg (P := P) (k := k),
     sweepExternalDegree_positive_true_eq_neg (P := P) (k := k)⟩
  positiveInv_filtered := positiveInv_signedSweepFiltered (P := P) (k := k)
  positiveInv_four_zero := positiveInv_four_entries_zero (P := P) (k := k)
  equalGrade_card := sweepEqualGradePair_card
  phase_halfSign := fun x y =>
    sweepExternalPhase_eq_halfSign (R := R) x y rest sourceOrder targetOrder
  phase_second_active := fun _ _ hp => sweepExternalPhase_eq_second_active (R := R) hp

end SupportAndPhase

/-!
### Section 2: Coloured Coefficient Coordinates, Matching & Units Package
-/

section CoefficientsMatchingUnits

/-! #### Gaussian-integer pigment homomorphism and quantum-unit cup/cap calculus -/

/-- The normalized pigment unit and its inverse are mutual inverses in `Coeff = Zsqrtd (-1)`. -/
theorem pigment_mul_pigmentInv_laws (c : Bool) :
    pigment c * pigmentInv c = 1 ∧ pigmentInv c * pigment c = 1 := by
  cases c <;> decide

/-- Under `pigmentHom P`, the Gaussian imaginary unit `⟨0, 1⟩` squares to `-1`. -/
theorem pigmentHom_imag_sq {R : Type*} [CommRing R] (P : Pigments R) :
    pigmentHom P (⟨0, 1⟩ : Coeff) ^ 2 = -1 := by
  have h : (⟨0, 1⟩ : Coeff) ^ 2 = -1 := by decide
  rw [← map_pow, h, map_neg, map_one]

/-- Under `pigmentHom P`, `pigmentInv c` multiplied by `P.r c` recovers `P.r false`. -/
theorem pigmentHom_pigmentInv_mul_r {R : Type*} [CommRing R] (P : Pigments R) (c : Bool) :
    pigmentHom P (pigmentInv c) * (P.r c : R) = (P.r false : R) := by
  calc
    _ = pigmentHom P (pigmentInv c) * (pigmentHom P (pigment c) * (P.r false : R)) := by
      rw [pigmentHom_pigment_mul]
    _ = pigmentHom P (pigmentInv c * pigment c) * (P.r false : R) := by
      rw [map_mul, mul_assoc]
    _ = (P.r false : R) := by
      rw [(pigment_mul_pigmentInv_laws c).2, map_one, one_mul]

/-- The image of the Gaussian phase under `pigmentHom P` squares to `1`. -/
theorem pigmentHom_phase_sq {R : Type*} [CommRing R] (P : Pigments R) (x y : State) :
    pigmentHom P (phase x y) * pigmentHom P (phase x y) = 1 := by
  rw [pigmentHom_phase]
  exact sweepExternalPhase_sq x.resolution y.resolution

/-- Direct bridge between `R3CoefficientCoordinates.pigmentHom_phase` and
`R3HalfStatePhase.sweepExternalPhase_eq_halfSign`. -/
theorem pigmentHom_phase_eq_halfSign {R : Type*} [CommRing R] (P : Pigments R) {n : ℕ}
    (x y : State) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) :
    pigmentHom P (phase x y) =
      riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.resolution.1.1 ∘ sourceOrder)) *
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.resolution.1.2 ∘ targetOrder)) :=
  (pigmentHom_phase P x y).trans
    (sweepExternalPhase_eq_halfSign (R := R) x.resolution y.resolution rest sourceOrder targetOrder)

/-- On equal-grade states, `pigmentHom P (phase x y)` agrees with the second external crossing
sign `riiSign (x.resolution.1.2.toNat + y.resolution.2.toNat)`. -/
theorem pigmentHom_phase_eq_second_active {R : Type*} [CommRing R] (P : Pigments R)
    {x y : State} (hp : sweepEqualGradePair x.resolution y.resolution) :
    pigmentHom P (phase x y) =
      riiSign (R := R) (x.resolution.1.2.toNat + y.resolution.2.toNat) :=
  (pigmentHom_phase P x y).trans (sweepExternalPhase_eq_second_active (R := R) hp)

/-- Explicit evaluation of `quantumUnit P` in terms of `P.r false` and `⅟2`. -/
theorem quantumUnit_eq {R : Type} [CommRing R] [Invertible (2 : R)] (P : Pigments R) :
    (quantumUnit P : R) = (P.r false : R) * ⅟(2 : R) := by
  calc
    (quantumUnit P : R) = (2 * (quantumUnit P : R)) * ⅟(2 : R) := by
      rw [mul_comm (2 : R), mul_assoc, mul_invOf_self, mul_one]
    _ = (P.r false : R) * ⅟(2 : R) := by rw [two_mul_quantumUnit]

/-- Scaling the `d`-th power of `quantumUnit P` by `2 ^ d` yields `(P.r false : R) ^ d`. -/
theorem two_pow_mul_quantumUnit_pow {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (d : ℕ) :
    (2 : R) ^ d * (quantumUnit P : R) ^ d = (P.r false : R) ^ d := by
  rw [← mul_pow, two_mul_quantumUnit]

/-- Explicit evaluation of the undotted circle factor `circleFactor P t false = (P.r t)⁻¹` via
`circleCup_factor`. -/
theorem circleFactor_false_eq {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (t : Bool) :
    circleFactor P t false = (↑((P.r t)⁻¹) : R) := by
  have h := circleCup_factor (P := P) (k := R) false 0 t false (fun _ => false)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  change (smoothing false true).birthMat P (fun _ => false) (Web.extend t (fun _ => false)) = _
  rw [Web.birthMat, Web.chi_pos ⟨smoothing_adm false true (fun _ => false), rfl⟩, one_mul]
  rfl

/-- Explicit evaluation of the dotted circle factor `circleFactor P t true = P.r t * ⅟2` via
`circleCup_factor`. -/
theorem circleFactor_true_eq {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (t : Bool) :
    circleFactor P t true = (P.r t : R) * ⅟(2 : R) := by
  have h := circleCup_factor (P := P) (k := R) false 0 t true (fun _ => false)
  simp only [↓reduceIte] at h
  rw [← h]
  let W := smoothing false true
  change (W.birthMat P ⬝ W.addCircle.dotMat P none)
    (fun _ => false) (Web.extend t (fun _ => false)) = _
  have hb : W.birthMat P (fun _ => false) (Web.extend t (fun _ => false)) =
      (↑((P.r t)⁻¹) : R) := by
    rw [Web.birthMat, Web.chi_pos ⟨smoothing_adm false true (fun _ => false), rfl⟩, one_mul]
    rfl
  rw [Web.dotMat, Matrix.mul_diagonal, hb,
    Web.chi_pos (Web.addCircle_adm.mpr (smoothing_adm false true (fun _ => false))), one_mul]
  simp only [Pigments.dot, Web.extend_none, pow_two]
  rw [mul_left_comm (↑((P.r t)⁻¹) : R), ← mul_assoc (↑((P.r t)⁻¹) : R),
    Units.inv_mul, one_mul, mul_comm]

/-- Multiplying the normalized pigment image by `quantumUnit P` yields the dotted circle factor
`circleFactor P t true`. -/
theorem pigmentHom_pigment_mul_quantumUnit {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (t : Bool) :
    pigmentHom P (pigment t) * (quantumUnit P : R) = circleFactor P t true := by
  rw [quantumUnit_eq, circleFactor_true_eq, ← mul_assoc, pigmentHom_pigment_mul]

/-- The product of the undotted and dotted circle factors for any pigment `t` equals `⅟2`. -/
theorem circleFactor_false_mul_true {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (t : Bool) :
    circleFactor P t false * circleFactor P t true = ⅟(2 : R) := by
  rw [circleFactor_false_eq, circleFactor_true_eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- Summing the undotted/dotted circle-factor pairing over both circle pigments yields `1`
(the delooping trace normalization). -/
theorem circleFactor_sum_pairing {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) :
    ∑ t : Bool, circleFactor P t false * circleFactor P t true = 1 := by
  simp only [circleFactor_false_mul_true, Fintype.sum_bool]
  rw [← two_mul, mul_invOf_self]

/-- Summing either squared circle factor over both pigments vanishes by `P.sq_add_sq`. -/
theorem circleFactor_same_sq_sums {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) :
    (∑ t : Bool, circleFactor P t true * circleFactor P t true = 0) ∧
    (∑ t : Bool, circleFactor P t false * circleFactor P t false = 0) := by
  have hsq : (P.r true : R) ^ 2 + (P.r false : R) ^ 2 = 0 := P.sq_add_sq
  constructor
  · simp only [Fintype.sum_bool, circleFactor_true_eq]
    calc
      (P.r true : R) * ⅟(2 : R) * ((P.r true : R) * ⅟(2 : R)) +
          (P.r false : R) * ⅟(2 : R) * ((P.r false : R) * ⅟(2 : R)) =
        ((P.r true : R) ^ 2 + (P.r false : R) ^ 2) * (⅟(2 : R) * ⅟(2 : R)) := by ring
      _ = 0 := by rw [hsq, zero_mul]
  · simp only [Fintype.sum_bool, circleFactor_false_eq]
    apply ((P.r true).isUnit.pow 2 |>.mul ((P.r false).isUnit.pow 2)).mul_left_cancel
    rw [mul_zero]
    have ht : (P.r true : R) * (↑((P.r true)⁻¹) : R) = 1 := Units.mul_inv _
    have hf : (P.r false : R) * (↑((P.r false)⁻¹) : R) = 1 := Units.mul_inv _
    calc
      ((P.r true : R) ^ 2 * (P.r false : R) ^ 2) *
          ((↑((P.r true)⁻¹) : R) * (↑((P.r true)⁻¹) : R) +
            (↑((P.r false)⁻¹) : R) * (↑((P.r false)⁻¹) : R)) =
        (P.r false : R) ^ 2 * ((P.r true : R) * (↑((P.r true)⁻¹) : R)) ^ 2 +
          (P.r true : R) ^ 2 * ((P.r false : R) * (↑((P.r false)⁻¹) : R)) ^ 2 := by ring
      _ = (P.r true : R) ^ 2 + (P.r false : R) ^ 2 := by rw [ht, hf]; ring
      _ = 0 := hsq

/-- Combining `circleCup_factor` and `circleCap_factor`, the opposite-dotted cup/cap pairings sum
to `1` and the same-dotted cup/cap pairings sum to `0` in `FoamCat`. -/
theorem circleCup_circleCap_duality_sums {R : Type} [CommRing R] {P : Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (w : Bool) (n : ℤ) (σ : Fin 3 → Bool) :
    let X : FoamCat P k (Fin 3) := ⟨Fin 3, smoothing w true, n⟩
    (∑ t : Bool, X.circleCup.val σ (Web.extend t σ) *
        X.circleDotCap.val (Web.extend t σ) σ = 1) ∧
    (∑ t : Bool, X.circleDotCup.val σ (Web.extend t σ) *
        X.circleCap.val (Web.extend t σ) σ = 1) ∧
    (∑ t : Bool, X.circleCup.val σ (Web.extend t σ) *
        X.circleCap.val (Web.extend t σ) σ = 0) ∧
    (∑ t : Bool, X.circleDotCup.val σ (Web.extend t σ) *
        X.circleDotCap.val (Web.extend t σ) σ = 0) := by
  dsimp only
  have hcupF : ∀ t : Bool,
      (⟨Fin 3, smoothing w true, n⟩ : FoamCat P k (Fin 3)).circleCup.val σ (Web.extend t σ) =
        circleFactor P t false := fun t => by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      circleCup_factor (P := P) (k := k) w n t false σ
  have hcupT : ∀ t : Bool,
      (⟨Fin 3, smoothing w true, n⟩ : FoamCat P k (Fin 3)).circleDotCup.val σ (Web.extend t σ) =
        circleFactor P t true := fun t => by
    simpa only [↓reduceIte] using circleCup_factor (P := P) (k := k) w n t true σ
  have hcapF : ∀ t : Bool,
      (⟨Fin 3, smoothing w true, n⟩ : FoamCat P k (Fin 3)).circleCap.val (Web.extend t σ) σ =
        circleFactor P t false := fun t => by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      circleCap_factor (P := P) (k := k) w n t false σ
  have hcapT : ∀ t : Bool,
      (⟨Fin 3, smoothing w true, n⟩ : FoamCat P k (Fin 3)).circleDotCap.val (Web.extend t σ) σ =
        circleFactor P t true := fun t => by
    simpa only [↓reduceIte] using circleCap_factor (P := P) (k := k) w n t true σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hcupF, hcapT]; exact circleFactor_sum_pairing P
  · simp only [hcupT, hcapF, mul_comm]; exact circleFactor_sum_pairing P
  · simp only [hcupF, hcapF]; exact (circleFactor_same_sq_sums P).2
  · simp only [hcupT, hcapT]; exact (circleFactor_same_sq_sums P).1

/-! #### Boundary colouring, admissible extensions, and saddle unification -/

/-- Equivalence identifying triples `SweepResolution` with boundary colourings `Fin 3 → Bool`. -/
def bitEquiv : SweepResolution ≃ (Fin 3 → Bool) where
  toFun := bit
  invFun σ := ((σ 0, σ 1), σ 2)
  left_inv := by
    rintro ⟨⟨a, b⟩, c⟩
    rfl
  right_inv σ := by
    funext i
    fin_cases i <;> rfl

/-- Extracting boundary bits from `colour w x b t` recovers `b`. -/
theorem boundaryBits_colour (w : Bool) (x b : SweepResolution) (t : Bool) :
    boundaryBits (colour w x b t) = b := by
  apply bitEquiv.injective
  funext c
  exact (bit_boundaryBits (colour w x b t) c).trans (colour_cut w x b t c)

/-- The finite colour extension is injective in its boundary colouring argument `b`. -/
theorem colour_injective_boundary (w : Bool) (x : SweepResolution) (t : Bool) :
    Function.Injective (fun b => colour w x b t) :=
  fun b c h => (boundaryBits_colour w x b t).symm.trans
    ((congrArg boundaryBits h).trans (boundaryBits_colour w x c t))

/-- On any non-circle resolution, `colour w x b t` does not depend on the circle pigment `t`. -/
theorem colour_circle_independent (w : Bool) (x b : SweepResolution) (t u : Bool)
    (hx : x ≠ circleResolution) : colour w x b t = colour w x b u := by
  funext p
  rcases x with ⟨⟨a, b₁⟩, c⟩
  rcases b with ⟨⟨d, e⟩, f⟩
  decide +revert

/-- On any non-circle resolution, an admissible state `σ` is uniquely determined by its boundary
colouring `boundaryBits σ`, for every choice of dummy circle pigment `t`. -/
theorem colour_of_adm_ordinary (w : Bool) (x : SweepResolution) (hx : x ≠ circleResolution)
    (σ : Arcs → Bool) (hσ : (resolution w x.1.1 x.1.2 x.2).Adm σ) (t : Bool) :
    σ = colour w x (boundaryBits σ) t :=
  (colour_of_adm w x σ hσ).trans (colour_circle_independent w x (boundaryBits σ) _ t hx)

/-- Two RIII chain maps have equal `sweepResolutionEntry` at `(x, y)` if and only if they agree on
all finite colour extensions `(colour false x b t, colour true y b u)`. -/
theorem sweepResolutionEntry_eq_iff_colour_eq {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F G : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    sweepResolutionEntry s r F x y = sweepResolutionEntry s r G x y ↔
    ∀ b t u, sweepResolutionEntry s r F x y (colour false x b t) (colour true y b u) =
      sweepResolutionEntry s r G x y (colour false x b t) (colour true y b u) :=
  ⟨fun h b t u => by rw [h], fun h =>
    matrix_eq_of_colour_eq x y (sweepResolutionEntry_supported s r F x y)
      (sweepResolutionEntry_supported s r G x y) h⟩

/-- When the target resolution has no circle, `signedCubeMatrix_colour` simplifies to the sum of
source `signedSaddleValue` terms (equivalently `pigmentHom P (saddle ...) * P.r false`). -/
theorem signedCubeMatrix_colour_ordinary {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (w p q r : Bool) (x y b : SweepResolution) (hy : y ≠ circleResolution) (s t : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q r
      (sweepResolutionBits p q r x) (sweepResolutionBits p q r y)
      (colour w x b s) (colour w y b t) =
    ((labels.filter (isEdge ((p, q), r) x y)).map fun j =>
      signedSaddleValue P w x j (colour w x b s)).sum := by
  rw [signedCubeMatrix_colour]
  simp only [hy, ↓reduceIte, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  exact (signedSaddleValue_colour (P := P) w x b j s).symm

/-! #### Matching webs, cycle counts, cylinders, and matching-entry calculus -/

/-- Reversing crossing signs twice is the identity; the all-parallel smoothing has degree `0`,
and the circle smoothing has degree `signedCircleShift p r`. -/
theorem reverse_and_degree_laws (p q r : Bool) :
    SweepCoefficients.reverse (SweepCoefficients.reverse ((p, q), r)) = ((p, q), r) ∧
    SweepCoefficients.degree ((p, q), r) parallel.resolution = 0 ∧
    SweepCoefficients.degree ((p, q), r) circleResolution = signedCircleShift p r := by
  cases p <;> cases q <;> cases r <;> decide

/-- The least-label representative of a relative cycle is idempotent. -/
theorem representative_idempotent (x y : State) (c : Fin 3) :
    representative x y (representative x y c) = representative x y c := by
  rcases x with ⟨⟨⟨a, b⟩, c₁⟩, sx⟩
  rcases y with ⟨⟨⟨d, e⟩, f⟩, sy⟩
  change representative ⟨((a, b), c₁), .ordinary⟩ ⟨((d, e), f), .ordinary⟩
      (representative ⟨((a, b), c₁), .ordinary⟩ ⟨((d, e), f), .ordinary⟩ c) =
    representative ⟨((a, b), c₁), .ordinary⟩ ⟨((d, e), f), .ordinary⟩ c
  clear sx sy
  decide +revert

/-- Every pair of resolved states has between `1` and `3` relative cycles. -/
theorem cycles_length_bounds (x y : State) :
    1 ≤ (cycles x y).length ∧ (cycles x y).length ≤ 3 := by
  rcases x with ⟨⟨⟨a, b⟩, c⟩, sx⟩
  rcases y with ⟨⟨⟨d, e⟩, f⟩, sy⟩
  change 1 ≤ (cycles ⟨((a, b), c), .ordinary⟩ ⟨((d, e), f), .ordinary⟩).length ∧
    (cycles ⟨((a, b), c), .ordinary⟩ ⟨((d, e), f), .ordinary⟩).length ≤ 3
  clear sx sy
  decide +revert

/-- The quotient orbit count of `matchingRelative x y` lies in `[1, 3]`. -/
theorem matchingCycles_card_bounds (x y : State) :
    1 ≤ Nat.card (Quotient (Perm.SameCycle.setoid (matchingRelative x y))) ∧
    Nat.card (Quotient (Perm.SameCycle.setoid (matchingRelative x y))) ≤ 3 := by
  rw [matchingCycles_card]
  exact cycles_length_bounds x y

/-- At the all-parallel pair `(parallel, parallel)`, the relative permutation is the identity and
has `3` cycles. -/
theorem matchingRelative_parallel_self :
    matchingRelative parallel parallel = 1 ∧ (cycles parallel parallel).length = 3 := by
  constructor
  · ext c
    rw [matchingRelative_apply]
    fin_cases c <;> decide
  · decide

/-- At the all-parallel pair `(parallel, parallel)`, the undotted matching weight equals `1` on
every boundary colouring `b`. -/
theorem matchingWeight_parallel_self {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (back : Bool) (b : SweepResolution) :
    P.theta (bit b) * P.lam (matchingRelative parallel parallel) (bit b) = 1 ∧
    pigmentHom P (SweepCoefficients.weight ⟨back, parallel, parallel, none⟩ b) = 1 := by
  have hw : SweepCoefficients.weight ⟨back, parallel, parallel, none⟩ b = 1 := by
    rcases b with ⟨⟨a, c⟩, d⟩
    cases back <;> decide +revert
  have h1 : pigmentHom P (SweepCoefficients.weight ⟨back, parallel, parallel, none⟩ b) = 1 := by
    rw [hw, map_one]
  have h2 := matchingWeight_eq P back parallel parallel b
  rw [matchingRelative_parallel_self.2, h1, Nat.sub_self, pow_zero, mul_one] at h2
  exact ⟨h2, h1⟩

/-- Two foams between ordinary resolutions agree if and only if their matching-cylinder transports
agree on all eight boundary colourings `bit b`. -/
theorem matchingCylinder_transport_eq_iff {R : Type*} [CommRing R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (x y : SweepResolution) (hx : x ≠ circleResolution) (hy : y ≠ circleResolution) (n m : ℤ)
    (f g : (⟨Arcs, resolution false x.1.1 x.1.2 x.2, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Arcs, resolution true y.1.1 y.1.2 y.2, m⟩ : FoamCat P k (Fin 3))) :
    f = g ↔
    ∀ b : SweepResolution,
      ((matchingCylinder false x hx n).hom ≫ f ≫
          (matchingCylinder true y hy m).inv).val (bit b) (bit b) =
        ((matchingCylinder false x hx n).hom ≫ g ≫
          (matchingCylinder true y hy m).inv).val (bit b) (bit b) := by
  constructor
  · intro h b
    rw [h]
  · intro h
    apply FoamCat.hom_ext
    apply matrix_eq_of_colour_eq x y f.property.supported g.property.supported
    intro b t u
    rw [colour_circle_independent false x b t false hx,
      colour_circle_independent true y b u false hy,
      ← matchingCylinder_transport_apply false true x y hx hy n m b f,
      ← matchingCylinder_transport_apply false true x y hx hy n m b g]
    exact h b

/-- Every `matchingEntry` is a diagonal matrix on boundary colourings `Fin 3 → Bool`. -/
theorem matchingEntry_diagonal {R : Type} [CommRing R] {P : Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j : ResolvedState)
    (σ τ : Fin 3 → Bool) (h : σ ≠ τ) :
    (matchingEntry s r F i j).val σ τ = 0 := by
  by_contra hn
  have hs := (matchingEntry s r F i j).property.supported σ τ hn
  exact h hs.2.2.1

/-- In any filtered degree-zero position whose shift difference does not equal
`3 - (cycles i j).length`, `matchingEntry` vanishes identically. -/
theorem matchingEntry_eq_zero_of_shift_ne {R : Type} [CommRing R] {P : Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j : ResolvedState)
    (hd : SweepCoefficients.degree ((s, s), r) i.val.resolution =
      SweepCoefficients.degree ((r, s), s) j.val.resolution)
    (hfil : external false ((s, s), r) i.val.resolution ≤
      external true ((r, s), s) j.val.resolution)
    (hne : j.val.shift.degree - i.val.shift.degree ≠ 3 - ((cycles i.val j.val).length : ℤ)) :
    matchingEntry s r F i j = 0 := by
  obtain ⟨_, hshape⟩ := matchingEntry_shape s r F i j hd hfil
  apply FoamCat.hom_ext
  simpa only [ite_eq_right hne, FoamCat.zero_val] using hshape

/-- The exposed resolved state for the all-parallel smoothing `((false, false), false)`. -/
def parallelResolvedState : ResolvedState := ⟨parallel, by decide⟩

/-- At `(parallelResolvedState, parallelResolvedState)`, the diagonal of `matchingEntry s r F` is
a single ground-ring scalar `algebraMap k R a`, independent of the boundary colouring `b`. -/
theorem matchingEntry_parallel_const {R : Type} [CommRing R] {P : Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) :
    ∃ a : k, ∀ b : SweepResolution,
      (matchingEntry s r F parallelResolvedState parallelResolvedState).val (bit b) (bit b) =
        algebraMap k R a := by
  have hd : SweepCoefficients.degree ((s, s), r) parallelResolvedState.val.resolution =
      SweepCoefficients.degree ((r, s), s) parallelResolvedState.val.resolution := by
    exact (reverse_and_degree_laws s s r).2.1.trans (reverse_and_degree_laws r s s).2.1.symm
  have hfil : external false ((s, s), r) parallelResolvedState.val.resolution ≤
      external true ((r, s), s) parallelResolvedState.val.resolution := by
    change sweepResolutionExternalGrade false s s r ((false, false), false) ≤
      sweepResolutionExternalGrade true r s s ((false, false), false)
    rw [(sweepResolutionExternalGrade_parallel_and_circle false s r).1,
      (sweepResolutionExternalGrade_parallel_and_circle true s r).2.1]
  obtain ⟨a, ha⟩ := matchingEntry_weight s r F parallelResolvedState parallelResolvedState hd hfil
  refine ⟨a, fun b => ?_⟩
  have hsh : parallelResolvedState.val.shift.degree - parallelResolvedState.val.shift.degree =
      3 - ((cycles parallelResolvedState.val parallelResolvedState.val).length : ℤ) := by
    change CircleShift.degree .ordinary - CircleShift.degree .ordinary =
      3 - ((cycles parallel parallel).length : ℤ)
    rw [matchingRelative_parallel_self.2]
    rfl
  have hb := ha b
  rw [ite_eq_left hsh] at hb
  have hw := (matchingWeight_parallel_self P (!s) b).2
  change (matchingEntry s r F parallelResolvedState parallelResolvedState).val (bit b) (bit b) =
    algebraMap k R a *
      (pigmentHom P (SweepCoefficients.weight ⟨!s, parallel, parallel, none⟩ b) *
        (quantumUnit P : R) ^ (3 - (cycles parallel parallel).length)) at hb
  rw [hb, matchingRelative_parallel_self.2, Nat.sub_self, pow_zero, mul_one, hw, mul_one]

/-- Consequently, all eight boundary colourings at `(parallelResolvedState, parallelResolvedState)`
yield the exact same diagonal value as `bit parallel.resolution`. -/
theorem matchingEntry_parallel_eq_of_any_boundary {R : Type} [CommRing R] {P : Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)] (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (b : SweepResolution) :
    (matchingEntry s r F parallelResolvedState parallelResolvedState).val (bit b) (bit b) =
      (matchingEntry s r F parallelResolvedState parallelResolvedState).val
        (bit parallel.resolution) (bit parallel.resolution) := by
  obtain ⟨a, ha⟩ := matchingEntry_parallel_const s r F
  rw [ha b, ha parallel.resolution]

/-- Both `edgeCoefficient` and `edgeValue` vanish whenever both endpoints are split-circle
summands. -/
theorem edge_circle_circle_zero {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (w : Bool) (j : Fin 3) (x y : State) (b : SweepResolution)
    (hx : x.shift ≠ .ordinary) (hy : y.shift ≠ .ordinary) :
    edgeCoefficient w j x y b = 0 ∧ edgeValue P w j x y b = 0 := by
  have hc : edgeCoefficient w j x y b = 0 := by
    rcases x with ⟨rx, sx⟩
    rcases y with ⟨ry, sy⟩
    cases sx <;> cases sy <;>
      first | exact absurd rfl hx | exact absurd rfl hy | rfl
  refine ⟨hc, ?_⟩
  rw [edgeWeight_eq, hc, map_zero, zero_mul]

/-- Both `differential` and `differentialValue` vanish on the diagonal `x = y`. -/
theorem differential_self_zero {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (w : Bool) (signs : SweepResolution) (x : State) (b : SweepResolution) :
    differential w signs x x b = 0 ∧ differentialValue P w signs x x b = 0 := by
  have hnil : labels.filter (isEdge signs x.resolution x.resolution) = [] := by
    rcases signs with ⟨⟨p, q⟩, r⟩
    rcases x with ⟨⟨⟨a, c⟩, d⟩, _⟩
    change labels.filter (isEdge ((p, q), r) ((a, c), d) ((a, c), d)) = []
    decide +revert
  have hd : differential w signs x x b = 0 := by
    simp [differential, hnil]
  refine ⟨hd, ?_⟩
  rw [differentialWeight_eq, hd, map_zero, zero_mul]

/-- Both `differential` and `differentialValue` vanish between any two split-circle summands. -/
theorem differential_circle_circle_zero {R : Type} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (w : Bool) (signs : SweepResolution) (x y : State) (b : SweepResolution)
    (hx : x.shift ≠ .ordinary) (hy : y.shift ≠ .ordinary) :
    differential w signs x y b = 0 ∧ differentialValue P w signs x y b = 0 := by
  have hd : differential w signs x y b = 0 := by
    unfold differential
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact (edge_circle_circle_zero P w j x y b hx hy).1
  refine ⟨hd, ?_⟩
  rw [differentialWeight_eq, hd, map_zero, zero_mul]

/-- Bundled Section 2 package unifying `R3CoefficientData`, `R3CoefficientCoordinates`,
`R3CoefficientMatching`, and `R3CoefficientUnits`. -/
structure R3CoefficientMatchingUnitsPackage {R : Type} [CommRing R] (P : Pigments R)
    (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- The ring homomorphism from Gaussian integers `Coeff` to the pigment ring `R`. -/
  pigmentMap : Coeff →+* R
  /-- The common quantum-degree-one unit `quantumUnit P`. -/
  qUnit : Rˣ
  /-- `pigmentMap` sends `⟨0, 1⟩` to a square root of `-1` and `phase` to `sweepExternalPhase`. -/
  imag_sq : pigmentMap (⟨0, 1⟩ : Coeff) ^ 2 = -1
  phase_bridge : ∀ x y : State,
    pigmentMap (phase x y) = sweepExternalPhase (R := R) x.resolution y.resolution
  /-- Quantum-unit scaling `2 * qUnit = P.r false` and cup/cap duality trace `= 1`. -/
  unit_scale : 2 * (qUnit : R) = (P.r false : R)
  cup_cap_trace : ∑ t : Bool, circleFactor P t false * circleFactor P t true = 1
  /-- Every admissible colour extension restricts to its boundary. -/
  boundary_recover : ∀ w x b t, boundaryBits (colour w x b t) = b
  /-- Relative cycle quotient cardinality equals `(cycles x y).length` and lies in `[1, 3]`. -/
  cycle_card_eq : ∀ x y : State,
    Nat.card (Quotient (Perm.SameCycle.setoid (matchingRelative x y))) = (cycles x y).length
  cycle_bounds : ∀ x y : State, 1 ≤ (cycles x y).length ∧ (cycles x y).length ≤ 3
  /-- Undotted matching weight and differential weight formulas in units of `qUnit`. -/
  matching_weight : ∀ back x y b,
    P.theta (bit b) * P.lam (matchingRelative x y) (bit b) =
      pigmentMap (SweepCoefficients.weight ⟨back, x, y, none⟩ b) *
        (qUnit : R) ^ (3 - (cycles x y).length)
  differential_weight : ∀ w signs x y b,
    differentialValue P w signs x y b =
      pigmentMap (differential w signs x y b) *
        (qUnit : R) ^ (Int.toNat (1 + y.shift.degree - x.shift.degree))

/-- Canonical constructor for `R3CoefficientMatchingUnitsPackage`. -/
def r3CoefficientMatchingUnitsPackage {R : Type} [CommRing R] (P : Pigments R)
    (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    R3CoefficientMatchingUnitsPackage P k where
  pigmentMap := pigmentHom P
  qUnit := quantumUnit P
  imag_sq := pigmentHom_imag_sq P
  phase_bridge := pigmentHom_phase P
  unit_scale := two_mul_quantumUnit P
  cup_cap_trace := circleFactor_sum_pairing P
  boundary_recover := boundaryBits_colour
  cycle_card_eq := matchingCycles_card
  cycle_bounds := cycles_length_bounds
  matching_weight := matchingWeight_eq P
  differential_weight := differentialWeight_eq P

end CoefficientsMatchingUnits

/-!
### Section 3: Transported Differential, Signed Filtration & Mixed Support Package
-/

section TransportedFiltrationMixed

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-! #### Transported differential and four-stage `d² = 0` bridge (`R3TransportedDifferential`) -/

/-- Every diagonal differential entry `i → i` vanishes on all boundary colourings. -/
theorem matchingDifferential_self_zero (w p q r : Bool) (i : ResolvedState) (b : SweepResolution) :
    (matchingDifferential (P := P) (k := k) w p q r i i).val (bit b) (bit b) = 0 :=
  (matchingDifferential_apply w p q r i i b).trans
    (differential_self_zero P w ((p, q), r) i.val b).2

/-- Every circle-to-circle differential entry vanishes on all boundary colourings. -/
theorem matchingDifferential_circle_circle_zero (w p q r : Bool) (i j : ResolvedState)
    (hi : i.val.shift ≠ .ordinary) (hj : j.val.shift ≠ .ordinary) (b : SweepResolution) :
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) = 0 :=
  (matchingDifferential_apply w p q r i j b).trans
    (differential_circle_circle_zero P w ((p, q), r) i.val j.val b hi hj).2

/-- Between two ordinary states, `matchingDifferential` scales with quantum-unit exponent `1`. -/
theorem matchingDifferential_ordinary_coeff (w p q r : Bool) (i j : ResolvedState)
    (hi : i.val.shift = .ordinary) (hj : j.val.shift = .ordinary) (b : SweepResolution) :
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
      pigmentHom P (differential w ((p, q), r) i.val j.val b) * (quantumUnit P : R) := by
  rw [matchingDifferential_eq_coefficient, hi, hj]
  simp [CircleShift.degree]

/-- Exact quantum-unit exponent classification for `matchingDifferential_eq_coefficient`:
`1` for ordinary-to-ordinary, `0` for `high → ordinary` or `ordinary → low`, and `2` for
`low → ordinary` or `ordinary → high`. -/
theorem matchingDifferential_exponent_cases (i j : ResolvedState) :
    (i.val.shift = .ordinary ∧ j.val.shift = .ordinary →
      Int.toNat (1 + j.val.shift.degree - i.val.shift.degree) = 1) ∧
    ((i.val.shift = .high ∧ j.val.shift = .ordinary) ∨
      (i.val.shift = .ordinary ∧ j.val.shift = .low) →
      Int.toNat (1 + j.val.shift.degree - i.val.shift.degree) = 0) ∧
    ((i.val.shift = .low ∧ j.val.shift = .ordinary) ∨
      (i.val.shift = .ordinary ∧ j.val.shift = .high) →
      Int.toNat (1 + j.val.shift.degree - i.val.shift.degree) = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hi, hj⟩; simp [hi, hj, CircleShift.degree]
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> simp [hi, hj, CircleShift.degree]
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> simp [hi, hj, CircleShift.degree]

private def checkDifferentialSqZero (w p q r : Bool) : Bool :=
  states.all fun x => states.all fun y => resolutions.all fun b =>
    (states.map fun z =>
      differential w ((p, q), r) x z b * differential w ((p, q), r) z y b).sum == 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Finite verification of d² = 0 in Z[i] across all 16 sign/word triples and 9×9×8 entries.
private theorem checkDifferentialSqZero_true (w p q r : Bool) :
    checkDifferentialSqZero w p q r = true := by
  cases w <;> cases p <;> cases q <;> cases r <;> decide +kernel

private theorem states_nodup_local : states.Nodup := by decide

private theorem sum_resolvedState_eq_list_sum {M : Type*} [AddCommMonoid M] (f : State → M) :
    ∑ z : ResolvedState, f z.val = (states.map f).sum := by
  classical
  rw [← List.sum_toFinset f states_nodup_local,
    ← Finset.sum_subtype states.toFinset (fun _ => List.mem_toFinset) f]

/-- **Stage 1 (`R3CoefficientData`)**: exact `d² = 0` identity in the Gaussian integer ring
`Coeff = Zsqrtd (-1)` across all nine resolved states and all sixteen sign/word configurations. -/
theorem differential_sq_zero_coeff (w p q r : Bool) (i j : ResolvedState) (b : SweepResolution) :
    ∑ z : ResolvedState,
      differential w ((p, q), r) i.val z.val b *
        differential w ((p, q), r) z.val j.val b = 0 := by
  rw [sum_resolvedState_eq_list_sum (fun z =>
    differential w ((p, q), r) i.val z b * differential w ((p, q), r) z j.val b)]
  have hb : b ∈ resolutions := by
    rcases b with ⟨⟨b₁, b₂⟩, b₃⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  have h1 := List.all_eq_true.mp (checkDifferentialSqZero_true w p q r) i.val i.property
  have h2 := List.all_eq_true.mp h1 j.val j.property
  have h3 := List.all_eq_true.mp h2 b hb
  exact beq_iff_eq.mp h3

omit [Invertible (2 : R)] in
/-- **Stage 2 (`R3CoefficientCoordinates`)**: transporting `d² = 0` through `pigmentHom P` to any
pigment ring `R`. -/
theorem pigmentHom_differential_sq_zero (w p q r : Bool) (i j : ResolvedState)
    (b : SweepResolution) :
    ∑ z : ResolvedState,
      pigmentHom P (differential w ((p, q), r) i.val z.val b) *
        pigmentHom P (differential w ((p, q), r) z.val j.val b) = 0 := by
  have h := congrArg (pigmentHom P) (differential_sq_zero_coeff w p q r i j b)
  simpa only [map_sum, map_mul, map_zero] using h

private theorem differential_zero_of_neg_shift (w : Bool) (signs : SweepResolution)
    (x y : State) (b : SweepResolution)
    (h : 1 + y.shift.degree - x.shift.degree < 0) :
    differential w signs x y b = 0 := by
  rcases x with ⟨rx, sx⟩
  rcases y with ⟨ry, sy⟩
  cases sx <;> cases sy <;> simp [CircleShift.degree] at h
  simp [differential, edgeCoefficient]

/-- **Stage 3 (`R3CoefficientUnits`)**: exact `d² = 0` identity on the raw weighted differential
values `differentialValue` across all nine resolved states. -/
theorem differentialValue_sq_zero (w p q r : Bool) (i j : ResolvedState) (b : SweepResolution) :
    ∑ z : ResolvedState,
      differentialValue P w ((p, q), r) i.val z.val b *
        differentialValue P w ((p, q), r) z.val j.val b = 0 := by
  let N : ℕ := Int.toNat (2 + j.val.shift.degree - i.val.shift.degree)
  have hterm : ∀ z : ResolvedState,
      differentialValue P w ((p, q), r) i.val z.val b *
        differentialValue P w ((p, q), r) z.val j.val b =
      (pigmentHom P (differential w ((p, q), r) i.val z.val b) *
        pigmentHom P (differential w ((p, q), r) z.val j.val b)) *
        (quantumUnit P : R) ^ N := fun z => by
    rw [differentialWeight_eq, differentialWeight_eq]
    by_cases h1 : 1 + z.val.shift.degree - i.val.shift.degree < 0
    · simp only [differential_zero_of_neg_shift _ _ _ _ _ h1, map_zero, zero_mul]
    · by_cases h2 : 1 + j.val.shift.degree - z.val.shift.degree < 0
      · simp only [differential_zero_of_neg_shift _ _ _ _ _ h2, map_zero, zero_mul, mul_zero]
      · have hexp : Int.toNat (1 + z.val.shift.degree - i.val.shift.degree) +
            Int.toNat (1 + j.val.shift.degree - z.val.shift.degree) = N := by
          dsimp only [N]
          omega
        rw [← hexp, pow_add]
        ring
  calc
    ∑ z : ResolvedState,
        differentialValue P w ((p, q), r) i.val z.val b *
          differentialValue P w ((p, q), r) z.val j.val b
      = ∑ z : ResolvedState,
          (pigmentHom P (differential w ((p, q), r) i.val z.val b) *
            pigmentHom P (differential w ((p, q), r) z.val j.val b)) *
            (quantumUnit P : R) ^ N :=
        Finset.sum_congr rfl fun z _ => hterm z
    _ = (∑ z : ResolvedState,
          pigmentHom P (differential w ((p, q), r) i.val z.val b) *
            pigmentHom P (differential w ((p, q), r) z.val j.val b)) *
          (quantumUnit P : R) ^ N := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [pigmentHom_differential_sq_zero (P := P), zero_mul]

/-- **Stage 4 (`R3TransportedDifferential`)**: exact `d² = 0` identity on the diagonal entries of
`matchingDifferential` at every boundary colouring `bit b`. -/
theorem matchingDifferential_sq_zero_diag (w p q r : Bool) (i j : ResolvedState)
    (b : SweepResolution) :
    ∑ z : ResolvedState,
      (matchingDifferential (P := P) (k := k) w p q r i z).val (bit b) (bit b) *
        (matchingDifferential (P := P) (k := k) w p q r z j).val (bit b) (bit b) = 0 := by
  simpa only [matchingDifferential_apply] using differentialValue_sq_zero (P := P) w p q r i j b

/-! #### Exact internal/external filtration equivalence (`R3SignedFiltration`) -/

/-- Exact degree balance on every signed RIII cube vertex: internal cohomological grade minus MWW
external homological degree equals the total cube cohomological degree. -/
theorem signedSweepInternalGrade_sub_external (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    signedSweepInternalGrade w p q r i -
      sweepExternalDegree w p q r ((signedIndex w p q r).symm i) =
    (signedWord (P := P) (k := k) w p q r).complex.deg i := by
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (signedIndex w p q r).surjective i
  rw [signedIndex_deg]
  simp only [signedSweepInternalGrade, sweepExternalDegree, Equiv.symm_apply_apply]
  cases w <;> simp <;> omega

/-- Converse of `signedSweepFiltered_of_internal`: MWW external homological filtration implies
internal cohomological filtration for every degree-zero signed RIII chain map. -/
theorem signedSweepInternal_of_external (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex)
    (hf : Filtered (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f) :
    Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f := by
  intro i j hn
  have hdeg : (signedWord (P := P) (k := k) true r q p).complex.deg j =
      (signedWord (P := P) (k := k) false p q r).complex.deg i :=
    (F.deg i j hn).trans (add_zero _)
  have hbal₁ := signedSweepInternalGrade_sub_external (P := P) (k := k) false p q r i
  have hbal₂ := signedSweepInternalGrade_sub_external (P := P) (k := k) true r q p j
  have hext := hf i j hn
  simp only [Function.comp_apply] at hext
  omega

/-- Full two-way equivalence between internal cohomological filtration (`R3SignedFiltration`) and
MWW external homological filtration (`R3SignedSupport`) for any signed RIII chain map. -/
theorem signedSweepFiltered_iff_internal (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f ↔
    Filtered (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f :=
  ⟨signedSweepFiltered_of_internal p q r F, signedSweepInternal_of_external p q r F⟩

/-- Internal filtration of a signed RIII chain map is equivalent to the vanishing of the exact
four entries from `R3SignedSupport`. -/
theorem signedSweepInternalFiltered_iff_four_entries (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f ↔
    F.f (signedIndex false p q r ((false, false), true))
        (signedIndex true r q p ((false, false), true)) = 0 ∧
    F.f (signedIndex false p q r ((false, false), true))
        (signedIndex true r q p ((false, true), false)) = 0 ∧
    F.f (signedIndex false p q r ((false, true), true))
        (signedIndex true r q p ((false, true), true)) = 0 ∧
    F.f (signedIndex false p q r ((true, false), true))
        (signedIndex true r q p ((false, true), true)) = 0 :=
  (signedSweepFiltered_iff_internal p q r F).trans (signedSweepFiltered_four_entries_iff p q r F)

/-- For any degree-zero signed RIII chain map, the grade-preserving part in internal cohomological
grade coincides entrywise with the grade-preserving part in MWW external homological degree. -/
theorem signedSweep_gradePart_internal_eq_external (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    gradePart (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f =
    gradePart (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f := by
  funext i j
  unfold gradePart
  by_cases h0 : F.f i j = 0
  · simp [h0]
  · have hdeg : (signedWord (P := P) (k := k) true r q p).complex.deg j =
        (signedWord (P := P) (k := k) false p q r).complex.deg i :=
      (F.deg i j h0).trans (add_zero _)
    have hbal₁ := signedSweepInternalGrade_sub_external (P := P) (k := k) false p q r i
    have hbal₂ := signedSweepInternalGrade_sub_external (P := P) (k := k) true r q p j
    have hiff : signedSweepInternalGrade false p q r i = signedSweepInternalGrade true r q p j ↔
        (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm) i =
          (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) j := by
      simp only [Function.comp_apply]
      omega
    by_cases h : signedSweepInternalGrade false p q r i = signedSweepInternalGrade true r q p j
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Conjugating an internally filtered chain map between signed cubes by `signedDeloopIso` yields
an internally filtered chain map between the delooped cubes, and conversely. -/
theorem signedDeloop_conj_internal_filtered_both (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex)
    (G : signedDeloopedComplex (P := P) (k := k) false p q r ⟶
      signedDeloopedComplex true r q p) :
    (Filtered (signedSweepInternalGrade false p q r)
        (signedSweepInternalGrade true r q p) F.f →
      Filtered (signedDeloopedSweepGrade false p q r)
        (signedDeloopedSweepGrade true r q p)
        ((signedDeloopIso false p q r).inv ≫ F ≫ (signedDeloopIso true r q p).hom).f) ∧
    (Filtered (signedDeloopedSweepGrade false p q r)
        (signedDeloopedSweepGrade true r q p) G.f →
      Filtered (signedSweepInternalGrade false p q r)
        (signedSweepInternalGrade true r q p)
        ((signedDeloopIso false p q r).hom ≫ G ≫ (signedDeloopIso true r q p).inv).f) :=
  ⟨fun hf => (signedDeloopInv_internal_filtered false p q r).comp
      (hf.comp (signedDeloopHom_internal_filtered true r q p)),
   fun hg => (signedDeloopHom_internal_filtered false p q r).comp
      (hg.comp (signedDeloopInv_internal_filtered true r q p))⟩

/-- Pre- and post-composing an internally filtered signed RIII chain map with the cube
differentials remains internally filtered. -/
theorem signedCube_d_comp_internal_filtered (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex)
    (hf : Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f) :
    Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p)
      ((signedWord false p q r).complex.d ≫ F.f) ∧
    Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p)
      (F.f ≫ (signedWord true r q p).complex.d) :=
  ⟨(signedCube_d_internal_filtered false p q r).comp hf,
    hf.comp (signedCube_d_internal_filtered true r q p)⟩

/-! #### Mixed-sign sweep representative calculus (`R3MixedSupport`) -/

/-- Linearity of `mixedSweepRepresentative` under `cxHomZero`, `cxHomAdd`, `cxHomNeg`, `cxHomSub`,
and `cxHomZsmul`. -/
theorem mixedSweepRepresentative_linear (s : Bool) (n : ℤ)
    (F G : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    mixedSweepRepresentative s
        (cxHomZero (signedWord (P := P) (k := k) false s s (!s)).complex
          (signedWord true (!s) s (!(!s))).complex) =
      cxHomZero (signedWord (P := P) (k := k) false s s (!s)).complex
        (signedWord true (!s) s (!(!s))).complex ∧
    mixedSweepRepresentative s (cxHomAdd F G) =
      cxHomAdd (mixedSweepRepresentative s F) (mixedSweepRepresentative s G) ∧
    mixedSweepRepresentative s (cxHomNeg F) = cxHomNeg (mixedSweepRepresentative s F) ∧
    mixedSweepRepresentative s (cxHomSub F G) =
      cxHomSub (mixedSweepRepresentative s F) (mixedSweepRepresentative s G) ∧
    mixedSweepRepresentative s (cxHomZsmul n F) =
      cxHomZsmul n (mixedSweepRepresentative s F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mixedSweepRepresentative, comp_cxHomZero, cxHomZero_comp]
  · simp [mixedSweepRepresentative, comp_cxHomAdd, cxHomAdd_comp]
  · simp [mixedSweepRepresentative, comp_cxHomNeg, cxHomNeg_comp]
  · simp [mixedSweepRepresentative, comp_cxHomSub, cxHomSub_comp]
  · simp [mixedSweepRepresentative, comp_cxHomZsmul, cxHomZsmul_comp]

/-- `mixedSweepRepresentative` respects chain homotopy equivalence and is homotopy-idempotent. -/
theorem mixedSweepRepresentative_homotopy_laws (s : Bool)
    (F G : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    (Cx.Homotopic F G →
      Cx.Homotopic (mixedSweepRepresentative s F) (mixedSweepRepresentative s G)) ∧
    Cx.Homotopic (mixedSweepRepresentative s (mixedSweepRepresentative s F))
      (mixedSweepRepresentative s F) :=
  ⟨fun h => ((mixedSweepRepresentative_homotopic s F).trans h).trans
      (mixedSweepRepresentative_homotopic s G).symm,
   mixedSweepRepresentative_homotopic s (mixedSweepRepresentative s F)⟩

/-- `mixedSweepRepresentative s F` is filtered in internal cohomological degree (via the exact
equivalence with MWW external filtration). -/
theorem mixedSweepRepresentative_internal_filtered (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    Filtered (signedSweepInternalGrade false s s (!s))
      (signedSweepInternalGrade true (!s) s (!(!s)))
      (mixedSweepRepresentative s F).f := by
  cases s
  · exact (signedSweepFiltered_iff_internal false false true
      (mixedSweepRepresentative false F)).mpr (mixedSweepRepresentative_filtered false F)
  · exact (signedSweepFiltered_iff_internal true true false
      (mixedSweepRepresentative true F)).mpr (mixedSweepRepresentative_filtered true F)

/-- All four forbidden signed-cube entries vanish on `mixedSweepRepresentative s F`. -/
theorem mixedSweepRepresentative_four_entries_zero (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    (mixedSweepRepresentative s F).f
        (signedIndex false s s (!s) ((false, false), true))
        (signedIndex true (!s) s (!(!s)) ((false, false), true)) = 0 ∧
    (mixedSweepRepresentative s F).f
        (signedIndex false s s (!s) ((false, false), true))
        (signedIndex true (!s) s (!(!s)) ((false, true), false)) = 0 ∧
    (mixedSweepRepresentative s F).f
        (signedIndex false s s (!s) ((false, true), true))
        (signedIndex true (!s) s (!(!s)) ((false, true), true)) = 0 ∧
    (mixedSweepRepresentative s F).f
        (signedIndex false s s (!s) ((true, false), true))
        (signedIndex true (!s) s (!(!s)) ((false, true), true)) = 0 := by
  cases s
  · exact (signedSweepFiltered_four_entries_iff false false true
      (mixedSweepRepresentative false F)).mp (mixedSweepRepresentative_filtered false F)
  · exact (signedSweepFiltered_four_entries_iff true true false
      (mixedSweepRepresentative true F)).mp (mixedSweepRepresentative_filtered true F)

/-- Every degree-zero filtered position of `mixedSweepRepresentative true F` has matching entry
governed by the undotted `SweepCoefficients.weight` and `quantumUnit P`. -/
theorem mixedSweepRepresentative_true_matchingEntry_weight
    (F : (signedWord (P := P) (k := k) false true true false).complex ⟶
      (signedWord true false true true).complex) (i j : ResolvedState)
    (hd : SweepCoefficients.degree ((true, true), false) i.val.resolution =
      SweepCoefficients.degree ((false, true), true) j.val.resolution)
    (hfil : external false ((true, true), false) i.val.resolution ≤
      external true ((false, true), true) j.val.resolution) :
    ∃ a : k, ∀ b : SweepResolution,
      (matchingEntry true false (mixedSweepRepresentative true F) i j).val (bit b) (bit b) =
        if j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
        then algebraMap k R a *
          (pigmentHom P (SweepCoefficients.weight ⟨false, i.val, j.val, none⟩ b) *
            (quantumUnit P : R) ^ (3 - (cycles i.val j.val).length))
        else 0 :=
  matchingEntry_weight true false (mixedSweepRepresentative true F) i j hd hfil

/-- Every degree-zero filtered position of `mixedSweepRepresentative false G` has matching entry
governed by the undotted `SweepCoefficients.weight` and `quantumUnit P`. -/
theorem mixedSweepRepresentative_false_matchingEntry_weight
    (G : (signedWord (P := P) (k := k) false false false true).complex ⟶
      (signedWord true true false false).complex) (i j : ResolvedState)
    (hd : SweepCoefficients.degree ((false, false), true) i.val.resolution =
      SweepCoefficients.degree ((true, false), false) j.val.resolution)
    (hfil : external false ((false, false), true) i.val.resolution ≤
      external true ((true, false), false) j.val.resolution) :
    ∃ a : k, ∀ b : SweepResolution,
      (matchingEntry false true (mixedSweepRepresentative false G) i j).val (bit b) (bit b) =
        if j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
        then algebraMap k R a *
          (pigmentHom P (SweepCoefficients.weight ⟨true, i.val, j.val, none⟩ b) *
            (quantumUnit P : R) ^ (3 - (cycles i.val j.val).length))
        else 0 :=
  matchingEntry_weight false true (mixedSweepRepresentative false G) i j hd hfil

/-- Every homotopy class of mixed-sign RIII chain maps contains a representative that is filtered
in both MWW external homological degree and internal cohomological degree. -/
theorem exists_mixed_filtered_representative (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    ∃ G : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
        (signedWord true (!s) s (!(!s))).complex,
      Cx.Homotopic G F ∧
      Filtered (sweepExternalDegree false s s (!s) ∘ (signedIndex false s s (!s)).symm)
        (sweepExternalDegree true (!s) s (!(!s)) ∘ (signedIndex true (!s) s (!(!s))).symm) G.f ∧
      Filtered (signedSweepInternalGrade false s s (!s))
        (signedSweepInternalGrade true (!s) s (!(!s))) G.f :=
  ⟨mixedSweepRepresentative s F, mixedSweepRepresentative_homotopic s F,
    mixedSweepRepresentative_filtered s F, mixedSweepRepresentative_internal_filtered s F⟩

/-- Bundled Section 3 package unifying `R3TransportedDifferential`, `R3SignedFiltration`, and
`R3MixedSupport`. -/
structure R3TransportedFiltrationMixedPackage {R : Type} [CommRing R] (P : Pigments R)
    (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- The canonical mixed-sign filtration refinement operator. -/
  mixedRefine : ∀ (s : Bool),
    ((signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) →
    ((signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex)
  /-- Transported differential entries match `differentialValue` and
  `pigmentHom P ∘ differential`. -/
  diff_apply : ∀ w p q r (i j : ResolvedState) b,
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
      differentialValue P w ((p, q), r) i.val j.val b
  diff_coeff : ∀ w p q r (i j : ResolvedState) b,
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
      pigmentHom P (differential w ((p, q), r) i.val j.val b) *
        (quantumUnit P : R) ^ (Int.toNat (1 + j.val.shift.degree - i.val.shift.degree))
  /-- Exact `d² = 0` on `differentialValue` and `matchingDifferential` across all nine states. -/
  diff_sq_zero : ∀ w p q r (i j : ResolvedState) b,
    ∑ z : ResolvedState,
      differentialValue P w ((p, q), r) i.val z.val b *
        differentialValue P w ((p, q), r) z.val j.val b = 0
  /-- Exact degree balance and internal/external filtration equivalence. -/
  internal_sub_external : ∀ w p q r
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι),
    signedSweepInternalGrade (P := P) (k := k) w p q r i -
      sweepExternalDegree w p q r ((signedIndex w p q r).symm i) =
    (signedWord (P := P) (k := k) w p q r).complex.deg i
  filtered_iff_internal : ∀ (p q r : Bool)
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶ (signedWord true r q p).complex),
    Filtered (signedSweepInternalGrade false p q r)
      (signedSweepInternalGrade true r q p) F.f ↔
    Filtered (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
      (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f
  /-- Both mixed-sign passages admit canonically filtered representatives in each homotopy class. -/
  mixed_homotopic : ∀ (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex),
    Cx.Homotopic (mixedRefine s F) F
  mixed_filtered : ∀ (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex),
    Filtered (sweepExternalDegree false s s (!s) ∘ (signedIndex false s s (!s)).symm)
      (sweepExternalDegree true (!s) s (!(!s)) ∘ (signedIndex true (!s) s (!(!s))).symm)
      (mixedRefine s F).f

/-- Canonical constructor for `R3TransportedFiltrationMixedPackage`. -/
def r3TransportedFiltrationMixedPackage {R : Type} [CommRing R] (P : Pigments R)
    (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    R3TransportedFiltrationMixedPackage P k where
  mixedRefine := mixedSweepRepresentative (P := P) (k := k)
  diff_apply := matchingDifferential_apply (P := P) (k := k)
  diff_coeff := matchingDifferential_eq_coefficient (P := P) (k := k)
  diff_sq_zero := differentialValue_sq_zero (P := P)
  internal_sub_external := signedSweepInternalGrade_sub_external (P := P) (k := k)
  filtered_iff_internal := signedSweepFiltered_iff_internal (P := P) (k := k)
  mixed_homotopic := mixedSweepRepresentative_homotopic (P := P) (k := k)
  mixed_filtered := mixedSweepRepresentative_filtered (P := P) (k := k)

end TransportedFiltrationMixed

/-!
### Section 4: Negative Pivot, Negative Support, Signed Comparison & Homotopy Obstruction Package
-/

section NegativeComparisonObstruction

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-! #### Adapted all-negative source pivot & filtered homotopy equivalence -/

/-- The adapted negative source pivot is a two-sided isomorphism in `FoamCat`, with inverse given
by `(negativeSweepPivotIso).inv = FoamCat.reverseCylinder rfl negativeSweepPivot`. -/
theorem negativeSweepPivotIso_laws :
    (negativeSweepPivotIso (P := P) (k := k)).hom = negativeSweepPivot ∧
    negativeSweepPivot ≫ (negativeSweepPivotIso (P := P) (k := k)).inv = 𝟙 _ ∧
    (negativeSweepPivotIso (P := P) (k := k)).inv ≫ negativeSweepPivot = 𝟙 _ :=
  ⟨rfl, (negativeSweepPivotIso (P := P) (k := k)).hom_inv_id,
    (negativeSweepPivotIso (P := P) (k := k)).inv_hom_id⟩

/-- The adapted cancellation pivot `negativeSweepCancellation` furnishes a chain homotopy
equivalence on `deloopedComplex false false` whose cancelled differential entry equals
`negativeSweepExpandedIso.hom`. -/
theorem negativeSweepCancellation_summary :
    (deloopedComplex (P := P) (k := k) false false).d
        negativeSweepSource (negativeFirstTarget false) =
      negativeSweepExpandedIso.hom ∧
    Cx.Homotopic
      ((negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.hom ≫
        (negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.inv) (𝟙 _) ∧
    Cx.Homotopic
      ((negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.inv ≫
        (negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.hom) (𝟙 _) :=
  ⟨negativeSweepExpanded_entry,
    (negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.hom_inv,
    (negativeSweepCancellation (P := P) (k := k)).homotopyEquiv.inv_hom⟩

/-- Expressing `negativeSweepInv_filtered` in the signed-cube coordinate system
`sweepExternalDegree ∘ signedIndex.symm`. -/
theorem negativeSweepInv_signedSweepFiltered :
    SweepAround.Filtered
      (sweepExternalDegree false false false false ∘
        (signedIndex (P := P) (k := k) false false false false).symm)
      (sweepExternalDegree true false false false ∘
        (signedIndex (P := P) (k := k) true false false false).symm)
      (negativeSweepInv (P := P) (k := k)).f := by
  intro i j hne
  simp only [Function.comp_apply,
    (signedIndex_uniform_false_identities (P := P) (k := k) i).2.1,
    (signedIndex_uniform_false_identities (P := P) (k := k) j).2.2.2]
  exact negativeSweepInv_filtered i j hne

/-- The all-negative sweep representative `negativeSweepInv` is also filtered in internal
cohomological degree. -/
theorem negativeSweepInv_internal_filtered :
    SweepAround.Filtered
      (signedSweepInternalGrade (P := P) (k := k) false false false false)
      (signedSweepInternalGrade (P := P) (k := k) true false false false)
      (negativeSweepInv (P := P) (k := k)).f :=
  (signedSweepFiltered_iff_internal false false false negativeSweepInv).mpr
    negativeSweepInv_signedSweepFiltered

/-- All four forbidden signed-cube entries vanish on `negativeSweepInv`. -/
theorem negativeSweepInv_four_entries_zero :
    (negativeSweepInv (P := P) (k := k)).f ((false, false), true) ((false, false), true) = 0 ∧
    (negativeSweepInv (P := P) (k := k)).f ((false, false), true) ((false, true), false) = 0 ∧
    (negativeSweepInv (P := P) (k := k)).f ((false, true), true) ((false, true), true) = 0 ∧
    (negativeSweepInv (P := P) (k := k)).f ((true, false), true) ((false, true), true) = 0 := by
  have h := (signedSweepFiltered_four_entries_iff (P := P) (k := k) false false false
    negativeSweepInv).mp negativeSweepInv_signedSweepFiltered
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- The all-negative sweep homotopy equivalence `left false ≃ right false` whose backward map is
the externally filtered representative `negativeSweepInv`. -/
def negativeSweepHEquiv :
    Cx.HEquiv (left (P := P) (k := k) false).complex (right false).complex where
  hom := (negativeEquiv (P := P) (k := k)).hom
  inv := negativeSweepInv
  hom_inv :=
    ((negativeSweepInv_homotopic (P := P) (k := k)).comp_right
      (negativeEquiv (P := P) (k := k)).hom).trans
      (negativeEquiv (P := P) (k := k)).hom_inv
  inv_hom :=
    ((negativeSweepInv_homotopic (P := P) (k := k)).comp_left
      (negativeEquiv (P := P) (k := k)).hom).trans
      (negativeEquiv (P := P) (k := k)).inv_hom

@[simp] theorem negativeSweepHEquiv_inv :
    (negativeSweepHEquiv (P := P) (k := k)).inv = negativeSweepInv := rfl

/-- Matching-entry weight expansion specialized directly to `negativeSweepInv`. -/
theorem negativeSweepInv_matchingEntry_weight (i j : ResolvedState)
    (hd : SweepCoefficients.degree ((false, false), false) i.val.resolution =
      SweepCoefficients.degree ((false, false), false) j.val.resolution)
    (hfil : external false ((false, false), false) i.val.resolution ≤
      external true ((false, false), false) j.val.resolution) :
    ∃ a : k, ∀ b : SweepResolution,
      (matchingEntry false false (negativeSweepInv (P := P) (k := k)) i j).val (bit b) (bit b) =
        if j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
        then algebraMap k R a *
          (pigmentHom P (SweepCoefficients.weight ⟨true, i.val, j.val, none⟩ b) *
            (quantumUnit P : R) ^ (3 - (cycles i.val j.val).length))
        else 0 :=
  matchingEntry_weight false false negativeSweepInv i j hd hfil

/-! #### Signed RIII equal-grade comparison calculus (`R3SignedComparison`) -/

/-- Symmetric form of MWW Proposition 3.13: expressing the back equal-grade entry as
`sweepExternalPhase x y` times the front equal-grade entry. -/
theorem sweepEqualGradeEntry_back_eq_phase_smul_front (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry false r G x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry true r F x y :=
  (sweepEqualGradeEntry_signed_comparison_symm true r F G).mp
    (sweepEqualGradeEntry_eq_phase_smul r F G hF hG hpar) x y

/-- MWW Proposition 3.13 expressed directly in terms of spectator-padded half-state RII signs
(`R3SignedComparison` bridged with `R3HalfStatePhase`). -/
theorem sweepEqualGradeEntry_eq_halfSign_smul {n : ℕ} (r : Bool) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1)))
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry true r F x y =
      (riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))) •
      sweepEqualGradeEntry false r G x y := by
  rw [← sweepExternalPhase_eq_halfSign (R := R) x y rest sourceOrder targetOrder]
  exact sweepEqualGradeEntry_eq_phase_smul r F G hF hG hpar x y

/-- MWW Proposition 3.13 on any equal-grade pair expressed using the second external crossing sign
`riiSign (x.1.2.toNat + y.2.toNat)`. -/
theorem sweepEqualGradeEntry_eq_second_active_smul (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    {x y : SweepResolution} (hp : sweepEqualGradePair x y) :
    sweepResolutionEntry true r F x y =
      riiSign (R := R) (x.1.2.toNat + y.2.toNat) • sweepResolutionEntry false r G x y := by
  have h := sweepEqualGradeEntry_eq_phase_smul r F G hF hG hpar x y
  rw [sweepEqualGradeEntry_of_pair true r F hp, sweepEqualGradeEntry_of_pair false r G hp,
    sweepExternalPhase_eq_second_active (R := R) hp] at h
  exact h

/-- Specializing MWW Proposition 3.13 to the all-parallel resolution yields exact `+1` equality,
while specializing to `circleResolution` yields exact `-1` negation. -/
theorem sweepEqualGradeEntry_parallel_and_circle (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false)) :
    sweepEqualGradeEntry true r F parallel.resolution parallel.resolution =
      sweepEqualGradeEntry false r G parallel.resolution parallel.resolution ∧
    sweepEqualGradeEntry true r F circleResolution circleResolution =
      -sweepEqualGradeEntry false r G circleResolution circleResolution := by
  have hv := sweepExternalPhase_values (R := R) parallel.resolution parallel.resolution
  constructor
  · have h := sweepEqualGradeEntry_eq_phase_smul r F G hF hG hpar
      parallel.resolution parallel.resolution
    simpa only [parallel, hv.2.1, one_smul] using h
  · have h := sweepEqualGradeEntry_eq_phase_smul r F G hF hG hpar
      circleResolution circleResolution
    simpa only [hv.2.2, neg_one_smul] using h

/-- MWW Proposition 3.13 deduced directly from internal cohomological filtration hypotheses
(`R3SignedFiltration` → `R3SignedComparison`). -/
theorem sweepEqualGradeEntry_eq_phase_smul_of_internal (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (signedSweepInternalGrade false true true r)
      (signedSweepInternalGrade true r true true) F.f)
    (hG : Filtered (signedSweepInternalGrade false false false r)
      (signedSweepInternalGrade true r false false) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry true r F x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry false r G x y :=
  sweepEqualGradeEntry_eq_phase_smul r F G
    (signedSweepFiltered_of_internal true true r F hF)
    (signedSweepFiltered_of_internal false false r G hG) hpar x y

/-- MWW Proposition 3.13 deduced directly from the four-entry vanishing test of
`R3SignedSupport`. -/
theorem sweepEqualGradeEntry_eq_phase_smul_of_four_entries (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF :
      F.f (signedIndex false true true r ((false, false), true))
          (signedIndex true r true true ((false, false), true)) = 0 ∧
      F.f (signedIndex false true true r ((false, false), true))
          (signedIndex true r true true ((false, true), false)) = 0 ∧
      F.f (signedIndex false true true r ((false, true), true))
          (signedIndex true r true true ((false, true), true)) = 0 ∧
      F.f (signedIndex false true true r ((true, false), true))
          (signedIndex true r true true ((false, true), true)) = 0)
    (hG :
      G.f (signedIndex false false false r ((false, false), true))
          (signedIndex true r false false ((false, false), true)) = 0 ∧
      G.f (signedIndex false false false r ((false, false), true))
          (signedIndex true r false false ((false, true), false)) = 0 ∧
      G.f (signedIndex false false false r ((false, true), true))
          (signedIndex true r false false ((false, true), true)) = 0 ∧
      G.f (signedIndex false false false r ((true, false), true))
          (signedIndex true r false false ((false, true), true)) = 0)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry true r F x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry false r G x y :=
  sweepEqualGradeEntry_eq_phase_smul r F G
    ((signedSweepFiltered_four_entries_iff true true r F).mpr hF)
    ((signedSweepFiltered_four_entries_iff false false r G).mpr hG) hpar x y

/-- **Canonical positive-internal (`r = true`) signed comparison**: bridges `R3Support`
(`positiveInv`) with `R3MixedSupport` (`mixedSweepRepresentative false G₀`) via
`R3SignedComparison`. -/
theorem sweepEqualGradeEntry_positive_vs_mixed
    (G₀ : (signedWord (P := P) (k := k) false false false true).complex ⟶
      (signedWord true true false false).complex)
    (hpar : sweepResolutionEntry true true (positiveInv (P := P) (k := k))
        ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false true (mixedSweepRepresentative false G₀)
        ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry true true (positiveInv (P := P) (k := k)) x y =
      sweepExternalPhase (R := R) x y •
        sweepEqualGradeEntry false true (mixedSweepRepresentative false G₀) x y :=
  sweepEqualGradeEntry_eq_phase_smul true positiveInv (mixedSweepRepresentative false G₀)
    positiveInv_signedSweepFiltered (mixedSweepRepresentative_filtered false G₀) hpar x y

/-- **Canonical negative-internal (`r = false`) signed comparison**: bridges `R3MixedSupport`
(`mixedSweepRepresentative true F₀`) with `R3NegativeSupport` (`negativeSweepInv`) via
`R3SignedComparison`. -/
theorem sweepEqualGradeEntry_mixed_vs_negative
    (F₀ : (signedWord (P := P) (k := k) false true true false).complex ⟶
      (signedWord true false true true).complex)
    (hpar : sweepResolutionEntry true false (mixedSweepRepresentative true F₀)
        ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false false (negativeSweepInv (P := P) (k := k))
        ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry true false (mixedSweepRepresentative true F₀) x y =
      sweepExternalPhase (R := R) x y •
        sweepEqualGradeEntry false false (negativeSweepInv (P := P) (k := k)) x y :=
  sweepEqualGradeEntry_eq_phase_smul false (mixedSweepRepresentative true F₀) negativeSweepInv
    (mixedSweepRepresentative_filtered true F₀) negativeSweepInv_signedSweepFiltered hpar x y

/-! #### Homotopy obstruction & positive RIII grading dichotomy (`R3HomotopyObstruction`) -/

/-- Specializing `negative_matching_hom_zero` to `matchingArc` objects: there is no nonzero
negative-degree foam between matching webs of any two resolved states. -/
theorem negative_matchingArc_hom_zero (w v : Bool) (x y : State) (n m : ℤ) (h : m < n)
    (f : MatchingModel.obj P (matchingArc (P := P) (k := k) w x) n ⟶
      MatchingModel.obj P (matchingArc (P := P) (k := k) v y) m) : f = 0 :=
  negative_matching_hom_zero (matchingArc w x) (matchingArc v y) n m h f

/-- Any two chain maps homotopic to `positiveInv` have the exact same retained `110 → 101`
component, equal to `(positiveInvRetainedIso 2).hom`, which is a two-sided isomorphism in
`FoamCat` and nonzero over any nontrivial ring `R`. -/
theorem positiveInv_retained_entry_rigidity [Nontrivial R]
    (f g : (right (P := P) (k := k) true).complex ⟶ (left true).complex)
    (hf : Cx.Homotopic positiveInv f) (hg : Cx.Homotopic positiveInv g) :
    f.f (normalVertex false 2) (normalVertex true 2) =
      g.f (normalVertex false 2) (normalVertex true 2) ∧
    f.f (normalVertex false 2) (normalVertex true 2) ≫ (positiveInvRetainedIso 2).inv = 𝟙 _ ∧
    (positiveInvRetainedIso 2).inv ≫ f.f (normalVertex false 2) (normalVertex true 2) = 𝟙 _ ∧
    f.f (normalVertex false 2) (normalVertex true 2) ≠ 0 := by
  have hfeq := positiveInv_sweep_retained_entry f hf
  have hgeq := positiveInv_sweep_retained_entry g hg
  refine ⟨hfeq.trans hgeq.symm, ?_, ?_, ?_⟩
  · rw [hfeq]; exact (positiveInvRetainedIso 2).hom_inv_id
  · rw [hfeq]; exact (positiveInvRetainedIso 2).inv_hom_id
  · rw [hfeq, ← positiveInv_retained_iso_hom 2]; exact positiveInv_retained_ne_zero 2

/-- Symmetric version of `positiveInv_sweep_no_homotopic_filtered` when the homotopy is oriented
`Cx.Homotopic f positiveInv`. -/
theorem positiveInv_sweep_no_homotopic_filtered_symm [Nontrivial R]
    (f : (right (P := P) (k := k) true).complex ⟶ (left true).complex)
    (hf : Cx.Homotopic f positiveInv) :
    ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
      (positiveSweepExternalDegree true) f.f :=
  positiveInv_sweep_no_homotopic_filtered f hf.symm

/-- `positiveInv` is filtered in internal cohomological degree (bridging `R3Support` and
`R3SignedFiltration`). -/
theorem positiveInv_internal_filtered :
    SweepAround.Filtered
      (signedSweepInternalGrade (P := P) (k := k) false true true true)
      (signedSweepInternalGrade (P := P) (k := k) true true true true)
      (positiveInv (P := P) (k := k)).f :=
  (signedSweepFiltered_iff_internal true true true positiveInv).mpr positiveInv_signedSweepFiltered

/-- **Positive RIII Grading Dichotomy Theorem**: over any nontrivial ring `R`, the canonical
all-positive Gaussian map `positiveInv` simultaneously satisfies:
1. it IS filtered in MWW external homological degree `sweepExternalDegree`
   (`= -positiveSweepExternalDegree`),
2. it IS filtered in internal cohomological degree `signedSweepInternalGrade`,
3. it is NOT filtered in unnegated cohomological degree `positiveSweepExternalDegree`, and
4. NO map in its entire chain homotopy class is filtered in `positiveSweepExternalDegree`, because
   its `110 → 101` component is rigidly fixed to `(positiveInvRetainedIso 2).hom ≠ 0`. -/
theorem positiveInv_grading_dichotomy [Nontrivial R] :
    SweepAround.Filtered (sweepExternalDegree false true true true)
      (sweepExternalDegree true true true true) (positiveInv (P := P) (k := k)).f ∧
    SweepAround.Filtered
      (signedSweepInternalGrade (P := P) (k := k) false true true true)
      (signedSweepInternalGrade (P := P) (k := k) true true true true)
      (positiveInv (P := P) (k := k)).f ∧
    ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
      (positiveSweepExternalDegree true) (positiveInv (P := P) (k := k)).f ∧
    (∀ f : (right (P := P) (k := k) true).complex ⟶ (left true).complex,
      Cx.Homotopic positiveInv f →
        f.f (normalVertex false 2) (normalVertex true 2) = (positiveInvRetainedIso 2).hom ∧
        f.f (normalVertex false 2) (normalVertex true 2) ≠ 0 ∧
        ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
          (positiveSweepExternalDegree true) f.f) :=
  ⟨positiveInv_sweep_filtered, positiveInv_internal_filtered, positiveInv_sweep_not_filtered,
    fun f hf => ⟨positiveInv_sweep_retained_entry f hf,
      (positiveInv_retained_entry_rigidity f f hf hf).2.2.2,
      positiveInv_sweep_no_homotopic_filtered f hf⟩⟩

/-- Bundled Section 4 package unifying `R3NegativePivot`, `R3NegativeSupport`,
`R3SignedComparison`, and `R3HomotopyObstruction` over any nontrivial ring `R`. -/
structure R3NegativeComparisonObstructionPackage {R : Type} [CommRing R] [Nontrivial R]
    (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Adapted all-negative source pivot cancellation entry in `deloopedComplex false false`. -/
  negative_pivot_entry :
    (deloopedComplex (P := P) (k := k) false false).d
      negativeSweepSource (negativeFirstTarget false) = negativeSweepExpandedIso.hom
  /-- Homotopy equivalence `left false ≃ right false` with filtered inverse `negativeSweepInv`. -/
  negativeHEquiv : Cx.HEquiv (left (P := P) (k := k) false).complex (right false).complex
  /-- The inverse map of `negativeHEquiv` is `negativeSweepInv`. -/
  negative_hequiv_inv : negativeHEquiv.inv = negativeSweepInv
  negative_filtered :
    SweepAround.Filtered
      (sweepExternalDegree false false false false ∘
        (signedIndex (P := P) (k := k) false false false false).symm)
      (sweepExternalDegree true false false false ∘
        (signedIndex (P := P) (k := k) true false false false).symm)
      (negativeSweepInv (P := P) (k := k)).f
  negative_internal_filtered :
    SweepAround.Filtered
      (signedSweepInternalGrade (P := P) (k := k) false false false false)
      (signedSweepInternalGrade (P := P) (k := k) true false false false)
      (negativeSweepInv (P := P) (k := k)).f
  /-- General MWW Proposition 3.13 signed comparison for arbitrary internal crossing sign `r`. -/
  signed_comparison : ∀ (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex),
    Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f →
    Filtered (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f →
    sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false) →
    ∀ x y, sweepEqualGradeEntry true r F x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry false r G x y
  /-- Homotopy obstruction & grading dichotomy for `positiveInv`. -/
  negative_hom_zero : ∀ (a b : Arc P k (Fin 3)) (n m : ℤ), m < n →
    ∀ f : MatchingModel.obj P a n ⟶ MatchingModel.obj P b m, f = 0
  positive_obstruction : ∀ f : (right (P := P) (k := k) true).complex ⟶ (left true).complex,
    Cx.Homotopic positiveInv f →
      f.f (normalVertex false 2) (normalVertex true 2) = (positiveInvRetainedIso 2).hom ∧
      ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
        (positiveSweepExternalDegree true) f.f

/-- Canonical constructor for `R3NegativeComparisonObstructionPackage`. -/
def r3NegativeComparisonObstructionPackage {R : Type} [CommRing R] [Nontrivial R]
    (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    R3NegativeComparisonObstructionPackage P k where
  negative_pivot_entry := negativeSweepExpanded_entry (P := P) (k := k)
  negativeHEquiv := negativeSweepHEquiv (P := P) (k := k)
  negative_hequiv_inv := rfl
  negative_filtered := negativeSweepInv_signedSweepFiltered (P := P) (k := k)
  negative_internal_filtered := negativeSweepInv_internal_filtered (P := P) (k := k)
  signed_comparison := sweepEqualGradeEntry_eq_phase_smul (P := P) (k := k)
  negative_hom_zero := fun a b n m h f => negative_matching_hom_zero a b n m h f
  positive_obstruction := fun f hf =>
    ⟨positiveInv_sweep_retained_entry f hf, positiveInv_sweep_no_homotopic_filtered f hf⟩

end NegativeComparisonObstruction

/-!
### Section 5: Master Sweep-Around Signed R3 Coherence Assembly
-/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- **Master Theorem 1 (Signed RIII Support, Internal/External Filtration & Half-State Phase)**:
Unifying `R3Support`, `R3SignedSupport`, `R3EqualGrade`, `R3HalfStatePhase`, and
`R3SignedFiltration`: for every signed RIII chain map `F` and spectator half-state `rest`:
1. internal cohomological filtration, MWW external homological filtration, and the four-entry
   vanishing test are all equivalent,
2. the internal and external `gradePart` projections of `F` coincide entrywise,
3. exactly twelve resolution pairs contribute at equal external grade (`6 + 6` by internal
   smoothing, `2 + 8 + 2` by external turnback count), and
4. `sweepExternalPhase` is an involutive unit that factors through the spectator-padded
   half-state RII signs independently of endpoint ordering and agrees with the second external
   crossing sign on all twelve equal-grade pairs. -/
theorem sweepR3SignedCoherence_support_phase_master {n : ℕ}
    (p q r : Bool) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1)))
    (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
      (signedWord true r q p).complex) :
    (Filtered (signedSweepInternalGrade false p q r)
        (signedSweepInternalGrade true r q p) F.f ↔
      Filtered (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
        (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f) ∧
    (Filtered (signedSweepInternalGrade false p q r)
        (signedSweepInternalGrade true r q p) F.f ↔
      F.f (signedIndex false p q r ((false, false), true))
          (signedIndex true r q p ((false, false), true)) = 0 ∧
      F.f (signedIndex false p q r ((false, false), true))
          (signedIndex true r q p ((false, true), false)) = 0 ∧
      F.f (signedIndex false p q r ((false, true), true))
          (signedIndex true r q p ((false, true), true)) = 0 ∧
      F.f (signedIndex false p q r ((true, false), true))
          (signedIndex true r q p ((false, true), true)) = 0) ∧
    (gradePart (signedSweepInternalGrade false p q r)
        (signedSweepInternalGrade true r q p) F.f =
      gradePart (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
        (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f) ∧
    Fintype.card {x : SweepResolution × SweepResolution // sweepEqualGradePair x.1 x.2} = 12 ∧
    (∀ x y : SweepResolution,
      sweepExternalPhase (R := R) x y =
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
          riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder)) ∧
      (sweepEqualGradePair x y →
        sweepExternalPhase (R := R) x y = riiSign (R := R) (x.1.2.toNat + y.2.toNat))) :=
  ⟨signedSweepFiltered_iff_internal p q r F,
   signedSweepInternalFiltered_iff_four_entries p q r F,
   signedSweep_gradePart_internal_eq_external p q r F,
   sweepEqualGradePair_card,
   fun x y => ⟨sweepExternalPhase_eq_halfSign x y rest sourceOrder targetOrder,
     fun hp => sweepExternalPhase_eq_second_active hp⟩⟩

/-- **Master Theorem 2 (Coloured Coefficients, Matching Units & Transported Differential)**:
Unifying `R3CoefficientData`, `R3CoefficientCoordinates`, `R3CoefficientMatching`,
`R3CoefficientUnits`, and `R3TransportedDifferential`:
1. `pigmentHom P` maps the Gaussian phase to `sweepExternalPhase`,
2. the delooping cup/cap factors satisfy trace normalization `= 1` and self-pairing `= 0`,
3. every `matchingDifferential` entry equals `differentialValue` and
   `pigmentHom P (differential ...) * (quantumUnit P) ^ (...)`,
4. `differential`, `differentialValue`, and `matchingDifferential` all satisfy exact `d² = 0`
   across the nine resolved states, and
5. every signed RIII chain map `F` has boundary-independent scalar value at
   `(parallelResolvedState, parallelResolvedState)` and admits the undotted `matchingEntry_weight`
   factorization on every filtered degree-zero position. -/
theorem sweepR3SignedCoherence_coefficients_differential_master (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) :
    (∀ x y : State,
      pigmentHom P (phase x y) = sweepExternalPhase (R := R) x.resolution y.resolution) ∧
    (∑ t : Bool, circleFactor P t false * circleFactor P t true = 1 ∧
      ∑ t : Bool, circleFactor P t true * circleFactor P t true = 0) ∧
    (∀ w p q r' (i j : ResolvedState) b,
      (matchingDifferential (P := P) (k := k) w p q r' i j).val (bit b) (bit b) =
        pigmentHom P (differential w ((p, q), r') i.val j.val b) *
          (quantumUnit P : R) ^ (Int.toNat (1 + j.val.shift.degree - i.val.shift.degree))) ∧
    (∀ w p q r' (i j : ResolvedState) b,
      ∑ z : ResolvedState,
        differentialValue P w ((p, q), r') i.val z.val b *
          differentialValue P w ((p, q), r') z.val j.val b = 0 ∧
      ∑ z : ResolvedState,
        (matchingDifferential (P := P) (k := k) w p q r' i z).val (bit b) (bit b) *
          (matchingDifferential (P := P) (k := k) w p q r' z j).val (bit b) (bit b) = 0) ∧
    (∀ b : SweepResolution,
      (matchingEntry s r F parallelResolvedState parallelResolvedState).val (bit b) (bit b) =
        (matchingEntry s r F parallelResolvedState parallelResolvedState).val
          (bit parallel.resolution) (bit parallel.resolution)) ∧
    (∀ (i j : ResolvedState),
      SweepCoefficients.degree ((s, s), r) i.val.resolution =
        SweepCoefficients.degree ((r, s), s) j.val.resolution →
      external false ((s, s), r) i.val.resolution ≤
        external true ((r, s), s) j.val.resolution →
      ∃ a : k, ∀ b : SweepResolution,
        (matchingEntry s r F i j).val (bit b) (bit b) =
          if j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
          then algebraMap k R a *
            (pigmentHom P (SweepCoefficients.weight ⟨!s, i.val, j.val, none⟩ b) *
              (quantumUnit P : R) ^ (3 - (cycles i.val j.val).length))
          else 0) :=
  ⟨pigmentHom_phase P,
   ⟨circleFactor_sum_pairing P, (circleFactor_same_sq_sums P).1⟩,
   matchingDifferential_eq_coefficient (P := P) (k := k),
   fun w p q r' i j b =>
     ⟨differentialValue_sq_zero (P := P) w p q r' i j b,
      matchingDifferential_sq_zero_diag (P := P) (k := k) w p q r' i j b⟩,
   matchingEntry_parallel_eq_of_any_boundary s r F,
   matchingEntry_weight s r F⟩

/-- **Master Theorem 3 (All Four Crossing-Sign Triples, Canonical Signed Comparisons & Positive
Grading Dichotomy)**:
Unifying `R3Support`, `R3MixedSupport`, `R3NegativePivot`, `R3NegativeSupport`,
`R3SignedComparison`, `R3HalfStatePhase`, and `R3HomotopyObstruction` over any nontrivial ring `R`:
1. All four signed RIII passages `(+,+,+)`, `(+,+,-)`, `(-,-,+)`, `(-,-,-)` admit externally and
   internally filtered representatives (`positiveInv`, `mixedSweepRepresentative true F₀`,
   `mixedSweepRepresentative false G₀`, and `negativeSweepInv`), with `negativeSweepInv` realized
   as the filtered inverse of `negativeSweepHEquiv`.
2. For `r = true` (`positiveInv` vs `mixedSweepRepresentative false G₀`) and `r = false`
   (`mixedSweepRepresentative true F₀` vs `negativeSweepInv`), agreement on the all-parallel
   resolution forces all equal-grade components to agree up to the spectator-padded half-state RII
   sign product.
3. Simultaneously, NO map homotopic to `positiveInv` is filtered in unnegated cohomological degree
   `positiveSweepExternalDegree`, because the retained `110 → 101` component is rigidly fixed to
   `(positiveInvRetainedIso 2).hom ≠ 0`. -/
theorem sweepR3SignedCoherence_four_signs_and_obstruction_master [Nontrivial R] {n : ℕ}
    (rest : Fin n → Bool) (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1)))
    (F₀ : (signedWord (P := P) (k := k) false true true false).complex ⟶
      (signedWord true false true true).complex)
    (G₀ : (signedWord (P := P) (k := k) false false false true).complex ⟶
      (signedWord true true false false).complex) :
    (SweepAround.Filtered
        (sweepExternalDegree false true true true ∘
          (signedIndex (P := P) (k := k) false true true true).symm)
        (sweepExternalDegree true true true true ∘
          (signedIndex (P := P) (k := k) true true true true).symm)
        (positiveInv (P := P) (k := k)).f ∧
      SweepAround.Filtered
        (sweepExternalDegree false true true false ∘
          (signedIndex (P := P) (k := k) false true true false).symm)
        (sweepExternalDegree true false true true ∘
          (signedIndex (P := P) (k := k) true false true true).symm)
        (mixedSweepRepresentative true F₀).f ∧
      SweepAround.Filtered
        (sweepExternalDegree false false false true ∘
          (signedIndex (P := P) (k := k) false false false true).symm)
        (sweepExternalDegree true true false false ∘
          (signedIndex (P := P) (k := k) true true false false).symm)
        (mixedSweepRepresentative false G₀).f ∧
      SweepAround.Filtered
        (sweepExternalDegree false false false false ∘
          (signedIndex (P := P) (k := k) false false false false).symm)
        (sweepExternalDegree true false false false ∘
          (signedIndex (P := P) (k := k) true false false false).symm)
        (negativeSweepInv (P := P) (k := k)).f) ∧
    (sweepResolutionEntry true true (positiveInv (P := P) (k := k))
          ((false, false), false) ((false, false), false) =
        sweepResolutionEntry false true (mixedSweepRepresentative false G₀)
          ((false, false), false) ((false, false), false) →
      ∀ x y, sweepEqualGradeEntry true true (positiveInv (P := P) (k := k)) x y =
        (riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
          riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))) •
        sweepEqualGradeEntry false true (mixedSweepRepresentative false G₀) x y) ∧
    (sweepResolutionEntry true false (mixedSweepRepresentative true F₀)
          ((false, false), false) ((false, false), false) =
        sweepResolutionEntry false false (negativeSweepInv (P := P) (k := k))
          ((false, false), false) ((false, false), false) →
      ∀ x y, sweepEqualGradeEntry true false (mixedSweepRepresentative true F₀) x y =
        (riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
          riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder))) •
        sweepEqualGradeEntry false false (negativeSweepInv (P := P) (k := k)) x y) ∧
    (∀ f : (right (P := P) (k := k) true).complex ⟶ (left true).complex,
      Cx.Homotopic positiveInv f →
        f.f (normalVertex false 2) (normalVertex true 2) = (positiveInvRetainedIso 2).hom ∧
        f.f (normalVertex false 2) (normalVertex true 2) ≠ 0 ∧
        ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
          (positiveSweepExternalDegree true) f.f) := by
  refine ⟨⟨positiveInv_signedSweepFiltered, mixedSweepRepresentative_filtered true F₀,
    mixedSweepRepresentative_filtered false G₀, negativeSweepInv_signedSweepFiltered⟩, ?_, ?_,
    fun f hf => ⟨positiveInv_sweep_retained_entry f hf,
      (positiveInv_retained_entry_rigidity f f hf hf).2.2.2,
      positiveInv_sweep_no_homotopic_filtered f hf⟩⟩
  · intro hpar x y
    rw [← sweepExternalPhase_eq_halfSign (R := R) x y rest sourceOrder targetOrder]
    exact sweepEqualGradeEntry_positive_vs_mixed G₀ hpar x y
  · intro hpar x y
    rw [← sweepExternalPhase_eq_halfSign (R := R) x y rest sourceOrder targetOrder]
    exact sweepEqualGradeEntry_mixed_vs_negative F₀ hpar x y

/-- Top-level master certificate structure assembling all four pillars of the sweep-around signed
Reidemeister III coherence formalization across all fifteen leaf modules. -/
structure SweepR3SignedCoherenceCertificate {R : Type} [CommRing R] [Nontrivial R]
    (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (n : ℕ) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) where
  /-- Pillar 1: R3 support, signed four-entry support, equal-grade pairs, and half-state phase. -/
  supportPhase : R3SupportPhasePackage P k n rest sourceOrder targetOrder
  /-- Pillar 2: Coloured coefficient data, coordinates, matching cylinders, and quantum units. -/
  coeffUnits : R3CoefficientMatchingUnitsPackage P k
  /-- Pillar 3: Transported matching differential, internal/external filtration, and mixed
  representatives. -/
  diffFiltrationMixed : R3TransportedFiltrationMixedPackage P k
  /-- Pillar 4: Adapted negative pivot, negative support, signed comparison, and homotopy
  obstruction. -/
  negComparisonObstruction : R3NegativeComparisonObstructionPackage P k

/-- Canonical constructor for `SweepR3SignedCoherenceCertificate`. -/
def sweepR3SignedCoherenceCertificate {R : Type} [CommRing R] [Nontrivial R]
    (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {n : ℕ} (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) :
    SweepR3SignedCoherenceCertificate P k n rest sourceOrder targetOrder where
  supportPhase := r3SupportPhasePackage P k rest sourceOrder targetOrder
  coeffUnits := r3CoefficientMatchingUnitsPackage P k
  diffFiltrationMixed := r3TransportedFiltrationMixedPackage P k
  negComparisonObstruction := r3NegativeComparisonObstructionPackage P k

/-- **Top-Level Unifying Master Theorem (`sweepR3SignedCoherence_full_assembly`)**:
Every `SweepR3SignedCoherenceCertificate` simultaneously delivers:
1. the exact twelve-pair equal-grade reduction and spectator-invariant half-state phase
   factorization (`R3EqualGrade`, `R3HalfStatePhase`),
2. `pigmentMap` phase compatibility, quantum-unit scaling `2 * qUnit = P.r false`, and
   delooping cup/cap trace normalization (`R3CoefficientData`, `R3CoefficientCoordinates`,
   `R3CoefficientMatching`, `R3CoefficientUnits`),
3. transported matching differential representation and `d² = 0` on `differentialValue`
   (`R3TransportedDifferential`),
4. internal/external filtration equivalence and canonically filtered mixed-sign representatives
   (`R3SignedSupport`, `R3SignedFiltration`, `R3MixedSupport`),
5. the adapted negative-pivot homotopy equivalence with filtered inverse `negativeSweepInv`
   (`R3NegativePivot`, `R3NegativeSupport`),
6. MWW Proposition 3.13 signed equal-grade comparison for every internal crossing sign `r`
   (`R3SignedComparison`), and
7. the positive RIII grading dichotomy and homotopy obstruction on `positiveSweepExternalDegree`
   (`R3Support`, `R3HomotopyObstruction`). -/
theorem sweepR3SignedCoherence_full_assembly [Nontrivial R] {n : ℕ}
    {rest : Fin n → Bool} {sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))}
    (cert : SweepR3SignedCoherenceCertificate P k n rest sourceOrder targetOrder) :
    Fintype.card {x : SweepResolution × SweepResolution // sweepEqualGradePair x.1 x.2} = 12 ∧
    (∀ x y : State,
      cert.coeffUnits.pigmentMap (phase x y) =
        riiSign (R := R) (halfTurnbackCount (Fin.snoc rest x.resolution.1.1 ∘ sourceOrder)) *
          riiSign (R := R) (halfTurnbackCount (Fin.snoc rest y.resolution.1.2 ∘ targetOrder))) ∧
    (2 * (cert.coeffUnits.qUnit : R) = (P.r false : R) ∧
      ∑ t : Bool, circleFactor P t false * circleFactor P t true = 1) ∧
    (∀ w p q r (i j : ResolvedState) b,
      (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
        pigmentHom P (differential w ((p, q), r) i.val j.val b) *
          (quantumUnit P : R) ^ (Int.toNat (1 + j.val.shift.degree - i.val.shift.degree)) ∧
      ∑ z : ResolvedState,
        differentialValue P w ((p, q), r) i.val z.val b *
          differentialValue P w ((p, q), r) z.val j.val b = 0) ∧
    (∀ (p q r : Bool)
      (F : (signedWord (P := P) (k := k) false p q r).complex ⟶
        (signedWord true r q p).complex),
      Filtered (signedSweepInternalGrade false p q r)
        (signedSweepInternalGrade true r q p) F.f ↔
      Filtered (sweepExternalDegree false p q r ∘ (signedIndex false p q r).symm)
        (sweepExternalDegree true r q p ∘ (signedIndex true r q p).symm) F.f) ∧
    (cert.negComparisonObstruction.negativeHEquiv.inv = negativeSweepInv ∧
      SweepAround.Filtered
        (sweepExternalDegree false false false false ∘
          (signedIndex (P := P) (k := k) false false false false).symm)
        (sweepExternalDegree true false false false ∘
          (signedIndex (P := P) (k := k) true false false false).symm)
        (negativeSweepInv (P := P) (k := k)).f) ∧
    (∀ (r : Bool)
      (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
        (signedWord true r true true).complex)
      (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
        (signedWord true r false false).complex),
      Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
        (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f →
      Filtered (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
        (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f →
      sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
        sweepResolutionEntry false r G ((false, false), false) ((false, false), false) →
      ∀ x y, sweepEqualGradeEntry true r F x y =
        sweepExternalPhase (R := R) x y • sweepEqualGradeEntry false r G x y) ∧
    (∀ f : (right (P := P) (k := k) true).complex ⟶ (left true).complex,
      Cx.Homotopic positiveInv f →
        f.f (normalVertex false 2) (normalVertex true 2) = (positiveInvRetainedIso 2).hom ∧
        ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
          (positiveSweepExternalDegree true) f.f) :=
  ⟨cert.supportPhase.equalGrade_card,
   fun x y => (cert.coeffUnits.phase_bridge x y).trans
     (cert.supportPhase.phase_halfSign x.resolution y.resolution),
   ⟨cert.coeffUnits.unit_scale, cert.coeffUnits.cup_cap_trace⟩,
   fun w p q r i j b =>
     ⟨cert.diffFiltrationMixed.diff_coeff w p q r i j b,
      cert.diffFiltrationMixed.diff_sq_zero w p q r i j b⟩,
   cert.diffFiltrationMixed.filtered_iff_internal,
   ⟨cert.negComparisonObstruction.negative_hequiv_inv,
    cert.negComparisonObstruction.negative_filtered⟩,
   cert.negComparisonObstruction.signed_comparison,
   cert.negComparisonObstruction.positive_obstruction⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.SweepAround.SweepR3SignedCoherenceAssembly

/-
Paper X, Section 11: the relative page estimate as named propositions on the page data.
-/
module

public import ExoticS4.Paper.Page
public import ExoticS4.Paper.PageEstimate.SupportDerivation

/-!
# The inputs of the relative page estimate, by name

`Paper/Page.lean` proves Theorem X:11.1 and its localized form from the fields of a
`PageEstimateData`. This file names the three statements in that chain as propositions on
the data, and proves each from the previous one with the single field it needs. The data
`DetectionConstruction.estimates` of `Paper/Detection.lean` is a `PageEstimateData`, so these
are the statements about it on which `exists_detectionSetup` depends.

* `PageEstimateData.TestBound`: every module of (11.3) has relative bound zero
  (X 6833–6839, the conclusion of Sections 11.2–11.6). This is where Propositions X:7.2 and
  X:7.3 enter: `testBound` derives it from the field `pageTests`, whose `geometry` is the
  `PageCalculation.IntersectionSupport` of the bounded-above tests (fields `bounded`,
  `small`, `large`; X 6877–6885, 7469–7586).
* `PageEstimateData.BoundZero`: **Theorem X:11.1** (X 6741–6752). `boundZero_of_testBound` is
  Lemma X:11.2 and uses the cell resolutions `resK` and `resCone` only.
* `PageEstimateData.LocalizedBoundZero`: the estimate after first-jet inversion
  (X 7624–7632, 7962–7964). `localizedBoundZero_of_boundZero` uses `markedLocalization`
  only.

No field of `PageEstimateData` is constructed here. The hypotheses that remain are exactly
`pageTests.geometry`, `resK`, `resCone` and `markedLocalization`.

`testBound_of_supportInputs` replaces `pageTests.geometry` by the statements of Sections
11.2–11.6 named in `PageEstimate/SupportDerivation.lean` (`PageCalculation.SupportInputs`),
among them `DGCat.ExactStacking` for the category of the four-holed page: this is where the
page estimate uses `Heart/Statement.lean`. It is stated for a source `R3o` that is nonpositive
on chains. For a source with cohomology in `h ≤ 0` the same inputs are needed over the
nonpositive model (`PageTestModel.relative_bound_of_hom_upper`).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

namespace PageEstimateData

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (D : PageEstimateData M)

/-- The conclusion of Sections 11.2–11.6 of X: every reflected, source-localized Hom of
(11.3) has relative bound zero (X 6833–6839, 7582–7586). -/
def TestBound : Prop := ∀ l, (D.pageGeometry.test l).HasRelativeBound 0

/-- **Theorem X:11.1** as a proposition (X 6741–6752): "Over `R'_o`, both `K_O(e)_o` and the
cofiber of the map `R'_o → K_O(e)_o` sending the unit to the ordinary empty filling have bound
zero." -/
def BoundZero : Prop :=
  (D.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
    (DGCat.LeftModule.cone ((D.omit3o.restrictLeft S.Kmod).ofElement D.pt3o D.kO3 D.kO3_closed
      D.kO3_deg)).HasRelativeBound 0

/-- The page estimate at the final localization (X 7624–7632, 7962–7964). -/
def LocalizedBoundZero : Prop :=
  (D.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
    (DGCat.LeftModule.cone ((D.omit3f.restrictLeft M.Kf).ofElement (D.lower.obj D.ptF)
      (M.Kf.elemAt D.lower_pt M.kOf) (M.Kf.elemAt_closed D.lower_pt M.kOf_closed)
      (M.Kf.elemAt_deg D.lower_pt M.kOf_deg))).HasRelativeBound 0

/-- Sections 11.2–11.6, from the intersection induction on the support of the truncated
tests (`pageTests`). -/
theorem testBound : D.TestBound := D.pageTests.relative_bound

/-- Sections 11.2–11.6 of X from their named inputs: the upper bound of Lemma X:11.3(2), the
shifted cones of the passes with Lemma X:11.3(1), and the crossing stacks with Propositions
X:7.2 and X:7.3 (`DGCat.ExactStacking`), on every bounded-above truncation of every right
test module. -/
theorem testBound_of_supportInputs (hR : D.R3o.NonpositiveHomological)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.SupportInputs D.pageGeometry (T.upperTruncation hR n)) : D.TestBound :=
  (PageCalculation.PageTestModel.ofSupportInputs hR inputs).relative_bound

/-- Sections 11.2–11.6 of X from their named inputs over a cohomologically nonpositive
source `R3o` (`∀ a b, (R3o.Hom a b).CohHLE 0`, X l.6877–6885), passing automatically to
`R3o.nonpositiveModel`. -/
theorem testBound_of_homUpperSupportInputs (hR : ∀ a b, (D.R3o.Hom a b).CohHLE 0)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.SupportInputs D.pageGeometry.restrictNonpositive
        ((D.R3o.nonpositiveModelIncl.restrictRight T).upperTruncation
          D.R3o.nonpositiveModel_nonpositive n)) : D.TestBound :=
  (PageCalculation.PageTestModel.ofHomUpperSupportInputs hR inputs).relative_bound

/-- **Lemma X:11.2** (X 6840–6870): "If every module in (11.3) has bound zero, then Theorem
11.1 holds." Uses the two cell resolutions only. -/
theorem boundZero_of_testBound (h : D.TestBound) : D.BoundZero :=
  ⟨D.resK.hasRelativeBound h, D.resCone.hasRelativeBound h⟩

/-- **Theorem X:11.1** for the page data. -/
theorem boundZero : D.BoundZero := D.boundZero_of_testBound D.testBound

/-- **Theorem X:11.1** from the inputs of Sections 11.2–11.6 and the two cell resolutions. -/
theorem boundZero_of_supportInputs (hR : D.R3o.NonpositiveHomological)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.SupportInputs D.pageGeometry (T.upperTruncation hR n)) : D.BoundZero :=
  D.boundZero_of_testBound (D.testBound_of_supportInputs hR inputs)

/-- **Theorem X:11.1** from cohomological nonpositivity of `R3o`, the named inputs of
Sections 11.2–11.6 over `R3o.nonpositiveModel`, and the two cell resolutions. -/
theorem boundZero_of_homUpperSupportInputs (hR : ∀ a b, (D.R3o.Hom a b).CohHLE 0)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.SupportInputs D.pageGeometry.restrictNonpositive
        ((D.R3o.nonpositiveModelIncl.restrictRight T).upperTruncation
          D.R3o.nonpositiveModel_nonpositive n)) : D.BoundZero :=
  D.boundZero_of_testBound (D.testBound_of_homUpperSupportInputs hR inputs)

/-- The estimate passes across first-jet inversion (X 7687–7689): "Its estimate extends across
first-jet inversion by restricting the localized test module to the ordinary algebra before
tensoring." Uses the marked localization only. -/
theorem localizedBoundZero_of_boundZero (h : D.BoundZero) : D.LocalizedBoundZero :=
  ⟨fun T hT => GComplex.CohGE.of_quasiIsomorphic (D.markedLocalization.test T)
      (h.1 (D.loc3.restrictRight T) (fun _ => hT _)),
    fun T hT => GComplex.CohGE.of_quasiIsomorphic
      (DGCat.DGFunctor.MarkedInduction.testConeAt D.loc3_pt _ D.markedLocalization T)
      (h.2 (D.loc3.restrictRight T) (fun _ => hT _))⟩

/-- The localized page estimate for the page data. -/
theorem localizedBoundZero : D.LocalizedBoundZero :=
  D.localizedBoundZero_of_boundZero D.boundZero

end PageEstimateData

end ExoticS4

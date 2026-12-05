/-
The conditional page estimates assembled from the explicit test construction interface.
-/
module

public import ExoticS4.Paper.PageEstimate.Interfaces

/-! # Theorem 11.1 and first-jet transfer from page-test models

These proofs use the counit-resolution and localization comparisons of `PageEstimate`,
and the smaller geometric support interface `PageTestModel`. They do not invoke
`PageEstimate.two_intersection` or `PageEstimate.crossing_stacks`. Constructing the
geometric model, its lifts and its framed movies is still required.
-/

@[expose] public section

namespace ExoticS4.PageCalculation

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

/-- **Theorem 11.1**, X l.6741–6752 and 7582–7596, from the counit bar and
the explicit graded-support/truncation model for the page tests. -/
theorem page_estimate (P : PageEstimate M) (C : PageTestModel P.test) :
    (P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3
        P.kO3_closed P.kO3_deg)).HasRelativeBound 0 :=
  P.lemma_11_2 C.relative_bound

/-- The same two estimates after first-jet inversion, X l.7962–7964. Both
module and vacuum-cofiber comparisons are needed; the latter encodes compatibility
with the localized empty filling. -/
theorem localized_page_estimate (P : PageEstimate M) (C : PageTestModel P.test) :
    (P.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.omit3f.restrictLeft M.Kf).ofElement (P.lower.obj P.ptF)
        (M.Kf.elemAt P.lower_pt M.kOf) (M.Kf.elemAt_closed P.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.lower_pt M.kOf_deg))).HasRelativeBound 0 :=
  ⟨transfer_relative_bound P.loc3 _ _ 0 P.first_jet (page_estimate P C).1,
    transfer_relative_bound P.loc3 _ _ 0 P.first_jet_cone (page_estimate P C).2⟩

end ExoticS4.PageCalculation

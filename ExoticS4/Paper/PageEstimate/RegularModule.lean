/-
Theorem 11.1 of paper X tested on the regular module of `R'_o`.
-/
module

public import ExoticS4.Paper.Page
public import ExoticS4.Lib.Homological.DGCat.RegularModule

/-! # Theorem 11.1 on the regular module

Theorem X:11.1 (X l.6741–6752) is stated for "any right `R'_o`-module" `N` (X l.6753–6757) and
does not mention the bars. `PageEstimate.RegularFreeness` is its content for `N = R'_o`:

> (∗) the degree-zero part `H_δ^0 (R'_o)` of the vacuum algebra of `Y' = Y ∖ seam 3` acts
> freely on the class of the empty filling of `O`.

`PageEstimate.regularFreeness` derives (∗) from `thm_11_1` and the hypothesis that the regular
right module has no cohomology in negative `δ`. The paper does not state that hypothesis for the
sewn algebra `R'_o = (R^{b3})_o` (X l.6787); it tests the regular module of the smaller algebra
`F'` in this way at X l.8139–8145.

`PageEstimate.kills_empty` is the form in which (∗) can be tested on `O` alone: a cocycle `τ`
of `R'_o` of bidegree `(0, 0)` (for instance the image of a function in the classical page
algebra of a seam, Theorem X:8.5(2)) which annihilates the class of the empty filling is zero
in `H (R'_o)`. For seam 5 and `f = tr² ρ([u³, p]) - 4` see
`ExoticS4/Spikes/SeamFiveTrace.lean` and ledger row PI-fable-x111.

For a `τ` that is invertible on cohomology the test needs no estimate at all:
`emptyFilling_primitive_of_unit` shows that `τ • k_O` is a coboundary only if `k_O` is. Since
`tr² ρ([u³, p]) - 4` is nonzero at every point over the pin (`seamFiveDefect_pin`), the question
"is the pair of tori `S¹_C × [u³, p]` equal to `4` times the empty filling of `O`" is, after
the ordinary localization, the question "does the empty filling of `O` vanish there".
`unit_act_emptyFilling_ne_zero` is the resulting commitment of Theorem X:11.1.

`emptyFilling_ne_zero_of_test` shows that the nonvanishing of the empty filling does not
depend on the hypothesis `hreg` on the regular module: one nonnegative test module with a
nonzero class of `H_δ^0` suffices. See `blueprint/spikes/X-empty-filling-of-O.md` for why the
regular-module case of the theorem is the formal one, and for what the test of (∗) by
`[u³, p]` can and cannot decide.

**The absolute form of Lemma X:11.2.** `CellResolution.cohGE_obj` evaluates a cell resolution
at one object by testing it on the regular right module: if the test modules have no
cohomology in negative `δ` at `a`, neither has the resolved module. Applied to the cofibre,
`regularFreeness_of_cells` gives (∗) from the absolute bound `δ ≥ 0` on the Homs (11.3) at
the base object. Neither `hreg` nor the relative estimate of Sections 11.2 to 11.6
(`test_hasRelativeBound`) is used. `cohGE_of_cells` is the same for `K_O(e)_o` itself.

Nothing here asserts (∗) outright: `PageEstimate M` is a hypothesis.
-/

@[expose] public section

namespace ExoticS4

/-- **Lemma X:11.2, absolute form** (X l.6842–6851, 6866–6868). A module resolved by cells that
are retracts of nonnegatively shifted test modules has no cohomology in negative `δ` at an
object `a` as soon as the test modules have none there. The filtration is tested on the
regular right module `Hom(-, a)`, where the derived tensor is evaluation at `a`; no bound on
that module is needed. -/
theorem CellResolution.cohGE_obj {k : Type} [Field k] {C : DGCat k} {ι : Type}
    {test : ι → C.LeftModule} {V : C.LeftModule} (R : CellResolution test V) (a : C.Obj)
    (h : ∀ l, ((test l).obj a).CohGE 0) : (V.obj a).CohGE 0 :=
  GComplex.CohGE.of_surjective (DGCat.coyonedaAug V a) (DGCat.coyonedaAug_quasiIso V a).2
    (R.cohGE_tensor (C.coyoneda a) fun l =>
      GComplex.CohGE.of_injective (DGCat.coyonedaAug (test l) a)
        (DGCat.coyonedaAug_quasiIso _ a).1 (h l))

end ExoticS4

namespace ExoticS4.PageEstimate

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M)

/-- The action of `R'_o` on the empty filling of `O`, `r ↦ r • k_O`: the component at the base
object of the map `R'_o → K_O(e)_o` of Theorem X:11.1 (X l.6744–6746). -/
abbrev emptyAction : GComplex.Hom (P.R3o.Hom P.pt3o P.pt3o)
    ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o) :=
  (P.omit3o.restrictLeft S.Kmod).ofElementApp P.pt3o P.kO3 P.kO3_closed P.kO3_deg P.pt3o

/-- **(∗), Theorem X:11.1 for the regular module** (X l.6741–6757 with `N = R'_o`): the
degree-zero cohomology of `R'_o` acts freely on the class of the empty filling of `O`. -/
def RegularFreeness : Prop :=
  ∀ ξ ∈ (P.R3o.Hom P.pt3o P.pt3o).Hδ 0, P.emptyAction.mapH ξ = 0 → ξ = 0

/-- Theorem X:11.1 implies (∗) when the regular right module of `R'_o` is supported in
`δ ≥ 0`. -/
theorem regularFreeness (hreg : (P.R3o.coyoneda P.pt3o).CohGE 0) : P.RegularFreeness :=
  fun ξ hξ h0 => (P.omit3o.restrictLeft S.Kmod).regular_injective_of_cofiber_bound P.pt3o
    P.kO3 P.kO3_closed P.kO3_deg P.thm_11_1.2 hreg ξ hξ h0

/-- **(∗) from the absolute bound on the cells** (X l.6852–6868; note
`blueprint/spikes/X-empty-filling-of-O.md`, Section 2). If the Homs (11.3) have no cohomology
in negative `δ` at the base object, the cofibre of `R'_o → K_O(e)_o` has none there, and the
exact triangle gives the injection of `H_δ^0 (R'_o)`. The hypothesis is the absolute lower
bound of Section 7, not the relative estimate. -/
theorem regularFreeness_of_cells (h : ∀ l, ((P.test l).obj P.pt3o).CohGE 0) :
    P.RegularFreeness :=
  fun ξ hξ h0 => GComplex.injective_of_cone_cohGE P.emptyAction
    (P.resCone.cohGE_obj P.pt3o h) ξ hξ h0

/-- The same for the cap itself: `K_O(e)_o` has no cohomology in negative `δ` at the base
object when the Homs (11.3) have none. -/
theorem cohGE_of_cells (h : ∀ l, ((P.test l).obj P.pt3o).CohGE 0) :
    ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).CohGE 0 :=
  P.resK.cohGE_obj P.pt3o h

/-- **The empty filling of `O` is nonzero by the absolute bound alone.** If the Homs (11.3)
have no cohomology in negative `δ` at the base object and the unit of `R'_o` is not a
coboundary, then `k_O` is not a coboundary in `K_O(e)_o`. -/
theorem emptyFilling_ne_zero_of_cells (h : ∀ l, ((P.test l).obj P.pt3o).CohGE 0)
    (hne : ¬ ∃ w, (P.R3o.Hom P.pt3o P.pt3o).d w = P.R3o.id P.pt3o) :
    ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 := by
  intro hk
  obtain ⟨w, hw⟩ := hk
  refine hne ((GComplex.cls_eq_zero_iff_exists _ _ (P.R3o.id_closed P.pt3o)).mp
    (P.regularFreeness_of_cells h _ (GComplex.Hdeg_le_Hδ _ (add_zero 0)
      (GComplex.cls_mem_Hdeg _ (P.R3o.id_closed P.pt3o) (P.R3o.id_deg P.pt3o))) ?_))
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  exact ⟨w, hw.trans ((P.omit3o.restrictLeft S.Kmod).id_actL P.pt3o P.kO3).symm⟩

/-- **The test of (∗) by one element.** Let `τ` be a cocycle of `R'_o` of bidegree `(0, 0)` at
the base object, for instance the image of a function in the classical page algebra of a seam
(Theorem X:8.5(2)). If `τ • k_O` is a coboundary in `K_O(e)_o`, then (∗) forces `τ` to be a
coboundary. Contrapositive: a class that is nonzero in `H (R'_o)` and kills the empty filling
refutes (∗). -/
theorem kills_empty (hfree : P.RegularFreeness) (τ : (P.R3o.Hom P.pt3o P.pt3o).V)
    (hτ : (P.R3o.Hom P.pt3o P.pt3o).d τ = 0) (hdeg : τ ∈ (P.R3o.Hom P.pt3o P.pt3o).deg 0 0)
    (hkill : ∃ v, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d v =
      (P.omit3o.restrictLeft S.Kmod).actL P.pt3o P.pt3o τ P.kO3) :
    ∃ w, (P.R3o.Hom P.pt3o P.pt3o).d w = τ := by
  rw [← GComplex.cls_eq_zero_iff_exists _ _ hτ]
  refine hfree _ (GComplex.Hdeg_le_Hδ _ (add_zero 0) (GComplex.cls_mem_Hdeg _ hτ hdeg)) ?_
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  exact hkill

/-- The same test with Theorem X:11.1 as the hypothesis: under `PageEstimate M`, if the regular
right module of `R'_o` is supported in `δ ≥ 0`, every cocycle of bidegree `(0, 0)` that kills
the empty filling of `O` on cohomology is a coboundary. -/
theorem kills_empty_of_thm_11_1 (hreg : (P.R3o.coyoneda P.pt3o).CohGE 0)
    (τ : (P.R3o.Hom P.pt3o P.pt3o).V)
    (hτ : (P.R3o.Hom P.pt3o P.pt3o).d τ = 0) (hdeg : τ ∈ (P.R3o.Hom P.pt3o P.pt3o).deg 0 0)
    (hkill : ∃ v, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d v =
      (P.omit3o.restrictLeft S.Kmod).actL P.pt3o P.pt3o τ P.kO3) :
    ∃ w, (P.R3o.Hom P.pt3o P.pt3o).d w = τ :=
  P.kills_empty (P.regularFreeness hreg) τ hτ hdeg hkill

/-- **A unit of `R'_o` cannot kill the empty filling unless the empty filling vanishes.** Let
`τ` be invertible on cohomology with inverse `σ` (for instance the image of a function in the
classical algebra of a seam that is nonzero at every point over the pin, hence a unit after
the ordinary localization, X l.6043–6045). If `τ • k_O` is a coboundary then `k_O` is a
coboundary. Neither Theorem X:11.1 nor any bound is used. -/
theorem emptyFilling_primitive_of_unit (τ σ : (P.R3o.Hom P.pt3o P.pt3o).V)
    (hσ : (P.R3o.Hom P.pt3o P.pt3o).d σ = 0) (hσdeg : σ ∈ (P.R3o.Hom P.pt3o P.pt3o).deg 0 0)
    (hinv : ∃ z, (P.R3o.Hom P.pt3o P.pt3o).d z =
      P.R3o.compL P.pt3o P.pt3o P.pt3o σ τ - P.R3o.id P.pt3o)
    (hkill : ∃ v, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d v =
      (P.omit3o.restrictLeft S.Kmod).actL P.pt3o P.pt3o τ P.kO3) :
    ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 :=
  (P.omit3o.restrictLeft S.Kmod).exists_primitive_of_unit_act P.pt3o P.kO3 P.kO3_closed τ σ
    hσ hσdeg hinv hkill

/-- Under (∗) the empty filling of `O` is not a coboundary as soon as the unit of `R'_o` is
not: the injection of X l.6753–6757 sends `1` to the empty filling. -/
theorem emptyFilling_ne_zero (hfree : P.RegularFreeness)
    (hne : ¬ ∃ w, (P.R3o.Hom P.pt3o P.pt3o).d w = P.R3o.id P.pt3o) :
    ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 := by
  intro h
  refine hne (P.kills_empty hfree (P.R3o.id P.pt3o) (P.R3o.id_closed P.pt3o)
    (P.R3o.id_deg P.pt3o) ?_)
  rwa [(P.omit3o.restrictLeft S.Kmod).id_actL]

/-- **The commitment of Theorem X:11.1 on `O`.** Under (∗), if `R'_o` is nonzero on
cohomology, then no cohomological unit `τ` of `R'_o` kills the empty filling. For `τ` the
image of `tr² ρ([u³, p]) - 4` from seam 5 this says that the pair of tori `S¹_C × [u³, p]` is
not `4` times the empty filling of `O`, although `[u³, p]` is null-homotopic in `O`. -/
theorem unit_act_emptyFilling_ne_zero (hfree : P.RegularFreeness)
    (hne : ¬ ∃ w, (P.R3o.Hom P.pt3o P.pt3o).d w = P.R3o.id P.pt3o)
    (τ σ : (P.R3o.Hom P.pt3o P.pt3o).V)
    (hσ : (P.R3o.Hom P.pt3o P.pt3o).d σ = 0) (hσdeg : σ ∈ (P.R3o.Hom P.pt3o P.pt3o).deg 0 0)
    (hinv : ∃ z, (P.R3o.Hom P.pt3o P.pt3o).d z =
      P.R3o.compL P.pt3o P.pt3o P.pt3o σ τ - P.R3o.id P.pt3o) :
    ¬ ∃ v, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d v =
      (P.omit3o.restrictLeft S.Kmod).actL P.pt3o P.pt3o τ P.kO3 :=
  fun hkill => P.emptyFilling_ne_zero hfree hne
    (P.emptyFilling_primitive_of_unit τ σ hσ hσdeg hinv hkill)

/-- **The empty filling of `O` is nonzero as soon as one test module has a nonzero class.**
Theorem X:11.1 gives this with no hypothesis on the regular module of `R'_o`: if some right
`R'_o`-module supported in `δ ≥ 0` has a nonzero class of `H_δ^0` at the base object, then
`k_O` is not a coboundary in `K_O(e)_o`. In the paper such a module is the polygon module
restricted to `R'_o`, with the class of its vacuum (Theorem X:10.6, X l.6353–6358); the proof
of Theorem X:13.1 (X l.8136–8152) uses the estimate only on modules of this kind. -/
theorem emptyFilling_ne_zero_of_test (N : P.R3o.RightModule) (hN : N.CohGE 0)
    (ξ : (N.obj P.pt3o).H) (hξ : ξ ∈ (N.obj P.pt3o).Hδ 0) (hne : ξ ≠ 0) :
    ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 :=
  (P.omit3o.restrictLeft S.Kmod).not_primitive_of_cofiber_bound P.pt3o P.kO3 P.kO3_closed
    P.kO3_deg P.thm_11_1.2 N hN ξ hξ hne

end ExoticS4.PageEstimate

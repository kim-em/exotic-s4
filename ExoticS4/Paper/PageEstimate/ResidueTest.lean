/-
Theorem 11.1 of paper X tested on a residue field of the bidegree `(0, 0)` ring of `R'_o`.
-/
module

public import ExoticS4.Paper.PageEstimate.RegularModule
public import ExoticS4.Paper.PageEstimate.ResidueModule

/-! # The residue-field test of Theorem 11.1 (T-res)

Theorem X:11.1 (X l.6741–6757) is stated for any right `R'_o`-module with no cohomology in
negative `δ`. On the regular module it is formal (`PageEstimate.regularFreeness_of_cells`).
The simplest module on which it is not formal is a residue field `κ` of the ring
`H^{0,0}(R'_o)`, for instance the pin itself (note
`blueprint/spikes/X-empty-filling-of-O.md`, Sections 2 and 6; ledger row PI-fable-x111):

> (T-res) `κ ⊗^L_{R'_o} K_O(e)_o` has no cohomology in `δ < 0`, and the empty filling is
> nonzero in its `H_δ^0`.

Here this is a Lean statement about the fields of `PageEstimate M`.

* `ResidueTest P ε l`: for an augmentation `ε : R'_o → κ` and a pair `l` of page labels, the
  derived fibre `κ ⊗^L_{R'_o} V(l)` of the Hom (11.3) has no cohomology in negative `δ`.
* `residueTest`: Theorem X:11.1 commits the paper to `ResidueTest P ε l` for every `ε`, `l`.
* `residue_cone_cohGE`, `residue_cap_cohGE`, `residue_emptyFilling_ne_zero`: Lemma X:11.2 on
  the one module `κ`. If `ResidueTest P ε l` holds for all labels, the fibres of the cofibre
  and of the cap have no cohomology in negative `δ`, and `1 ⊗ k_O` is a nonzero class of the
  fibre of the cap. No other test module enters, and neither does the relative estimate.
* `exists_not_residueTest`: conversely, if `1 ⊗ k_O` vanishes in the fibre for one
  augmentation to a nontrivial `κ`, then `ResidueTest` fails for some label, and with it
  Theorem X:11.1, for every choice of bars.
* `ModelResidueTest`, `modelResidueTest`, `character_emptyFilling_ne_zero`: the same over the
  nonpositive model of `R'_o` (X l.6877–6881), where an augmentation is a character of
  `H^{0,0}` (`DGCat.HCharacter.toFunctor`). The hypotheses on `R'_o` are the two bounds of
  X l.6877–6880: Hom cohomology in `h ≤ 0` and in `δ ≥ 0`.

The question for the next informal run is whether `ResidueTest` holds at the simplest
nonperipheral label. In `δ = -1` its failure is detected by the first Tor group of
`H_δ^0 V(l)` against `κ` over `H_δ^0 (R'_o)`: the bar filtration of the fibre has first page
`Tor_p (κ, H V(l))` in `δ = n - p` for internal degree `n ≥ 0`, and the term `p = 1`, `n = 0`
supports no differential.
-/

@[expose] public section

namespace ExoticS4.PageEstimate

open DGCat

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M) {κ : Type} [Ring κ] [Algebra k κ]

/-- **(T-res) at a pair of page labels**: the derived fibre at the augmentation `ε` of the
Hom (11.3) has no cohomology in negative `δ`. -/
def ResidueTest (ε : DGFunctor P.R3o (ofAlgebra κ)) (l : P.PageLabel) : Prop :=
  (barTensor ε.residueModule (P.test l)).CohGE 0

/-- Theorem X:11.1 asserts (T-res) at every augmentation and every pair of labels: the residue
module is an admissible test module for Section 11.6. -/
theorem residueTest (ε : DGFunctor P.R3o (ofAlgebra κ)) (l : P.PageLabel) :
    P.ResidueTest ε l :=
  P.test_hasRelativeBound l _ ε.residueModule_cohGE

/-- **Lemma X:11.2 at a residue field, for the cofibre** (X l.6852–6868). -/
theorem residue_cone_cohGE (ε : DGFunctor P.R3o (ofAlgebra κ))
    (h : ∀ l, P.ResidueTest ε l) :
    (barTensor ε.residueModule (LeftModule.cone
      ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed P.kO3_deg))).CohGE 0 :=
  P.resCone.cohGE_tensor _ h

/-- **Lemma X:11.2 at a residue field, for the cap** (X l.6842–6851): the derived fibre of
`K_O(e)_o` has no cohomology in negative `δ`. -/
theorem residue_cap_cohGE (ε : DGFunctor P.R3o (ofAlgebra κ))
    (h : ∀ l, P.ResidueTest ε l) :
    (barTensor ε.residueModule (P.omit3o.restrictLeft S.Kmod)).CohGE 0 :=
  P.resK.cohGE_tensor _ h

/-- **The empty filling is nonzero in the fibre** (X l.6753–6757 with `N = κ`): if (T-res)
holds at every pair of labels, `1 ⊗ k_O` is a nonzero class of `κ ⊗^L_{R'_o} K_O(e)_o`. -/
theorem residue_emptyFilling_ne_zero (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0)
    (h : ∀ l, P.ResidueTest ε l) :
    barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o (ε.residueOne P.pt3o)
      P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 :=
  (P.omit3o.restrictLeft S.Kmod).residue_pair_ne_zero P.pt3o P.kO3 P.kO3_closed P.kO3_deg ε h1
    (P.residue_cone_cohGE ε h)

/-- **The commitment of Theorem X:11.1 at a residue field.** Under `PageEstimate M`, for every
augmentation of `R'_o` to a nontrivial algebra the empty filling of `O` is nonzero in the
derived fibre. The augmentation need not extend over `O`. -/
theorem fibre_emptyFilling_ne_zero (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o (ε.residueOne P.pt3o)
      P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 :=
  P.residue_emptyFilling_ne_zero ε h1 (P.residueTest ε)

/-- **The form in which (T-res) can refute the page estimate.** If the empty filling vanishes
in the derived fibre at one augmentation to a nontrivial algebra, then (T-res) fails at some
pair of page labels. Since `residueTest` holds under `PageEstimate M`, this cannot happen
when Theorem X:11.1 is true. -/
theorem exists_not_residueTest (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0)
    (h0 : barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o (ε.residueOne P.pt3o)
      P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg = 0) :
    ∃ l, ¬ P.ResidueTest ε l := by
  by_contra h
  push Not at h
  exact P.residue_emptyFilling_ne_zero ε h1 h h0

/-! ### Over the nonpositive model -/

/-- **(T-res) over the nonpositive model** `τ_{≤0} R'_o` (X l.6877–6881), where augmentations
are characters of `H^{0,0}`. -/
def ModelResidueTest (ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ)) (l : P.PageLabel) :
    Prop :=
  (barTensor ε.residueModule (P.R3o.nonpositiveModelIncl.restrictLeft (P.test l))).CohGE 0

/-- The inclusion of the nonpositive model is strict when Hom cohomology is in `h ≤ 0`. -/
theorem nonpositiveModelIncl_strict (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0) :
    P.R3o.nonpositiveModelIncl.IsStrict :=
  DGFunctor.IsStrict.of_isQuasiFullyFaithful (P.R3o.nonpositiveModelIncl_quasiFullyFaithful hR)

/-- Theorem X:11.1 asserts (T-res) over the nonpositive model, when the Hom complexes of `R'_o`
have cohomology in `h ≤ 0` (X l.6877–6880). -/
theorem modelResidueTest (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0)
    (ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ)) (l : P.PageLabel) :
    P.ModelResidueTest ε l :=
  (P.test_hasRelativeBound l).restrictAlongStrict P.R3o.nonpositiveModelIncl
    Function.surjective_id (P.nonpositiveModelIncl_strict hR) _ ε.residueModule_cohGE

/-- (T-res) over the nonpositive model is (T-res) for the derived induction of the residue
module to `R'_o`. -/
theorem modelResidueTest_iff (ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ))
    (l : P.PageLabel) :
    P.ModelResidueTest ε l ↔
      (barTensor (P.R3o.nonpositiveModelIncl.induceRight ε.residueModule) (P.test l)).CohGE 0 :=
  (P.R3o.nonpositiveModelIncl.derivedChangeOfRingsRight_cohGE_iff _ _ 0).symm

/-- **The commitment of Theorem X:11.1 at an augmentation of the nonpositive model.** -/
theorem model_emptyFilling_ne_zero (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0)
    (ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    barClass ε.residueModule
      ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod) P.pt3o
      (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 :=
  LeftModule.residue_pair_ne_zero_of_bound
    ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod) P.pt3o P.kO3
    P.kO3_closed P.kO3_deg ε h1
    (LeftModule.cone_ofElement_restrict_of_strict P.R3o.nonpositiveModelIncl
      Function.surjective_id (P.nonpositiveModelIncl_strict hR) P.omit3o S.Kmod P.pt3o
      P.kO3 P.kO3_closed P.kO3_deg P.thm_11_1.2)

/-- **The commitment of Theorem X:11.1 at a point of `Spec H^{0,0}(R'_o)`.** Assume the two
bounds of X l.6877–6880 on `R'_o`: Hom cohomology in `h ≤ 0` and in `δ ≥ 0`. Then every
character `X` of the bidegree `(0, 0)` cohomology of the nonpositive model with values in a
nontrivial algebra (the residue field of the pin, for any signs of the seven seam classes)
gives a test module on which the empty filling of `O` survives. -/
theorem character_emptyFilling_ne_zero (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0)
    (hpos : ∀ a b, (P.R3o.Hom a b).CohGE 0) (X : HCharacter P.R3o.nonpositiveModel κ)
    (h1 : (1 : κ) ≠ 0) :
    let ε := X.toFunctor P.R3o.nonpositiveModel_nonpositive
      (P.R3o.nonpositiveModel_Hdeg_eq_bot hpos)
    barClass ε.residueModule
      ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod) P.pt3o
      (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 :=
  P.model_emptyFilling_ne_zero hR _ h1

end ExoticS4.PageEstimate

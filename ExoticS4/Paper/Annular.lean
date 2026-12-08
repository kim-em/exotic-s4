/-
Paper X, Section 4 and Part III, Section 7: fibre-parallel curves, the annular category and
the arc group `PGL₂[[u]]`.
-/
module

public import ExoticS4.Lib.Annular.RepresentedLabels
public import ExoticS4.Lib.Annular.RadialBoundary
public import ExoticS4.Lib.Annular.RadialWire
public import ExoticS4.Lib.Gluing.Sweep
public import ExoticS4.Lib.ArcGroup.FlagGeneration
public import ExoticS4.Lib.ArcGroup.Jg
public import ExoticS4.Lib.ArcGroup.Reduction.RankTwoArcCohomology

/-!
# The annular category (paper X, Sections 4 and 7)

`AnnularTheory k` is the structure parameter for the solid-torus (annular) link category of the
derived theory and its comparison with graded representations of the arc group
`J^g = {g ∈ GL₂[[u]] : det g constant}` and `J = PGL₂[[u]]` (Theorem 7.1).
Blueprint nodes II.1-II.4 and III.2-III.11.

The defect is specified in winding zero by the rational derived adjunction on the annular
unit. The gluing comparison in `AnnularClosure.lean` relates this same annular category to
the local disk theory. The reconstructed heart acts on the moving core over every
coefficient algebra. The two radial comparisons constrain the reflected wire and the
connecting line in the same rational realization defect.
-/

@[expose] public section

namespace ExoticS4

open CategoryTheory Matrix

/-- Core, surface, seam and pure-label data preceding reconstruction
(X 1742–1961, 3931–3952, 4202–4222). -/
structure AnnularCoreGeometry (k : Type) [Field k] where
  /-- The category of the solid torus, one colour, unlifted. -/
  Ann : DGCat k
  /-- The object `x^P` of parallel cores with signs `P` (`true` is the positive core `V`). -/
  core : List Bool → Ann.Obj
  /-- **Claim 4.0** (node II.1; X l.1742-1816): "parallel cores generate". -/
  cores_generate : Ann.Generates (Set.range core)
  /-- Claim 4.0 and **Proposition 7.2** (nodes II.1, III.2; X l.1742-1816, 3934-4201):
  "Hom cohomology is in `h ≤ 0`, `δ ≥ 0`". -/
  hom_h : ∀ P Q, (Ann.Hom (core P) (core Q)).CohHLE 0
  hom_delta : ∀ P Q, (Ann.Hom (core P) (core Q)).CohGE 0
  /-- Claim 4.0: "`H^{0,0}` has a basis of noncrossing matchings; the `(0,0)` category of
  powers of `V = x^+` is the tensor-power subcategory of `Rep(GL₂)`" (X l.1786-1806). -/
  end_rank : ∀ n : ℕ, Module.finrank k
    ↥((Ann.Hom (core (List.replicate n true)) (core (List.replicate n true))).Hdeg 0 0) =
      catalan n
  /-- The category of fibre-parallel curves in `S¹ × U`, `U` connected with boundary and
  `b₁(U) = g` (node II.2). -/
  surface : ℕ → DGCat k
  /-- Fibre-parallel curves. -/
  fibre : ∀ g, List Bool → (surface g).Obj
  /-- **Formula (4.1)** (node II.2; X l.1818-1832): `H^{0,0} Hom(A, B)` on `S¹ × U` is
  `(O(GL₂^g) ⊗ Hom_k(A, B))^{GL₂}`, and "Hom in `h ≤ 0`, `q ≥ 0`". Only the bounds are typed.
  Formula (4.2) (node II.3; X l.1836-1847), "the oppositely oriented torus pair `S¹ × γ` acts
  as `t = tr(M) tr(M⁻¹)`", is `PolygonModule.fin_torus` together with `sqTrace_eq`. -/
  formula_4_1 : ∀ g P Q, ((surface g).Hom (fibre g P) (fibre g Q)).CohHLE 0 ∧
    ∀ q : ℤ, q < 0 → ((surface g).Hom (fibre g P) (fibre g Q)).Hdeg 0 q = ⊥
  /-- The localized category of a product seam. -/
  seam : DGCat k
  /-- The vacuum of the seam. -/
  seamVac : seam.Obj
  /-- The `n`-th power of the fibre. -/
  fibrePow : ℕ → seam.Obj
  /-- **Lemma 4.1** (node II.4; X l.1856-1961): "After localizing free-leg traces at the pin:
  in a product seam ... every even power of the fibre is a `(0,0)` summand of a sum of
  vacua". -/
  lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac}
  /-- The unshifted irreducible ("pure") labels, indexed by highest weight and determinant twist
  (node III.3). -/
  pure : ℕ × ℤ → Ann.Obj
  /-- **Proposition 7.3** (node III.3; X l.4202-4293): "Shifted irreducible labels are the
  simples of a bounded finite-length heart for `δ`". The finiteness conjunct makes the rank
  formula on unshifted labels meaningful for `a ≠ b`: an infinite-dimensional space has
  `Module.finrank` zero. With finiteness, the formula gives the vanishing in
  `AnnularTheory.hom_pure_eq_bot`. -/
  prop_7_3 : ∀ a b, (Ann.Hom (pure a) (pure b)).CohGE 0 ∧
    Module.Finite k ↥((Ann.Hom (pure a) (pure b)).Hδ 0) ∧
    Module.finrank k ↥((Ann.Hom (pure a) (pure b)).Hδ 0) = if a = b then 1 else 0

/-- **The annular theory** (nodes II.1-II.4, III.2-III.11). -/
structure AnnularTheory (k : Type) [Field k] extends AnnularCoreGeometry k where
  /-- The realized augmented heart (X l.4202–4222, 4294–4314). -/
  heart : Annular.AugmentedHeart Ann (core []) (core [true])
  /-- The placement, degree-zero Hom test and filtered covers of Proposition 7.3
  on this geometric heart (X l.4202–4222). -/
  heartLabels : Annular.HeartLabelPresentation heart.inclusion pure
  /-- Tensor automorphisms of its augmented fiber, evaluated on the moving core,
  and the group-functor comparison (X l.4355–4470, 4915–4922). -/
  reconstruction : Annular.HeartReconstruction heart
  /-- Comparison of the moving wire under reflection (X l.4641–4662, 4746–4794). -/
  radialWire : Annular.RadialWireComparison reconstruction
  /-- The bounded-below rational value of the realization right adjoint on the annular unit
  (X l.3890–3896, 4330–4353, 4923–4926). -/
  realization : Annular.DefectRealization Ann (core [])
  /-- The projection formula for realizing bounded finite rational complexes (X l.4330–4332). -/
  projection : Annular.DefectProjection realization
  /-- The radial connecting line in the first cohomology of the same defect cofiber
  (X l.4673–4745, 5026–5047). -/
  radialBoundary : Annular.RadialBoundary realization
  /-- The rational arc invariants in degree two of this same defect vanish. -/
  thm_7_1_invariants : realization.InvariantsVanish

namespace AnnularTheory

variable {k : Type} [Field k] (T : AnnularTheory k)

/-- The shifted geometric labels, indexed independently of the determinant twist. -/
noncomputable abbrev heartPure := Annular.chosenHeartLabel T.heart.inclusion T.pure
  T.heartLabels.membership

/-- The realization has the specified internal shift (X l.4202–4204). -/
noncomputable def heartPureIso (a : Annular.ShiftedPureLabel) :
    T.heart.inclusion.obj (T.heartPure a) ≅ a.module T.pure :=
  Annular.chosenHeartLabelIso T.heart.inclusion T.pure T.heartLabels.membership a

/-- The shifted labels are simple (X l.4214–4220). -/
theorem heartPureSimple (a : Annular.ShiftedPureLabel) : Simple (T.heartPure a) :=
  Annular.simple_label_of_covers T.heartLabels.covers T.heartLabels.nonzero T.heartLabels.schur a

/-- Every heart simple is isomorphic to one of the shifted geometric labels. -/
theorem heartSimpleCovered (X : T.heart.Obj) (h : Simple X) :
    ∃ a, Nonempty (X ≅ T.heartPure a) :=
  Annular.simple_covered_of_covers T.heartLabels.covers T.heartLabels.nonzero T.heartLabels.schur X

/-- Every object has a finite filtration in this heart (X l.4202–4204, 4219–4220). -/
theorem heartLabelFiltration (X : T.heart.Obj) : Annular.LabelFiltration T.heartPure X :=
  Annular.labelFiltration_of_covers T.heartLabels.covers T.heartLabels.nonzero T.heartLabels.schur X

end AnnularTheory

/-- The cofiber of the adjunction unit begins in perverse degree two. -/
theorem AnnularTheory.thm_7_1_cofib {k : Type} [Field k] (T : AnnularTheory k) :
    T.realization.CofiberBound :=
  T.radialBoundary.cofiber

/-- Every C9 heart detects the prescribed infinitesimal moving wire (X l.4355–4470). -/
theorem AnnularTheory.detectsWireJet {k : Type} [Field k] (T : AnnularTheory k) :
    Annular.DetectsWireJet T.reconstruction.nu.hom :=
  T.reconstruction.detectsWireJet

/-- Proposition 7.3, consequence (X l.4202-4293): there are no degree-zero maps between
distinct unshifted pure labels. -/
theorem AnnularTheory.hom_pure_eq_bot {k : Type} [Field k] (T : AnnularTheory k) {a b : ℕ × ℤ}
    (hab : a ≠ b) : ((T.Ann.Hom (T.pure a) (T.pure b)).Hδ 0) = ⊥ := by
  obtain ⟨-, hfin, hrank⟩ := T.prop_7_3 a b
  simp only [hab, ↓reduceIte] at hrank
  exact Submodule.finrank_eq_zero.mp hrank

/-- **Lemma 7.9** (node III.10, X lines 4830–4913). In characteristic zero,
`H^*(PGL₂[[u]], k) = k`. The cohomology is the Hochschild cohomology
`ArcGroup.rationalCohomology` of the coordinate Hopf algebra `ArcGroup.PGL2Arc k`
with trivial coefficients. Degree zero is computed by `ArcGroup.rationalCohomologyZeroIso`.
Degree 2 is used in the conclusion of Theorem 7.1 (X line 4915, via (7.5)),
and degree 4 in Lemma 8.2 (X line 5053). -/
theorem AnnularTheory.lemma_7_9 {k : Type} [Field k] [CharZero k] (_T : AnnularTheory k) :
    ArcGroup.PositiveCohomologyVanishes k (ArcGroup.PGL2Arc k) :=
  (ArcGroup.cohomologyOfRankTwoArcs k).2 two_ne_zero

end ExoticS4

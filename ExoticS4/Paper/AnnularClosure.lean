/-
Paper X, Section 4, Claim 4.0: the annular category as the Hochschild coend of the disk
categories of the local theory.
-/
module

public import ExoticS4.Paper.Annular

/-!
# The annular category and the local theory (paper X, Claim 4.0)

"Cut the annulus across its core and write `B(P, Q)` for the disk category of tangles from `P`
to `Q`. The two entries at the cut for `x^P`, `x^Q` are identities, so the Hom coend of
Theorem F:1.1 gives
`Hom_T(x^P, x^Q) ≃ ∫^{a ∈ B(P, Q)} Hom_{B(P, Q)}(a, a) = HH(B(P, Q))`" (X l.1752-1756).

`AnnularComparison T A` ties an `AnnularTheory` `A` to the local theory `T` of a
`DerivedGluingTheory` through this formula, in the part that can be stated without the
Hochschild complex of a dg category: the length-zero terms of the coend, the first relation of
the coend, and the fact that in homological degree zero the length-zero terms span.

**What is not recorded** (review `blueprint/astra-skeleton-review.md`, item 10).

* The full quasi-isomorphism with `HH(B(P, Q))`: the Hochschild complex of a `DGCat` is not
  defined in this library.
* The defect `D` of `AnnularTheory` as the defect of a comparison functor. Theorem 7.1 says
  `L : D^b Rep_gr J → B` has a right adjoint `R` after Ind-completion with `RL(X) ≃ D ⊗ X`,
  `D = R(1)` (X l.3890-3895), that is `Hom_B(L X, L Y) ≃ RHom_J(X, D ⊗ Y)`. Typing this needs
  the derived category of graded rational `J`-modules, or at least rational cohomology of the
  arc group with coefficients in a complex of comodules (`D ⊗ Hom(X, Y)`); the available
  `ArcGroup.rationalCohomology` has trivial coefficients only. The fields `defect`,
  `thm_7_1_cofib`, `thm_7_1_invariants` of `AnnularTheory` therefore still describe a complex
  that is not tied to `Ann`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [Field k]

/-- **Claim 4.0, the coend formula** (node II.1; X l.1752-1760), tying the annular category of
`A` to the disk categories of the local theory `T`.

* `closure P Q m hm a`: for an object `a` of the disk category `B(P, Q)` on
  `|P| + |Q| = 2m` endpoints, the inclusion `Hom_B(a, a) → Hom_T(x^P, x^Q)` of the term of the
  coend indexed by `a` (annular closure).
* `closure_trace`: the first relation of the coend. For `f : a → b` and `g : b → a` of
  homological degree zero, the closures of `g ∘ f` and of `f ∘ g` differ by a coboundary.
* `closure_span`: the disk Homs between matching webs are in homological degree zero
  (Lemma F:2.2) and the webs generate, so the coend is in `h ≤ 0` and its part in `h = 0` is
  spanned by the length-zero terms at the matching webs: "The classes `[1_a]` compose by
  stacking their indexing webs" (X l.1757-1758). -/
structure AnnularComparison (T : FunctorialGl2Theory k) (A : AnnularTheory k) where
  /-- The annular closure, the length-zero term of the coend. -/
  closure : ∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m → ∀ a : (T.disk m).Obj,
    GComplex.Hom ((T.disk m).Hom a a) (A.Ann.Hom (A.core P) (A.core Q))
  closure_trace : ∀ (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (a b : (T.disk m).Obj) (q q' : ℤ) (f : ((T.disk m).Hom a b).V) (g : ((T.disk m).Hom b a).V),
    f ∈ ((T.disk m).Hom a b).deg 0 q → g ∈ ((T.disk m).Hom b a).deg 0 q' →
    ((T.disk m).Hom a b).d f = 0 → ((T.disk m).Hom b a).d g = 0 →
    ∃ z, (closure P Q m hm a).f (((T.disk m).comp a b a).f (g ⊗ₜ f)) -
        (closure P Q m hm b).f (((T.disk m).comp b a b).f (f ⊗ₜ g)) =
      (A.Ann.Hom (A.core P) (A.core Q)).d z
  closure_span : ∀ (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m) (q : ℤ),
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q ≤
      ⨆ a : Matching m, (((T.disk m).Hom (T.web a) (T.web a)).Hdeg 0 q).map
        (closure P Q m hm (T.web a)).mapH

/-- **Construct node C9, tied to the gluing theory** (paper X, Sections 4 and 7): the annular
theory of a derived gluing theory exists, with its comparison to the local theory. -/
theorem exists_annularComparison [CharZero k] (G : DerivedGluingTheory k) :
    ∃ A : AnnularTheory k, Nonempty (AnnularComparison G.gl2 A) := by
  sorry

end ExoticS4

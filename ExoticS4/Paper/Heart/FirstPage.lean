import ExoticS4.Paper.Heart.Statement
import ExoticS4.Paper.PageEstimate.FirstPage

/-!
# The first page of a trace, from Propositions X:7.2 and X:7.3

`PageEstimate/FirstPage.lean` computes the part of `δ = 0` of the normalized cyclic bar
complex of a trace `∫^w hom(w, Φ w)` over a set of simples (X 5855–5860, 5927–5929), from two
vanishing conditions on a `PageTrace.FirstPageData`. Here both conditions are derived from
the statements of `Heart/Statement.lean`:

* `E_pos`, reduced morphisms between simples are in `δ ≥ 1`, from `DGCat.SimpleLabels`
  (Proposition X:7.2(2));
* `B_nonneg`, the coefficients `hom(L_μ, Φ L_ν)` are in `δ ≥ 0`, from `DGCat.InHeart` for
  the objects `Φ L_ν` (Proposition X:7.3, exactness of stacking).

`DGCat.SimpleLabels.firstPageData` is the resulting data. Its reduced morphisms are the
cohomology classes modulo the multiples of the identity.
-/

noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k} {ι : Type} {L : ι → C.Obj}

/-- The first page data of the trace of `Φ` over the simples `L`: reduced morphism classes
between simples and coefficient classes `hom(L_μ, Φ L_ν)`, by total degree. -/
def SimpleLabels.firstPageData (S : C.SimpleLabels L) (Φ : ι → C.Obj)
    (hΦ : ∀ ν, C.InHeart L (Φ ν)) : PageTrace.FirstPageData k ι where
  E μ ν d := ↥((C.Hom (L μ) (L ν)).Hδ d) ⧸
    (C.unitSpan L μ ν).comap ((C.Hom (L μ) (L ν)).Hδ d).subtype
  B μ ν d := ↥((C.Hom (L μ) (Φ ν)).Hδ d)
  acgE _ _ _ := inferInstance
  modE _ _ _ := inferInstance
  acgB _ _ _ := inferInstance
  modB _ _ _ := inferInstance
  E_pos μ ν d hd := by
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
    exact S.reduced_le_unitSpan μ ν hd
  B_nonneg μ ν d hd := by
    rw [Submodule.subsingleton_iff_eq_bot]
    exact (hΦ ν).from_simple μ d hd

end ExoticS4.DGCat

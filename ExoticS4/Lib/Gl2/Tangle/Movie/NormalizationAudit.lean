/- Inverse identities do not determine ETW normalization (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Sign ambiguity in inverse-pair tests

ETW Lemma 3.18 fixes individual event maps using oriented, decorated foams. An inverse
pair alone cannot fix this normalization: negating both maps preserves the pair's inverse
homotopies. The integer example computes a different coefficient on the negated map.
See `blueprint/notes-mmtools-normalization.md` for the precise missing comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory

variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]

/-- Simultaneous negation cancels in a composable pair. -/
theorem negatedMap_comp {K L N : Cx A} (φ : K ⟶ L) (ψ : L ⟶ N) :
    smulMap (-1 : k) φ ≫ smulMap (-1 : k) ψ = φ ≫ ψ := by
  exact hom_ext (Mat_.hom_ext _ _ fun i j => by
    simp only [comp_f, Mat_.comp_apply, smulMap, neg_one_smul, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_neg])

/-- Negating both maps preserves both inverse homotopies. Thus a successful inverse-pair
check does not determine the sign of the individual Reidemeister event maps. -/
def negatedHEquiv {K L : Cx A} (e : HEquiv K L) : HEquiv K L where
  hom := smulMap (-1 : k) e.hom
  inv := smulMap (-1 : k) e.inv
  hom_inv := (Homotopic.of_eq (negatedMap_comp e.hom e.inv)).trans e.hom_inv
  inv_hom := (Homotopic.of_eq (negatedMap_comp e.inv e.hom)).trans e.inv_hom

/-- Small-matrix example: an individual negated map has coefficient -1, by reduction. -/
theorem negated_integer_entry :
    ((smulMap (-1 : ℤ) (singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0)).f () ()).hom (1 : ℤ) = (-1 : ℤ) := rfl

/-- The corresponding unscaled coefficient is +1, with the same source and target. -/
theorem positive_integer_entry :
    ((singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0).f () ()).hom (1 : ℤ) = (1 : ℤ) := rfl

/-- These event maps are distinct, despite the simultaneous-sign inverse ambiguity. -/
theorem negated_integer_map_ne :
    smulMap (-1 : ℤ) (singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0) ≠
      singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0 :=
  fun h => (by decide : (-1 : ℤ) ≠ 1)
    (congrArg (fun f : single (ModuleCat.of ℤ ℤ) 0 ⟶ single (ModuleCat.of ℤ ℤ) 0 =>
      (f.f () ()).hom (1 : ℤ)) h)

/-- The ETW R2 epsilon exponent vanishes for two blue labels a = b = 1.
This checks only the scalar formula, not the missing identification of foams. -/
theorem etw_blue_r2_epsilon : (-1 : ℤ) ^ (min 1 1 * (1 - 1) : ℕ) = 1 := by decide

end ExoticS4.Gl2.Tangle.Cx

/- Signed local evaluator comparisons (Bar-Natan l.1889–1923; F l.1272–1302). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx

/-!
# Signed evaluator comparisons

Both readings are transported to the same endpoint chart and checked
independently against their signed reference maps. The relation can be chain
homotopy, or exact equality for a chart with an exact coefficient detector.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie
open CategoryTheory

variable {A : Type*} [Category A] [Preadditive A] {K L U V : Cx A}

/-- In the common endpoint chart, each signed reading compares to its own
reference. In particular a sign on a reference is part of the hypothesis. -/
structure SignedEvaluatorComparison (source : K ≅ U) (target : L ≅ V)
    (readLeft readRight : K ⟶ L) (refLeft refRight : U ⟶ V)
    (rel : (U ⟶ V) → (U ⟶ V) → Prop) : Prop where
  /-- The left signed evaluator comparison in the common chart. -/
  left : rel (source.inv ≫ readLeft ≫ target.hom) refLeft
  /-- The right signed evaluator comparison in the common chart. -/
  right : rel (source.inv ≫ readRight ≫ target.hom) refRight

namespace SignedEvaluatorComparison

variable {source : K ≅ U} {target : L ≅ V}
  {readLeft readRight : K ⟶ L} {refLeft refRight : U ⟶ V}

/-- A reference homotopy identifies the two signed evaluator readings. -/
theorem homotopic
    (h : SignedEvaluatorComparison source target readLeft readRight refLeft refRight Cx.Homotopic)
    (href : Cx.Homotopic refLeft refRight) : Cx.Homotopic readLeft readRight := by
  have hh := (h.left.trans (href.trans h.right.symm)).comp_right source.hom
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    hh.comp_left target.inv

/-- An exact equality in the endpoint chart identifies the full evaluated maps. -/
theorem eq_of_eq
    (h : SignedEvaluatorComparison source target readLeft readRight refLeft refRight Eq)
    (href : refLeft = refRight) : readLeft = readRight :=
  (cancel_mono target.hom).mp ((cancel_epi source.inv).mp (by
    simpa only [Category.assoc] using h.left.trans (href.trans h.right.symm)))

end SignedEvaluatorComparison
end ExoticS4.Gl2.Tangle.Movie

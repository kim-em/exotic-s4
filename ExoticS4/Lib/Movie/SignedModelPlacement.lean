module

public import ExoticS4.Lib.Movie.FiniteModelCover
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator

/-!
# Signed readings of a placed exceptional model

Bar-Natan Figures 11–13 and F lines 596–601, 1272–1302. The catalogue
indexes all fifteen model kinds and their oriented variants. For an actual
charted exceptional point, signed recut cylinders on both movie sides
transport the independently calibrated reference maps in the endpoint chart.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie

open CategoryTheory Gl2.Tangle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {family : FlagFamily M} {catalogue : FlagModelCatalogue} {point : ExceptionalPoint family}
  {A : Type*} [Category A] [Preadditive A] {K L U V : Cx A}
  {Presentation : Type*} {recut : Presentation → Presentation → Prop}
  {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}

private theorem recut_homotopic (eval : Presentation → (K ⟶ L))
    (cylinder : ∀ x y, recut x y → Cx.Homotopic (eval x) (eval y))
    {x y} (path : Relation.EqvGen recut x y) : Cx.Homotopic (eval x) (eval y) := by
  induction path with
  | rel x y h => exact cylinder x y h
  | refl x => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- For each placed variant of MM1–MM15, transport *both* signed calibrations
from the reference pair to the two actual boundary readings. The outside
complexes and quantum offsets have already been identified in the two charts.
This also applies to a distant exchange when supplied with the same data. -/
theorem FlagModelChart.signed_comparison (chart : FlagModelChart catalogue point)
    (boundary : ExceptionalModel.BoundaryReading (catalogue.family chart.variant) recut reads)
    (pair : Presentation × Presentation)
    (track : ExceptionalModel.ChamberReading chart.deformation recut reads pair
      (boundary.sides chart.parameter))
    (eval : Presentation → (K ⟶ L))
    (cylinder : ∀ x y, recut x y → Cx.Homotopic (eval x) (eval y))
    (source : K ≅ U) (target : L ≅ V) (f g : U ⟶ V)
    (calibrated : let ref := boundary.sides (catalogue.family chart.variant).reference
      Gl2.Tangle.Movie.SignedEvaluatorComparison source target (eval ref.1) (eval ref.2)
        f g Cx.Homotopic) :
    Gl2.Tangle.Movie.SignedEvaluatorComparison source target (eval pair.1) (eval pair.2)
      f g Cx.Homotopic := by
  obtain ⟨_, _, left, right⟩ := ExceptionalModel.exceptional_germ_has_model
    boundary chart.parameter chart.deformation pair track
  have placed {x y} (h : Relation.EqvGen recut x y) :
      Cx.Homotopic (source.inv ≫ eval x ≫ target.hom) (source.inv ≫ eval y ≫ target.hom) :=
    ((recut_homotopic eval cylinder h).comp_left target.hom).comp_right source.inv
  exact ⟨(placed left).trans calibrated.left, (placed right).trans calibrated.right⟩

end ExoticS4.Movie

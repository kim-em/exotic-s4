/-
The signed sweep-around input for a labelled spherical collar (F l.590–598, 1756–1762).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Basic

/-!
# Signed evaluation of a collar turn

In MWW Definition 4.10 and Lemma 4.11, read the product cylinder of the
fixed spherical framed link in the complement of the moving pole track.
For a positive meridional track the geometric comparison identifies that
reading, in the same signed movie evaluator, with the front transfer followed
by the reversed back transfer. The endpoint comparison is made with the
same normalized equivalence at both ends, including the boundary framing
shifts. The relative normal winding on the supported shell remains geometric
data (F l.590–598, 1756–1762).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open CategoryTheory ExoticS4.Gl2.Tangle

variable {R : Type*} [CommRing R] {P : ExoticS4.Gl2.Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
  (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))

/-- F l.590–598 and 1756–1762, MWW Lemma 4.11. The geometric input
`realizes_sweep` compares the actual punctured-cylinder reading to the
specified K.7 sweep using signed endpoint identifications. K.7 supplies
`TransferPair.IdentityLaw` for that pair and the same evaluator. -/
theorem collarTurn_eval_eq_id {D : Diagram P k Empty} (turn : Gl2.Tangle.Movie Event D D)
    (sweep : SweepAround.TransferPair Event) (endpoint : Cx.HEquiv D.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (sweep_eval_eq_id : sweep.IdentityLaw eventMap) :
    Cx.Homotopic (turn.map eventMap) (𝟙 D.complex) :=
  SweepAround.identity_of_conjugacy endpoint _ _ (by
    simpa only [Category.assoc] using realizes_sweep) sweep_eval_eq_id

/-- A label-collar reading change can discard an inserted meridional turn
after its signed identity comparison has been established. The surrounding
movies, including any dots they carry, remain the same (F l.590–598). -/
theorem collarTurn_between_readings {D E F : Diagram P k Empty}
    (before : Gl2.Tangle.Movie Event D E) (turn : Gl2.Tangle.Movie Event E E)
    (after : Gl2.Tangle.Movie Event E F)
    (collarTurn_eval_eq_id : Cx.Homotopic (turn.map eventMap) (𝟙 E.complex)) :
    Cx.Homotopic ((before.then (turn.then after)).map eventMap)
      ((before.then after).map eventMap) := by
  simpa only [Gl2.Tangle.Movie.map_then, Category.id_comp] using
    (collarTurn_eval_eq_id.comp_left (after.map eventMap)).comp_right (before.map eventMap)

end ExoticS4.Movie

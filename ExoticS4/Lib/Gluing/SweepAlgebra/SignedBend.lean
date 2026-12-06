module

public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelCurvature
public import ExoticS4.Lib.Gl2.Tangle.Movie.GridEventSigns

/-!
# Signed foam terms under reflection and disjoint Morse events

The weighted crossing uses unsigned opposite complexes for its ordinary
differential and the negative transpose for its perturbation (F l.1638–1640).
Here transpose commutes with planar sewing. The marked circle births and deaths
are the completed-grid Morse foams. A change of reference on the completed
grid preserves their mate phase under the conditions of `Grid.reread_signs`.
These equations are local inputs for the product bends of F l.2669–2687.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-- Transpose with the perturbation sign commutes with sewing the marked
cuts. The two operations use the same incoming-end permutation
(F l.1633–1640). -/
theorem sew_negativeTranspose (θ : Equiv.Perm C) (keep : D ↪ C)
    {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (reglue θ ⋙ reindex keep).map (-dualMap f) =
      -dualMap ((reglue θ ⋙ reindex keep).map f) :=
  (Functor.map_neg (reglue θ ⋙ reindex keep) (f := dualMap f)).trans
    (congrArg Neg.neg ((congrArg (reindex keep).map (dualMap_reglue θ f).symm).trans
      (dualMap_reindex keep ((reglue θ).map f)).symm))

/-- A foam entry of even total degree passes a disjoint cup or cap by planar
interchange. Applying the sewing functor retains this exact equality for the
two presentations, including all the signs of the supplied entries
(F l.1775–1780 and 2659–2663). -/
theorem sew_disjointMorse (θ : Equiv.Perm (C ⊕ D)) {E : Type} (keep : E ↪ C ⊕ D)
    {X Y : FoamCat P k C} {U V : FoamCat P k D} (f : X ⟶ Y) (morse : U ⟶ V) :
    let sew := reglue θ ⋙ reindex keep
    sew.map (tensor.map f (𝟙 U) ≫ tensor.map (𝟙 Y) morse) =
      sew.map (tensor.map (𝟙 X) morse ≫ tensor.map f (𝟙 V)) := by
  simp only [← Pairing.map_comp, Category.comp_id, Category.id_comp]

end ExoticS4.Gl2.Tangle.FoamCat

namespace ExoticS4.Gl2.Tangle.MovieMove.Grid

open CategoryTheory FoamCat

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C : Type}

/-- The adjoint of the signed cup has the signed cap matrix in a compatible
reference of the completed slice. The two opposite shifts are part of the
cup and cap types in F l.1248–1255 and 2675–2685. -/
theorem dual_cup_reread (blue : List Outline) (r r' : Red) (other : List Red)
    (p : Point) (X : FoamCat P k C)
    (same : ∀ q, r.outline.inside q = r'.outline.inside q)
    (marks : dark (other.map Red.outline) r.sample = dark (other.map Red.outline) r'.sample) :
    (dualMap (cup ⟨blue, r :: other⟩ p X)).val =
      (cap ⟨blue, r' :: other⟩ p (dualObj X)).val := by
  unfold cup cap
  rw [(reread_signs blue r r' other p same marks).2]
  rfl

end ExoticS4.Gl2.Tangle.MovieMove.Grid

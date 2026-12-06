/- Actual uniform-sign MM5 inverse comparisons (paper F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5

/-!
# Concrete uniform-sign MM5 comparisons

The evaluator uses the explicit R3 equivalence for each uniform sign. Both time orders are
homotopic to the stationary clip, including every presented exterior. This proves the fixed
braid targets of `MM5`; mixed signs, bent templates, geometric realization and the primitive
coefficient normalization required by other movie comparisons remain separate.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM5
open CategoryTheory ReidemeisterThree
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Evaluate the fixed braid events using the actual Gaussian equivalence. -/
def uniformEventMap (positive : Bool) {C : Type} {D E : Diagram P k C} :
    Event positive D E → (D.complex ⟶ E.complex)
  | .forward => (uniformEquiv positive).hom
  | .backward => (uniformEquiv positive).inv

/-- Both actual uniform-sign MM5 clips agree up to the specified inverse homotopies. -/
theorem uniformComparison (positive : Bool) :
    Comparison (P := P) (k := k) positive (uniformEventMap positive) :=
  ⟨(uniformEquiv positive).hom_inv, (uniformEquiv positive).inv_hom⟩

/-- The left-starting MM5 comparison extends through every presented exterior. -/
theorem uniformLeft_inContext (positive : Bool) {C : Type}
    (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((leftClip positive).map (uniformEventMap positive)))
      (H.map ((leftIdentity positive).map (uniformEventMap positive))) :=
  H.map_homotopic (uniformComparison positive).1

/-- The right-starting comparison extends through the same arbitrary exteriors. -/
theorem uniformRight_inContext (positive : Bool) {C : Type}
    (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((rightClip positive).map (uniformEventMap positive)))
      (H.map ((rightIdentity positive).map (uniformEventMap positive))) :=
  H.map_homotopic (uniformComparison positive).2

end ExoticS4.Gl2.Tangle.Movie.MM5

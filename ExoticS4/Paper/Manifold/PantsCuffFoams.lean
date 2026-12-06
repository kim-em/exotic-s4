import ExoticS4.Paper.Manifold.PantsCuffDots
import ExoticS4.Lib.Annular.MeridionalFoamFamilies

/-!
# Exterior substitution with foam coefficients on the cuff annulus

Use the marked family action at fixed quantum degree of the input foams. The
substitution into the exterior Hom and the homotopy on its collision locus are
explicit inputs (F 354–368, 447–530).
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie.Dots

open CategoryTheory Annular.MeridionalCut

variable {k : Type} [CommRing k] {A B : GComplex k} {W : TopCat.{0}}
  {F : ChainComplex (CochainComplex (ModuleCat k) ℤ) ℕ}

/-- Place a chart of pants dot configurations with its signed disk cochain map,
then substitute in the exterior target. A single homotopy must cover the full
collision locus, including multiple collisions (F 354–368, 498–530). -/
def foamExteriorEvaluation {j : ℕ} (mark : (sheetPair j).fst ⟶ W)
    (disk : GComplex.Hom A B) (q : ℤ) (substitute : foamChains W B q ⟶ F)
    (collisionNull : Homotopy (collisions (A.quantumCochains q) j ≫
      (placeFoamChains mark disk q ≫ substitute)) 0) :
    ExteriorEvaluation (A.quantumCochains q) j F where
  evaluate := placeFoamChains mark disk q ≫ substitute
  collisionHomotopy := collisionNull

end ExoticS4.PantsCuffMovie.Dots

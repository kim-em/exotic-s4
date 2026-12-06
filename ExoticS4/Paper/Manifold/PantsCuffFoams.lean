import ExoticS4.Paper.Manifold.PantsCuffDots
import ExoticS4.Lib.Annular.MeridionalFoamFamilies
import ExoticS4.Lib.Annular.LiftedBandCorner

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

/-- Two dots at the same physical point of the cuff (F 1217–1244). -/
def doubleDot : (sheetPair 2).snd :=
  ⟨Sym.ofFn (fun _ : Fin 2 => core 1), fun h =>
    (show (0 : Fin 2) ≠ 1 by decide) ((Sym.nodup_coe_ofFn_iff.mp h) rfl)⟩

open Annular.LiftedBandCorner AlgebraicTopology

/-- Before exterior substitution a single chart with any nonzero foam cochain
map cannot kill the double-dot collision by a singular homotopy. The stationary
double dot already detects its coefficient (F 354–368, 498–505, 1217–1244). -/
theorem raw_collision_null_iff {C : Type*} [Category C] [Abelian C] [Limits.HasCoproducts.{0} C]
    {R U : C} (mark : (sheetPair 2).fst ⟶ W) (f : R ⟶ U) :
    Nonempty (Homotopy (collisions R 2 ≫ placed mark f) 0) ↔ f = 0 := by
  let inc := (sheetPair 2).map
  let T := (singularChainComplexFunctor C).obj R
  have composed : collisions R 2 ≫ placed mark f = placed (inc ≫ mark) f := by
    change T.map inc ≫ (T.map mark ≫ _) = T.map (inc ≫ mark) ≫ _
    rw [Functor.map_comp, Category.assoc]
  have zeroPlaced : placed (inc ≫ mark) (0 : R ⟶ U) = 0 := by
    change T.map (inc ≫ mark) ≫ ((singularChainComplexFunctor C).map (0 : R ⟶ U)).app W = 0
    rw [Functor.map_zero]
    exact Limits.comp_zero
  have spatial : TopCat.Homotopy (inc ≫ mark) (inc ≫ mark) :=
    ContinuousMap.Homotopy.refl _
  have test := placed_homotopy_iff spatial doubleDot f (0 : R ⟶ U)
  rw [zeroPlaced] at test
  exact composed.symm ▸ test

end ExoticS4.PantsCuffMovie.Dots

/-
The odd-retract step for perfect hulls over a dg source (node K.3m.hull of `PLAN.md`, towards
node K.3m of `blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGHullCone
public import ExoticS4.Lib.Strict.DGShift

/-!
# The odd-retract step for perfect hulls

`DGCoeff.OddRetractStep` (`Lib/Strict/DGHull.lean`) holds for a unital dg bimodule when the
identities have degree `0`: this is `DGCoeff.restrictMap_cohomology_bijective_oddRetract`
(K.3m.shift). With it, `DGCoeff.restrictMap_cohomology_bijective_hull_shift` is Morita
invariance for perfect hulls given only the cone step `DGCoeff.ConeStep`. Combined with
`DGCoeff.coneStep` (`Lib/Strict/DGHullCone.lean`), it gives
`DGCoeff.restrictMap_cohomology_bijective_perfectHull`: Morita invariance for perfect hulls with
no step hypotheses.
-/

@[expose] public section

namespace ExoticS4.Strict

variable {k : Type} [CommRing k] {I J : Type}

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} {M : DGCoeff C} {u : C.toLinCat.Units}

/-- **The odd-retract step holds** for a unital dg bimodule when identities have degree `0`. -/
theorem oddRetractStep (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) :
    M.OddRetractStep u :=
  fun _ _ _ _ _ hd α β hβα hα hβ hαo hβo hαd hβd n =>
    M.restrictMap_cohomology_bijective_oddRetract hu hd α β hβα hα hβ hαo hβo hαd hβd
      (fun _ => hone _) n

/-- **Morita invariance for perfect hulls, given the cone step**, in every degree: if every
object of `C` is a retract, through closed even arrows of degree `0`, of a finite sum of
generators `ι i` and of finitely many objects `ξ j` of the perfect hull of `ι`, then restriction
to `ι` is bijective on cohomology of the transformation tower. -/
theorem restrictMap_cohomology_bijective_hull_shift (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (hcone : M.ConeStep u) {ι : I → C.Obj} [Finite J]
    (ξ : J → C.Obj) (hξ : ∀ j, InHull u ι (ξ j)) (S : ∀ a, Split u (Sum.elim ι ξ) a)
    (hS : SplitClosed S) (n : ℤ) : Function.Bijective ((M.restrictMap ι).cohomology n) :=
  restrictMap_cohomology_bijective_hull hu hone hcone (oddRetractStep hu hone) ξ hξ S hS n

/-- **Morita invariance for perfect hulls**, in every degree: for a unital dg bimodule with
identities of degree `0`, if every object of `C` is a retract, through closed even arrows of
degree `0`, of a finite sum of generators `ι i` and of finitely many objects `ξ j` of the perfect
hull of `ι`, then restriction to `ι` is bijective on cohomology of the transformation tower. -/
theorem restrictMap_cohomology_bijective_perfectHull (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} [Finite J] (ξ : J → C.Obj)
    (hξ : ∀ j, InHull u ι (ξ j)) (S : ∀ a, Split u (Sum.elim ι ξ) a) (hS : SplitClosed S)
    (n : ℤ) : Function.Bijective ((M.restrictMap ι).cohomology n) :=
  restrictMap_cohomology_bijective_hull hu hone (coneStep hu hone) (oddRetractStep hu hone) ξ hξ
    S hS n

/-- **Morita invariance for perfect hulls**, finitely many objects: if `C` has finitely many
objects, all in the perfect hull of `ι`, restriction to `ι` is bijective on cohomology. -/
theorem restrictMap_cohomology_bijective_perfectHull_of_finite [Finite C.Obj] (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} (h : ∀ a, InHull u ι a) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) :=
  restrictMap_cohomology_bijective_of_finite hu hone (coneStep hu hone) (oddRetractStep hu hone)
    h n

end DGCoeff

end ExoticS4.Strict

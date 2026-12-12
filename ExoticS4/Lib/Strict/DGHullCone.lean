/-
The cone step for perfect hulls over a dg source (node K.3m.hull of `PLAN.md`, towards node K.3m
of `blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGHull
public import ExoticS4.Lib.Strict.DGConeNil

/-!
# The cone step for perfect hulls

`DGCoeff.ConeStep` (`Lib/Strict/DGHull.lean`) holds for a unital dg bimodule when the
identities have degree `0`: this is `DGCoeff.cone_cohomology_bijective` (K.3m.nil). With it,
`DGCoeff.restrictMap_cohomology_bijective_hull_cone` is Morita invariance for perfect hulls
given only the odd-retract step `DGCoeff.OddRetractStep`, which is proved in
`Lib/Strict/DGHullShift.lean`, which combines both steps.
-/

@[expose] public section

namespace ExoticS4.Strict

variable {k : Type} [CommRing k] {I J : Type}

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} {M : DGCoeff C} {u : C.toLinCat.Units}

/-- **The cone step holds** for a unital dg bimodule when identities have degree `0`. -/
theorem coneStep (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) : M.ConeStep u :=
  fun _ _ _ _ _ H n => cone_cohomology_bijective H hu hone n

/-- **Morita invariance for perfect hulls, given the odd-retract step**, in every degree: if
every object of `C` is a retract, through closed even arrows of degree `0`, of a finite sum of
generators `ι i` and of finitely many objects `ξ j` of the perfect hull of `ι`, then
restriction to `ι` is bijective on cohomology of the transformation tower. -/
theorem restrictMap_cohomology_bijective_hull_cone (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (hodd : M.OddRetractStep u) {ι : I → C.Obj} [Finite J]
    (ξ : J → C.Obj) (hξ : ∀ j, InHull u ι (ξ j)) (S : ∀ a, Split u (Sum.elim ι ξ) a)
    (hS : SplitClosed S) (n : ℤ) : Function.Bijective ((M.restrictMap ι).cohomology n) :=
  restrictMap_cohomology_bijective_hull hu hone (coneStep hu hone) hodd ξ hξ S hS n

end DGCoeff

end ExoticS4.Strict

module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSphereRelations
public import ExoticS4.Lib.Movie.FoamThetaBindingJoin
public import ExoticS4.Lib.Movie.FoamTubeCircleJoin

/-!
# Sphere removal at the theta and red-tube joins

Apply the marked sphere relations at the proper theta join and at the
whole-circle red-tube join. Use the universal state spaces on their
actual sewn boundaries (BHPW (2.6), l.489–494, l.504–513, l.616–627).
-/

public noncomputable section

namespace ExoticS4.Movie

open ExoticS4.Gl2.Blanchet

variable (R : Type*) [CommRing R]

namespace ThetaBindingJoin

/-- The sphere relation is zero in both universal spaces of the sewn
theta filling with its three proper regular ports
(BHPW l.489–494, l.616–627, l.1555–1563). -/
theorem sphereRelation_classes_eq_zero (color : Bool) (d : Fin 2) :
    (sewn.forget.webRadical R).mkQ
        (sewing.contextualSphereRelation compatible R color d) = 0 ∧
      (sewn.forget.webClosingRadical R).mkQ
        (sewing.contextualSphereRelation compatible R color d) = 0 :=
  let hs := sewing.contextualSphereRelation_mem_radicals compatible R color d
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

end ThetaBindingJoin

namespace TubeCircleJoin

/-- The sphere relation is zero in both universal spaces of the
whole-blue-circle join, in either order of the blue sides
(BHPW l.489–494, l.504–513, l.616–627). -/
theorem sphereRelation_classes_eq_zero (positive color : Bool) (d : Fin 2) :
    (((sewing positive).webPrefoam (compatible positive)).webRadical R).mkQ
        ((sewing positive).contextualSphereRelation (compatible positive) R color d) = 0 ∧
      (((sewing positive).webPrefoam (compatible positive)).webClosingRadical R).mkQ
        ((sewing positive).contextualSphereRelation (compatible positive) R color d) = 0 :=
  let hs := (sewing positive).contextualSphereRelation_mem_radicals
    (compatible positive) R color d
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

end TubeCircleJoin

end ExoticS4.Movie

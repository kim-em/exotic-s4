/-
A model of the classifying space used by the integral Thom lifts (F l.220–228).
-/
module

public import ExoticS4.Lib.Gluing.CutGeometry
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Geometry.Sphere.Connected
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A Thom classifying space

Attach cells of dimension at least four to the one-point compactification
of the normal plane. The inclusion is an isomorphism on the second homotopy group.
-/

@[expose] public noncomputable section

namespace ExoticS4.ThomModel

open Metric TauCeti
open scoped Topology Topology.Homotopy

/-- A based `K(ℤ, 2)` with the normal sphere as its chosen generator
(F l.220–228, X l.231–237). -/
def standard : ThomModel :=
  let e : OnePoint E2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  letI := TauCeti.pathConnectedSpace_euclideanSphere 1 0
  letI : PathConnectedSpace (OnePoint E2) := e.symm.pathConnectedSpace
  let base : OnePoint E2 := OnePoint.infty
  let S := TopCat.of (OnePoint E2)
  let K := killHomotopyGroups 3 S base
  let incl := killHomotopyGroupsIncl 3 S base
  let eqv : π_ 2 (OnePoint E2) base ≃* Multiplicative ℤ :=
    (HomotopyGroup.homeomorphMulEquiv e base).trans (AddEquiv.toMultiplicativeRight
      (homotopyGroupSphereAddEquivOfFinrankEq (n := 0) (by simp) (e base)))
  let hLow : ∀ j : ℕ, j ≠ 0 → j < 2 → Subsingleton (π_ j S base) :=
    fun j hj hlt =>
      letI : NeZero j := ⟨hj⟩
      (HomotopyGroup.homeomorphMulEquiv (N := Fin j) e base).toEquiv.subsingleton_congr.mpr
        (subsingleton_homotopyGroup_sphere_of_lt (n := 2) (by simp)
          (by simpa using hlt) (e base))
  { K := K
    zero := incl base
    isK₂ := (isEilenbergMacLaneSpace_killHomotopyGroups 2 S base hLow).of_mulEquiv eqv
    sphere := incl.hom
    sphere_infty := rfl
    sphere_generator := bijective_homotopyGroupMap_killHomotopyGroupsIncl 3 S base (by simp) }

end ExoticS4.ThomModel

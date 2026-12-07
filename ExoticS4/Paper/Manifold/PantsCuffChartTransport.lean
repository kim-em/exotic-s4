import ExoticS4.Lib.Annular.ExteriorSubstitutionFlag
import ExoticS4.Lib.Annular.ExteriorChartHomotopies
import ExoticS4.Paper.Manifold.PantsCuffCollisionFlag
import ExoticS4.Paper.Manifold.PantsCuffDiskAction

/-!
# Exterior chart transport on the U08 pants cuff

The oriented substitution edge carries both the split double dot and its sweep
into the joint chart (F 354–368, 561–576). Inserting a reduced coefficient chart
in the signed one-strand composite produces an explicit primitive on every chain.
-/

namespace ExoticS4.PantsCuffMovie.ChartTransport

open CategoryTheory CategoryTheory.Limits ExoticS4 ExoticS4.Annular
open ExoticS4.PantsCuffMovie.CollisionFlag
noncomputable section

variable (k : Type) [Field k]
local notation "X" => TopCat.of Circle
local notation "S" => charts k X (Fin 2)
local notation "J" => charts k X Unit

/-- An independent target receives the full cuff flag from its vertex maps
and the homotopy on the oriented merger (F 354–368). -/
def placement {F : ChainComplex (ModuleCat k) ℕ} (a : S ⟶ F) (b : J ⟶ F)
    (H : Homotopy a (fold k X ≫ b)) : replacement k X ⟶ F :=
  ExteriorFlag.realize _ a b H

/-- Restrict the merger homotopy to the swept split double dot (F 354–368). -/
def sweptCollision {F : ChainComplex (ModuleCat k) ℕ} (a : S ⟶ F) (b : J ⟶ F)
    (H : Homotopy a (fold k X ≫ b)) : Homotopy (raw k ≫ a) 0 :=
  ExteriorFlag.collision _ a b H _ (by rw [fold_zero, comp_zero])

/-- The edge of the placement recovers the specified homotopy in each
singular degree, with the split-to-joint orientation (F 354–368). -/
theorem placement_edge {F : ChainComplex (ModuleCat k) ℕ} (a : S ⟶ F) (b : J ⟶ F)
    (H : Homotopy a (fold k X ≫ b)) (n : ℕ) :
    HomologicalComplex.homotopyCofiber.inlX (boundary k X) n (n+1) rfl ≫
      (placement k a b H).f (n+1) = H.hom n (n+1) :=
  ExteriorFlag.edge _ _ _ _ _

open Gl2 Gl2.Tangle MatchingModel FoamCat.Reduced PantsCuffMovie.StrandDisk
variable {R : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)] {P : Pigments R}
  (r a : Matching 1)
local notation "K" => matchingCx P (Matching.toArc P k r a)
variable (W : Cx (FoamCat P k (Matching.Evens 1)))
local notation "V" => homComplex W K

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The cuff movie acts on the full coefficient module before extracting
the quantum grading (F 354–368, 578–586). -/
abbrev dotOperator (u : K ⟶ (FoamCat.shiftCx 2).obj K) : Module.End k (V).V :=
  (fillingAction W 2 u).f

/-- Chart insertion in the vanishing signed composite gives a nullhomotopy
whose input-differential term persists on noncycles (F 354–368, 578–586). -/
theorem signed_chart_collision (ht : Transcendental k P.teeVal)
    (f g : K ⟶ (FoamCat.shiftCx 2).obj K) {D : GComplex k}
    (s : GComplex.DeformationRetract (V) D) (x : (V).V) :
    let u := dotOperator k r a W f
    let v := dotOperator k r a W g
    let H : (V).V → (V).V := fun z => -v (s.homotopy (u z))
    (V).d (H x) + H ((V).d x) = v (s.embed.f (s.project.f (u x))) := by
  let u := dotOperator k r a W f
  let v := dotOperator k r a W g
  have hu (z : (V).V) : u ((V).d z) = (V).d (u z) := (fillingAction W 2 f).comm_apply z
  have hv (z : (V).V) : v ((V).d z) = (V).d (v z) := (fillingAction W 2 g).comm_apply z
  have eqn := congrArg v (s.contract (u x))
  change v ((V).d (s.homotopy (u x)) + s.homotopy ((V).d (u x))) =
    v (u x - s.embed.f (s.project.f (u x))) at eqn
  rw [map_add, map_sub, show v (u x) = 0 from signed_movies_twice ht r a W f g x,
    zero_sub] at eqn
  change (V).d (-v (s.homotopy (u x))) + -v (s.homotopy (u ((V).d x))) = _
  rw [map_neg, ← hv, hu, ← neg_add, eqn, neg_neg]

end

end ExoticS4.PantsCuffMovie.ChartTransport

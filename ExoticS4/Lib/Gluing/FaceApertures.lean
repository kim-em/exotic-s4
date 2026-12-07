module

public import ExoticS4.Lib.Gluing.CutGeometry
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Opening a lifted link at a finite list of input balls

F 313–324, 354–374. An oriented four-dimensional chart adapted to the
cut height parametrizes an oriented three-ball in the face at height zero.
Use the ball of radius one half, leaving a product annulus on both sides.
In this presentation the normal equation, collapse and Thom path are
constant in the radial coordinate on that annulus.
-/

@[expose] public noncomputable section

namespace ExoticS4.CutTangle

open Set Metric CategoryTheory
open scoped unitInterval

variable {X : ClosedSmooth4} {cut : Cut X} {T : ThomModel}

/-- Angular directions in the equator of the adapted four-chart (F 313–324). -/
abbrev Direction := {u : E4 // u 0 = 0 ∧ ‖u‖ = 1}

/-- A three-ball in the face, thickened in the positive height direction to
fix its orientation (F 313–324). -/
structure InputChart (o : X.Orientation) (cut : Cut X) where
  /-- Enlarged oriented chart, with the zeroth coordinate normal to the cut. -/
  chart : E4 → X
  oriented : IsBallChart o chart
  height : ∀ z ∈ closedBall (0 : E4) 1, cut.f (chart z) = z 0

/-- One collared input of a filled, lifted tangle (F 313–324). -/
structure Aperture (o : X.Orientation) (t : CutTangle cut T) extends InputChart o cut where
  /-- The physical points of the product annulus in the cutting face. -/
  shell : I → Direction → cut.Face
  shell_eq : ∀ s u, (shell s u).val = chart (((1 + (s : ℝ)) / 3) • u.val)
  /-- Half the number of ends on the input sphere. -/
  pairs : ℕ
  /-- Ordered, distinct directions of the actual strands in the chart. -/
  ends : Fin (2 * pairs) ↪ Direction
  strands : ∀ s u, shell s u ∈ t.surface.carrier ↔ u ∈ range ends
  normal : ∀ s u, t.surface.f (shell s u) = t.surface.f (shell 0 u)
  collapse : ∀ s u, t.lift.collapse (shell s u) = t.lift.collapse (shell 0 u)
  path : ∀ s u v, t.lift.path (v, shell s u) = t.lift.path (v, shell 0 u)

/-- Coordinates of the actual closed three-dimensional input (F 313–324). -/
abbrev InputPoint := {z : E4 // z 0 = 0 ∧ ‖z‖ ≤ 1 / 2}

/-- Parametrization in the cutting face, restricted to the input ball (F 313–324). -/
def InputChart.point {o : X.Orientation} (c : InputChart o cut) (z : InputPoint) : cut.Face :=
  have h : z.val ∈ Metric.closedBall (0 : E4) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (z.property.2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  ⟨c.chart z, (c.height _ h).trans z.property.1⟩

/-- The retained complement contains every marked input sphere (F 313–324). -/
def retained {o : X.Orientation} (cs : List (InputChart o cut)) : Set cut.Face :=
  {p | ∀ c ∈ cs, ∀ z : InputPoint, ‖z.val‖ < 1 / 2 → c.point z ≠ p}

namespace Aperture

variable {o : X.Orientation} {t : CutTangle cut T} (a : Aperture o t)

/-- Image of the closed input ball, including its marked boundary (F 313–324). -/
def closedInput : Set X := a.chart '' {z | z 0 = 0 ∧ ‖z‖ ≤ 1 / 2}

/-- Image of the open input ball (F 313–324). -/
def openInput : Set X := a.chart '' {z | z 0 = 0 ∧ ‖z‖ < 1 / 2}

theorem openInput_subset : a.openInput ⊆ a.closedInput :=
  image_mono fun _ h => ⟨h.1, h.2.le⟩

end Aperture

/-- A physical, ordered aperture configuration on one specified lifted link
(F 313–324, 358–370). -/
structure Apertures (o : X.Orientation) (t : CutTangle cut T) where
  /-- Number of input balls. -/
  n : ℕ
  /-- The parametrized collared inputs. -/
  ball : Fin n → Aperture o t
  disjoint : Pairwise (Function.onFun Disjoint fun i => (ball i).closedInput)

namespace Apertures

variable {o : X.Orientation} {t : CutTangle cut T}

/-- The nullary presentation retains the entire lifted link (F 354–357). -/
def empty : Apertures o t := ⟨0, Fin.elim0, fun i => i.elim0⟩

/-- Substitution from fine to coarse apertures. A retained input keeps the
same chart; every proper input has clearance inside its enclosing ball.
The complement and every inserted tangle are read from the same link
(F 313–324, 354–370). -/
instance : Preorder (Apertures o t) where
  le a b := ∀ i, ∃ j, a.ball i = b.ball j ∨ (a.ball i).closedInput ⊆ (b.ball j).openInput
  le_refl _ i := ⟨i, Or.inl rfl⟩
  le_trans a b c h k i :=
    let ⟨j, hij⟩ := h i
    let ⟨l, hjl⟩ := k j
    ⟨l, hij.elim (fun eq => eq ▸ hjl)
      (fun sub => Or.inr (hjl.elim (fun eq => eq ▸ sub)
        (fun sub' => sub.trans ((b.ball j).openInput_subset.trans sub'))))⟩

/-- Filling all inputs is the arrow from the nullary presentation (F 358–370). -/
theorem empty_le (a : Apertures o t) : empty ≤ a := fun i => i.elim0

end Apertures
end ExoticS4.CutTangle

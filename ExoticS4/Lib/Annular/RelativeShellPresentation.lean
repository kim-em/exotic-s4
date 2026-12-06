module

public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Mathlib.Tactic.FunProp

/-!
# Relative obstruction to retaining an auxiliary ball

A constant unary exterior admits a boundary family of two-vertex presentations:
place an extra ball with empty nullary filling halfway along the parameter direction.
Its center runs around the genuine input. Forgetting the auxiliary vertex gives the
same exterior at every parameter. Retaining it over the parameter ball would extend
the direction of the difference of the two centers. This concerns the relative
presentation test for F l.319–324, 385–398; the aritywise test in F retains only
the genuine input.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.RelativeShellPresentation

open Metric Set

/-- Euclidean coordinates for the chamber and the parameter disk. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- Closed three-dimensional parameter disk. -/
abbrev Ball := closedBall (0 : Space) 1
/-- Directions parametrizing the boundary presentations. -/
abbrev Boundary := sphere (0 : Space) 1

/-- Include a parameter direction as a point of the closed parameter ball. -/
def boundaryPoint (u : Boundary) : Ball := ⟨u.val, sphere_subset_closedBall u.property⟩

/-- Two labelled positive round ports in the open unit chamber. Their parametrizations
are positive similarities with the standard direction frame (F l.313–319). -/
structure Ports where
  /-- Center of the genuine input retained after sewing. -/
  input : Space
  /-- Center of the input receiving the empty nullary operation. -/
  auxiliary : Space
  /-- Radius of the genuine input ball. -/
  inputRadius : ℝ
  /-- Radius of the auxiliary input ball. -/
  auxRadius : ℝ
  input_pos : 0 < inputRadius
  aux_pos : 0 < auxRadius
  input_inside : ‖input‖ + inputRadius < 1
  aux_inside : ‖auxiliary‖ + auxRadius < 1
  separate : inputRadius + auxRadius < ‖auxiliary - input‖

/-- The nullary child has empty tangle and empty boundary configuration.
Substitution forgets its ball, leaving the origin input of radius one eighth
(F l.319–324). -/
def boundaryPorts (u : Boundary) : Ports where
  input := 0
  auxiliary := (2 : ℝ)⁻¹ • u.val
  inputRadius := 1 / 8
  auxRadius := 1 / 8
  input_pos := by norm_num
  aux_pos := by norm_num
  input_inside := by norm_num
  aux_inside := by norm_num [norm_smul, mem_sphere_zero_iff_norm.mp u.property]
  separate := by norm_num [norm_smul, mem_sphere_zero_iff_norm.mp u.property]

/-- Sewing the empty child into the auxiliary port retains just the genuine ball on
these empty tangles. The ordered direction frame is the identity throughout. -/
def sewEmpty (p : Ports) : Space × ℝ := (p.input, p.inputRadius)

/-- The sewn boundary family extends as the constant parametrized ball over the disk. -/
theorem sewEmpty_boundary (u : Boundary) : sewEmpty (boundaryPorts u) = (0, 1 / 8) := rfl

/-- Retaining two continuously readable centers already obstructs the relative lift,
including for nonlinear, shrinking, or otherwise varying input charts (F l.385–398). -/
theorem no_distinct_center_extension (a b : C(Ball, Space))
    (ha : ∀ u, a (boundaryPoint u) = (boundaryPorts u).input)
    (hb : ∀ u, b (boundaryPoint u) = (boundaryPorts u).auxiliary) :
    ¬ ∀ p, b p ≠ a p := fun h ↦
  let d := b - a
  let dir : C(Ball, Boundary) :=
    ⟨fun p ↦ ⟨‖d p‖⁻¹ • d p, mem_sphere_zero_iff_norm.mpr
      (norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr (h p)))⟩,
      ((d.continuous.norm.inv₀ (fun p ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h p)))).smul
        d.continuous).subtype_mk _⟩
  let r : C(TopCat.disk.{0} 3, TopCat.diskBoundary.{0} 3) :=
    Homeomorph.ulift.symm.toContinuousMap.comp (dir.comp Homeomorph.ulift.toContinuousMap)
  (TauCeti.noRetraction_diskBoundary 3).false
    ⟨TopCat.diskBoundaryInclusion 3, TopCat.ofHom r, by
      ext u
      apply ULift.ext
      apply Subtype.ext
      change ‖d (boundaryPoint u.down)‖⁻¹ • d (boundaryPoint u.down) = u.down.val
      norm_num [d, ha, hb, boundaryPorts, norm_smul, smul_smul,
        mem_sphere_zero_iff_norm.mp u.down.property]⟩

/-- Even round presentations of the empty tangle fail the strict relative
extension test. Larger models with continuously recoverable distinct centers
are ruled out by `no_distinct_center_extension` itself. -/
theorem no_relative_ports :
    ¬ ∃ P : Ball → Ports, Continuous (fun p ↦ (P p).input) ∧
      Continuous (fun p ↦ (P p).auxiliary) ∧ ∀ u, P (boundaryPoint u) = boundaryPorts u :=
  fun ⟨P, ha, hb, hP⟩ ↦ no_distinct_center_extension
    ⟨_, ha⟩ ⟨_, hb⟩ (fun u ↦ congrArg Ports.input (hP u))
    (fun u ↦ congrArg Ports.auxiliary (hP u))
    (fun p he ↦ (norm_pos_iff.mp ((add_pos (P p).input_pos (P p).aux_pos).trans
      (P p).separate)) (sub_eq_zero.mpr he))

end ExoticS4.Annular.RelativeShellPresentation

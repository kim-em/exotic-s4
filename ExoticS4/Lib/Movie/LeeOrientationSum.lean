module

public import ExoticS4.Lib.Movie.LeeFilling
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The component formula for unfiltered Lee evaluation

Ren–Willis equations (11) and (12) (HTML l.428–438) give the matrix in the
canonical orientation basis. Here the boundary incidences come from the
actual filling. Reversing a component changes the sign of its local base
from two to minus two. Euler numbers are evaluated using the rational Betti
numbers of the component. The comparison to signed foam movies and the
topological Euler gluing theorem are separate obligations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

variable {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)

/-- Coefficient functions on the orientations of the framed link. A component
marked true has the opposite orientation (Ren–Willis l.403–421). -/
abbrev Label (L : FramedLink) := (LinkComponent L → Bool) → ℚ

/-- Euler number of a sheet, from the ordinary rational Betti numbers in
dimensions 0, 1 and 2. Identifying this number with a finite cellular
Euler characteristic requires the finite-type comparison. -/
def sheetEuler (c : Sheet F) : ℤ :=
  let X := {x : F.surface.carrier // ConnectedComponents.mk x = c}
  (TauCeti.bettiNumber ℚ X 0 : ℤ) - TauCeti.bettiNumber ℚ X 1 + TauCeti.bettiNumber ℚ X 2

/-- The integer in Ren–Willis equation (12), using the incidence of each
boundary circle. The incoming sum ranges over circles in all input balls.
Exact division in the surface formula uses evenness of the numerator. -/
def exponent (out : LinkComponent L → Sheet F) (c : Sheet F) : ℤ :=
  (-(sheetEuler F c) + (Nat.card {z // out z = c} : ℤ) -
    Nat.card {z : (i : Fin F.n) × LinkComponent (F.link i) // inputSheet F z.1 z.2 = c}) / 2

attribute [local instance] finite_sheet

open Classical in
/-- Weight of a single orientation of the whole sheet, including unconstrained
closed components (Ren–Willis l.428–438). -/
def weight (out : LinkComponent L → Sheet F) (s : Sheet F → Bool) : ℚ :=
  letI := Fintype.ofFinite (Sheet F)
  ∏ c, (if s c then (-2 : ℚ) else 2) ^ exponent F out c

open Classical in
/-- A multilinear operation on the labels of the actual boundary links. Each
surface orientation samples the incident input orientations and contributes
only to its own output orientation (Ren–Willis l.428–438, F l.1294–1306). -/
def operationAt (out : LinkComponent L → Sheet F) :
    ((i : Fin F.n) → Label (F.link i)) →ₘₗ[ℚ] Label L :=
  letI := Fintype.ofFinite (Sheet F)
  ∑ s : Sheet F → Bool,
    (MultilinearMap.mkPiRing ℚ (Fin F.n)
      (fun o => if s ∘ out = o then weight F out s else 0 : Label L)).compLinearMap
        fun i => LinearMap.proj (s ∘ inputSheet F i)

/-- The candidate Lee filling map on canonical orientation coordinates. -/
def operation := operationAt F (endRadius F).outputSheet

/-- Every conical cutoff calculates the same multilinear map. -/
theorem operation_eq (e : EndRadius F) : operation F = operationAt F e.outputSheet :=
  congrArg (operationAt F) ((endRadius F).outputSheet_eq e)

open Classical in
/-- The matrix element on arbitrary input label functions. The empty product
also covers fillings without input balls (Ren–Willis l.406–410, 428–438). -/
theorem operation_apply (e : EndRadius F) (v : ∀ i, Label (F.link i)) (o : LinkComponent L → Bool) :
    letI := Fintype.ofFinite (Sheet F)
    operation F v o = ∑ s : Sheet F → Bool,
      (∏ i, v i (s ∘ inputSheet F i)) *
        (if s ∘ e.outputSheet = o then weight F e.outputSheet s else 0) := by
  rw [operation_eq F e]
  classical
  let := Fintype.ofFinite (Sheet F)
  simp [operationAt, MultilinearMap.mkPiRing_apply, Finset.sum_apply]

/-- Evaluate an actual labelled ball filling on its own tuple of orientation
coordinates (F l.203–210, 1294–1306). -/
def evaluate (B : BallFilling Label L) : Label L := operation B B.label

theorem evaluate_update_add (B : BallFilling Label L) (i : Fin B.n)
    (u v : Label (B.link i)) :
    evaluate (B.updateLabel i (u + v)) =
      evaluate (B.updateLabel i u) + evaluate (B.updateLabel i v) :=
  (operation B).map_update_add B.label i u v

theorem evaluate_update_smul (B : BallFilling Label L) (i : Fin B.n)
    (a : ℚ) (v : Label (B.link i)) :
    evaluate (B.updateLabel i (a • v)) = a • evaluate (B.updateLabel i v) :=
  (operation B).map_update_smul B.label i a v

/-- The empty filling in the standard ball evaluates to the rational vacuum
(Ren–Willis Proposition 2.8(1), HTML l.406–410). -/
theorem evaluate_emptyBall : evaluate (Filling.emptyBall Label) = 1 := by
  classical
  let B := Filling.emptyBall Label
  have hempty : IsEmpty (Sheet B) := ConnectedComponents.isEmpty_iff_isEmpty.mpr
    (inferInstanceAs (IsEmpty (∅ : Set E4)))
  have hout : IsEmpty (LinkComponent FramedLink.empty) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr ⟨fun z => z.property.1⟩
  funext o
  change operation B B.label o = 1
  rw [operation_apply B (endRadius B)]
  let := Fintype.ofFinite (Sheet B)
  have : IsEmpty (Fin B.n) := inferInstanceAs (IsEmpty (Fin 0))
  let : Unique (Sheet B → Bool) := uniqueOfSubsingleton (fun _ => false)
  simp only [Fintype.sum_unique, Fintype.prod_empty, Subsingleton.elim (_ ∘ _) o,
    ite_true, one_mul, weight]

end ExoticS4.Movie.LeeFilling

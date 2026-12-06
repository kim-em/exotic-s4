module

public import ExoticS4.Lib.Movie.R3FramedEndpoints
public import ExoticS4.Lib.Movie.R3OrientedStrips

/-!
# A placed reading on the grouped R3 boundary

F 1272–1283; ETW 1473–1483, 1622–1626. Evaluate the two transverse
height orders and both temporal directions at the framed braid endpoints.
The selected map on other vertices is the existing Gaussian lift. The
independent completed-strip comparison below is on its oriented block.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie.R3Placement

open CategoryTheory Gl2.Tangle MovieTool.R3Input MovieTool.R3Placement
open ExceptionalQuadruple (Plane)
open scoped ContDiff

/-- An orientation-preserving placement in the evaluation plane. The inverse
transports both transverse coordinates in the normal germ. -/
structure Chart where
  /-- Underlying bijection on the diagram plane. -/
  plane : Plane ≃ Plane
  /-- Smooth placement of the whole still. -/
  smooth : ContDiff ℝ ∞ plane
  /-- Smooth return to the reference coordinates. -/
  smooth_inv : ContDiff ℝ ∞ plane.symm
  /-- The placed crossing agrees with the orientation of the evaluation plane. -/
  positive : ∀ p, 0 < jacobian (fderiv ℝ plane p)

/-- The normalized reference plane is itself an allowed placement. -/
def referenceChart : Chart where
  plane := Equiv.refl _
  smooth := contDiff_id
  smooth_inv := contDiff_id
  positive p := by
    change 0 < jacobian (fderiv ℝ id p)
    norm_num [fderiv_id, jacobian, ExceptionalQuadruple.planarDet]

/-- No additional phase enters the crossing determinant in a curved
orientation-preserving chart. -/
theorem placed_positive_iff (c : Chart) (s y : ℝ) (hy : y ^ 2 < 1 / 16) (i j : Fin 3)
    (meet : horizontal s y i = horizontal s y j) :
    0 < ExceptionalQuadruple.planarDet
      (deriv (fun v => c.plane (horizontal s v i, v)) y)
      (deriv (fun v => c.plane (horizontal s v j, v)) y) ↔
    0 < ExceptionalQuadruple.planarDet (tangent false i) (tangent false j) := by
  rw [placed_determinant c.plane s y hy i j meet (c.smooth.differentiable (by simp) _),
    mul_pos_iff_of_pos_left (c.positive _)]

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- A grouped event at its exact decorated endpoints. Its model carries the
plane chart, the two graph smoothings, and the depth/word choices of the
full three-sheeted tube. -/
inductive Grouped : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type where
  | braid (b left : Bool) (ref : Fin 3 → ℤ) (place : Chart) (src tgt : Smoothing) :
      Grouped (boundary fun _ => true) .reidemeisterThree (framed left b ref) (framed (!left) b ref)

/-- The local vocabulary for these placed R3 generators. -/
def groupedTemplates : LocalTemplates P k Empty where
  additional := Grouped
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- Supply the actual chart, ordered graph strips and framed transport. -/
def groupedTemplate (b left : Bool) (ref : Fin 3 → ℤ) (place : Chart) (src tgt : Smoothing) :
    AdditionalTemplate (groupedTemplates (P := P) (k := k)) (boundary fun _ => true)
      .reidemeisterThree (framed left b ref) (framed (!left) b ref) :=
  ⟨transport left b ref, .braid b left ref place src tgt⟩

/-- Evaluate the full cube at its actual diagram endpoints. The primitive
comparison tests its scaling separately from this choice of representative. -/
def groupedMap {C : Type} {B : DiagramBoundary C} {kind : AdditionalKind Empty}
    {D E : FramedDiagram P k B} : Grouped B kind D E → (D.diagram.complex ⟶ E.diagram.complex)
  | .braid b true _ _ _ _ => (braidEquiv b).hom
  | .braid b false _ _ _ _ => (braidEquiv b).inv

/-- Exact chart entries of both evaluated generators. The independent test
uses the membership of the nine physical marks in the placed smooth strips. -/
theorem grouped_primitive (place : Chart) (A B : Smoothing) (b : Bool) (ref : Fin 3 → ℤ) :
    entry place.plane.toEmbedding A B =
      (forwardEntry (p := b) (q := b) (r := b) (groupedMap
        (groupedTemplate (P := P) (k := k) b true ref place A B).model)).val ∧
    entry place.plane.toEmbedding B A =
      (backwardEntry (p := b) (q := b) (r := b) (groupedMap
        (groupedTemplate (P := P) (k := k) b false ref place B A).model)).val :=
  uniform_entries place.plane.toEmbedding A B b

end ExoticS4.Movie.R3Placement

module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingDotMovement
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryClosedBindings
public import ExoticS4.Lib.Gl2.Blanchet.WebTubeDetachment

/-!
# A whole-circle join of the red-tube filling and its reflection

Sew the blue boundary circles in BHPW (2.9), leaving the red boundary
circles available for closing. This tests the ordered circular binding in
a marked whole-circle context (BHPW l.478–487, 500–513, 597–627).
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.TubeCircleJoin

open ExoticS4.Gl2.Blanchet

private def sewColor (positive red : Bool) {C : Type} [Fintype C]
    (circle : C ↪ TubeDetachment.web.CircleOf red) :
    MarkedSewing (TubeDetachment.attached positive)
      (TubeDetachment.attached positive).reverse red where
  Circle := C
  Interval := Empty
  circleLeft := circle
  circleRight := circle
  marksLeft _ := 0
  marksRight _ := 0
  intervalLeft := Function.Embedding.ofIsEmpty
  intervalRight := Function.Embedding.ofIsEmpty
  separatedLeft v := v.elim
  separatedRight v := v.elim

private def blueCircle : Unit ↪ TubeDetachment.web.CircleOf false :=
  ⟨fun _ => ⟨.inl (), rfl⟩, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The whole-blue-circle sewing retains both original red boundary
circles (BHPW l.504–513, 597–627). -/
def sewing (positive : Bool) :
    MarkedWebSewing (TubeDetachment.attached positive)
      (TubeDetachment.attached positive).reverse where
  sewing
    | false => sewColor positive false blueCircle
    | true => sewColor positive true (Function.Embedding.ofIsEmpty (α := Empty))
  Vertex := Empty
  vertexLeft := Function.Embedding.ofIsEmpty
  vertexRight := Function.Embedding.ofIsEmpty
  ends := Function.Embedding.ofIsEmpty
  ends_left v := v.elim
  ends_right v := v.elim
  ports_left p := by
    rcases p with ⟨red, e, _⟩
    cases red <;> exact Empty.elim e
  ports_right p := by
    rcases p with ⟨red, e, _⟩
    cases red <;> exact Empty.elim e

/-- The circle join has no common trivalent vertices
(BHPW l.504–513, 597–627). -/
theorem compatible (positive : Bool) : (sewing positive).Compatible :=
  fun v => Empty.elim v

/-- The ordered binding sides of each color (BHPW l.478–487, 597–627). -/
local instance (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _

/-- The actual sewn cut boundary (BHPW l.478–487, 597–627). -/
local instance (positive red : Bool) :
    Fintype ((((sewing positive).webPrefoam (compatible positive)).corners red).Boundary
      ((sewing positive).webPrefoam (compatible positive)).BindingCircle) :=
  (((sewing positive).webPrefoam (compatible positive)).corners red).instFintypeBoundaryOfFinite _

/-- The cut boundary of the reflected tube (BHPW l.478–487, 597–627). -/
local instance (positive red : Bool) :
    Fintype (((TubeDetachment.attached positive).reverse.corners red).Boundary
      (TubeDetachment.attached positive).reverse.BindingCircle) :=
  ((TubeDetachment.attached positive).reverse.corners red).instFintypeBoundaryOfFinite _

/-- The original marked boundary pieces of the tube (BHPW l.478–487, 597–627). -/
local instance (positive red : Bool) :
    Fintype (WebPrefoam.MarkedBoundary.Segment (TubeDetachment.attached positive) red
      ((sewing positive).sewing red).circleLeft ((sewing positive).sewing red).marksLeft) :=
  Fintype.ofFinite _

/-- The original marked boundary pieces of the reflected tube (BHPW l.478–487, 597–627). -/
local instance (positive red : Bool) :
    Fintype (WebPrefoam.MarkedBoundary.Segment (TubeDetachment.attached positive).reverse red
      ((sewing positive).sewing red).circleRight ((sewing positive).sewing red).marksRight) :=
  Fintype.ofFinite _

/-- Whole-circle sewing contributes zero Euler correction on each
sewn facet (BHPW (2.18)–(2.19), l.597–620). -/
theorem eulerChar (positive red : Bool) (K : ((sewing positive).sewing red).Facet) :
    (((sewing positive).webPrefoam (compatible positive)).surface red).toNilPreFoam.eulerChar K =
      PartialSewing.facetSum ((sewing positive).sewing red).leftPiece
        ((sewing positive).sewing red).rightPiece
        ((sewing positive).sewing red).leftSurface ((sewing positive).sewing red).rightSurface
        ((TubeDetachment.attached positive).surface red).toNilPreFoam.eulerChar
        ((TubeDetachment.attached positive).reverse.surface red).toNilPreFoam.eulerChar K := by
  let _ : IsEmpty ((sewing positive).sewing red).Interval := by
    cases red <;> exact inferInstanceAs (IsEmpty Empty)
  simpa [PartialSewing.intervalCount] using
    (sewing positive).webPrefoam_eulerChar (compatible positive) red K

/-- Dot movement at the original circular binding lies in both
actual closure radicals after sewing the blue boundary circles
(BHPW l.500–513, 597–627, 728–767). -/
theorem dotMovement_mem_radicals (positive : Bool) (R : Type*) [CommRing R] :
    (sewing positive).contextualBindingDotRelation (compatible positive) R (.inl ()) ∈
      ((sewing positive).webPrefoam (compatible positive)).webRadical R ⊓
        ((sewing positive).webPrefoam (compatible positive)).webClosingRadical R :=
  (sewing positive).contextualBindingDotRelation_mem_radicals (compatible positive) R (.inl ())

/-- The complementary binding comparison applies after the circular
sewing against any test on the remaining boundary
(BHPW l.478–487, 504–513, 597–627, 728–774). -/
def closedBindingEquiv (positive : Bool) (H : WebPrefoam (sewing positive).outputWeb)
    (hH : ((sewing positive).webPrefoam (compatible positive)).BlueCornersCompatible H) :
    (((sewing positive).webPrefoam (compatible positive)).closedWebComposite H hH).Binding ≃
      ((TubeDetachment.attached positive).closedWebComposite
        ((sewing positive).complementaryPrefoam (compatible positive) H hH)
        ((sewing positive).complementaryPrefoam_blueCornersCompatible
          (compatible positive) H hH)).Binding :=
  (sewing positive).complementaryClosedBindingEquiv (compatible positive) H hH

/-- The whole-circle join has no marked sewing intervals in either color
(BHPW l.504–513, l.616–627). -/
theorem sewingInterval_isEmpty (positive red : Bool) :
    IsEmpty ((sewing positive).sewing red).Interval := by
  cases red <;> exact ⟨fun a => a.elim⟩

end ExoticS4.Movie.TubeCircleJoin

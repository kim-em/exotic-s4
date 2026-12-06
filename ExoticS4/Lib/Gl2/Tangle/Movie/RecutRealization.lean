/- Required geometric realization of finite recuts (F l.582–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutGeometry

/-!
# Handoff to the geometric event worker

This interface is an obligation, with no instance or existence theorem. In the
geometric implementation of `LocalTemplates`, `geometry.model` must contain the
actual boundary-fixed framed planar path, its independently protected blue end
collars, unchanged exterior and transported full normal germs. A component
permutation or numerical ledger cannot implement that model. The independent
geometric evaluator must agree up to chain homotopy with the *computed* finite
cylinder. Defining the geometric evaluator to be that cylinder does not establish
geometric realization.

Offsets are separate at the two ends: MM7 e1 changes the raw presentation and
uses offsets 0 and 1. They cannot be erased by a common-offset convention.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie
open CategoryTheory Gl2.Tangle
variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {Label : Type}

/-- Precise gm1 obligation for one finite recut, including its framing offsets.
`evaluate` is supplied by the geometric implementation, independently of `r`. -/
structure RecutRealization (T : LocalTemplates P k Label) {C : Type}
    {B : DiagramBoundary C} (D E : FramedDiagram P k B) (n m : ℤ)
    {K L : Cx (FoamCat P k C)} (r : MovieTool.CubeRecut K L)
    (evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)) where
  /-- Exact source normalization, including a written shift by zero if needed. -/
  source : K = (FoamCat.shiftCx n).obj D.diagram.complex
  /-- Exact target normalization; no arbitrary endpoint isomorphism is accepted. -/
  target : L = (FoamCat.shiftCx m).obj E.diagram.complex
  /-- Chosen actual oriented/framed path in the geometric template implementation. -/
  geometry : AdditionalTemplate T B .planarIsotopy D E
  /-- The geometric cylinder realizes exactly the finite signed recut cylinder. -/
  cylinder : Cx.Homotopic (evaluate geometry) r.iso.hom

end ExoticS4.Movie

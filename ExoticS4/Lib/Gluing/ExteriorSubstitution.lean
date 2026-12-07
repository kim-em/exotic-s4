module

public import ExoticS4.Lib.Annular.PerverseDG
public import ExoticS4.Lib.Gluing.FaceApertures
public import ExoticS4.Lib.Interfaces.Gl2Disk
public import ExoticS4.Lib.Strict.DGBicat
public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic

/-!
# Exterior substitution on a cutting face

In F 354–374 the exterior is contravariant in a list of input colors and the disk
category is covariant. We describe a cocone on a supplied model of these two
actions by using their right and coCartesian fibrations over the same envelope.
An object of their pullback is an exterior with a disk coefficient. A coCartesian
edge over the exterior replaces that coefficient by its directed substitution.
The image of this edge is an equivalence; the substitution functor on disk
coefficients need not itself be an equivalence.

The dg nerve retains the higher comparisons. Formal internal translates allow
one to read different quantum degrees in the same nerve. On each fiber the map
of nerves is induced by a bigraded dg functor. The geometric construction of
the envelope and its actions and the universal property of the perfect coend
are additional tasks.
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

variable {k : Type} [Field k]

/-- The enhanced category with internal translates, used to record simplices
of substitution coherences (F 354–368). -/
abbrev DGCat.substitutionNerve (A : DGCat k) : SSet :=
  TauCeti.dgNerve k (DGCat.InternalTranslate A)

/-- Generator tuples for a finite list of disk colors (F 358–370).
The empty tensor has values in the supplied model of the perfect unit. -/
def diskTensorTerms (D : Gl2DiskTheory k) (unit : DGCat k) (ms : List ℕ) : DGCat k :=
  ms.foldr (fun m A => (D.disk m).tensor A) unit

/-- Input diagram for F 354–374. The right fibration encodes the space-valued
exterior weight, and the coCartesian fibration its covariant disk coefficients.
The list records half the number of signed ends on each input, independently
of the additional framing and lift data carried by the colors of the envelope. -/
structure ExteriorDiskDiagram (k : Type) [Field k] where
  /-- Symmetric monoidal envelope, restricted to arrows that use every input. -/
  envelope : SSet
  [envelopeCategory : SSet.Quasicategory envelope]
  /-- Space-valued exterior right module in its category-of-elements presentation. -/
  exteriors : SSet
  /-- Projection to the list of input colors. -/
  weight : exteriors ⟶ envelope
  [rightFibration : SSet.RightFibration weight]
  /-- Total category of the disk action on finite lists. -/
  disks : SSet
  /-- The disk action transports coefficients along substitutions. -/
  coefficients : disks ⟶ envelope
  [diskFibration : SSet.CoCartesianFibration coefficients]
  /-- Half the number of ends on each ball in an input profile. -/
  ends : envelope _⦋0⦌ → List ℕ
  /-- Profile with no input balls. -/
  nil : envelope _⦋0⦌
  ends_nil : ends nil = List.nil
  profiles : Function.Surjective ends
  /-- Local Khovanov categories of the disk colors (F 354–357). -/
  localDisk : Gl2DiskTheory k
  /-- Coefficient category at an input profile. -/
  term : envelope _⦋0⦌ → DGCat k
  /-- Identification in the chosen fiber models, including all higher simplices. -/
  fiberModel : ∀ b, (term b).substitutionNerve ≅ (SSet.fiber coefficients b : SSet)
  /-- Tensor products of disk coefficients in the completed term. -/
  tuple : ∀ b, DGCat.DGFunctor (diskTensorTerms localDisk (term nil) (ends b)) (term b)
  tuple_ff : ∀ b, (tuple b).IsQuasiFullyFaithful
  tuple_generate : ∀ b, (term b).Generates (Set.range (tuple b).obj)
  /-- The ground field in the perfect empty tensor (F 301–311, 358–368). -/
  scalar : DGCat.DGFunctor (DGCat.ofAlgebra k) (term nil)
  scalar_ff : scalar.IsQuasiFullyFaithful
  scalar_generate : (term nil).Generates (Set.range scalar.obj)
  /-- A representative of zero in the perfect empty tensor. Its identity
  is null-homotopic, allowing a contractible complex as the representative. -/
  zeroTerm : (term nil).Obj
  zero_exact : ∃ v, ((term nil).Hom zeroTerm zeroTerm).d v = (term nil).id zeroTerm

namespace ExteriorDiskDiagram

variable (D : ExteriorDiskDiagram k)

/-- Decorated exteriors in the common envelope (F 358–368). -/
abbrev decorated := pullback D.weight D.coefficients

/-- Fixing an exterior leaves exactly its disk coefficients (F 358–368). -/
def atExterior (e : D.exteriors _⦋0⦌) :
    (D.term (D.weight.app _ e)).substitutionNerve ⟶ D.decorated :=
  pullback.lift (SSet.const e) ((D.fiberModel _).hom ≫ (SSet.fiber D.coefficients _).ι)
    (by simp only [SSet.const_comp, Category.assoc, SSet.fiber.ι_comp, SSet.comp_const])

end ExteriorDiskDiagram

/-- A coherent exterior cocone on a supplied disk diagram (F 354–374).
The pullback keeps parameter simplices as well as noninvertible disk arrows. -/
structure ExteriorCocone (D : ExteriorDiskDiagram k) (C : DGCat k) where
  /-- Evaluation on decorated exteriors and on every simplex of substitutions. -/
  read : D.decorated ⟶ C.substitutionNerve
  balance : ∀ {x y} (u : SSet.Edge x y),
    u.IsCoCartesian (pullback.fst D.weight D.coefficients) → (u.map read).IsEquivalence
  /-- The disk-to-face dg functor at this exterior. -/
  place : ∀ e, DGCat.DGFunctor (D.term (D.weight.app _ e)) C
  place_eq : ∀ e, D.atExterior e ≫ read = (place e).perverseFunctor.mapDGNerve

/-- Mark the nullary exteriors by the actual lifted links in this cut (F 354–374).
Both their objects and the local disk functors belong to the same cocone. -/
structure FaceExteriorSubstitution {X : ClosedSmooth4} (o : X.Orientation)
    (cut : Cut X) (T : ThomModel) (C : DGCat k) (obj : CutTangle cut T → C.Obj) where
  /-- The exterior and disk actions used by this cutting face. -/
  diagram : ExteriorDiskDiagram k
  /-- The coherent evaluation of their decorated exteriors. -/
  cocone : ExteriorCocone diagram C
  /-- Physical input charts at each exterior vertex (F 313–324). -/
  charts : diagram.exteriors _⦋0⦌ → List (CutTangle.InputChart o cut)
  chart_count : ∀ e, (charts e).length = (diagram.ends (diagram.weight.app _ e)).length
  /-- The retained sheet, framing germ and integral trivialization (F 223–236). -/
  sheet : ∀ e, SurfaceData (CutTangle.retained (charts e))
  /-- The marked normal collapse and its integral Thom path on the retained sheet (F 223–236). -/
  lift : ∀ e, FramedLift T (sheet e)
  /-- A physical lifted link as an exterior of the empty input profile. -/
  link : CutTangle cut T → (SSet.fiber diagram.weight diagram.nil : SSet) _⦋0⦌
  at_link : ∀ t, (cocone.place (link t).val).obj
    ((SSet.fiber.app_coe_obj₀ diagram.weight (link t)).symm ▸ diagram.scalar.obj ()) = obj t

  /-- Opening a filled physical link in any sequence of nested marked apertures.
  Vertices contain the disk coefficients of the restrictions; inner faces compose
  substitutions, and outer faces retain the indicated subflag (F 358–370). -/
  opened : ∀ t : CutTangle cut T, nerve (CutTangle.Apertures o t) ⟶ diagram.decorated
  opened_profile : ∀ t (a : CutTangle.Apertures o t), diagram.ends
    ((opened t ≫ pullback.fst _ _ ≫ diagram.weight).app _ (nerveEquiv.symm a)) =
      List.ofFn (fun i => (a.ball i).pairs)
  opened_charts : ∀ t (a : CutTangle.Apertures o t),
    let e := (opened t ≫ pullback.fst _ _).app (Opposite.op ⦋0⦌) (nerveEquiv.symm a)
    (charts e).map CutTangle.InputChart.point =
      List.ofFn (fun i => (a.ball i).toInputChart.point)
  opened_lift : ∀ t (a : CutTangle.Apertures o t),
    let e := (opened t ≫ pullback.fst _ _).app (Opposite.op ⦋0⦌) (nerveEquiv.symm a)
    ∀ p, (sheet e).f p = t.surface.f p.val ∧ (lift e).collapse p = t.lift.collapse p.val ∧
      ∀ v, (lift e).path (v, p) = t.lift.path (v, p.val)
  opened_empty : ∀ t, (opened t).app (Opposite.op ⦋0⦌)
    (nerveEquiv.symm (CutTangle.Apertures.empty (o := o) (t := t))) =
    (diagram.atExterior (link t).val).app _ ((TauCeti.dgNerveEquiv k _).symm
      ⟨(SSet.fiber.app_coe_obj₀ diagram.weight (link t)).symm ▸ diagram.scalar.obj (), 0⟩)
  opened_transport : ∀ t {x y} (u : SSet.Edge x y),
    (u.map (opened t)).IsCoCartesian (pullback.fst diagram.weight diagram.coefficients)

namespace FaceExteriorSubstitution

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {C : DGCat k} {obj : CutTangle cut T → C.Obj}

/-- Evaluation at a physical link on the entire empty tensor of disk coefficients,
including contractible objects (F 358–374). -/
def atLink (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T) :
    DGCat.DGFunctor (S.diagram.term S.diagram.nil) C :=
  (SSet.fiber.app_coe_obj₀ S.diagram.weight (S.link t)) ▸ S.cocone.place (S.link t).val

/-- The scalar category cannot carry the exterior cocone of a closed cutting
face (F 301–311, 354–374). A dg functor from the perfect unit would send the
boundary of the identity of a contractible object to the scalar identity. -/
theorem not_scalar (mark : CutTangle cut T → (DGCat.ofAlgebra (k := k) k).Obj) :
    IsEmpty (FaceExteriorSubstitution o cut T (DGCat.ofAlgebra k) mark) :=
  ⟨fun S =>
    let f := S.atLink (CutTangle.empty T)
    let z := S.diagram.zeroTerm
    let ⟨v, hv⟩ := S.diagram.zero_exact
    have h : (0 : k) = 1 := ((f.map z z).comm_apply v).symm.trans
      ((congrArg (f.map z z).f hv).trans (f.map_id z))
    zero_ne_one h⟩

end FaceExteriorSubstitution
end ExoticS4

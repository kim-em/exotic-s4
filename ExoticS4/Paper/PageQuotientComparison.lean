module

public import ExoticS4.Paper.PageDenominatorImage
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-! # Comparison from the completed Verdier quotient to the geometric page

F 3151–3164. The chain-level functor of the marked sewing takes every
geometric test to an invertible arrow. Extend through finite twisted
complexes, Verdier localization, and finally splitting idempotents.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TauCeti DGHomotopyCategory

namespace ExoticS4.DGCat

universe v u u₂
variable {R : Type v} [CommRing R] {A : Type u} {B : Type u₂} [DGCategory R A] [DGCategory R B]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A B)

private theorem shiftMap_isIso {X : A} (f : of R X ⟶ of R X)
    (h : IsIso (F.mapDGHomotopyCategory.map f)) :
    IsIso (F.mapDGShiftClosure.mapDGHomotopyCategory.map
      ((DGShiftClosure.ι R).mapDGHomotopyCategory.map f)) := by
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R f
  let e := (DGShiftClosure.ι (C := B) R).mapDGHomotopyCategory
  have hi := e.map_isIso (F.mapDGHomotopyCategory.map (homOf R g hg))
  erw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  change IsIso ((DGShiftClosure.ι R).mapDGHomotopyCategory.map
    (F.mapDGHomotopyCategory.map (homOf R g hg))) at hi
  erw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf] at hi
  refine (congrArg IsIso (homOf_congr R _ _ ?_)).mpr hi
  apply (DGShiftClosure.dgHomEquiv R _ _ _).injective
  erw [F.dgMap_mapDGShiftClosure, F.dgHomEquiv_mapDGShiftClosureHom, DGShiftClosure.dgMap_ι,
    DGShiftClosure.dgMap_ι, DGShiftClosure.dgHomEquiv_ιHomEquiv,
    DGShiftClosure.dgHomEquiv_ιHomEquiv]
  simp only [← castDeg_def]
  exact F.dgMap_castDeg _ _

private theorem sumMap_isIso {X : A} (f : of R X ⟶ of R X)
    (h : IsIso (F.mapDGHomotopyCategory.map f)) :
    IsIso (F.mapDGAdditiveClosure.mapDGHomotopyCategory.map
      ((DGAdditiveClosure.embedding R).mapDGHomotopyCategory.map f)) := by
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R f
  have hi := (DGAdditiveClosure.embedding R).mapDGHomotopyCategory.map_isIso
    (F.mapDGHomotopyCategory.map (homOf R g hg))
  erw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  erw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf] at hi
  refine (congrArg IsIso (homOf_congr R _ _ ?_)).mpr hi
  apply DGAdditiveClosure.dgHom_ext R
  intro i j
  rw [EnrichedFunctor.dgMap_mapDGAdditiveClosure,
    EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom,
    DGAdditiveClosure.dgMap_embedding, DGAdditiveClosure.dgMap_embedding]
  exact (congrArg (F.dgMap 0) (DGAdditiveClosure.dgHomEquiv_embeddingHomEquiv R g i j)).trans
    (DGAdditiveClosure.dgHomEquiv_embeddingHomEquiv R (F.dgMap 0 g) i j).symm

private theorem zeroTwist_isIso {X : DGTwistedObject R A} (hx : X.twist = 0)
    {f : DGHom R 0 X X} (hf : f ∈ dgCycles R X X)
    {g : DGHom R 0 X.obj X.obj} (hg : g ∈ dgCycles R X.obj X.obj)
    (he : DGTwistedObject.dgHomEquiv R X X 0 f = g) (h : IsIso (homOf R g hg)) :
    IsIso (homOf R f hf) := by
  obtain ⟨X, t, ht⟩ := X
  change t = 0 at hx
  subst t
  have hi := (DGTwistedObject.embedding R).mapDGHomotopyCategory.map_isIso (homOf R g hg)
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf] at hi
  refine (congrArg IsIso (homOf_congr R _ _ ?_)).mpr hi
  apply (DGTwistedObject.dgHomEquiv R _ _ _).injective
  rw [DGTwistedObject.dgMap_embedding]
  exact he.trans (DGTwistedObject.dgHomEquiv_embeddingHomEquiv R g).symm

private theorem twistMap_isIso {X : A} (f : of R X ⟶ of R X)
    (h : IsIso (F.mapDGHomotopyCategory.map f)) :
    IsIso (F.mapDGTwistedObject.mapDGHomotopyCategory.map
      ((DGTwistedObject.embedding R).mapDGHomotopyCategory.map f)) := by
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R f
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf] at h
  erw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  apply zeroTwist_isIso (map_zero _) _ _ _ h
  rw [EnrichedFunctor.dgMap_mapDGTwistedObject, EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom,
    DGTwistedObject.dgMap_embedding]
  exact congrArg (F.dgMap 0) (DGTwistedObject.dgHomEquiv_embeddingHomEquiv R g)

end ExoticS4.DGCat

namespace ExoticS4.DetectionPageSewing

open CategoryTheory Pretriangulated Limits Strict.LowerWidth DGCat

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

local notation "Tests" => SweepAlgebra.oneColorDenominators loops.atPin
local notation "D" => S.initialSewing.localized

private theorem mappedTranslate_isIso (a : S.Tuple) (q : ℤ) (d : Tests) :
    let z := C.denominatorCycle a d
    IsIso (C.loc.perverseFunctor.mapDGHomotopyCategory.map
      (InternalTranslate.homOfZeroCycle z.val.val z.val.property z.property q)) := by
  exact C.loc.perverseFunctor_map_homOfZeroCycle_isIso _ _ _ q (C.imageDenominator_isIso a d q)

/-- The geometric finite-hull functor inverts the tested endomorphism at
each translated ordinary tuple (F 3151–3164). -/
theorem finiteFunctor_denominator_isIso (a : S.Tuple) (q : ℤ) (d : Tests) :
    IsIso (C.loc.perverseFiniteFunctor.map (C.denominatorArrow a q d).asHom) := by
  have hi := DGCat.twistMap_isIso _ _ (DGCat.sumMap_isIso _ _ (DGCat.shiftMap_isIso _ _
    (C.mappedTranslate_isIso a q d)))
  let I := (DGTwistedObject.oneSided k (InternalTranslate (D))).ι
  let : IsIso (I.map (C.loc.perverseFiniteFunctor.map (C.denominatorArrow a q d).asHom)) := hi
  exact isIso_of_reflects_iso _ I

/-- The finite-hull functor kills the thick closure of the tested cones (F 3151–3153). -/
theorem geometric_inverts :
    (thick C.denominatorCones).trW.IsInvertedBy C.loc.perverseFiniteFunctor := by
  let F := C.loc.perverseFiniteFunctor
  apply ((thick C.denominatorCones).trW_isInvertedBy_iff F).2
  apply (thick_le_iff _ F.kernel).2
  rintro _ ⟨a, q, d, i, p, h⟩
  exact Triangle.isZero₃_of_isIso₁ _ (F.map_distinguished _ h)
    (C.finiteFunctor_denominator_isIso a q d)

/-- The ordinary finite-hull functor of the marked page descends to the
idempotent-completed Verdier quotient (F 3151–3158). -/
def geometricQuotientComparison :=
  (Idempotents.functorExtension₂ _ _).obj
    (Localization.lift C.loc.perverseFiniteFunctor C.geometric_inverts
      (thick C.denominatorCones).trW.Q)

/-- On every ordinary object and arrow the completed comparison restricts
to the original geometric functor, up to a specified natural isomorphism
(F 3151–3158). -/
def geometricQuotientComparison_fac :
    C.pageQuotientFunctor ⋙ C.geometricQuotientComparison ≅
      C.loc.perverseFiniteFunctor ⋙ Idempotents.toKaroubi _ :=
  let W := (thick C.denominatorCones).trW
  let L := Localization.lift C.loc.perverseFiniteFunctor C.geometric_inverts W.Q
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft W.Q
    ((Idempotents.functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app L) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (Localization.fac C.loc.perverseFiniteFunctor C.geometric_inverts W.Q) _

end ExoticS4.DetectionPageSewing

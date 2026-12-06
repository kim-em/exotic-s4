module

public import ExoticS4.Lib.Annular.ExtensionTower
public import ExoticS4.Lib.Annular.GeometricCut
public import ExoticS4.Lib.Annular.FiniteFiltration
public import ExoticS4.Lib.Annular.Heart
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The symmetric augmentation on a represented geometric heart

X 4294–4302 uses the stable braided projection on the *same* tensor product
as placement. Its short exactness on the heart and nonzero label fibers
imply faithfulness. Faithfulness reflects the symmetry equation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory

variable {H T : Type*} [Category* H] [Abelian H] [Category* T]
  [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] {k : Type} [Field k]

/-- Short exact sequences use the specified geometric inclusion and projection
in a distinguished triangle (X 4214–4222). -/
def HeartExactTriangles (J : H ⥤ T) : Prop := ∀ (s : ShortComplex H), s.ShortExact →
  ∃ d, Triangle.mk (J.map s.f) (J.map s.g) d ∈ distTriang T

private theorem concentrated_of_filtration {ι : Type*} {L : ι → H}
    (J : H ⥤ T) [J.Additive] (F : T ⥤ ModuleCat k) [F.IsHomological]
    (triangles : HeartExactTriangles J) (cells : ∀ a, FiberInDegreeZero F (J.obj (L a)))
    {X : H} (h : LabelFiltration L X) : FiberInDegreeZero F (J.obj X) := by
  induction h with
  | zero hz => exact fun n _ => (J ⋙ shiftFunctor T n ⋙ F).map_isZero hz
  | step a i p w he _ ih =>
    obtain ⟨e, ht⟩ := triangles _ he
    exact fun n hn => (F.map_distinguished_exact _ (Triangle.shift_distinguished _ ht n)
      ).isZero_of_both_isZero (cells a n hn) (ih n hn)

/-- Exactness on the specified arrows of every short exact sequence, from
label concentration and the stable homological projection (X 4295–4298). -/
theorem shortExact_of_label_cut {ι : Type*} {L : ι → H}
    (J : H ⥤ T) [J.Additive] (F : T ⥤ ModuleCat k) [F.IsHomological]
    (triangles : HeartExactTriangles J) (cells : ∀ a, FiberInDegreeZero F (J.obj (L a)))
    (filtered : ∀ X, LabelFiltration L X) (s : ShortComplex H) (hs : s.ShortExact) :
    (s.map (J ⋙ F)).ShortExact :=
  let ⟨_, ht⟩ := triangles s hs
  fiber_shortExact F ht (concentrated_of_filtration J F triangles cells (filtered s.X₁))
    (concentrated_of_filtration J F triangles cells (filtered s.X₃))

section FiniteFiber

variable {ι : Type*} {L : ι → H} (F : H ⥤ ModuleCat k) [F.Additive]
  (exactF : ∀ (s : ShortComplex H), s.ShortExact → (s.map F).ShortExact)

include exactF in
/-- Exactness and nonzero simple fibers detect every arrow in the original
abelian heart (X 4296–4298). -/
theorem faithful_of_label_fibers (cover : HasFilteredCovers L) (simple : ∀ i, Simple (L i))
    (nz : ∀ i, ¬IsZero (F.obj (L i))) : F.Faithful := by
  obtain ⟨hlim, hcolim⟩ := ((F.exact_tfae.out 1 4).1 exactF)
  have reflects {X : H} (h : IsZero (F.obj X)) : IsZero X := by
    by_contra hx
    obtain ⟨i, f, hf⟩ := label_maps_to_nonzero cover hx
    have := simple i
    have := mono_of_ne_zero_from_simple hf
    exact nz i ((IsZero.iff_id_eq_zero _).2 ((cancel_mono (F.map f)).1 (h.eq_of_tgt _ _)))
  have detects {X Y : H} (f : X ⟶ Y) (hf : F.map f = 0) : f = 0 := by
    have h : F.map (image.ι f) = 0 := (cancel_epi (F.map (factorThruImage f))).1 (by
      simp only [← F.map_comp, image.fac, hf, comp_zero])
    have hz := reflects ((IsZero.iff_id_eq_zero _).2 ((cancel_mono (F.map (image.ι f))).1
      (by rw [h, comp_zero, comp_zero])))
    exact (image.fac f).symm.trans (hz.eq_of_src (image.ι f) 0 ▸ comp_zero)
  exact ⟨fun {X Y} f g h => sub_eq_zero.1 (detects (f - g) (by rw [F.map_sub, h, sub_self]))⟩

include exactF in
/-- The actual fiber of a filtered object is finite, including the zero object. -/
theorem finite_of_label_fibers (finite : ∀ i, Module.Finite k (F.obj (L i)))
    {X : H} (h : LabelFiltration L X) : Module.Finite k (F.obj X) := by
  induction h with
  | zero hz =>
    have := ModuleCat.subsingleton_of_isZero (F.map_isZero hz)
    infer_instance
  | step a i p w he _ ih =>
    have := finite a
    exact Module.Finite.of_basis (ModuleCat.Basis.ofShortExact (exactF _ he)
      (Module.Free.chooseBasis k (F.obj (L a))) (Module.Free.chooseBasis k (F.obj _)))

end FiniteFiber

/-- A heart whose specified fiber is computed by the same geometric cut used
for its power and projector comparisons (X 4294–4302). -/
structure RealizedCutHeart {C : DGCat k} {core : List Bool → C.Obj} {pure : ℕ × ℤ → C.Obj}
    {irrep : ℕ × ℤ → ModuleCat k} (cut : GeometricLabelCut core pure irrep) where
  /-- The augmented abelian heart on the original geometric annulus. -/
  heart : AugmentedHeart C (core []) (core [true])
  labels : HeartLabelPresentation heart.inclusion pure
  /-- Identification of its fiber with the derived cut on this same realization. -/
  fiberIso : heart.fiber ≅ heart.inclusion ⋙ derivedCutFiber cut.coefficient 0

section Assembly

variable {C : DGCat k} {core : List Bool → C.Obj} {pure : ℕ × ℤ → C.Obj}
  {irrep : ℕ × ℤ → ModuleCat k} (cut : GeometricLabelCut core pure irrep)
  {A : Type} [Category.{0} A] [Abelian A] [MonoidalCategory A] [BraidedCategory A]
  [RigidCategory A] (J : A ⥤ T) [J.Additive] (K : T ⥤ ExtensionTower.Model C)

local notation "I" => (J ⋙ K ⋙ (ExtensionTower.inclusion C))
local notation "P" => ((K ⋙ (ExtensionTower.inclusion C)) ⋙ derivedCutFiber cut.coefficient 0)
local notation "F" => (J ⋙ P)

variable (labels : HeartLabelPresentation (J ⋙ K ⋙ (ExtensionTower.inclusion C)) pure)
local notation "L" => (chosenHeartLabel (H := A) I pure labels.membership)

/-- Tests on the geometric placement and its tensorator, before constructing
the symmetric fiber or representing the objects of the heart. -/
structure HeartCutTests where
  /-- Identification of heart arrows with the arrows between its placed towers. -/
  ff : (J ⋙ K).FullyFaithful
  empty : ∃ c, ∀ s ∈ Set.range core, (C.Hom s c).Acyclic
  attach : ∀ (a t : C.Obj) (z : DGCat.ModuleCycle (C.coyoneda t) a),
    let cone := DGCat.RightModule.cone ((C.coyoneda t).fromCycle a z)
    ∃ c, ∃ u : DGCat.ModuleCycle cone c,
      ∀ s ∈ Set.range core, ((cone.fromCycle c u).app s).QuasiIso
  placement : ExtensionTower.MatchesAttachments K
  triangles : HeartExactTriangles J
  /-- Shifting a label in the geometric category computes its prescribed perverse fiber. -/
  shiftLabel : ∀ (a : ShiftedPureLabel) (n : ℤ), (P).obj ((J.obj (L a))⟦n⟧) ≅
    (derivedCutFiber cut.coefficient n).obj (a.module pure)
  /-- Tensorator of the cut projection for transverse placement. -/
  [monoidal : (F).Monoidal]
  flip : ∀ X Y : A, Functor.LaxMonoidal.μ F X Y ≫ (F).map (β_ X Y).hom =
    (β_ ((F).obj X) ((F).obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X
  /-- The tensor unit lies over the empty core. -/
  unit : K.obj (J.obj (𝟙_ A)) ≅ ExtensionTower.represented C (core [])
  /-- The heart object lying over the positive core. -/
  positive : A
  /-- Identification of its placed tower with the positive core cell. -/
  positiveCore : K.obj (J.obj positive) ≅ ExtensionTower.represented C (core [true])
  /-- The specified even-quantum translates of the unit in this heart. -/
  shifts : ℤ → A

/-- Assemble the C9 heart on a geometric triangulated realization. The cut
identifies the label fibers. Short exactness, faithfulness, finiteness and
symmetry follow (X 3934–3938, 4214–4222, 4294–4302). -/
def augmentedHeartOfCut (gen : C.Generates (Set.range core)) (data : HeartCutTests cut J K labels)
    (nz : ∀ a, ¬IsZero (irrep a)) (finite : ∀ a, Module.Finite k (irrep a)) :
    RealizedCutHeart cut := by
  letI := data.monoidal
  let : (P).IsHomological :=
    geometricCut_isHomological (ExtensionTower.realizesConePairs data.placement) _ _
  let filtered := labelFiltration_of_covers labels.covers labels.nonzero labels.schur
  have cells (a) : FiberInDegreeZero P (J.obj (L a)) := fun n hn =>
    (cut.labelFiber_vanishes a hn).of_iso (data.shiftLabel a n)
  have exactF := shortExact_of_label_cut J P data.triangles cells filtered
  have fibers (a : ShiftedPureLabel) :
      (F).obj (L a) ≅ irrep (a.highestWeight, a.determinantTwist) :=
    (derivedCutFiber cut.coefficient 0).mapIso (chosenHeartLabelIso I pure labels.membership a) ≪≫
      cut.labelFiberZero a
  let : (F).Faithful := faithful_of_label_fibers _ exactF labels.covers
    (simple_label_of_covers labels.covers labels.nonzero labels.schur)
    (fun a h => nz _ ((fibers a).isZero_iff.1 h))
  let : (F).Braided := { braided := data.flip }
  let symm := SymmetricCategory.ofFaithful F
  have exactLimits := ((F).exact_tfae.out 1 4).1 exactF
  let heart : AugmentedHeart C (core []) (core [true]) :=
    { Obj := A
      symmetric := symm
      inclusion := I
      inclusionFullyFaithful := data.ff.comp (ExtensionTower.fullyFaithful C)
      representable := fun X =>
        let r := ExtensionTower.all_represented gen data.empty data.attach (K.obj (J.obj X))
        ⟨r.choose, (ExtensionTower.inclusion C).mapIso r.choose_spec.some.symm⟩
      unitIso := (ExtensionTower.inclusion C).mapIso data.unit
      core := data.positive
      coreIso := (ExtensionTower.inclusion C).mapIso data.positiveCore
      unitShift := data.shifts
      fiber := F
      fiberBraided := ‹(F).Braided›
      fiberFaithful := ‹(F).Faithful›
      fiberPreservesFiniteLimits := exactLimits.1
      fiberPreservesFiniteColimits := exactLimits.2
      finiteFiber := fun X => finite_of_label_fibers _ exactF (fun a => by
        have := finite (a.highestWeight, a.determinantTwist)
        exact Module.Finite.equiv (fibers a).symm.toLinearEquiv) (filtered X) }
  exact ⟨heart, labels, Iso.refl _⟩

end Assembly

/-- Geometric source of the finite towers, with the checks on the same
shifted labels and cut coefficient throughout (X 4202–4222, 4294–4302). -/
structure PlacedHeartData.{u, v} {C : DGCat k} {core : List Bool → C.Obj}
    {pure : ℕ × ℤ → C.Obj} {irrep : ℕ × ℤ → ModuleCat k} (cut : GeometricLabelCut core pure irrep)
    where
  /-- The geometric category carrying the distinguished triangles of label extensions. -/
  triangulated : Type u
  /-- Geometric morphisms of the perfect category. -/
  [catT : Category.{v} triangulated]
  /-- Additive structure on the geometric Hom groups. -/
  [preaddT : Preadditive triangulated]
  [zeroT : HasZeroObject triangulated]
  /-- Cohomological translation of a geometric complex. -/
  [shiftT : HasShift triangulated ℤ]
  [addShift : ∀ n : ℤ, (shiftFunctor triangulated n).Additive]
  /-- Distinguished triangles of the perfect category. -/
  [trianglesT : Pretriangulated triangulated]
  /-- Objects in the proposed geometric heart. -/
  objects : Type
  /-- The geometric arrows between objects of the heart. -/
  [catA : Category.{0} objects]
  /-- Kernels, cokernels and exact sequences in the proposed heart. -/
  [abelianA : Abelian objects]
  /-- Tensor product given by geometric placement. -/
  [tensorA : MonoidalCategory objects]
  /-- Exchange from moving the placed factors in the transverse disk. -/
  [braidA : BraidedCategory objects]
  /-- Duals of the placed heart objects. -/
  [rigidA : RigidCategory objects]
  /-- The additive inclusion into the geometric perfect category. -/
  includeHeart : objects ⥤ triangulated
  [addJ : includeHeart.Additive]
  /-- Realization of the perfect category by finite annular towers. -/
  place : triangulated ⥤ ExtensionTower.Model C
  labels : HeartLabelPresentation (includeHeart ⋙ place ⋙ ExtensionTower.inclusion C) pure
  /-- Local cone, shift, unit and tensorator comparisons on that placement. -/
  tests : HeartCutTests cut includeHeart place labels

/-- Construct the augmented heart for the specified nonzero finite label
fibers using the power generation test from the surrounding core record. -/
def PlacedHeartData.realize {C : DGCat k} {core : List Bool → C.Obj} {pure : ℕ × ℤ → C.Obj}
    {irrep : ℕ × ℤ → ModuleCat k} {cut : GeometricLabelCut core pure irrep}
    (p : PlacedHeartData cut) (gen : C.Generates (Set.range core))
    (nz : ∀ a, ¬IsZero (irrep a)) (finite : ∀ a, Module.Finite k (irrep a)) :
    RealizedCutHeart cut := by
  letI := p.catT
  letI := p.preaddT
  letI := p.zeroT
  letI := p.shiftT
  letI := p.addShift
  letI := p.trianglesT
  letI := p.catA
  letI := p.abelianA
  letI := p.tensorA
  letI := p.braidA
  letI := p.rigidA
  letI := p.addJ
  exact augmentedHeartOfCut cut p.includeHeart p.place p.labels gen p.tests nz finite

end ExoticS4.Annular

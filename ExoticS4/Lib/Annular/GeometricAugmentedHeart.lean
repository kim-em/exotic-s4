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
  heart : AugmentedHeart C (core []) (core [true])
  labels : HeartLabelPresentation heart.inclusion pure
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

/-- Assemble the existing C9 heart record on a geometric triangulated
realization. The cut identifies the label fibers; short exact sequences,
faithfulness, finiteness and symmetry are conclusions. The tensorator
and its comparison with the actual placement braiding are geometric inputs
(X 3934–3938, 4214–4222, 4294–4302). -/
def augmentedHeartOfCut
    (ff : (J ⋙ K).FullyFaithful)
    (gen : C.Generates (Set.range core))
    (empty : ∃ c, ∀ s ∈ Set.range core, (C.Hom s c).Acyclic)
    (attach : ∀ (a t : C.Obj) (z : DGCat.ModuleCycle (C.coyoneda t) a),
      let cone := DGCat.RightModule.cone ((C.coyoneda t).fromCycle a z)
      ∃ c, ∃ u : DGCat.ModuleCycle cone c,
        ∀ s ∈ Set.range core, ((cone.fromCycle c u).app s).QuasiIso)
    (placement : ExtensionTower.MatchesAttachments K) (triangles : HeartExactTriangles J)
    (shiftLabel : ∀ (a : ShiftedPureLabel) (n : ℤ), (P).obj ((J.obj (L a))⟦n⟧) ≅
      (derivedCutFiber cut.coefficient n).obj (a.module pure))
    (nz : ∀ a, ¬IsZero (irrep a)) (finite : ∀ a, Module.Finite k (irrep a))
    [(F).Monoidal]
    (flip : ∀ X Y : A, Functor.LaxMonoidal.μ F X Y ≫ (F).map (β_ X Y).hom =
      (β_ ((F).obj X) ((F).obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X)
    (unit : K.obj (J.obj (𝟙_ A)) ≅ ExtensionTower.represented C (core [])) (positive : A)
    (positiveCore : K.obj (J.obj positive) ≅ ExtensionTower.represented C (core [true]))
    (shifts : ℤ → A) :
    RealizedCutHeart cut := by
  let : (P).IsHomological :=
    geometricCut_isHomological (ExtensionTower.realizesConePairs placement) _ _
  let filtered := labelFiltration_of_covers labels.covers labels.nonzero labels.schur
  have cells (a) : FiberInDegreeZero P (J.obj (L a)) := fun n hn =>
    (cut.labelFiber_vanishes a hn).of_iso (shiftLabel a n)
  have exactF := shortExact_of_label_cut J P triangles cells filtered
  have fibers (a : ShiftedPureLabel) :
      (F).obj (L a) ≅ irrep (a.highestWeight, a.determinantTwist) :=
    (derivedCutFiber cut.coefficient 0).mapIso (chosenHeartLabelIso I pure labels.membership a) ≪≫
      cut.labelFiberZero a
  let : (F).Faithful := faithful_of_label_fibers _ exactF labels.covers
    (simple_label_of_covers labels.covers labels.nonzero labels.schur)
    (fun a h => nz _ ((fibers a).isZero_iff.1 h))
  let : (F).Braided := { braided := flip }
  let symm := SymmetricCategory.ofFaithful F
  have exactLimits := ((F).exact_tfae.out 1 4).1 exactF
  let heart : AugmentedHeart C (core []) (core [true]) :=
    { Obj := A
      symmetric := symm
      inclusion := I
      inclusionFullyFaithful := ff.comp (ExtensionTower.fullyFaithful C)
      representable := fun X =>
        let r := ExtensionTower.all_represented gen empty attach (K.obj (J.obj X))
        ⟨r.choose, (ExtensionTower.inclusion C).mapIso r.choose_spec.some.symm⟩
      unitIso := (ExtensionTower.inclusion C).mapIso unit
      core := positive
      coreIso := (ExtensionTower.inclusion C).mapIso positiveCore
      unitShift := shifts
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

end ExoticS4.Annular

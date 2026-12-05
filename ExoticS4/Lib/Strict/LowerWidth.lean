module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Thick subcategories for lower-width factorizations

Route S option (c), F l.2491–2496 and `blueprint/astra-k5r.md`.
The width filtration is categorical: close the specified factorization objects
under shifts, cones and retracts. Bounds at all other cuts remain in the generator
predicate. Exact functors need only be checked on these generators.

This file does not construct the geometric factorization objects or prove that
coherent band kernels give exact functors preserving them. Those are the explicit
inputs to the transport results, independent of the trace construction K.9.
-/

@[expose] public section

namespace ExoticS4.Strict.LowerWidth

open CategoryTheory Limits
open scoped ZeroObject

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Include zero before taking the triangulated envelope. This also gives the
correct zero thick subcategory when no lower-width factorization exists. -/
def thick (P : ObjectProperty C) : ObjectProperty C :=
  (P ⊔ ObjectProperty.singleton (0 : C)).triangEnvelope

instance generatorsWithZero_nonempty (P : ObjectProperty C) :
    (P ⊔ ObjectProperty.singleton (0 : C)).Nonempty :=
  ObjectProperty.nonempty_of_prop (X := (0 : C)) (Or.inr ⟨()⟩)

instance (P : ObjectProperty C) : (thick P).IsStableUnderRetracts :=
  inferInstanceAs ((P ⊔ ObjectProperty.singleton (0 : C)).triangEnvelope.IsStableUnderRetracts)

instance [IsTriangulated C] (P : ObjectProperty C) : (thick P).IsTriangulated :=
  inferInstanceAs ((P ⊔ ObjectProperty.singleton (0 : C)).triangEnvelope.IsTriangulated)

/-- Every named factorization object belongs to the categorical filtration. -/
theorem le_thick (P : ObjectProperty C) : P ≤ thick P :=
  le_trans le_sup_left (P ⊔ ObjectProperty.singleton (0 : C)).le_triangEnvelope

/-- The categorical universal property includes cones and retracts, even when
`P` is empty. It is not equality of a coefficient-ring ideal. -/
theorem thick_le_iff (P Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] : thick P ≤ Q ↔ P ≤ Q := by
  rw [thick, ObjectProperty.triangEnvelope_le_iff, sup_le_iff,
    ObjectProperty.ofObj_le_iff]
  simp only [Q.prop_zero, implies_true, and_true]

/-- Enlarging the specified factorization family enlarges its thick closure. -/
theorem thick_mono {P Q : ObjectProperty C} (h : P ≤ Q) : thick P ≤ thick Q :=
  ObjectProperty.monotone_triangEnvelope (sup_le_sup h le_rfl)

/-- Taking the categorical closure twice does not change the subcategory. -/
theorem thick_idempotent [IsTriangulated C] (P : ObjectProperty C) :
    thick (thick P) = thick P :=
  le_antisymm ((thick_le_iff (thick P) (thick P)).2 le_rfl) (le_thick (thick P))

/-- An exact functor preserves the entire thick subcategory once it preserves
its generators. All higher cones, shifts and retracts are included. -/
theorem map_thick [IsTriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) :
    thick P ≤ (thick Q).inverseImage F :=
  (thick_le_iff P ((thick Q).inverseImage F)).2 h

/-- The resulting map preserves Verdier denominators: cones in the smaller-width
subcategory stay in that subcategory after transport. -/
theorem map_thick_trW [IsTriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) {X Y : C} (f : X ⟶ Y)
    (hf : (thick P).trW f) : (thick Q).trW (F.map f) :=
  ((thick Q).inverseImage_trW_iff F f).1
    (ObjectProperty.trW_monotone (map_thick F P Q h) f hf)

/-- The same operation induces a functor between the Verdier localizations.
This packages preservation of categorical denominators, without assuming a
geometric factorization or constructing a replacement hierarchy. -/
def localizerMorphism [IsTriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) :
    LocalizerMorphism (thick P).trW (thick Q).trW where
  functor := F
  map _ _ f hf := map_thick_trW F P Q h f hf

/-- Generator-compatible exact equivalences identify the full thick
subcategories in both directions, rather than just their generator objects. -/
theorem thick_equivalence_iff [IsTriangulated C] [IsTriangulated D] (e : C ≌ D)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hforward : P ≤ (thick Q).inverseImage e.functor)
    (hbackward : Q ≤ (thick P).inverseImage e.inverse) (X : C) :
    thick P X ↔ thick Q (e.functor.obj X) :=
  ⟨map_thick e.functor P Q hforward X,
    fun hX => (thick P).prop_of_iso (e.unitIso.app X).symm
      (map_thick e.inverse Q P hbackward (e.functor.obj X) hX)⟩

/-- A generator-compatible exact equivalence also gives an equivalence of the
Verdier quotients used by the leading-coefficient argument, F l.2493–2496. -/
theorem localizer_isLocalizedEquivalence [IsTriangulated C] [IsTriangulated D] (e : C ≌ D)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hforward : P ≤ (thick Q).inverseImage e.functor)
    (hbackward : Q ≤ (thick P).inverseImage e.inverse) :
    (localizerMorphism e.functor P Q hforward).IsLocalizedEquivalence :=
  LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit
    (localizerMorphism e.functor P Q hforward) (localizerMorphism e.inverse Q P hbackward)
    e.unitIso.hom e.counitIso.inv
    (fun X => (thick P).trW_of_isIso (e.unitIso.app X).hom)
    (fun X => (thick Q).trW_of_isIso (e.counitIso.app X).inv)

/-- The induced equivalence of the constructed Verdier quotients. -/
noncomputable def quotientEquivalence [IsTriangulated C] [IsTriangulated D] (e : C ≌ D)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hforward : P ≤ (thick Q).inverseImage e.functor)
    (hbackward : Q ≤ (thick P).inverseImage e.inverse) :
    (thick P).trW.Localization ≌ (thick Q).trW.Localization :=
  letI := localizer_isLocalizedEquivalence e P Q hforward hbackward
  ((localizerMorphism e.functor P Q hforward).localizedFunctor
    (thick P).trW.Q (thick Q).trW.Q).asEquivalence

/-- Restrict an actual exact operation to the full subcategories, using only
its generator compatibility. -/
def restrict [IsTriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) :
    (thick P).FullSubcategory ⥤ (thick Q).FullSubcategory :=
  (thick Q).lift ((thick P).ι ⋙ F) (fun X => map_thick F P Q h X.obj X.property)

set_option maxSynthPendingDepth 5 in
noncomputable instance restrictCommShift [IsTriangulated C] [IsTriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) : (restrict F P Q h).CommShift ℤ :=
  ObjectProperty.commShiftLift (thick Q) ((thick P).ι ⋙ F)
    (fun X => map_thick F P Q h X.obj X.property)

set_option maxSynthPendingDepth 5 in
instance restrictIsTriangulated [IsTriangulated C] [IsTriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) : (restrict F P Q h).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (thick Q) ((thick P).ι ⋙ F)
    (fun X => map_thick F P Q h X.obj X.property)

/-- The restricted operation retains its original exterior functor on the nose. -/
theorem restrict_comp_inclusion [IsTriangulated D] (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : P ≤ (thick Q).inverseImage F) :
    restrict F P Q h ⋙ (thick Q).ι = (thick P).ι ⋙ F := rfl

/-- A compatible exact equivalence restricts to an actual equivalence of the
lower-width thick subcategories. The unit and counit are the original comparisons. -/
def restrictEquivalence [IsTriangulated C] [IsTriangulated D] (e : C ≌ D)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated]
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hforward : P ≤ (thick Q).inverseImage e.functor)
    (hbackward : Q ≤ (thick P).inverseImage e.inverse) :
    (thick P).FullSubcategory ≌ (thick Q).FullSubcategory where
  functor := restrict e.functor P Q hforward
  inverse := restrict e.inverse Q P hbackward
  unitIso := NatIso.ofComponents (fun X => (thick P).isoMk (e.unitIso.app X.obj))
    (fun f => ObjectProperty.hom_ext _ (e.unitIso.hom.naturality f.hom))
  counitIso := NatIso.ofComponents (fun X => (thick Q).isoMk (e.counitIso.app X.obj))
    (fun f => ObjectProperty.hom_ext _ (e.counitIso.hom.naturality f.hom))
  functor_unitIso_comp X := ObjectProperty.hom_ext _ (e.functor_unitIso_comp X.obj)

section Width

variable {I J Cut : Type*}

/-- Smaller width at the selected cut, with every other bound retained.
The cut labels may record colors as well as disjoint geometric cuts. -/
def Admissible (width : I → Cut → ℕ) (bound : Cut → ℕ) (cut : Cut)
    (level : ℕ) (i : I) : Prop :=
  width i cut < level ∧ ∀ c, c ≠ cut → width i c ≤ bound c

/-- The specified factorization objects, before taking cones or retracts.
`obj i` is an independently supplied geometric factorization, not every object
whose numerical width happens to be small. -/
def factorizations (obj : I → C) (width : I → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ) : ObjectProperty C :=
  fun X => ∃ i, obj i = X ∧ Admissible width bound cut level i

/-- F l.2493–2496: the thick subcategory generated by lower-width factorizations,
with the bounds at all other cuts fixed before taking the categorical closure. -/
def subcategory (obj : I → C) (width : I → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ) : ObjectProperty C :=
  thick (factorizations obj width bound cut level)

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- At width zero no smaller natural-number width exists. Zero is nevertheless
present in the generated thick subcategory by construction of `thick`. -/
theorem factorizations_zero (obj : I → C) (width : I → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) : factorizations obj width bound cut 0 = ⊥ :=
  funext fun _ => propext ⟨fun ⟨i, _, hi⟩ => Nat.not_lt_zero (width i cut) hi.1,
    fun h => h.elim⟩

/-- Each admissible geometric factorization is a generator of the subcategory. -/
theorem factorization_mem (obj : I → C) (width : I → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ) (i : I) (hi : Admissible width bound cut level i) :
    subcategory obj width bound cut level (obj i) :=
  le_thick _ _ ⟨i, rfl, hi⟩

/-- Width-decreasing substitutions retain every other-cut bound. -/
theorem admissible_transport (width : I → Cut → ℕ) (width' : J → Cut → ℕ)
    (bound bound' : Cut → ℕ) (cut : Cut) (level : ℕ) (σ : I → J)
    (hwidth : ∀ i c, width' (σ i) c ≤ width i c)
    (hbound : ∀ c, c ≠ cut → bound c ≤ bound' c) {i : I}
    (hi : Admissible width bound cut level i) :
    Admissible width' bound' cut level (σ i) :=
  ⟨lt_of_le_of_lt (hwidth i cut) hi.1,
    fun c hc => (hwidth i c).trans ((hi.2 c hc).trans (hbound c hc))⟩

/-- Enlarging the selected width and the retained bounds enlarges the
categorical subcategory. This monotonicity passes through cones and retracts. -/
theorem subcategory_mono (obj : I → C) (width : I → Cut → ℕ)
    (bound bound' : Cut → ℕ) (cut : Cut) {level level' : ℕ}
    (hlevel : level ≤ level') (hbound : ∀ c, c ≠ cut → bound c ≤ bound' c) :
    subcategory obj width bound cut level ≤ subcategory obj width bound' cut level' :=
  thick_mono (fun _ ⟨i, he, hi⟩ =>
    ⟨i, he, lt_of_lt_of_le hi.1 hlevel, fun c hc => (hi.2 c hc).trans (hbound c hc)⟩)

/-- Acceptance condition for an exact band operation: identify its value on each
factorization and check width inequalities at every cut. The theorem then extends
the comparison to the full categorical lower-width subcategory. -/
theorem map_subcategory [IsTriangulated D] (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (obj : I → C) (obj' : J → D) (width : I → Cut → ℕ) (width' : J → Cut → ℕ)
    (bound bound' : Cut → ℕ) (cut : Cut) (level : ℕ) (σ : I → J)
    (hobj : ∀ i, F.obj (obj i) ≅ obj' (σ i))
    (hwidth : ∀ i c, width' (σ i) c ≤ width i c)
    (hbound : ∀ c, c ≠ cut → bound c ≤ bound' c) :
    subcategory obj width bound cut level ≤
      (subcategory obj' width' bound' cut level).inverseImage F :=
  map_thick F _ _ (fun _ ⟨i, he, hi⟩ => he ▸
    (thick (factorizations obj' width' bound' cut level)).prop_of_iso (hobj i).symm
      (factorization_mem obj' width' bound' cut level (σ i)
        (admissible_transport width width' bound bound' cut level σ hwidth hbound hi)))

end Width

end ExoticS4.Strict.LowerWidth

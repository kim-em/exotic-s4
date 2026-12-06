module

public import ExoticS4.Lib.Annular.ExtensionConeTest
public import ExoticS4.Lib.Annular.CutTriangles
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# A fully faithful realization of finite annular extensions

The construction adjoins zero and cones of arbitrary derived arrows from a
represented cell to an earlier stage. The universal-cycle test determines
when a tower was already present in the original geometric category
(X 4202–4222). All inclusions use the actual module-cone arrow.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ExtensionTower

open CategoryTheory DGCat

variable {k : Type} [Field k] (C : DGCat k)

/-- A stage remembers its cycle, so the twisting differential uses the
specified attaching class and composition in the given annular category. -/
def stage : ℕ → Σ I : Type, I → C.RightModule
  | 0 => ⟨Option C.Obj, fun a => a.elim (zeroModule C) C.coyoneda⟩
  | n + 1 =>
    let prev := stage n
    ⟨Σ b : prev.1, Σ a : C.Obj, ModuleCycle (prev.2 b) a,
      fun t => RightModule.cone ((prev.2 t.1).fromCycle t.2.1 t.2.2)⟩

/-- A finite tower together with its stage. -/
abbrev Object := Σ n, (stage C n).1

/-- The strict module obtained by taking all the indicated twisted cones. -/
def value (b : Object C) := (stage C b.1).2 b.2

/-- The tower as an object of the C9 localization. -/
def realize (b : Object C) := C.rightModuleQuasiIso.Q.obj (value C b)

/-- All derived arrows between the constructed objects, with composition
in the same localization as the C9 inclusion. -/
abbrev Model := InducedCategory C.DerivedRightModules (realize C)

/-- Realization of towers and their arrows in derived modules. -/
abbrev inclusion : Model C ⥤ C.DerivedRightModules := inducedFunctor (realize C)

/-- Every derived arrow between two towers is already a morphism of the model. -/
def fullyFaithful : (inclusion C).FullyFaithful := fullyFaithfulInducedFunctor (realize C)

/-- The empty tower represents the zero module. -/
def zero : Model C := ⟨0, none⟩

theorem zero_realizes : Limits.IsZero ((inclusion C).obj (zero C)) := isZero_derivedZero C

/-- The initial cell belonging to a geometric annular object. -/
def represented (a : C.Obj) : Model C := ⟨0, some a⟩

/-- The original degree-zero annular arrows among the initial cells are
sent to their actual derived Yoneda classes, with the dg stacking product. -/
def representedFunctor : C.DegreeZero ⥤ Model C where
  obj := represented C
  map f := InducedCategory.homMk (C.degreeZeroYoneda.map f)
  map_id a := InducedCategory.hom_ext (C.degreeZeroYoneda.map_id a)
  map_comp f g := InducedCategory.hom_ext (C.degreeZeroYoneda.map_comp f g)

/-- Full faithfulness on initial cells by the degree-preserving derived Yoneda equivalence. -/
def representedFullyFaithful : (representedFunctor C).FullyFaithful where
  preimage f := C.degreeZeroYonedaFullyFaithful.preimage f.hom
  map_preimage f := InducedCategory.hom_ext (C.degreeZeroYonedaFullyFaithful.map_preimage f.hom)
  preimage_map f := C.degreeZeroYonedaFullyFaithful.preimage_map f

/-- Any full geometric subcategory has a fully faithful realization in
the tower model before deciding whether it is an abelian heart. -/
def fullGeometricRealization (P : ObjectProperty C.DegreeZero) :
    (P.ι ⋙ representedFunctor C).FullyFaithful := P.fullyFaithfulι.comp (representedFullyFaithful C)

variable {C} {a : C.Obj} {b : Model C} (e : represented C a ⟶ b)

/-- Attach any localized arrow out of a represented cell. -/
def attach : Model C := ⟨b.1 + 1, b.2, a, (exists_fromCycle ((inclusion C).map e)).choose⟩

/-- The second arrow is the specified inclusion of the previous stage. -/
def intoAttach : b ⟶ attach e :=
  InducedCategory.homMk (C.rightModuleQuasiIso.Q.map (moduleConeInclusion
    (extensionMap (M := value C b) ((inclusion C).map e))))

/-- Both arrows are realized by the very same strict cone presentation. -/
theorem attach_pair :
    ∃ f : C.coyoneda a ⟶ value C b,
      ∃ h : (inclusion C).obj (attach e) = C.rightModuleQuasiIso.Q.obj (RightModule.cone f),
        C.rightModuleQuasiIso.Q.map f = (inclusion C).map e ∧
        (inclusion C).map (intoAttach e) ≫ eqToHom h =
          C.rightModuleQuasiIso.Q.map (moduleConeInclusion f) := by
  exact ⟨extensionMap ((inclusion C).map e), rfl, extensionMap_localizes _, Category.comp_id _⟩

/-- Geometric descent of an entire tower uses a single universal element
on a generating family, including for nonsplit extensions. -/
theorem represented_iff {S : Set C.Obj} (gen : C.Generates S) (b : Model C) (a : C.Obj) :
    Nonempty (represented C a ≅ b) ↔
      ∃ x : ModuleCycle (value C b) a, ∀ s ∈ S, (((value C b).fromCycle a x).app s).QuasiIso := by
  rw [← represents_iff_on_generators gen]
  exact ⟨fun ⟨i⟩ => ⟨(inclusion C).mapIso i⟩, fun ⟨i⟩ => ⟨InducedCategory.isoMk i⟩⟩

/-- Descent of one extension along a represented target. The given target
isomorphism lifts to an objectwise quasi-isomorphism. A shear compares
the two attaching cycles obtained from the same derived arrow. -/
private theorem descendStep {M : C.RightModule} (x : ModuleCycle M a)
    {t : C.Obj} (i : C.derivedRepresentable t ≅ C.rightModuleQuasiIso.Q.obj M)
    (cones : ∀ (a t : C.Obj) (z : ModuleCycle (C.coyoneda t) a),
      ∃ c, Nonempty (C.derivedRepresentable c ≅
        C.rightModuleQuasiIso.Q.obj (RightModule.cone ((C.coyoneda t).fromCycle a z)))) :
    ∃ c, Nonempty (C.derivedRepresentable c ≅
      C.rightModuleQuasiIso.Q.obj (RightModule.cone (M.fromCycle a x))) := by
  let Q := C.rightModuleQuasiIso.Q
  obtain ⟨u, hu⟩ := exists_fromCycle i.hom
  let v := M.fromCycle t u
  have hv : C.rightModuleQuasiIso v := (isIso_localized_iff _).1 (hu ▸ i.isIso_hom)
  obtain ⟨z, hz⟩ := exists_fromCycle (Q.map (M.fromCycle a x) ≫ i.inv)
  let f := (C.coyoneda t).fromCycle a z
  let y := imageCycle v z
  have sq (b : C.Obj) (p : (C.Hom b a).V) : (v.app b).f ((f.app b).f p) =
      ((M.fromCycle a y).app b).f p := v.app_actR b a p z.val
  let m := RightModule.coneMap f (M.fromCycle a y) v sq
  let iso := Localization.isoOfHom Q C.rightModuleQuasiIso m
    (fun b => GComplex.coneMap_quasiIso _ _ _ (sq b) (hv b))
  have equal : Q.map (M.fromCycle a y) = Q.map (M.fromCycle a x) := by
    rw [← fromCycle_natural, Q.map_comp, hz]
    change (_ ≫ i.inv) ≫ Q.map (M.fromCycle t u) = _
    rw [hu, Category.assoc, i.inv_hom_id, Category.comp_id]
  obtain ⟨shear, _⟩ := coneIso_of_equal_arrows y x equal
  obtain ⟨c, ⟨h⟩⟩ := cones a t z
  exact ⟨c, ⟨h ≪≫ iso ≪≫ shear⟩⟩

/-- Zero and the two-object extension tests on the generating powers
suffice to represent every finite tower in the original geometric category.
The tests concern every cohomology degree of each twisted Hom. -/
theorem all_represented {S : Set C.Obj} (gen : C.Generates S)
    (empty : ∃ c, ∀ s ∈ S, (C.Hom s c).Acyclic)
    (step : ∀ (a t : C.Obj) (z : ModuleCycle (C.coyoneda t) a),
      let cone := RightModule.cone ((C.coyoneda t).fromCycle a z)
      ∃ c, ∃ u : ModuleCycle cone c, ∀ s ∈ S, ((cone.fromCycle c u).app s).QuasiIso)
    (b : Model C) : ∃ c, Nonempty (represented C c ≅ b) := by
  suffices h : ∀ n (p : (stage C n).1), ∃ c, Nonempty
      (C.derivedRepresentable c ≅ C.rightModuleQuasiIso.Q.obj ((stage C n).2 p)) by
    obtain ⟨c, ⟨i⟩⟩ := h b.1 b.2
    exact ⟨c, ⟨InducedCategory.isoMk i⟩⟩
  intro n
  induction n with
  | zero =>
    intro p
    change Option C.Obj at p
    cases p with
    | none =>
      obtain ⟨c, hc⟩ := empty
      exact ⟨c, ⟨((represents_zero_iff gen c).2 hc).iso (isZero_derivedZero C)⟩⟩
    | some c => exact ⟨c, ⟨Iso.refl _⟩⟩
  | succ n ih =>
    rintro ⟨b, a, x⟩
    obtain ⟨t, ⟨i⟩⟩ := ih b
    apply descendStep x i
    intro a t z
    obtain ⟨c, h⟩ := step a t z
    exact ⟨c, (represents_iff_on_generators gen _ c).2 h⟩

open ComposableArrows

/-- Recognize an actual triangle from its attachment and its specified
second arrow. The source can be any tower with a geometric representative. -/
def conePair {X Y Z : Model C} (f : X ⟶ Y) (g : Y ⟶ Z)
    {a : C.Obj} (i : represented C a ≅ X) (j : Z ≅ attach (i.hom ≫ f))
    (mark : g ≫ j.hom = intoAttach (i.hom ≫ f)) :
    let I := inclusion C
    let Q := C.rightModuleQuasiIso.Q
    let m := extensionMap (M := value C Y) (I.map (i.hom ≫ f))
    mk₂ (I.map f) (I.map g) ≅ mk₂ (Q.map m) (Q.map (moduleConeInclusion m)) := by
  let I := inclusion C
  let e := i.hom ≫ f
  refine isoMk₂ (I.mapIso i.symm) (Iso.refl _) (I.mapIso j) ?_ ?_
  · change I.map f ≫ 𝟙 _ = I.map i.inv ≫ C.rightModuleQuasiIso.Q.map (extensionMap (I.map e))
    exact (Category.comp_id _).trans ((congrArg I.map (Iso.inv_hom_id_assoc i f).symm).trans
      ((I.map_comp i.inv e).trans (congrArg (fun p => I.map i.inv ≫ p)
        (extensionMap_localizes (M := value C Y) (a := a) (I.map e)).symm)))
  · change I.map g ≫ I.map j.hom = 𝟙 _ ≫ I.map (intoAttach e)
    rw [← I.map_comp, mark, Category.id_comp]

/-- Every arrow between geometrically represented towers admits a cone
inside the fully faithful model, with its second map (X 4214–4222). -/
theorem exists_conePair
    (reps : ∀ b : Model C, ∃ a, Nonempty (represented C a ≅ b))
    {X Y : Model C} (f : X ⟶ Y) :
    ∃ (Z : Model C) (g : Y ⟶ Z) (a : C.Obj) (m : C.coyoneda a ⟶ value C Y),
      Nonempty (mk₂ ((inclusion C).map f) ((inclusion C).map g) ≅
        mk₂ (C.rightModuleQuasiIso.Q.map m)
          (C.rightModuleQuasiIso.Q.map (moduleConeInclusion m))) := by
  obtain ⟨a, ⟨i⟩⟩ := reps X
  let e := i.hom ≫ f
  exact ⟨attach e, intoAttach e, a, _,
    ⟨conePair f (intoAttach e) i (Iso.refl _) (Category.comp_id _)⟩⟩

open CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The geometric placement takes the third vertex to the attachment and
its given second arrow to the inclusion (X 4218–4222). -/
def MatchesAttachments (K : T ⥤ Model C) : Prop := ∀ t : Triangle T, t ∈ distTriang T →
  ∃ (a : C.Obj) (i : represented C a ≅ K.obj t.obj₁)
    (j : K.obj t.obj₃ ≅ attach (i.hom ≫ K.map t.mor₁)),
      K.map t.mor₂ ≫ j.hom = intoAttach (i.hom ≫ K.map t.mor₁)

theorem realizesConePairs {K : T ⥤ Model C} (matchCone : MatchesAttachments K) :
    RealizesConePairs (K ⋙ inclusion C) := by
  intro t ht
  obtain ⟨a, i, j, h⟩ := matchCone t ht
  exact ⟨C.coyoneda a, value C _, _, ⟨conePair _ _ i j h⟩⟩

end ExoticS4.Annular.ExtensionTower

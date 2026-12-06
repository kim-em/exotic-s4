module

public import ExoticS4.Lib.Strict.TraceComplex
public import Mathlib.CategoryTheory.Localization.Construction

/-!
# Derived right modules of a bigraded dg category

The Ind-completed target of X l.3890–3896 and 4330–4332 is modeled on
the derived category of modules of the annular category. Its unit comes
from the right representable of the empty core.
-/

@[expose] public section

namespace ExoticS4.DGCat

open CategoryTheory

variable {k : Type} [CommRing k]

instance (C : DGCat k) : Category C.RightModule where
  Hom M N := M.Hom N
  id M := ⟨fun a => GComplex.Hom.id (M.obj a), fun _ _ _ _ => rfl⟩
  comp f g := ⟨fun a => (g.app a).comp (f.app a), fun a b u x =>
    (congrArg (g.app a).f (f.natural a b u x)).trans (g.natural a b u ((f.app b).f x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Weak equivalences of right modules are tested at every object. -/
def rightModuleQuasiIso (C : DGCat k) : MorphismProperty C.RightModule :=
  fun _ _ f => ∀ a, (f.app a).QuasiIso

/-- The derived category of right dg modules is the localization at
objectwise quasi-isomorphisms. -/
abbrev DerivedRightModules (C : DGCat k) := (rightModuleQuasiIso C).Localization

/-- The representable of an object viewed in derived right modules. -/
noncomputable def derivedRepresentable (C : DGCat k) (a : C.Obj) : C.DerivedRightModules :=
  (rightModuleQuasiIso C).Q.obj (C.coyoneda a)

end ExoticS4.DGCat

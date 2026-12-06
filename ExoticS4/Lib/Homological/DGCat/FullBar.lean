module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit

/-!
# Restricting a sewing to a full subcategory

The width stages of X l.2025–2038, 2221–2228 keep every morphism complex between
the retained arguments. The cap modules restrict along the same inclusion.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- Keep exactly the objects satisfying `P` and the entire Hom complexes
between those objects (X l.2027–2028). -/
def fullSubcategory (C : DGCat k) (P : C.Obj → Prop) : DGCat k where
  Obj := Subtype P
  Hom a b := C.Hom a.val b.val
  comp a b c := C.comp a.val b.val c.val
  id a := C.id a.val
  id_deg a := C.id_deg a.val
  id_closed a := C.id_closed a.val
  id_comp a b := C.id_comp a.val b.val
  comp_id a b := C.comp_id a.val b.val
  assoc a b c d := C.assoc a.val b.val c.val d.val

/-- The dg functor including the retained objects with their original morphisms. -/
def fullInclusion (C : DGCat k) (P : C.Obj → Prop) : DGFunctor (C.fullSubcategory P) C where
  obj := Subtype.val
  map a b := GComplex.Hom.id (C.Hom a.val b.val)
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

variable {C : DGCat k} (P : C.Obj → Prop) (M : C.RightModule) (L : C.LeftModule)

/-- Sewing the restrictions of the same caps over the full subcategory (X l.2025–2028). -/
noncomputable def fullBar : GComplex k :=
  barTensor ((C.fullInclusion P).restrictRight M) ((C.fullInclusion P).restrictLeft L)

/-- Include the strings of the restricted sewing in the original bar (X l.2032–2038). -/
noncomputable def fullBarInclusion : GComplex.Hom (fullBar P M L) (barTensor M L) :=
  (C.fullInclusion P).restrictedBarComparison M L

/-- Any retained argument carries its original cap pairing across the inclusion
(X l.2036, 2251–2252). -/
theorem fullBarInclusion_pair (a : (C.fullSubcategory P).Obj) (m : (M.obj a.val).V)
    (x : (L.obj a.val).V) :
    (fullBarInclusion P M L).f
      ((barPair ((C.fullInclusion P).restrictRight M) ((C.fullInclusion P).restrictLeft L) a).f
        (m ⊗ₜ x)) = (barPair M L a.val).f (m ⊗ₜ x) :=
  (C.fullInclusion P).restrictedBarComparison_pair M L a m x

end ExoticS4.DGCat

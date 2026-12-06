/-
The marked external balance on representable product kernels (F l.646–651, 702–706).
-/
module

public import ExoticS4.Lib.Homological.DGCat.Yoneda
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Bending an appended marked cylinder in product caps

Contract the two representatives in their own seam categories. The given
shifted adjunction on the contracted Hom identifies the two product bars.
The cylinder and both of its exterior factors can be nonidentity.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MarkedBoundaryMate

open DGCat TensorProduct CategoryTheory

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The product bar contracts to the Hom between its two exterior ends
(F l.567–575, 634–641). -/
def contract (C : DGCat k) (a b : C.Obj) :
    (barTensor (C.coyoneda b) (C.yoneda a)).H ≃ₗ[k] (C.Hom a b).H :=
  LinearEquiv.ofLinearMap (yonedaAug (C.coyoneda b) a).mapH (yonedaUnit (C.coyoneda b) a).mapH
    (LinearMap.ext (yonedaAug_mapH_unit (C.coyoneda b) a))
    (LinearMap.ext (yonedaUnit_mapH_aug (C.coyoneda b) a))

/-- Actual seam objects with all bigraded cohomology classes as arrows.
The quantum normalization of a reflected band belongs to the adjoint
used on these objects (F l.248–253, 625–632). -/
structure SeamObject (C : DGCat k) where
  /-- The object of the dg seam category. -/
  obj : C.Obj

instance (C : DGCat k) : Category (SeamObject C) where
  Hom u v := (C.Hom u.obj v.obj).H
  id u := (C.Hom u.obj u.obj).cls _ (C.id_closed u.obj)
  comp {u v w} x m := (C.comp u.obj v.obj w.obj).mapH₂ m x
  id_comp {u v} x := by
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls x
    exact ((C.comp u.obj u.obj v.obj).mapH₂_cls hf (C.id_closed _)).trans
        ((C.Hom u.obj v.obj).cls_congr _ _ (C.compL_id _ _ f))
  comp_id {u v} x := by
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls x
    exact ((C.comp u.obj v.obj v.obj).mapH₂_cls (C.id_closed _) hf).trans
        ((C.Hom u.obj v.obj).cls_congr _ _ (C.id_compL _ _ f))
  assoc {u v w z} x y m := by
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls x
    obtain ⟨g, hg, rfl⟩ := GComplex.exists_cls y
    obtain ⟨h, hh, rfl⟩ := GComplex.exists_cls m
    simp only [GComplex.Hom.mapH₂_cls]
    exact (C.Hom u.obj z.obj).cls_congr _ _ (C.compL_assoc _ _ _ _ f g h).symm

/-- The actual length-zero pairing of two marked product-cap classes
(F l.267–279, 692–698). -/
def pair {u w v : SeamObject C} (x : u ⟶ w) (m : w ⟶ v) :
    (barTensor (C.coyoneda v.obj) (C.yoneda u.obj)).H :=
  (barPair (C.coyoneda v.obj) (C.yoneda u.obj) w.obj).mapH₂ m x

/-- On a length-zero representative the contraction composes the two
marked arrows at their specified index, in all bidegrees (F l.634–641). -/
theorem contract_pair {u w v : SeamObject C} (x : u ⟶ w) (m : w ⟶ v) :
    contract C u.obj v.obj (pair x m) = x ≫ m := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls (A := C.Hom u.obj w.obj) x
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls (A := C.Hom w.obj v.obj) m
  change (yonedaAug (C.coyoneda v.obj) u.obj).mapH
    ((barPair _ _ _).mapH₂ _ _) = (C.comp _ _ _).mapH₂ _ _
  simp only [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls]
  exact (C.Hom u.obj v.obj).cls_congr _ _ ((yonedaAugV_incl _ _ 0 _).trans
    (yonedaAug0_gen (C.coyoneda v.obj) u.obj w.obj m x))

variable {F : SeamObject C ⥤ SeamObject D} {G : SeamObject D ⥤ SeamObject C}

/-- Conjugate the shifted boundary adjunction by the two product-kernel
contractions. This compares different seam categories (F l.646–651, 702–706). -/
def transfer (adj : F ⊣ G) (u : SeamObject C) (v : SeamObject D) :
    (barTensor (D.coyoneda v.obj) (D.yoneda (F.obj u).obj)).H ≃
      (barTensor (C.coyoneda (G.obj v).obj) (C.yoneda u.obj)).H :=
  (contract D (F.obj u).obj v.obj).toEquiv.trans ((adj.homEquiv u v).trans
    (contract C u.obj (G.obj v).obj).toEquiv.symm)

/-- The upper cut appends the band to the lower mark and then applies the
strip. The lower cut first takes the strip's right mate and reflects the
upper mark. The two actual bar classes agree after transfer, even when
the cylinder changes the seam object (F l.702–706). -/
theorem transfer_pair (adj : F ⊣ G) {u w : SeamObject C} {z v : SeamObject D}
    (x : u ⟶ w) (h : F.obj w ⟶ z) (m : z ⟶ v) :
    transfer adj u v (pair (F.map x ≫ h) m) =
      pair x (adj.homEquiv w z h ≫ G.map m) :=
  (contract C u.obj (G.obj v).obj).injective <| calc
    _ = adj.homEquiv u v (contract D (F.obj u).obj v.obj (pair (F.map x ≫ h) m)) :=
      (contract C u.obj (G.obj v).obj).apply_symm_apply _
    _ = _ := by simp only [contract_pair, Category.assoc, adj.homEquiv_naturality_left,
                  adj.homEquiv_naturality_right]

/-- Two successive boundary strips give the transfer for the composite
adjunction. The intermediate bar contraction cancels its own section on
every class (F l.628–630, 646–651, 704–706). -/
theorem transfer_comp {E : DGCat k} {F' : SeamObject D ⥤ SeamObject E}
    {G' : SeamObject E ⥤ SeamObject D} (adj : F ⊣ G) (adj' : F' ⊣ G')
    (u : SeamObject C) (v : SeamObject E) :
    transfer (adj.comp adj') u v =
      (transfer adj' (F.obj u) v).trans (transfer adj u (G'.obj v)) := by
  ext x
  simp only [transfer, Adjunction.comp_homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Functor.comp_obj]

end ExoticS4.Movie.MarkedBoundaryMate

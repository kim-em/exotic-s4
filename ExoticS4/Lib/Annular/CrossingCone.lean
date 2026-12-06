module

public import ExoticS4.Lib.Annular.ResolutionTowers
import all ExoticS4.Lib.Annular.ResolutionTowers
import all ExoticS4.Lib.Gl2.Tangle.CxCone
public import ExoticS4.Lib.Gl2.Tangle.Morse
public import ExoticS4.Lib.Gl2.Tangle.FoamConeTrace

/-!
# The two resolution terms of the cut braid

The positive crossing at the two-core cut has its oriented smoothing in degree zero.
Its cone uses the actual saddle (X 1766–1775; F 1272–1283, 2595–2601).
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory
open private cone_d_block from ExoticS4.Lib.Annular.ResolutionTowers
set_option backward.isDefEq.respectTransparency false

/-- The cone of the saddle between single terms carries the same differential as
the two-term crossing. This applies to any arrow in the additive category. -/
def singleMapConeIso {A : Type*} [Category.{0} A] [Preadditive A] {X Y : A} (f : X ⟶ Y) :
    cone (singleMap f 0) ≅ twoTerm f (-1) := by
  refine coordinateIso _ _ Equiv.boolEquivPUnitSumPUnit.symm
    (fun i => match i with | .inl _ => Iso.refl _ | .inr _ => Iso.refl _)
    (fun i => by cases i <;> rfl) (fun i j => by
      cases i <;> cases j <;> rw [cone_d_block, Iso.refl_hom, Iso.refl_hom,
        Category.comp_id, Category.id_comp] <;> first | rfl | (simp [single]; rfl))

end ExoticS4.Gl2.Tangle.Cx

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory Strict DGCat
variable {R k B I : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (F : I → Cx (FoamCat P k B)) {E : DGCat k}
  (G : DGFunctor (dgCatOn F) E) {a b : I}

private theorem placed_closed (f : F a ⟶ F b) :
    (E.Hom (G.obj a) (G.obj b)).d ((G.map a b).f (matrixIncl _ _ f.f)) = 0 :=
  (G.map a b).map_closed ((matrixIncl_d _ _ _).trans
    ((congrArg (matrixIncl _ _) (Cx.Hom.closed (k := k) f)).trans (map_zero _)))

private theorem placed_inverse {f : F a ⟶ F b} {g : F b ⟶ F a} (hf : f ≫ g = 𝟙 _) :
    E.compL (G.obj a) (G.obj b) (G.obj a) ((G.map b a).f (matrixIncl _ _ g.f))
      ((G.map a b).f (matrixIncl _ _ f.f)) = E.id _ :=
  (G.map_comp ..).symm.trans ((congrArg (G.map a a).f
    (show (dgCatOn F).compL a b a (matrixIncl _ _ g.f) (matrixIncl _ _ f.f) = (dgCatOn F).id a from
      (TensorProduct.lift.tmul _ _).trans ((matrixIncl_comp _ _ _ f.f g.f).trans
        (congrArg (matrixIncl _ _) (congrArg Cx.Hom.f hf))))).trans (G.map_id a))

/-- The trace classes of chain-isomorphic members of a placed family agree, also
after reducing foam coefficients (F 2595–2601). -/
theorem identityClass_map_iso (e : F a ≅ F b) :
    Trace.identityClass (G.obj b) = Trace.identityClass (G.obj a) := by
  simpa only [Int.negOnePow_zero, Units.val_one, one_smul] using
    Trace.identityClass_shift (h := 0) (q := 0)
      ((G.map a b).map_mem_deg (matrixIncl_homog _ _ _ _ e.hom.deg))
      ((G.map b a).map_mem_deg (matrixIncl_homog _ _ _ _ e.inv.deg))
      (placed_closed F G e.hom) (placed_closed F G e.inv)
      (placed_inverse F G e.inv_hom_id) (placed_inverse F G e.hom_inv_id)

namespace PositiveCrossing

variable (X : FoamCat P k B) {u v : X.E} (h : u ≠ v)

/-- Unshifted homological representatives of both smoothings and the actual
positive crossing, retaining the quantum shift of the first smoothing. -/
def family : Fin 3 → Cx (FoamCat P k B) :=
  ![Cx.single (X.shiftBy (-1)) 0, Cx.single ((X.shiftBy (-1)).surgery u v) 0, X.posCrossing h]

/-- The off-diagonal entry of the positive crossing in the foam disk (F 1279–1283). -/
def arrow : family X h 0 ⟶ family X h 1 := Cx.singleMap ((X.shiftBy (-1)).saddle h) 0

/-- The two resolutions, the braid and the cone needed to compare them in one dg category. -/
abbrev cutFamily := coneFamily (family X h) (arrow X h)

/-- The cyclic class of the braid uses the oriented smoothing with positive
sign and the other smoothing with negative sign, after any dg placement.
The comparison includes the saddle entry of the actual crossing differential
(X 1766–1775; F 2595–2601). -/
theorem identityClass_crossing (G : DGFunctor (dgCatOn (cutFamily X h)) E) :
    Trace.identityClass (G.obj (.inl 2)) =
      Trace.identityClass (G.obj (.inl 1)) - Trace.identityClass (G.obj (.inl 0)) :=
  (identityClass_map_iso (cutFamily X h) G (a := .inr .cone) (b := .inl 2)
    (Cx.singleMapConeIso ((X.shiftBy (-1)).saddle h))).trans
      (identityClass_map_cone (family X h) (arrow X h) G)

/-- The signed smoothing expansion in the undeformed disk at the same marked
braid (X 1758–1775). -/
theorem reduced_identityClass_crossing :
    Trace.identityClass (C := Reduced.dgCatOn (cutFamily X h)) (.inl 2) =
      Trace.identityClass (C := Reduced.dgCatOn (cutFamily X h)) (.inl 1) -
        Trace.identityClass (C := Reduced.dgCatOn (cutFamily X h)) (.inl 0) :=
  identityClass_crossing X h (reduceFamily (cutFamily X h))

end PositiveCrossing

end ExoticS4.Gl2.Tangle.FoamCat

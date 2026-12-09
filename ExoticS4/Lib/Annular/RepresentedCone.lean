module

public import ExoticS4.Lib.Annular.CutTriangles
public import ExoticS4.Lib.Strict.TraceConeIdentity
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Representing the cone and its inclusion by dg block maps

A cone in a geometric dg category has a twisted graded biproduct. Its
four block maps identify the localized module cone, with its specified
inclusion, with the Yoneda object of the geometric cone (X 4214–4222).
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory DGCat TensorProduct

variable {k : Type} [Field k] {C : DGCat k}

set_option backward.isDefEq.respectTransparency false

/-- Desuspension of a right module. Right composition carries no extra
sign, since the shifted module is the first tensor factor (X 3867–3871). -/
def DGCat.RightModule.desuspend (M : C.RightModule) : C.RightModule where
  obj a := (M.obj a).unshift
  act a b :=
    { f := (M.act a b).f
      comm := TensorProduct.ext' fun x f => by
        change (M.act a b).f ((-(M.obj b).d x) ⊗ₜ[k] f +
          (-(M.obj b).sgn x) ⊗ₜ[k] (C.Hom a b).d f) = -(M.obj a).d ((M.act a b).f (x ⊗ₜ[k] f))
        rw [neg_tmul, neg_tmul, ← neg_add, map_neg, neg_inj]
        exact (M.act a b).comm_apply (x ⊗ₜ[k] f)
      deg_le h q := GComplex.tensorDeg_le _ _ fun t r x f hx hf =>
        M.actR_mem a b (h₁ := t - 1) (q₁ := r) hx hf (by omega) (by omega) }
  act_id := M.act_id
  act_act := M.act_act

namespace Strict.Trace.ConeBlocks

variable {S Y K : C.Obj} (B : ConeBlocks S Y K)

theorem arrow_sign : (C.Hom S Y).sgn B.arrow = -B.arrow := by
  simpa using (C.Hom S Y).sgn_deg 1 0 _ B.arrow_deg

/-- The twisting entry of degree one becomes the degree-zero arrow from
the desuspended Yoneda module. -/
def moduleArrow : ((C.coyoneda S).desuspend).Hom (C.coyoneda Y) where
  app a :=
    { f := C.compL a S Y B.arrow
      comm := LinearMap.ext fun x => by
        simpa [B.d_arrow, B.arrow_sign, RightModule.desuspend, GComplex.unshift] using
          (C.d_compL a S Y B.arrow x).symm
      deg_le h q _ hx := C.compL_mem _ _ _ B.arrow_deg (h₂ := h - 1) hx (by omega) (by omega) }
  natural a b f x := (C.compL_assoc a b S Y f x B.arrow).symm

/-- Postcomposition with the two inclusions adds the graded coordinates.
The differential of the first inclusion produces the off-diagonal entry. -/
def assemble : (RightModule.cone B.moduleArrow).Hom (C.coyoneda K) where
  app a :=
    { f := LinearMap.coprod (C.compL a S K B.inclX) (C.compL a Y K B.inclY)
      comm := LinearMap.ext fun ⟨x, y⟩ => by
        simp [RightModule.cone, moduleArrow, RightModule.desuspend,
          GComplex.unshift, C.d_compL, B.d_inclX, B.d_inclY, C.compL_assoc,
          (C.Hom S K).sgn_deg 0 0 _ B.inclX_deg, (C.Hom Y K).sgn_deg 0 0 _ B.inclY_deg,
          add_left_comm, add_comm]
      deg_le h q p hp := add_mem
        (C.compL_mem _ _ _ B.inclX_deg (h₂ := h + 1 - 1) hp.1 (by omega) (by omega))
        (C.compL_mem _ _ _ B.inclY_deg hp.2 (by omega) (by omega)) }
  natural a b f p := by
    change C.compL a S K B.inclX (C.compL a b S p.1 f) +
      C.compL a Y K B.inclY (C.compL a b Y p.2 f) =
      C.compL a b K (C.compL b S K B.inclX p.1 + C.compL b Y K B.inclY p.2) f
    simp only [map_add, LinearMap.add_apply, C.compL_assoc]

theorem assemble_apply (a : C.Obj) (x : (C.Hom a S).V) (y : (C.Hom a Y).V) :
    (B.assemble.app a).f (x, y) = C.compL a S K B.inclX x + C.compL a Y K B.inclY y := rfl

theorem projY_inclX : C.compL S K Y B.projY B.inclX = 0 := by
  have eqn := congrArg (fun z => C.compL S K Y B.projY (C.compL S K K z B.inclX)) B.split
  simpa [← C.compL_assoc, B.projY_inclY, C.compL_assoc S S K Y,
    C.compL_assoc S K S K, B.projX_inclX, C.id_compL, C.compL_id] using eqn

/-- The underlying inverse recovers the two projections of the geometric cone. -/
theorem assemble_bijective (a : C.Obj) : Function.Bijective (B.assemble.app a).f :=
  let inv := fun z => (C.compL a K S B.projX z, C.compL a K Y B.projY z)
  have left : Function.LeftInverse inv (B.assemble.app a).f := fun ⟨x, y⟩ => by
    change inv (C.compL a S K B.inclX x + C.compL a Y K B.inclY y) = (x, y)
    simp [inv, ← C.compL_assoc, B.projX_inclX, B.projX_inclY,
      B.projY_inclY, B.projY_inclX, C.id_compL]
  have right : Function.RightInverse inv (B.assemble.app a).f := fun z =>
    (show C.compL a S K B.inclX (C.compL a K S B.projX z) +
      C.compL a Y K B.inclY (C.compL a K Y B.projY z) = z from by
      simpa [C.compL_assoc, C.id_compL] using congrArg (fun u => C.compL a K K u z) B.split)
  ⟨left.injective, right.surjective⟩

/-- The actual geometric cone represents the localized module cone. -/
def representedCone :
    C.rightModuleQuasiIso.Q.obj (RightModule.cone B.moduleArrow) ≅ C.derivedRepresentable K :=
  Localization.isoOfHom _ C.rightModuleQuasiIso B.assemble fun a =>
    (B.assemble.app a).quasiIso_of_bijective (B.assemble_bijective a)

/-- The specified second map of the module cone is the geometric target
inclusion on every test object. -/
theorem assemble_inclusion (a : C.Obj) (y : (C.Hom a Y).V) :
    (B.assemble.app a).f (((Annular.moduleConeInclusion B.moduleArrow).app a).f y) =
      C.compL a Y K B.inclY y := by
  change C.compL a S K B.inclX 0 + C.compL a Y K B.inclY y = _
  rw [map_zero, zero_add]

end Strict.Trace.ConeBlocks

/-- Yoneda map of a closed degree-zero arrow. -/
def DGCat.yonedaArrow {a b : C.Obj} (f : (C.Hom a b).V) (df : (C.Hom a b).d f = 0)
    (hf : f ∈ (C.Hom a b).deg 0 0) : (C.coyoneda a).Hom (C.coyoneda b) where
  app := C.postComp f df hf
  natural p q v x := (C.compL_assoc p q a b v x f).symm

theorem DGCat.rightModuleHom_ext {M N : C.RightModule} {f g : M.Hom N}
    (h : ∀ a x, (f.app a).f x = (g.app a).f x) : f = g := by
  cases f with | mk f hf =>
    cases g with | mk g hg =>
      have e : f = g := funext fun a => GComplex.Hom.ext (LinearMap.ext (h a))
      cases e
      rfl

namespace Strict.Trace.ConeBlocks

open ComposableArrows

variable {X S Y K : C.Obj} (B : ConeBlocks S Y K)
  (u : (C.Hom X S).V) (du : (C.Hom X S).d u = 0) (hu : u ∈ (C.Hom X S).deg (-1) 0)

/-- The shift isomorphism as a degree-zero map of desuspended Yoneda modules. -/
def desuspendSource : (C.coyoneda X).Hom ((C.coyoneda S).desuspend) where
  app a :=
    { f := C.compL a X S u
      comm := LinearMap.ext fun x => by
        simpa [du, (C.Hom X S).sgn_deg (-1) 0 u hu, RightModule.desuspend, GComplex.unshift]
          using congrArg Neg.neg (C.d_compL a X S u x).symm
      deg_le h q _ hx := C.compL_mem _ _ _ hu hx (by omega) (by omega) }
  natural a b f x := (C.compL_assoc a b X S f x u).symm

variable (v : (C.Hom S X).V) (vu : C.compL X S X v u = C.id X)
  (uv : C.compL S X S u v = C.id S)

include vu uv in
/-- The graded inverse identifies the desuspended source before localization. -/
theorem desuspendSource_bijective (a : C.Obj) :
    Function.Bijective ((desuspendSource u du hu).app a).f :=
  let inverse := C.compL a S X v
  have left : Function.LeftInverse inverse ((desuspendSource u du hu).app a).f := fun x =>
    (C.compL_assoc a X S X x u v).symm.trans (vu ▸ C.id_compL a X x)
  have right : Function.RightInverse inverse ((desuspendSource u du hu).app a).f := fun x =>
    (C.compL_assoc a S X S x v u).symm.trans (uv ▸ C.id_compL a S x)
  ⟨left.injective, right.surjective⟩

/-- The two arrows from a geometric dg cone give exactly a localized cone
pair as required by `RealizesConePairs` (X 4214–4222). -/
def yonedaConePair (f : (C.Hom X Y).V) (df : (C.Hom X Y).d f = 0)
    (hf : f ∈ (C.Hom X Y).deg 0 0) (mark : C.compL X S Y B.arrow u = f) :
    let Q := C.rightModuleQuasiIso.Q
    mk₂ (Q.map (yonedaArrow f df hf)) (Q.map (yonedaArrow B.inclY B.d_inclY B.inclY_deg)) ≅
      mk₂ (Q.map B.moduleArrow) (Q.map (Annular.moduleConeInclusion B.moduleArrow)) := by
  let Q := C.rightModuleQuasiIso.Q
  let s := desuspendSource u du hu
  let e := Localization.isoOfHom Q C.rightModuleQuasiIso s fun a =>
    (s.app a).quasiIso_of_bijective (desuspendSource_bijective u du hu v vu uv a)
  let i := yonedaArrow B.inclY B.d_inclY B.inclY_deg
  have first : (yonedaArrow f df hf : C.coyoneda X ⟶ C.coyoneda Y) =
      @CategoryStruct.comp C.RightModule _ _ _ _ s B.moduleArrow := by
    apply rightModuleHom_ext
    intro a x
    exact (mark ▸ C.compL_assoc a X S Y x u B.arrow)
  have second : @CategoryStruct.comp C.RightModule _ _ _ _
      (Annular.moduleConeInclusion B.moduleArrow)
      B.assemble = i := by
    apply rightModuleHom_ext
    exact B.assemble_inclusion
  refine isoMk₂ e (Iso.refl _) B.representedCone.symm ?_ ?_
  · change Q.map (yonedaArrow f df hf) ≫ 𝟙 _ = Q.map s ≫ Q.map B.moduleArrow
    rw [Category.comp_id, ← Q.map_comp, first]
  · change Q.map i ≫ B.representedCone.inv =
      𝟙 _ ≫ Q.map (Annular.moduleConeInclusion B.moduleArrow)
    rw [Category.id_comp, Iso.comp_inv_eq]
    change Q.map i = Q.map (Annular.moduleConeInclusion B.moduleArrow) ≫ Q.map B.assemble
    rw [← Q.map_comp, second]

end Strict.Trace.ConeBlocks

end ExoticS4

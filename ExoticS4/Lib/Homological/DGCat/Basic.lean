/-
Bigraded dg categories and their modules, as used for the derived gluing of paper F (l.205-217)
and of paper X (l.243-262).
-/
module

public import ExoticS4.Lib.Homological.GComplex

/-!
# dg categories and modules

`DGCat k` is a small bigraded dg category over `k`, with left (covariant) and right
(contravariant) dg modules, representable modules and cones of module maps. A dg algebra is a
`DGCat` with one object.

The structure fields state composition and the actions as chain maps out of a tensor product.
For computations we also provide them as bilinear maps, `DGCat.compL`, `LeftModule.actL` and
`RightModule.actR`, with the Leibniz rule and the compatibility with the parity operator.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

/-- A (small) bigraded dg category over `k`. `Hom a b` is the complex of morphisms `a → b` and
`comp a b c` composes `g ⊗ f ↦ g ∘ f` for `f : a → b`, `g : b → c`. -/
structure DGCat (k : Type) [CommRing k] where
  /-- Objects. -/
  Obj : Type
  /-- Morphism complexes. -/
  Hom : Obj → Obj → GComplex k
  /-- Composition `Hom b c ⊗ Hom a b → Hom a c`. -/
  comp : ∀ a b c, GComplex.Hom ((Hom b c).tensor (Hom a b)) (Hom a c)
  /-- Identities. -/
  id : ∀ a, (Hom a a).V
  id_deg : ∀ a, id a ∈ (Hom a a).deg 0 0
  id_closed : ∀ a, (Hom a a).d (id a) = 0
  id_comp : ∀ a b (f : (Hom a b).V), (comp a b b).f (id b ⊗ₜ f) = f
  comp_id : ∀ a b (f : (Hom a b).V), (comp a a b).f (f ⊗ₜ id a) = f
  assoc : ∀ a b c e (f : (Hom a b).V) (g : (Hom b c).V) (h : (Hom c e).V),
    (comp a b e).f ((comp b c e).f (h ⊗ₜ g) ⊗ₜ f) = (comp a c e).f (h ⊗ₜ (comp a b c).f (g ⊗ₜ f))

namespace DGCat

/-- A left dg module (covariant): `Hom a b ⊗ L a → L b`. -/
structure LeftModule (C : DGCat k) where
  /-- Values. -/
  obj : C.Obj → GComplex k
  /-- The action. -/
  act : ∀ a b, GComplex.Hom ((C.Hom a b).tensor (obj a)) (obj b)
  id_act : ∀ a (x : (obj a).V), (act a a).f (C.id a ⊗ₜ x) = x
  act_act : ∀ a b c (f : (C.Hom a b).V) (g : (C.Hom b c).V) (x : (obj a).V),
    (act b c).f (g ⊗ₜ (act a b).f (f ⊗ₜ x)) = (act a c).f ((C.comp a b c).f (g ⊗ₜ f) ⊗ₜ x)

/-- A right dg module (contravariant): `M b ⊗ Hom a b → M a`. -/
structure RightModule (C : DGCat k) where
  /-- Values. -/
  obj : C.Obj → GComplex k
  /-- The action. -/
  act : ∀ a b, GComplex.Hom ((obj b).tensor (C.Hom a b)) (obj a)
  act_id : ∀ a (x : (obj a).V), (act a a).f (x ⊗ₜ C.id a) = x
  act_act : ∀ a b c (f : (C.Hom a b).V) (g : (C.Hom b c).V) (x : (obj c).V),
    (act a b).f ((act b c).f (x ⊗ₜ g) ⊗ₜ f) = (act a c).f (x ⊗ₜ (C.comp a b c).f (g ⊗ₜ f))

variable {C : DGCat k}

/-- A map of left modules. -/
structure LeftModule.Hom (L L' : C.LeftModule) where
  /-- Components. -/
  app : ∀ a, GComplex.Hom (L.obj a) (L'.obj a)
  natural : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
    (app b).f ((L.act a b).f (f ⊗ₜ x)) = (L'.act a b).f (f ⊗ₜ (app a).f x)

/-- A map of right modules. -/
structure RightModule.Hom (M M' : C.RightModule) where
  /-- Components. -/
  app : ∀ a, GComplex.Hom (M.obj a) (M'.obj a)
  natural : ∀ a b (f : (C.Hom a b).V) (x : (M.obj b).V),
    (app a).f ((M.act a b).f (x ⊗ₜ f)) = (M'.act a b).f ((app b).f x ⊗ₜ f)

/-- The representable left module `Hom(a, -)`. -/
def yoneda (C : DGCat k) (a : C.Obj) : C.LeftModule where
  obj b := C.Hom a b
  act b c := C.comp a b c
  id_act b x := C.id_comp a b x
  act_act b c e f g x := (C.assoc a b c e x f g).symm

/-- The representable right module `Hom(-, a)`. -/
def coyoneda (C : DGCat k) (a : C.Obj) : C.RightModule where
  obj b := C.Hom b a
  act b c := C.comp b c a
  act_id b x := C.comp_id b a x
  act_act b c e f g x := C.assoc b c e a f g x

/-- The map of left modules `Hom(a, -) → L` determined by a closed element of `L a` of
bidegree `(0, 0)`: `f ↦ f • x`. -/
def LeftModule.ofElement (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (_hx : (L.obj a).d x = 0) (_hdeg : x ∈ (L.obj a).deg 0 0) : (C.yoneda a).Hom L where
  app b :=
    { f := (L.act a b).f ∘ₗ (TensorProduct.mk k (C.Hom a b).V (L.obj a).V).flip x
      comm := sorry
      deg_le := sorry }
  natural := sorry

/-- The cone of a map of left modules, objectwise the cone of complexes. The action on the
shifted summand carries the Koszul sign: `f • (s x) = s((sgn f) • x)`. -/
def LeftModule.cone {L L' : C.LeftModule} (φ : L.Hom L') : C.LeftModule where
  obj a := GComplex.cone (φ.app a)
  act a b :=
    { f := TensorProduct.lift
        { toFun := fun f =>
            LinearMap.prodMap
              ((L.act a b).f ∘ₗ TensorProduct.mk k _ _ ((C.Hom a b).sgn f))
              ((L'.act a b).f ∘ₗ TensorProduct.mk k _ _ f)
          map_add' := sorry
          map_smul' := sorry }
      comm := sorry
      deg_le := sorry }
  id_act := sorry
  act_act := sorry

/-- The cone of a map of right modules, objectwise the cone of complexes. -/
def RightModule.cone {M M' : C.RightModule} (φ : M.Hom M') : C.RightModule where
  obj a := GComplex.cone (φ.app a)
  act a b :=
    { f := TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun f =>
                ((M.act a b).f (x.1 ⊗ₜ f), (M'.act a b).f (x.2 ⊗ₜ f))
              map_add' := sorry
              map_smul' := sorry }
          map_add' := sorry
          map_smul' := sorry }
      comm := sorry
      deg_le := sorry }
  act_id := sorry
  act_act := sorry

/-! ### Composition and the actions as bilinear maps -/

variable (C)

/-- Composition as a bilinear map, `compL g f = g ∘ f`. -/
def compL (a b c : C.Obj) : (C.Hom b c).V →ₗ[k] (C.Hom a b).V →ₗ[k] (C.Hom a c).V :=
  LinearMap.compr₂ (TensorProduct.mk k (C.Hom b c).V (C.Hom a b).V)
    (show (C.Hom b c).V ⊗[k] (C.Hom a b).V →ₗ[k] (C.Hom a c).V from (C.comp a b c).f)

theorem compL_apply (a b c : C.Obj) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    C.compL a b c g f = (C.comp a b c).f (g ⊗ₜ[k] f) := rfl

theorem d_compL (a b c : C.Obj) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (C.Hom a c).d (C.compL a b c g f) =
      C.compL a b c ((C.Hom b c).d g) f + C.compL a b c ((C.Hom b c).sgn g) ((C.Hom a b).d f) := by
  have h := (C.comp a b c).comm_apply (g ⊗ₜ[k] f)
  exact h.symm.trans (map_add (show (C.Hom b c).V ⊗[k] (C.Hom a b).V →ₗ[k] (C.Hom a c).V from
    (C.comp a b c).f) _ _)

theorem sgn_compL (a b c : C.Obj) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (C.Hom a c).sgn (C.compL a b c g f) =
      C.compL a b c ((C.Hom b c).sgn g) ((C.Hom a b).sgn f) :=
  ((C.comp a b c).sgn_apply (g ⊗ₜ[k] f)).symm

theorem compL_assoc (a b c e : C.Obj) (f : (C.Hom a b).V) (g : (C.Hom b c).V)
    (h : (C.Hom c e).V) :
    C.compL a b e (C.compL b c e h g) f = C.compL a c e h (C.compL a b c g f) :=
  C.assoc a b c e f g h

variable {C}

/-- The left action as a bilinear map. -/
def LeftModule.actL (L : C.LeftModule) (a b : C.Obj) :
    (C.Hom a b).V →ₗ[k] (L.obj a).V →ₗ[k] (L.obj b).V :=
  LinearMap.compr₂ (TensorProduct.mk k (C.Hom a b).V (L.obj a).V)
    (show (C.Hom a b).V ⊗[k] (L.obj a).V →ₗ[k] (L.obj b).V from (L.act a b).f)

theorem LeftModule.d_actL (L : C.LeftModule) (a b : C.Obj) (f : (C.Hom a b).V)
    (x : (L.obj a).V) :
    (L.obj b).d (L.actL a b f x) =
      L.actL a b ((C.Hom a b).d f) x + L.actL a b ((C.Hom a b).sgn f) ((L.obj a).d x) := by
  have h := (L.act a b).comm_apply (f ⊗ₜ[k] x)
  exact h.symm.trans (map_add (show (C.Hom a b).V ⊗[k] (L.obj a).V →ₗ[k] (L.obj b).V from
    (L.act a b).f) _ _)

theorem LeftModule.actL_actL (L : C.LeftModule) (a b c : C.Obj) (f : (C.Hom a b).V)
    (g : (C.Hom b c).V) (x : (L.obj a).V) :
    L.actL b c g (L.actL a b f x) = L.actL a c (C.compL a b c g f) x :=
  L.act_act a b c f g x

/-- The right action as a bilinear map. -/
def RightModule.actR (M : C.RightModule) (a b : C.Obj) :
    (M.obj b).V →ₗ[k] (C.Hom a b).V →ₗ[k] (M.obj a).V :=
  LinearMap.compr₂ (TensorProduct.mk k (M.obj b).V (C.Hom a b).V)
    (show (M.obj b).V ⊗[k] (C.Hom a b).V →ₗ[k] (M.obj a).V from (M.act a b).f)

theorem RightModule.d_actR (M : C.RightModule) (a b : C.Obj) (x : (M.obj b).V)
    (f : (C.Hom a b).V) :
    (M.obj a).d (M.actR a b x f) =
      M.actR a b ((M.obj b).d x) f + M.actR a b ((M.obj b).sgn x) ((C.Hom a b).d f) := by
  have h := (M.act a b).comm_apply (x ⊗ₜ[k] f)
  exact h.symm.trans (map_add (show (M.obj b).V ⊗[k] (C.Hom a b).V →ₗ[k] (M.obj a).V from
    (M.act a b).f) _ _)

theorem RightModule.sgn_actR (M : C.RightModule) (a b : C.Obj) (x : (M.obj b).V)
    (f : (C.Hom a b).V) :
    (M.obj a).sgn (M.actR a b x f) = M.actR a b ((M.obj b).sgn x) ((C.Hom a b).sgn f) :=
  ((M.act a b).sgn_apply (x ⊗ₜ[k] f)).symm

theorem RightModule.actR_actR (M : C.RightModule) (a b c : C.Obj) (f : (C.Hom a b).V)
    (g : (C.Hom b c).V) (x : (M.obj c).V) :
    M.actR a b (M.actR b c x g) f = M.actR a c x (C.compL a b c g f) :=
  M.act_act a b c f g x

end DGCat

end ExoticS4

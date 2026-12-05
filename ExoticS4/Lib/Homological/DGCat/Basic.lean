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

/-- The representable left module `Hom(a, -)`. Reducible, so that `((C.yoneda a).obj b).V` is seen
as `(C.Hom a b).V`. -/
@[reducible] def yoneda (C : DGCat k) (a : C.Obj) : C.LeftModule where
  obj b := C.Hom a b
  act b c := C.comp a b c
  id_act b x := C.id_comp a b x
  act_act b c e f g x := (C.assoc a b c e x f g).symm

/-- The representable right module `Hom(-, a)`. -/
@[reducible] def coyoneda (C : DGCat k) (a : C.Obj) : C.RightModule where
  obj b := C.Hom b a
  act b c := C.comp b c a
  act_id b x := C.comp_id b a x
  act_act b c e f g x := C.assoc b c e a f g x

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

theorem sgn_id (a : C.Obj) : (C.Hom a a).sgn (C.id a) = C.id a := by
  rw [(C.Hom a a).sgn_deg 0 0 _ (C.id_deg a)]
  simp

theorem id_compL (a b : C.Obj) (f : (C.Hom a b).V) : C.compL a b b (C.id b) f = f :=
  C.id_comp a b f

theorem compL_id (a b : C.Obj) (f : (C.Hom a b).V) : C.compL a a b f (C.id a) = f :=
  C.comp_id a b f

theorem compL_mem (a b c : C.Obj) {g : (C.Hom b c).V} {f : (C.Hom a b).V}
    {h₁ q₁ h₂ q₂ h q : ℤ} (hg : g ∈ (C.Hom b c).deg h₁ q₁) (hf : f ∈ (C.Hom a b).deg h₂ q₂)
    (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) : C.compL a b c g f ∈ (C.Hom a c).deg h q :=
  (C.comp a b c).deg_le h q (GComplex.tmul_mem_tensorDeg _ _ hg hf hh hq)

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


theorem LeftModule.id_actL (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V) :
    L.actL a a (C.id a) x = x :=
  L.id_act a x

theorem LeftModule.actL_mem (L : C.LeftModule) (a b : C.Obj) {f : (C.Hom a b).V}
    {x : (L.obj a).V} {h₁ q₁ h₂ q₂ h q : ℤ} (hf : f ∈ (C.Hom a b).deg h₁ q₁)
    (hx : x ∈ (L.obj a).deg h₂ q₂) (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    L.actL a b f x ∈ (L.obj b).deg h q :=
  (L.act a b).deg_le h q (GComplex.tmul_mem_tensorDeg _ _ hf hx hh hq)

theorem LeftModule.Hom.app_actL {L L' : C.LeftModule} (φ : L.Hom L') (a b : C.Obj)
    (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (φ.app b).f (L.actL a b f x) = L'.actL a b f ((φ.app a).f x) :=
  φ.natural a b f x

theorem RightModule.actR_id (M : C.RightModule) (a : C.Obj) (x : (M.obj a).V) :
    M.actR a a x (C.id a) = x :=
  M.act_id a x

theorem RightModule.actR_mem (M : C.RightModule) (a b : C.Obj) {x : (M.obj b).V}
    {f : (C.Hom a b).V} {h₁ q₁ h₂ q₂ h q : ℤ} (hx : x ∈ (M.obj b).deg h₁ q₁)
    (hf : f ∈ (C.Hom a b).deg h₂ q₂) (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    M.actR a b x f ∈ (M.obj a).deg h q :=
  (M.act a b).deg_le h q (GComplex.tmul_mem_tensorDeg _ _ hx hf hh hq)

theorem RightModule.Hom.app_actR {M M' : C.RightModule} (φ : M.Hom M') (a b : C.Obj)
    (f : (C.Hom a b).V) (x : (M.obj b).V) :
    (φ.app a).f (M.actR a b x f) = M'.actR a b ((φ.app b).f x) f :=
  φ.natural a b f x

/-! ### Maps out of representables, and cones -/

/-- The component at `b` of the map `Hom(a, -) → L`, `f ↦ f • x`. -/
def LeftModule.ofElementApp (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) (b : C.Obj) :
    GComplex.Hom (C.Hom a b) (L.obj b) where
  f := (L.act a b).f ∘ₗ (TensorProduct.mk k (C.Hom a b).V (L.obj a).V).flip x
  comm := by
    refine LinearMap.ext fun f => ?_
    change L.actL a b ((C.Hom a b).d f) x = (L.obj b).d (L.actL a b f x)
    rw [L.d_actL, hx, map_zero, add_zero]
  deg_le := fun h q _ hf => L.actL_mem a b hf hdeg (add_zero h) (add_zero q)

/-- The map of left modules `Hom(a, -) → L` determined by a closed element of `L a` of
bidegree `(0, 0)`: `f ↦ f • x`. -/
def LeftModule.ofElement (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) : (C.yoneda a).Hom L where
  app b := L.ofElementApp a x hx hdeg b
  natural := fun b c f g => (L.actL_actL a b c g f x).symm

theorem LeftModule.ofElement_app (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) (b : C.Obj) (f : (C.Hom a b).V) :
    ((L.ofElement a x hx hdeg).app b).f f = L.actL a b f x := rfl

/-- The action on the cone of a map of left modules, as a bilinear map:
`f • (s x, y) = (s((sgn f) • x), f • y)`. -/
def LeftModule.coneAct (L L' : C.LeftModule) (a b : C.Obj) :
    (C.Hom a b).V →ₗ[k] (L.obj a).V × (L'.obj a).V →ₗ[k] (L.obj b).V × (L'.obj b).V :=
  LinearMap.mk₂ k (fun f p => (L.actL a b ((C.Hom a b).sgn f) p.1, L'.actL a b f p.2))
    (by intros; simp [map_add]) (by intros; simp [map_smul])
    (by intros; simp [map_add]) (by intros; simp [map_smul])

theorem LeftModule.coneAct_apply (L L' : C.LeftModule) (a b : C.Obj) (f : (C.Hom a b).V)
    (x : (L.obj a).V) (y : (L'.obj a).V) :
    L.coneAct L' a b f (x, y) = (L.actL a b ((C.Hom a b).sgn f) x, L'.actL a b f y) := rfl

/-- The action on the cone of a map of left modules, as a chain map. -/
def LeftModule.coneActHom {L L' : C.LeftModule} (φ : L.Hom L') (a b : C.Obj) :
    GComplex.Hom ((C.Hom a b).tensor (GComplex.cone (φ.app a))) (GComplex.cone (φ.app b)) where
  f := TensorProduct.lift (L.coneAct L' a b)
  comm := by
    refine TensorProduct.ext' fun f p => ?_
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift (L.coneAct L' a b)
        ((C.Hom a b).d f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V) +
          (C.Hom a b).sgn f ⊗ₜ[k]
            ((GComplex.cone (φ.app a)).d (x, y) : (L.obj a).V × (L'.obj a).V)) =
      (GComplex.cone (φ.app b)).d (TensorProduct.lift (L.coneAct L' a b)
        (f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V)))
    rw [map_add, GComplex.cone_d_apply, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, L.coneAct_apply, L.coneAct_apply, L.coneAct_apply,
      GComplex.cone_d_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, L.d_actL, GComplex.sgn_sgn, GComplex.d_sgn, map_neg,
        LinearMap.neg_apply]
      abel
    · simp only [Prod.snd_add, L'.d_actL, φ.app_actL, map_add]
      abel
  deg_le := fun h q z hz => by
    refine GComplex.tensorDeg_le (C.Hom a b) (GComplex.cone (φ.app a))
      (S := ((GComplex.cone (φ.app b)).deg h q).comap (TensorProduct.lift (L.coneAct L' a b)))
      (fun h₁ q₁ f p hf hp => ?_) hz
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := (GComplex.mem_cone_deg (φ.app a)).1 hp
    change TensorProduct.lift (L.coneAct L' a b)
      (f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V)) ∈ (GComplex.cone (φ.app b)).deg h q
    rw [TensorProduct.lift.tmul, L.coneAct_apply]
    exact (GComplex.mem_cone_deg (φ.app b)).2
      ⟨L.actL_mem a b ((C.Hom a b).sgn_mem hf) hx (by ring) (by ring),
        L'.actL_mem a b hf hy (by ring) (by ring)⟩

/-- The cone of a map of left modules, objectwise the cone of complexes. The action on the
shifted summand carries the Koszul sign: `f • (s x) = s((sgn f) • x)`. -/
def LeftModule.cone {L L' : C.LeftModule} (φ : L.Hom L') : C.LeftModule where
  obj a := GComplex.cone (φ.app a)
  act a b := LeftModule.coneActHom φ a b
  id_act := fun a p => by
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift (L.coneAct L' a a)
      (C.id a ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V)) = (x, y)
    rw [TensorProduct.lift.tmul, L.coneAct_apply, C.sgn_id, L.id_actL, L'.id_actL]
  act_act := fun a b c f g p => by
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift (L.coneAct L' b c) (g ⊗ₜ[k]
        (TensorProduct.lift (L.coneAct L' a b) (f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V)))) =
      TensorProduct.lift (L.coneAct L' a c)
        (C.compL a b c g f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      L.coneAct_apply, L.coneAct_apply, L.coneAct_apply, L.actL_actL, L'.actL_actL,
      C.sgn_compL]

/-- The action on the cone of a map of right modules, as a bilinear map:
`(s x, y) • f = (s(x • f), y • f)`. -/
def RightModule.coneAct (M M' : C.RightModule) (a b : C.Obj) :
    (M.obj b).V × (M'.obj b).V →ₗ[k] (C.Hom a b).V →ₗ[k] (M.obj a).V × (M'.obj a).V :=
  LinearMap.mk₂ k (fun p f => (M.actR a b p.1 f, M'.actR a b p.2 f))
    (by intros; simp [map_add]) (by intros; simp [map_smul])
    (by intros; simp [map_add]) (by intros; simp [map_smul])

theorem RightModule.coneAct_apply (M M' : C.RightModule) (a b : C.Obj) (x : (M.obj b).V)
    (y : (M'.obj b).V) (f : (C.Hom a b).V) :
    M.coneAct M' a b (x, y) f = (M.actR a b x f, M'.actR a b y f) := rfl

/-- The action on the cone of a map of right modules, as a chain map. -/
def RightModule.coneActHom {M M' : C.RightModule} (φ : M.Hom M') (a b : C.Obj) :
    GComplex.Hom ((GComplex.cone (φ.app b)).tensor (C.Hom a b)) (GComplex.cone (φ.app a)) where
  f := TensorProduct.lift (M.coneAct M' a b)
  comm := by
    refine TensorProduct.ext' fun p f => ?_
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift (M.coneAct M' a b)
        (((GComplex.cone (φ.app b)).d (x, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k] f +
          ((GComplex.cone (φ.app b)).sgn (x, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k]
            (C.Hom a b).d f) =
      (GComplex.cone (φ.app a)).d (TensorProduct.lift (M.coneAct M' a b)
        (((x, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k] f))
    rw [map_add, GComplex.cone_d_apply, GComplex.cone_sgn_apply, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, TensorProduct.lift.tmul, M.coneAct_apply, M.coneAct_apply,
      M.coneAct_apply, GComplex.cone_d_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, M.d_actR, map_neg, LinearMap.neg_apply]
      abel
    · simp only [Prod.snd_add, M'.d_actR, φ.app_actR, map_add, LinearMap.add_apply]
      abel
  deg_le := fun h q z hz => by
    refine GComplex.tensorDeg_le (GComplex.cone (φ.app b)) (C.Hom a b)
      (S := ((GComplex.cone (φ.app a)).deg h q).comap (TensorProduct.lift (M.coneAct M' a b)))
      (fun h₁ q₁ p f hp hf => ?_) hz
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := (GComplex.mem_cone_deg (φ.app b)).1 hp
    change TensorProduct.lift (M.coneAct M' a b)
      (((x, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k] f) ∈ (GComplex.cone (φ.app a)).deg h q
    rw [TensorProduct.lift.tmul, M.coneAct_apply]
    exact (GComplex.mem_cone_deg (φ.app a)).2
      ⟨M.actR_mem a b hx hf (by ring) (by ring), M'.actR_mem a b hy hf (by ring) (by ring)⟩

/-- The cone of a map of right modules, objectwise the cone of complexes. -/
def RightModule.cone {M M' : C.RightModule} (φ : M.Hom M') : C.RightModule where
  obj a := GComplex.cone (φ.app a)
  act a b := RightModule.coneActHom φ a b
  act_id := fun a p => by
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift (M.coneAct M' a a)
      (((x, y) : (M.obj a).V × (M'.obj a).V) ⊗ₜ[k] C.id a) = (x, y)
    rw [TensorProduct.lift.tmul, M.coneAct_apply, M.actR_id, M'.actR_id]
  act_act := fun a b c f g p => by
    obtain ⟨x, y⟩ := p
    change TensorProduct.lift (M.coneAct M' a b)
        ((TensorProduct.lift (M.coneAct M' b c)
          (((x, y) : (M.obj c).V × (M'.obj c).V) ⊗ₜ[k] g)) ⊗ₜ[k] f) =
      TensorProduct.lift (M.coneAct M' a c)
        (((x, y) : (M.obj c).V × (M'.obj c).V) ⊗ₜ[k] C.compL a b c g f)
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      M.coneAct_apply, M.coneAct_apply, M.coneAct_apply, M.actR_actR, M'.actR_actR]

end DGCat

end ExoticS4

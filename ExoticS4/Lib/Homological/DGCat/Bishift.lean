/-
Bigraded shifts of complexes and of left dg modules (X l.211-217, 4202-4204, 6966-6968).
-/
module

public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.Acyclic
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Bigraded shifts of left modules

"A shift `⟨b⟩`, `b = (h, q)`, raises perverse degree by `δ(b) = h + q`. The suspension `[1]`
lowers it by one." (X 6966–6968.) This file constructs the shift `L⟨a, b⟩` of a left dg
module and the maps out of a shifted representable.

* `GComplex.bishift A a b`: the complex `A` with `A⟨a, b⟩^{h,q} = A^{h-a,q-b}`. The
  differential is unchanged and the parity operator is multiplied by `(-1)^a`.
* `DGCat.LeftModule.bishift L a b`: the same module with the same action. A left action
  `f ⊗ x ↦ f • x` only moves `f` past nothing, so no Koszul sign appears: the Leibniz rule
  `d(f • x) = df • x + sgn(f) • dx` does not involve the parity of `x`. This model of the
  shift is isomorphic to the one with differential `(-1)^a d` and action twisted by the parity
  of `f`, by the parity operator of `L`; compare `LeftModule.suspend`, which is that model for
  `(a, b) = (-1, 0)`.
* `GComplex.bishift_Hdeg`: `H^{h,q}(A⟨a, b⟩) = H^{h-a,q-b}(A)`, an equality of submodules of
  the same cohomology module.
* `LeftModule.ofShiftedElement`: a closed element `x ∈ L(X)` of bidegree `(a, b)` is a map of
  left modules `Hom(X, -)⟨a, b⟩ → L`, and `LeftModule.Hom.app_shiftedYoneda` says every map
  out of a shifted representable is of this form (the Yoneda lemma).
* `LeftModule.Hom.id`, `LeftModule.Hom.comp`, `LeftModule.coneIncl`: identities, composites
  and the inclusion in a cone.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [CommRing k]

namespace GComplex

/-- The bigraded shift `A⟨a, b⟩`, with `A⟨a, b⟩^{h,q} = A^{h-a,q-b}`: a class of bidegree
`(h, q)` of `A` has bidegree `(h + a, q + b)` in `A⟨a, b⟩`. The differential is unchanged.

This definition is reducible, so that `(A.bishift a b).V` is seen as `A.V` by instance search,
`rw` and `simp`. -/
@[reducible] def bishift (A : GComplex k) (a b : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg (h - a) (q - b)
  d := A.d
  sgn := ((Int.negOnePow a : ℤˣ) : ℤ) • A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 - a, p.2 - b), fun p => (p.1 + a, p.2 + b), fun p => by simp,
      fun p => by simp⟩
  d_sq := A.d_sq
  d_deg := fun h q x hx => by
    have := A.d_deg _ _ x hx
    rwa [show h - a + 1 = h + 1 - a by ring] at this
  sgn_deg := fun h q x hx => by
    rw [LinearMap.smul_apply, A.sgn_deg _ _ x hx, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add]
    congr 3
    ring

theorem bishift_deg (A : GComplex k) (a b h q : ℤ) :
    (A.bishift a b).deg h q = A.deg (h - a) (q - b) := rfl

/-- `H^{h,q}(A⟨a, b⟩) = H^{h-a,q-b}(A)`. -/
theorem bishift_Hdeg (A : GComplex k) (a b h q : ℤ) :
    (A.bishift a b).Hdeg h q = A.Hdeg (h - a) (q - b) := rfl

theorem mem_bishift_deg (A : GComplex k) {a b h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    x ∈ (A.bishift a b).deg (h + a) (q + b) := by
  change x ∈ A.deg (h + a - a) (q + b - b)
  rwa [add_sub_cancel_right, add_sub_cancel_right]

/-- The shift of an acyclic complex is acyclic. -/
theorem Acyclic.bishift {A : GComplex k} (hA : A.Acyclic) (a b : ℤ) :
    (A.bishift a b).Acyclic := hA

end GComplex

namespace DGCat

open TensorProduct

variable {C : DGCat k}

/-- The bigraded shift `L⟨a, b⟩` of a left module (X 4202–4204, 6966–6968), with the same
action. Reducible, so that `((L.bishift a b).obj c).V` is seen as `(L.obj c).V`. -/
@[reducible] def LeftModule.bishift (L : C.LeftModule) (a b : ℤ) : C.LeftModule where
  obj c := (L.obj c).bishift a b
  act x y :=
    { f := (L.act x y).f
      comm := by
        refine TensorProduct.ext' fun g (z : (L.obj x).V) => ?_
        change (L.act x y).f ((C.Hom x y).d g ⊗ₜ[k] z + (C.Hom x y).sgn g ⊗ₜ[k] (L.obj x).d z) =
          (L.obj y).d ((L.act x y).f (g ⊗ₜ[k] z))
        exact (L.act x y).comm_apply (g ⊗ₜ[k] z)
      deg_le := fun h q => GComplex.tensorDeg_le (C.Hom x y) ((L.obj x).bishift a b)
        (S := (((L.obj y).bishift a b).deg h q).comap (L.act x y).f) fun hg qg g z hgd hzd => by
        change (L.obj x).V at z
        have hzd' : z ∈ (L.obj x).deg (h - hg - a) (q - qg - b) := hzd
        change L.actL x y g z ∈ (L.obj y).deg (h - a) (q - b)
        exact L.actL_mem x y hgd hzd' (by ring) (by ring) }
  id_act := fun x z => L.id_act x z
  act_act := fun x y w f g z => L.act_act x y w f g z

theorem LeftModule.bishift_actL (L : C.LeftModule) (a b : ℤ) (x y : C.Obj) (f : (C.Hom x y).V)
    (z : (L.obj x).V) : (L.bishift a b).actL x y f z = L.actL x y f z := rfl

/-- The shift by `(0, 0)` is the module itself. -/
def LeftModule.unshiftZero (L : C.LeftModule) : (L.bishift 0 0).Hom L where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        have hx' : x ∈ (L.obj c).deg (h - 0) (q - 0) := hx
        rwa [sub_zero, sub_zero] at hx' }
  natural _ _ _ _ := rfl

theorem LeftModule.unshiftZero_quasiIso (L : C.LeftModule) (c : C.Obj) :
    (L.unshiftZero.app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

/-- The identity map of a left module. -/
def LeftModule.Hom.id (L : C.LeftModule) : L.Hom L where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- The composite of two maps of left modules. -/
def LeftModule.Hom.comp {L M N : C.LeftModule} (g : M.Hom N) (f : L.Hom M) : L.Hom N where
  app a := (g.app a).comp (f.app a)
  natural a b r x := by
    change (g.app b).f ((f.app b).f ((L.act a b).f (r ⊗ₜ x))) =
      (N.act a b).f (r ⊗ₜ (g.app a).f ((f.app a).f x))
    rw [f.natural, g.natural]

theorem LeftModule.Hom.comp_app {L M N : C.LeftModule} (g : M.Hom N) (f : L.Hom M) (a : C.Obj)
    (x : (L.obj a).V) : ((g.comp f).app a).f x = (g.app a).f ((f.app a).f x) := rfl

/-- The inclusion of the target of a map of left modules in its cone. -/
def LeftModule.coneIncl {L L' : C.LeftModule} (φ : L.Hom L') : L'.Hom (LeftModule.cone φ) where
  app a := GComplex.coneIncl (φ.app a)
  natural a b f y := by
    change ((0 : (L.obj b).V), L'.actL a b f y) = L.coneAct L' a b f (0, y)
    rw [L.coneAct_apply, map_zero]

theorem LeftModule.coneIncl_app {L L' : C.LeftModule} (φ : L.Hom L') (a : C.Obj)
    (y : (L'.obj a).V) : ((LeftModule.coneIncl φ).app a).f y = ((0 : (L.obj a).V), y) := rfl

/-- The action on a cone. -/
theorem LeftModule.cone_actL' {L L' : C.LeftModule} (φ : L.Hom L') (a b : C.Obj)
    (f : (C.Hom a b).V) (x : (L.obj a).V) (y : (L'.obj a).V) :
    (LeftModule.cone φ).actL a b f ((x, y) : (L.obj a).V × (L'.obj a).V) =
      ((L.actL a b ((C.Hom a b).sgn f) x, L'.actL a b f y) : (L.obj b).V × (L'.obj b).V) := by
  change TensorProduct.lift (L.coneAct L' a b) (f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V)) = _
  rw [TensorProduct.lift.tmul, L.coneAct_apply]

/-- The map of left modules `Hom(X, -)⟨a, b⟩ → L` determined by a closed element of `L X` of
bidegree `(a, b)`: `f ↦ f • x`. -/
def LeftModule.ofShiftedElement (L : C.LeftModule) (X : C.Obj) (a b : ℤ) (x : (L.obj X).V)
    (hx : (L.obj X).d x = 0) (hdeg : x ∈ (L.obj X).deg a b) :
    ((C.yoneda X).bishift a b).Hom L where
  app c :=
    { f := (L.actL X c).flip x
      comm := by
        refine LinearMap.ext fun (f : (C.Hom X c).V) => ?_
        have h := L.d_actL X c f x
        rw [hx, map_zero, add_zero] at h
        exact h.symm
      deg_le := fun h q (f : (C.Hom X c).V) hf => by
        have hf' : f ∈ (C.Hom X c).deg (h - a) (q - b) := hf
        exact L.actL_mem X c hf' hdeg (by ring) (by ring) }
  natural := fun c e f g => (L.actL_actL X c e g f x).symm

theorem LeftModule.ofShiftedElement_app (L : C.LeftModule) (X : C.Obj) (a b : ℤ)
    (x : (L.obj X).V) (hx : (L.obj X).d x = 0) (hdeg : x ∈ (L.obj X).deg a b) (c : C.Obj)
    (f : (C.Hom X c).V) : ((L.ofShiftedElement X a b x hx hdeg).app c).f f = L.actL X c f x := rfl

/-- The identity of `X`, as an element of the shifted representable, has bidegree `(a, b)`. -/
theorem id_mem_bishift (C : DGCat k) (X : C.Obj) (a b : ℤ) :
    C.id X ∈ (((C.yoneda X).bishift a b).obj X).deg a b := by
  change C.id X ∈ (C.Hom X X).deg (a - a) (b - b)
  rw [sub_self, sub_self]
  exact C.id_deg X

/-- **The Yoneda lemma** for a shifted representable: a map of left modules out of
`Hom(X, -)⟨a, b⟩` is `f ↦ f • x` for `x` the image of the identity. -/
theorem LeftModule.Hom.app_shiftedYoneda {L : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom L) (c : C.Obj) (f : (C.Hom X c).V) :
    (ψ.app c).f f = L.actL X c f ((ψ.app X).f (C.id X)) := by
  have h := ψ.natural X c f (C.id X)
  change (ψ.app c).f (C.compL X X c f (C.id X)) = _ at h
  rwa [C.compL_id] at h

/-- The image of the identity under a map out of a shifted representable. -/
abbrev LeftModule.Hom.unitImage {L : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom L) : (L.obj X).V := (ψ.app X).f (C.id X)

theorem LeftModule.Hom.unitImage_closed {L : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom L) : (L.obj X).d ψ.unitImage = 0 :=
  (ψ.app X).map_closed (C.id_closed X)

theorem LeftModule.Hom.unitImage_mem {L : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom L) : ψ.unitImage ∈ (L.obj X).deg a b :=
  (ψ.app X).map_mem_deg (C.id_mem_bishift X a b)

end DGCat

end ExoticS4

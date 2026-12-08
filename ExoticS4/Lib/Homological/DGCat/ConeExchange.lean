/-
Cones of maps out of shifted representables: homotopic maps, exchange of two cones, and the
cancellation of an isomorphism (the octahedral axiom in the three cases used for X l.7574-7575).
-/
module

public import ExoticS4.Lib.Homological.DGCat.Bishift

/-!
# Exchanging and cancelling cones

Three constructions on cones of maps of left dg modules, used to sort a finite filtration by
shifted simples (`Paper/Heart/PerverseSorting.lean`).

* `GComplex.coneIncl_coneIncl_quasiIso`: **cancellation.** For `f : A → M` and
  `g : B → cone f`, if the component `B → A[1]` of `g` is an isomorphism on cohomology, the
  inclusion `M → cone g` is a quasi-isomorphism.
* `DGCat.LeftModule.conePush`: the map `cone ψ → cone (φ ∘ ψ)`, a quasi-isomorphism when `φ`
  is one.
* `DGCat.LeftModule.coneSwap`: **exchange.** For `ψ : A → M` and `ψ' : B → M`, the cone of
  `B → M → cone ψ` is the cone of `A → M → cone ψ'`.
* `DGCat.LeftModule.coneHomotopy`: **homotopy.** Two maps `ψ₁, ψ₂ : Hom(X, -)⟨a, b⟩ → N` whose
  images of the identity differ by a coboundary `d w` have isomorphic cones, by
  `(y, z) ↦ (y, z - sgn(y) • w)`.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [CommRing k]

namespace GComplex

variable {A B M : GComplex k}

theorem Hom.cone_fst_d (f : Hom A M) (g : Hom B (cone f)) (y : B.V) :
    (g.f (B.d y)).1 = -A.d (g.f y).1 := by
  have h := g.comm_apply y
  have e := cone_d_apply f (g.f y).1 (g.f y).2
  rw [Prod.mk.eta] at e
  exact congrArg Prod.fst (h.trans e)

theorem Hom.cone_snd_d (f : Hom A M) (g : Hom B (cone f)) (y : B.V) :
    (g.f (B.d y)).2 = f.f (g.f y).1 + M.d (g.f y).2 := by
  have h := g.comm_apply y
  have e := cone_d_apply f (g.f y).1 (g.f y).2
  rw [Prod.mk.eta] at e
  exact congrArg Prod.snd (h.trans e)

theorem cone_cone_d_apply (f : Hom A M) (g : Hom B (cone f)) (y' : B.V) (y : A.V) (z : M.V) :
    (cone g).d ((y', ((y, z) : A.V × M.V)) : B.V × (A.V × M.V)) =
      ((-B.d y', (((g.f y').1 - A.d y, (g.f y').2 + (f.f y + M.d z)) : A.V × M.V)) :
        B.V × (A.V × M.V)) := by
  rw [cone_d_apply, cone_d_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (g.f y').1 + -A.d y = (g.f y').1 - A.d y
  rw [sub_eq_add_neg]

/-- **Cancellation.** If the component `B → A[1]` of `g : B → cone f` is injective and
surjective on cohomology, the inclusion `M → cone f → cone g` is a quasi-isomorphism. -/
theorem coneIncl_coneIncl_quasiIso (f : Hom A M) (g : Hom B (cone f))
    (hinj : ∀ y' : B.V, B.d y' = 0 → (∃ u, A.d u = (g.f y').1) → ∃ w', B.d w' = y')
    (hsurj : ∀ y : A.V, A.d y = 0 → ∃ v' u, B.d v' = 0 ∧ y = (g.f v').1 + A.d u) :
    ((coneIncl g).comp (coneIncl f)).QuasiIso := by
  have key : ∀ (y' : B.V) (y : A.V) (z : M.V), B.d y' = 0 → (g.f y').1 - A.d y = 0 →
      ∃ (v' w' : B.V) (u : A.V), B.d v' = 0 ∧ B.d w' = y' ∧
        y + (g.f w').1 = (g.f v').1 + A.d u := by
    intro y' y z hy' hy
    obtain ⟨w', hw'⟩ := hinj y' hy' ⟨y, (sub_eq_zero.mp hy).symm⟩
    have hcl : A.d (y + (g.f w').1) = 0 := by
      have h1 := f.cone_fst_d g w'
      rw [hw'] at h1
      rw [map_add, ← sub_eq_zero.mp hy, h1, neg_add_cancel]
    obtain ⟨v', u, hv', hu⟩ := hsurj _ hcl
    exact ⟨v', w', u, hv', hw', hu⟩
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro ξ hξ
    obtain ⟨z, hz, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨⟨y', y, w⟩, h⟩ := hξ
    rw [cone_cone_d_apply] at h
    have h1 : -B.d y' = 0 := congrArg Prod.fst h
    have h2 : (g.f y').1 - A.d y = 0 := congrArg (fun t => t.2.1) h
    have h3 : (g.f y').2 + (f.f y + M.d w) = z := congrArg (fun t => t.2.2) h
    obtain ⟨v', w', u, hv', hw', hu⟩ := key y' y w (neg_eq_zero.mp h1) h2
    have F1 := f.cone_snd_d g v'
    rw [hv', map_zero] at F1
    have F2 := f.cone_snd_d g w'
    rw [hw'] at F2
    have F3 := congrArg f.f hu
    rw [map_add, map_add, f.comm_apply] at F3
    have F1' : (0 : M.V) = f.f (g.f v').1 + M.d (g.f v').2 := F1
    refine (cls_eq_zero_iff_exists _ _ hz).2 ⟨-(g.f v').2 + f.f u + (w + (g.f w').2), ?_⟩
    rw [map_add, map_add, map_add, map_neg]
    grind
  · intro ξ
    obtain ⟨⟨y', y, z⟩, hc, rfl⟩ := exists_cls ξ
    have h := hc
    rw [cone_cone_d_apply] at h
    have h1 : -B.d y' = 0 := congrArg Prod.fst h
    have h2 : (g.f y').1 - A.d y = 0 := congrArg (fun t => t.2.1) h
    have h3 : (g.f y').2 + (f.f y + M.d z) = 0 := congrArg (fun t => t.2.2) h
    obtain ⟨v', w', u, hv', hw', hu⟩ := key y' y z (neg_eq_zero.mp h1) h2
    have F1 := f.cone_snd_d g v'
    rw [hv', map_zero] at F1
    have F2 := f.cone_snd_d g w'
    rw [hw'] at F2
    have F3 := congrArg f.f hu
    rw [map_add, map_add, f.comm_apply] at F3
    have F1' : (0 : M.V) = f.f (g.f v').1 + M.d (g.f v').2 := F1
    have hz2 : M.d (z + (g.f w').2 - (g.f v').2 + f.f u) = 0 := by
      rw [map_add, map_sub, map_add]
      grind
    refine ⟨M.cls _ hz2, ?_⟩
    rw [Hom.mapH_cls]
    refine cls_eq_of_sub_eq_d _ _ hc
      ((w' - v', ((u, 0) : A.V × M.V)) : B.V × (A.V × M.V)) ?_
    rw [cone_cone_d_apply]
    change _ = (((0 : B.V), ((0 : A.V), z + (g.f w').2 - (g.f v').2 + f.f u)) :
      B.V × (A.V × M.V)) - (y', ((y, z) : A.V × M.V))
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, map_sub, map_sub, hw', hv', map_zero, add_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -(y' - 0) = 0 - y'
      abel
    · change (g.f w' - g.f v').1 - A.d u = 0 - y
      rw [Prod.fst_sub]
      grind
    · change (g.f w' - g.f v').2 + f.f u = z + (g.f w').2 - (g.f v').2 + f.f u - z
      rw [Prod.snd_sub]
      abel

end GComplex

namespace DGCat

open TensorProduct

variable {C : DGCat k}

/-- The map of cones `cone ψ → cone (φ ∘ ψ)` induced by `φ`. -/
def LeftModule.conePush {A M M' : C.LeftModule} (ψ : A.Hom M) (φ : M.Hom M') :
    (LeftModule.cone ψ).Hom (LeftModule.cone (φ.comp ψ)) :=
  LeftModule.coneComparison ψ (φ.comp ψ) (LeftModule.Hom.id A) φ fun _ _ => rfl

/-- The map of cones induced by an objectwise quasi-isomorphism is one. -/
theorem LeftModule.conePush_quasiIso {A M M' : C.LeftModule} (ψ : A.Hom M) (φ : M.Hom M')
    (hφ : ∀ c, (φ.app c).QuasiIso) (c : C.Obj) : ((LeftModule.conePush ψ φ).app c).QuasiIso :=
  GComplex.coneComparison_quasiIso (ψ.app c) ((φ.comp ψ).app c) (GComplex.Hom.id _) (φ.app c)
    (fun _ => rfl) ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) (hφ c)

/-- The cone of the map out of `Hom(X, -)⟨0, 0⟩` given by an element of bidegree `(0, 0)` is
the cone of the map out of `Hom(X, -)`. -/
def LeftModule.coneUnshiftZero (N : C.LeftModule) (X : C.Obj) (u : (N.obj X).V)
    (hu : (N.obj X).d u = 0) (hdeg : u ∈ (N.obj X).deg 0 0) :
    (LeftModule.cone (N.ofShiftedElement X 0 0 u hu hdeg)).Hom
      (LeftModule.cone (N.ofElement X u hu hdeg)) :=
  LeftModule.coneComparison (N.ofShiftedElement X 0 0 u hu hdeg) (N.ofElement X u hu hdeg)
    (C.yoneda X).unshiftZero (LeftModule.Hom.id N) fun _ _ => rfl

theorem LeftModule.coneUnshiftZero_quasiIso (N : C.LeftModule) (X : C.Obj) (u : (N.obj X).V)
    (hu : (N.obj X).d u = 0) (hdeg : u ∈ (N.obj X).deg 0 0) (c : C.Obj) :
    ((N.coneUnshiftZero X u hu hdeg).app c).QuasiIso :=
  GComplex.coneComparison_quasiIso ((N.ofShiftedElement X 0 0 u hu hdeg).app c)
    ((N.ofElement X u hu hdeg).app c) ((C.yoneda X).unshiftZero.app c) (GComplex.Hom.id _)
    (fun _ => rfl) ((C.yoneda X).unshiftZero_quasiIso c)
    ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)

/-- The linear map `(y', (y, z)) ↦ (y, (y', z))`. -/
def swapL (U V W : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] : U × (V × W) →ₗ[k] V × (U × W) :=
  LinearMap.prod (LinearMap.fst k V W ∘ₗ LinearMap.snd k U (V × W))
    (LinearMap.prod (LinearMap.fst k U (V × W))
      (LinearMap.snd k V W ∘ₗ LinearMap.snd k U (V × W)))

theorem swapL_apply (U V W : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (t : U × (V × W)) :
    swapL (k := k) U V W t = (t.2.1, (t.1, t.2.2)) := rfl

/-- **Exchange.** For `ψ : A → M` and `ψ' : B → M`, the cone of `B → M → cone ψ` is the cone
of `A → M → cone ψ'`: both are `M ⊕ A[1] ⊕ B[1]`. -/
def LeftModule.coneSwap {A B M : C.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M) :
    (LeftModule.cone ((LeftModule.coneIncl ψ).comp ψ')).Hom
      (LeftModule.cone ((LeftModule.coneIncl ψ').comp ψ)) where
  app c :=
    { f := swapL (B.obj c).V (A.obj c).V (M.obj c).V
      comm := by
        refine LinearMap.ext fun (x : (B.obj c).V × ((A.obj c).V × (M.obj c).V)) => ?_
        obtain ⟨y', y, z⟩ := x
        have h1 := GComplex.cone_cone_d_apply (ψ.app c)
          (((LeftModule.coneIncl ψ).comp ψ').app c) y' y z
        have h2 := GComplex.cone_cone_d_apply (ψ'.app c)
          (((LeftModule.coneIncl ψ').comp ψ).app c) y y' z
        refine (congrArg (swapL (k := k) (B.obj c).V (A.obj c).V (M.obj c).V) h1).trans
          (Eq.trans ?_ h2.symm)
        rw [swapL_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change (0 : (A.obj c).V) - (A.obj c).d y = -(A.obj c).d y
          rw [zero_sub]
        · change -(B.obj c).d y' = (0 : (B.obj c).V) - (B.obj c).d y'
          rw [zero_sub]
        · change (ψ'.app c).f y' + ((ψ.app c).f y + (M.obj c).d z) =
            (ψ.app c).f y + ((ψ'.app c).f y' + (M.obj c).d z)
          abel
      deg_le := fun h q (x : (B.obj c).V × ((A.obj c).V × (M.obj c).V)) hx => by
        obtain ⟨y', y, z⟩ := x
        obtain ⟨hy', hy, hz⟩ := hx
        exact ⟨hy, hy', hz⟩ }
  natural c e r (x : (B.obj c).V × ((A.obj c).V × (M.obj c).V)) := by
    obtain ⟨y', y, z⟩ := x
    rfl

theorem LeftModule.coneSwap_bijective {A B M : C.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M)
    (c : C.Obj) : Function.Bijective ((LeftModule.coneSwap ψ ψ').app c).f := by
  change Function.Bijective (swapL (k := k) (B.obj c).V (A.obj c).V (M.obj c).V)
  constructor
  · rintro ⟨y', y, z⟩ ⟨y₁', y₁, z₁⟩ h
    rw [swapL_apply, swapL_apply] at h
    have h1 : y = y₁ := congrArg Prod.fst h
    have h2 : y' = y₁' := congrArg (fun t => t.2.1) h
    have h3 : z = z₁ := congrArg (fun t => t.2.2) h
    rw [h1, h2, h3]
  · rintro ⟨y, y', z⟩
    exact ⟨(y', (y, z)), rfl⟩

theorem LeftModule.coneSwap_quasiIso {A B M : C.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M)
    (c : C.Obj) : ((LeftModule.coneSwap ψ ψ').app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ (LeftModule.coneSwap_bijective ψ ψ' c)

/-- The linear map `(y, z) ↦ (y, z - η y)`. -/
def shearL (U W : Type) [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (η : U →ₗ[k] W) : U × W →ₗ[k] U × W :=
  LinearMap.prod (LinearMap.fst k U W) (LinearMap.snd k U W - η ∘ₗ LinearMap.fst k U W)

theorem shearL_apply (U W : Type) [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (η : U →ₗ[k] W) (t : U × W) : shearL U W η t = (t.1, t.2 - η t.1) := rfl

theorem shearL_bijective (U W : Type) [AddCommGroup U] [Module k U] [AddCommGroup W]
    [Module k W] (η : U →ₗ[k] W) : Function.Bijective (shearL U W η) := by
  constructor
  · rintro ⟨y, z⟩ ⟨y₁, z₁⟩ h
    rw [shearL_apply, shearL_apply] at h
    have h1 : y = y₁ := congrArg Prod.fst h
    have h2 : z - η y = z₁ - η y₁ := congrArg Prod.snd h
    rw [h1] at h2
    rw [h1, sub_left_inj.mp h2]
  · rintro ⟨y, z⟩
    refine ⟨(y, z + η y), ?_⟩
    rw [shearL_apply]
    exact Prod.ext rfl (add_sub_cancel_right z (η y))

/-- **Homotopy.** Two maps `ψ₁, ψ₂ : Hom(X, -)⟨a, b⟩ → N` whose images of the identity differ
by `d w` have isomorphic cones: `(y, z) ↦ (y, z - sgn(y) • w)`. -/
def LeftModule.coneHomotopy {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b) :
    (LeftModule.cone ψ₁).Hom (LeftModule.cone ψ₂) where
  app c :=
    { f := shearL (C.Hom X c).V (N.obj c).V ((N.actL X c).flip w ∘ₗ (C.Hom X c).sgn)
      comm := by
        refine LinearMap.ext fun (x : (C.Hom X c).V × (N.obj c).V) => ?_
        obtain ⟨y, z⟩ := x
        have e1 := GComplex.cone_d_apply (ψ₁.app c) y z
        have e2 := GComplex.cone_d_apply (ψ₂.app c) y
          (z - N.actL X c ((C.Hom X c).sgn y) w)
        have e3 := N.d_actL X c ((C.Hom X c).sgn y) w
        rw [GComplex.sgn_sgn, GComplex.d_sgn, hw, map_neg, LinearMap.neg_apply, map_sub,
          ← ψ₁.app_shiftedYoneda, ← ψ₂.app_shiftedYoneda] at e3
        refine (congrArg (shearL (C.Hom X c).V (N.obj c).V
          ((N.actL X c).flip w ∘ₗ (C.Hom X c).sgn)) e1).trans (Eq.trans ?_ e2.symm)
        rw [shearL_apply]
        refine Prod.ext rfl ?_
        change (ψ₁.app c).f y + (N.obj c).d z -
            N.actL X c ((C.Hom X c).sgn (-(C.Hom X c).d y)) w =
          (ψ₂.app c).f y + (N.obj c).d (z - N.actL X c ((C.Hom X c).sgn y) w)
        rw [map_sub, e3, map_neg, map_neg, LinearMap.neg_apply]
        abel
      deg_le := fun h q (x : (C.Hom X c).V × (N.obj c).V) hx => by
        obtain ⟨y, z⟩ := x
        obtain ⟨hy, hz⟩ := hx
        have hy' : y ∈ (C.Hom X c).deg (h + 1 - a) (q - b) := hy
        exact ⟨hy, sub_mem hz (N.actL_mem X c ((C.Hom X c).sgn_mem hy') hdeg (by ring)
          (by ring))⟩ }
  natural c e r (x : (C.Hom X c).V × (N.obj c).V) := by
    obtain ⟨y, z⟩ := x
    change ((C.compL X c e ((C.Hom c e).sgn r) y,
        N.actL c e r z - N.actL X e ((C.Hom X e).sgn (C.compL X c e ((C.Hom c e).sgn r) y)) w) :
          (C.Hom X e).V × (N.obj e).V) =
      (C.compL X c e ((C.Hom c e).sgn r) y,
        N.actL c e r (z - N.actL X c ((C.Hom X c).sgn y) w))
    rw [C.sgn_compL, GComplex.sgn_sgn, map_sub, N.actL_actL]

theorem LeftModule.coneHomotopy_bijective {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b)
    (c : C.Obj) : Function.Bijective ((LeftModule.coneHomotopy ψ₁ ψ₂ w hw hdeg).app c).f :=
  shearL_bijective _ _ _

theorem LeftModule.coneHomotopy_quasiIso {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b)
    (c : C.Obj) : ((LeftModule.coneHomotopy ψ₁ ψ₂ w hw hdeg).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ (LeftModule.coneHomotopy_bijective ψ₁ ψ₂ w hw hdeg c)

end DGCat

end ExoticS4

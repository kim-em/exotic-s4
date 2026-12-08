/-
The cone of a composite: the octahedron of `A → N → M` (used for X l.6976-6984, 7563-7565).
-/
module

public import ExoticS4.Lib.Homological.DGCat.ConeExchange

/-!
# The octahedron of a composite

For `ψ : A → N` and `φ : N → M` the map of cones `cone ψ → cone (φ ∘ ψ)` induced by `φ` has
cone quasi-isomorphic to the cone of `φ`. This is what refines a filtration: if `N` is a
submodule of `M` and `A` is a submodule of `N`, then `N / A` is a submodule of `M / A` with
quotient `M / N`.

* `GComplex.coneOctahedron`, `GComplex.coneOctahedron_quasiIso`: the map
  `((y₁, n), (y₂, m)) ↦ (n + ψ y₂, m)` and its quasi-isomorphism.
* `DGCat.LeftModule.coneOctahedron`: the same for left modules.
* `GComplex.coneIncl_quasiIso_of_acyclic`: the inclusion of the target in the cone of a map
  from an acyclic complex is a quasi-isomorphism.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [CommRing k]

namespace GComplex

variable {A N M : GComplex k}

/-- The inclusion of the target in the cone of a map from an acyclic complex is a
quasi-isomorphism. -/
theorem coneIncl_quasiIso_of_acyclic (f : Hom A M) (hA : A.Acyclic) :
    (coneIncl f).QuasiIso := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro ξ hξ
    obtain ⟨b, hb, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨⟨a, b'⟩, h⟩ := hξ
    rw [cone_d_apply] at h
    have h1 : -A.d a = 0 := congrArg Prod.fst h
    have h2 : f.f a + M.d b' = b := congrArg Prod.snd h
    obtain ⟨a', ha'⟩ := hA.cycle_bounds a (neg_eq_zero.mp h1)
    refine (cls_eq_zero_iff_exists _ _ hb).2 ⟨f.f a' + b', ?_⟩
    rw [map_add, ← f.comm_apply, ha', h2]
  · intro ξ
    obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_cls ξ
    have h := hc
    rw [cone_d_apply] at h
    have h1 : -A.d a = 0 := congrArg Prod.fst h
    have h2 : f.f a + M.d b = 0 := congrArg Prod.snd h
    obtain ⟨a', ha'⟩ := hA.cycle_bounds a (neg_eq_zero.mp h1)
    have hcl : M.d (b + f.f a') = 0 := by
      rw [map_add, ← f.comm_apply, ha', add_comm]
      exact h2
    refine ⟨M.cls _ hcl, ?_⟩
    rw [Hom.mapH_cls]
    refine cls_eq_of_sub_eq_d _ _ hc ((a', 0) : A.V × M.V) ?_
    rw [cone_d_apply, ha', map_zero, add_zero]
    change ((-a, f.f a') : A.V × M.V) = ((0, b + f.f a') : A.V × M.V) - (a, b)
    rw [Prod.mk_sub_mk, zero_sub, add_sub_cancel_left]

/-- The linear map `((y₁, n), (y₂, m)) ↦ (n + η y₂, m)`. -/
def octaL (U V W : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (η : U →ₗ[k] V) : (U × V) × (U × W) →ₗ[k] V × W :=
  LinearMap.prod
    (LinearMap.snd k U V ∘ₗ LinearMap.fst k (U × V) (U × W) +
      η ∘ₗ LinearMap.fst k U W ∘ₗ LinearMap.snd k (U × V) (U × W))
    (LinearMap.snd k U W ∘ₗ LinearMap.snd k (U × V) (U × W))

theorem octaL_apply (U V W : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (η : U →ₗ[k] V) (t : (U × V) × (U × W)) :
    octaL U V W η t = (t.1.2 + η t.2.1, t.2.2) := rfl

theorem cone_coneComparison_d_apply (ψ : Hom A N) (χ : Hom A M) (φ : Hom N M)
    (w : ∀ a, φ.f (ψ.f a) = χ.f ((Hom.id A).f a)) (y₁ : A.V) (n : N.V) (y₂ : A.V) (m : M.V) :
    (cone (coneComparison ψ χ (Hom.id A) φ w)).d
        ((((y₁, n) : A.V × N.V), ((y₂, m) : A.V × M.V)) : (A.V × N.V) × (A.V × M.V)) =
      ((((A.d y₁, -(ψ.f y₁ + N.d n)) : A.V × N.V),
        ((y₁ - A.d y₂, φ.f n + (χ.f y₂ + M.d m)) : A.V × M.V)) :
          (A.V × N.V) × (A.V × M.V)) := by
  rw [cone_d_apply, cone_d_apply, cone_d_apply]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · change - -A.d y₁ = A.d y₁
    rw [neg_neg]
  · change y₁ + -A.d y₂ = y₁ - A.d y₂
    rw [sub_eq_add_neg]

/-- **The octahedron.** For `ψ : A → N`, `φ : N → M` and `χ = φ ∘ ψ`, the cone of the map of
cones `cone ψ → cone χ` maps to the cone of `φ` by `((y₁, n), (y₂, m)) ↦ (n + ψ y₂, m)`. -/
def coneOctahedron (ψ : Hom A N) (χ : Hom A M) (φ : Hom N M)
    (w : ∀ a, φ.f (ψ.f a) = χ.f ((Hom.id A).f a)) :
    Hom (cone (coneComparison ψ χ (Hom.id A) φ w)) (cone φ) where
  f := octaL A.V N.V M.V ψ.f
  comm := by
    refine LinearMap.ext fun (x : (A.V × N.V) × (A.V × M.V)) => ?_
    obtain ⟨⟨y₁, n⟩, ⟨y₂, m⟩⟩ := x
    have h1 := cone_coneComparison_d_apply ψ χ φ w y₁ n y₂ m
    have h2 := cone_d_apply φ (n + ψ.f y₂) m
    refine (congrArg (octaL A.V N.V M.V ψ.f) h1).trans (Eq.trans ?_ h2.symm)
    rw [octaL_apply]
    have hw : φ.f (ψ.f y₂) = χ.f y₂ := w y₂
    refine Prod.ext ?_ ?_
    · change -(ψ.f y₁ + N.d n) + ψ.f (y₁ - A.d y₂) = -N.d (n + ψ.f y₂)
      rw [map_sub, map_add, ψ.comm_apply]
      abel
    · change φ.f n + (χ.f y₂ + M.d m) = φ.f (n + ψ.f y₂) + M.d m
      rw [map_add, hw]
      abel
  deg_le := fun h q (x : (A.V × N.V) × (A.V × M.V)) hx => by
    obtain ⟨⟨y₁, n⟩, ⟨y₂, m⟩⟩ := x
    obtain ⟨⟨_, hn⟩, ⟨hy₂, hm⟩⟩ := hx
    exact ⟨add_mem hn (ψ.deg_le _ _ hy₂), hm⟩

theorem coneOctahedron_quasiIso (ψ : Hom A N) (χ : Hom A M) (φ : Hom N M)
    (w : ∀ a, φ.f (ψ.f a) = χ.f ((Hom.id A).f a)) : (coneOctahedron ψ χ φ w).QuasiIso := by
  have hw : ∀ a, φ.f (ψ.f a) = χ.f a := w
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro ξ hξ
    obtain ⟨(x : (A.V × N.V) × (A.V × M.V)), hx, rfl⟩ := exists_cls ξ
    obtain ⟨⟨y₁, n⟩, ⟨y₂, m⟩⟩ := x
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨⟨n', m'⟩, h⟩ := hξ
    have h' : (cone φ).d ((n', m') : N.V × M.V) = ((n + ψ.f y₂, m) : N.V × M.V) := h
    rw [cone_d_apply] at h'
    have e1 : -N.d n' = n + ψ.f y₂ := congrArg Prod.fst h'
    have e2 : φ.f n' + M.d m' = m := congrArg Prod.snd h'
    have hx' := hx
    rw [cone_coneComparison_d_apply] at hx'
    have e3 : y₁ - A.d y₂ = 0 := congrArg (fun t => t.2.1) hx'
    refine (cls_eq_zero_iff_exists _ _ hx).2
      ⟨((((y₂, n') : A.V × N.V), ((0, m') : A.V × M.V)) : (A.V × N.V) × (A.V × M.V)), ?_⟩
    rw [cone_coneComparison_d_apply, map_zero, map_zero, sub_zero, zero_add, e2]
    refine Prod.ext (Prod.ext (sub_eq_zero.mp e3).symm ?_) rfl
    change -(ψ.f y₂ + N.d n') = n
    rw [neg_add, e1]
    abel
  · intro ξ
    obtain ⟨⟨n, m⟩, hc, rfl⟩ := exists_cls ξ
    have h := hc
    rw [cone_d_apply] at h
    have h1 : -N.d n = 0 := congrArg Prod.fst h
    have h2 : φ.f n + M.d m = 0 := congrArg Prod.snd h
    have hcl : (cone (coneComparison ψ χ (Hom.id A) φ w)).d
        ((((0, n) : A.V × N.V), ((0, m) : A.V × M.V)) : (A.V × N.V) × (A.V × M.V)) = 0 := by
      rw [cone_coneComparison_d_apply, map_zero, map_zero, map_zero, sub_zero, zero_add,
        zero_add, h2, neg_eq_zero.mp h1, neg_zero]
      rfl
    refine ⟨(cone (coneComparison ψ χ (Hom.id A) φ w)).cls _ hcl, ?_⟩
    rw [Hom.mapH_cls]
    refine cls_congr _ _ _ ?_
    change ((n + ψ.f 0, m) : N.V × M.V) = (n, m)
    rw [map_zero, add_zero]

end GComplex

namespace DGCat

variable {C : DGCat k}

/-- **The octahedron for left modules**: the cone of `cone ψ → cone (φ ∘ ψ)` maps to the cone
of `φ`. -/
def LeftModule.coneOctahedron {A N M : C.LeftModule} (ψ : A.Hom N) (φ : N.Hom M) :
    (LeftModule.cone (LeftModule.conePush ψ φ)).Hom (LeftModule.cone φ) where
  app c := GComplex.coneOctahedron (ψ.app c) ((φ.comp ψ).app c) (φ.app c) fun _ => rfl
  natural a b r (x : ((A.obj a).V × (N.obj a).V) × ((A.obj a).V × (M.obj a).V)) := by
    obtain ⟨⟨y₁, n⟩, ⟨y₂, m⟩⟩ := x
    change ((N.actL a b ((C.Hom a b).sgn r) n +
        (ψ.app b).f (A.actL a b ((C.Hom a b).sgn r) y₂), M.actL a b r m) :
          (N.obj b).V × (M.obj b).V) =
      (N.actL a b ((C.Hom a b).sgn r) (n + (ψ.app a).f y₂), M.actL a b r m)
    rw [map_add, ψ.app_actL]

theorem LeftModule.coneOctahedron_quasiIso {A N M : C.LeftModule} (ψ : A.Hom N) (φ : N.Hom M)
    (c : C.Obj) : ((LeftModule.coneOctahedron ψ φ).app c).QuasiIso :=
  GComplex.coneOctahedron_quasiIso (ψ.app c) ((φ.comp ψ).app c) (φ.app c) fun _ => rfl

/-- The inclusion of the target in the cone of a map from an objectwise acyclic module is an
objectwise quasi-isomorphism. -/
theorem LeftModule.coneIncl_quasiIso_of_acyclic {N M : C.LeftModule} (φ : N.Hom M)
    (hN : ∀ c, (N.obj c).Acyclic) (c : C.Obj) : ((LeftModule.coneIncl φ).app c).QuasiIso :=
  GComplex.coneIncl_quasiIso_of_acyclic (φ.app c) (hN c)

end DGCat

end ExoticS4

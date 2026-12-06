/-
Functoriality of the cofiber with fixed source, used for natural
quasi-isomorphisms in X l.7997–8001.

Ported from Jack McCarthy’s proof in pull request 263.
-/
module

public import ExoticS4.Lib.Homological.DGCat.RightBarCone
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Cofiber comparisons

A map between targets under a common source induces a map on cofibers. An
objectwise quasi-isomorphism of targets gives the same tested cofiber bounds.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- The map of cones `(a, b) ↦ (a, v b)` induced by a chain map `v : B → B'` with
`v ∘ φ = ψ`. -/
def coneMap {A B B' : GComplex k} (φ : Hom A B) (ψ : Hom A B') (v : Hom B B')
    (h : ∀ a, v.f (φ.f a) = ψ.f a) : Hom (cone φ) (cone ψ) where
  f := LinearMap.prodMap LinearMap.id v.f
  comm := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    change LinearMap.prodMap LinearMap.id v.f ((cone φ).d ((a, b) : A.V × B.V)) =
      (cone ψ).d ((a, v.f b) : A.V × B'.V)
    rw [cone_d_apply, cone_d_apply, LinearMap.prodMap_apply, LinearMap.id_apply, map_add, h,
      v.comm_apply]
  deg_le := fun _ _ _ hx => ⟨hx.1, v.deg_le _ _ hx.2⟩

theorem coneMap_apply {A B B' : GComplex k} (φ : Hom A B) (ψ : Hom A B') (v : Hom B B')
    (h : ∀ a, v.f (φ.f a) = ψ.f a) (a : A.V) (b : B.V) :
    (coneMap φ ψ v h).f ((a, b) : A.V × B.V) = ((a, v.f b) : A.V × B'.V) :=
  rfl

/-- A chain map with an inverse up to coboundaries on cocycles is a quasi-isomorphism. -/
theorem Hom.quasiIso_of_inverse (φ : Hom A B) (ψ : Hom B A)
    (h₁ : ∀ x, A.d x = 0 → ∃ y, ψ.f (φ.f x) = x + A.d y)
    (h₂ : ∀ x, B.d x = 0 → ∃ y, φ.f (ψ.f x) = x + B.d y) : φ.QuasiIso := by
  have k₁ : Function.LeftInverse ψ.mapH φ.mapH := fun ξ => by
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨y, hy⟩ := h₁ x hx
    rw [Hom.mapH_cls, Hom.mapH_cls]
    exact A.cls_eq_of_sub_eq_d _ hx y (by rw [hy, add_sub_cancel_left])
  have k₂ : Function.RightInverse ψ.mapH φ.mapH := fun ξ => by
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨y, hy⟩ := h₂ x hx
    rw [Hom.mapH_cls, Hom.mapH_cls]
    exact B.cls_eq_of_sub_eq_d _ hx y (by rw [hy, add_sub_cancel_left])
  exact ⟨k₁.injective, k₂.surjective⟩

/-- **Five lemma for cones.** If `v ∘ φ = ψ` and `v` is a quasi-isomorphism, the map of cones
`(a, b) ↦ (a, v b)` is a quasi-isomorphism. -/
theorem coneMap_quasiIso {B' : GComplex k} (φ : Hom A B) (ψ : Hom A B') (v : Hom B B')
    (h : ∀ a, v.f (φ.f a) = ψ.f a) (hv : v.QuasiIso) : (coneMap φ ψ v h).QuasiIso := by
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun ξ hξ => ?_), fun ξ => ?_⟩
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_cls ξ
    have hab' : -A.d a = 0 ∧ φ.f a + B.d b = 0 := by
      rw [cone_d_apply] at hab
      exact Prod.mk_eq_zero.mp hab
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨⟨a', b'⟩, he⟩ := hξ
    rw [cone_d_apply, coneMap_apply, Prod.mk.injEq] at he
    have ha' : A.d a' = -a := by rw [← he.1, neg_neg]
    have hc : B.d (b - φ.f a') = 0 := by
      rw [map_sub, ← φ.comm_apply, ha', map_neg, sub_neg_eq_add, add_comm, hab'.2]
    have hv0 : v.mapH (B.cls _ hc) = v.mapH 0 := by
      rw [map_zero, Hom.mapH_cls, cls_eq_zero_iff_exists]
      exact ⟨b', by rw [map_sub, h, ← he.2, add_sub_cancel_left]⟩
    obtain ⟨b'', hb''⟩ := (cls_eq_zero_iff_exists B _ hc).mp (hv.1 hv0)
    refine (cls_eq_zero_iff_exists _ _ _).mpr ⟨((a', b'') : A.V × B.V), ?_⟩
    rw [cone_d_apply, he.1, hb'', add_sub_cancel]
  · obtain ⟨⟨a, b'⟩, hab, rfl⟩ := exists_cls ξ
    have hab' : -A.d a = 0 ∧ ψ.f a + B'.d b' = 0 := by
      rw [cone_d_apply] at hab
      exact Prod.mk_eq_zero.mp hab
    have ha : A.d a = 0 := neg_eq_zero.mp hab'.1
    have hv0 : v.mapH (B.cls _ (φ.map_closed ha)) = v.mapH 0 := by
      rw [map_zero, Hom.mapH_cls, cls_eq_zero_iff_exists]
      exact ⟨-b', by rw [map_neg, h]; exact (eq_neg_of_add_eq_zero_left hab'.2).symm⟩
    obtain ⟨b₀, hb₀⟩ := (cls_eq_zero_iff_exists B _ _).mp (hv.1 hv0)
    have hy : B'.d (b' + v.f b₀) = 0 := by
      rw [map_add, ← v.comm_apply, hb₀, h, add_comm, hab'.2]
    obtain ⟨η, hη⟩ := hv.2 (B'.cls _ hy)
    obtain ⟨c, hc, rfl⟩ := exists_cls η
    rw [Hom.mapH_cls] at hη
    simp only [cls, Submodule.Quotient.eq] at hη
    obtain ⟨w, hw⟩ : ∃ w, B'.d w = v.f c - (b' + v.f b₀) := hη
    have hz : (cone φ).d ((a, -b₀ + c) : A.V × B.V) = 0 := by
      rw [cone_d_apply, Prod.mk_eq_zero, ha, neg_zero, map_add, map_neg, hb₀, hc, add_zero,
        add_neg_cancel]
      exact ⟨rfl, rfl⟩
    refine ⟨(cone φ).cls _ hz, ?_⟩
    rw [Hom.mapH_cls]
    refine (cone ψ).cls_eq_of_sub_eq_d _ _ ((0, w) : A.V × B'.V) ?_
    rw [cone_d_apply, coneMap_apply, hw]
    refine Prod.ext ?_ ?_
    · simp only [map_zero, neg_zero, Prod.fst_sub, sub_self]
    · simp only [map_zero, zero_add, Prod.snd_sub, map_add, map_neg]
      abel

end GComplex

namespace DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The map of cones of left modules `(x, y) ↦ (x, v y)` induced by `v : L' → L''` with
`v ∘ φ = ψ`. -/
def LeftModule.coneMap {L L' L'' : C.LeftModule} (φ : L.Hom L') (ψ : L.Hom L'')
    (v : L'.Hom L'') (h : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x) :
    (LeftModule.cone φ).Hom (LeftModule.cone ψ) where
  app c := GComplex.coneMap (φ.app c) (ψ.app c) (v.app c) (h c)
  natural a b f p := by
    obtain ⟨x, y⟩ := p
    change ((L.actL a b ((C.Hom a b).sgn f) x, (v.app b).f (L'.actL a b f y)) :
        (L.obj b).V × (L''.obj b).V) =
      (L.actL a b ((C.Hom a b).sgn f) x, L''.actL a b f ((v.app a).f y))
    rw [v.app_actL]

/-- The map of cones of right modules `(x, y) ↦ (x, v y)` induced by `v : M' → M''` with
`v ∘ φ = ψ`. -/
def RightModule.coneMap {M M' M'' : C.RightModule} (φ : M.Hom M') (ψ : M.Hom M'')
    (v : M'.Hom M'') (h : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x) :
    (RightModule.cone φ).Hom (RightModule.cone ψ) where
  app c := GComplex.coneMap (φ.app c) (ψ.app c) (v.app c) (h c)
  natural a b f p := by
    obtain ⟨x, y⟩ := p
    change ((M.actR a b x f, (v.app a).f (M'.actR a b y f)) : (M.obj a).V × (M''.obj a).V) =
      (M.actR a b x f, M''.actR a b ((v.app b).f y) f)
    rw [v.app_actR]

section Field

variable {K : Type} [Field K] {D : DGCat K}

/-- Relative bounds of right modules are invariant under quasi-isomorphism. -/
theorem RightModule.HasRelativeBound.of_quasiIso {M M' : D.RightModule} (φ : M.Hom M')
    (hφ : ∀ c, (φ.app c).QuasiIso) (d : ℤ) :
    M.HasRelativeBound d ↔ M'.HasRelativeBound d :=
  ⟨fun hM L hL => GComplex.CohGE.of_surjective (barMapRight φ L)
      (barMapRight_quasiIso φ L hφ).2 (hM L hL),
    fun hM L hL => GComplex.CohGE.of_injective (barMapRight φ L)
      (barMapRight_quasiIso φ L hφ).1 (hM L hL)⟩

end Field

end DGCat

end ExoticS4

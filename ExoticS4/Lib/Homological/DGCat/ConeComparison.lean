module

public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-! # Cones of commutative squares

The source-first cone comparison retains the map on the suspended coefficient.
This is used for the relative diagonals and the marked vacuum in X l.7624–7632,
l.7997–8001.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B A' B' : GComplex k}

/-- A commutative square acts by the two maps on the two cone coordinates. -/
def coneComparison (f : Hom A B) (g : Hom A' B') (u : Hom A A') (v : Hom B B')
    (w : ∀ a, v.f (f.f a) = g.f (u.f a)) : Hom (cone f) (cone g) where
  f := LinearMap.prodMap u.f v.f
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    change (u.f ((cone f).d (a, b)).1, v.f ((cone f).d (a, b)).2) =
      (cone g).d (u.f a, v.f b)
    rw [cone_d_apply, cone_d_apply]
    simp only [map_neg, map_add, u.comm_apply, v.comm_apply, w]
  deg_le _ _ p hp := ⟨u.deg_le _ _ hp.1, v.deg_le _ _ hp.2⟩

private theorem reflects_boundary (u : Hom A A') (hu : u.QuasiIso) {a : A.V}
    (ha : A.d a = 0) (s : A'.V) (hs : A'.d s = u.f a) : ∃ t, A.d t = a :=
  (cls_eq_zero_iff_exists A a ha).1
    (hu.1 ((u.mapH_cls a ha).trans
      (((cls_eq_zero_iff_exists A' _ _).2 ⟨s, hs⟩).trans (map_zero u.mapH).symm)))

private theorem lifts_cycle (u : Hom A A') (hu : u.QuasiIso) (a : A'.V)
    (ha : A'.d a = 0) : ∃ b t, A.d b = 0 ∧ A'.d t = a - u.f b := by
  obtain ⟨ξ, hξ⟩ := hu.2 (A'.cls a ha)
  obtain ⟨b, hb, rfl⟩ := exists_cls ξ
  rw [u.mapH_cls] at hξ
  have h := hξ.symm
  simp only [cls, Submodule.Quotient.eq] at h
  obtain ⟨t, ht⟩ : ∃ t, A'.d t = a - u.f b := h
  exact ⟨b, t, hb, ht⟩

/-- Objectwise quasi-isomorphisms on both terms of a square induce a
quasi-isomorphism of its cofibers. -/
theorem coneComparison_quasiIso (f : Hom A B) (g : Hom A' B') (u : Hom A A')
    (v : Hom B B') (w : ∀ a, v.f (f.f a) = g.f (u.f a))
    (hu : u.QuasiIso) (hv : v.QuasiIso) : (coneComparison f g u v w).QuasiIso := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro ξ hξ
    obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨⟨s, t⟩, hst⟩ := hξ
    have h := hc
    rw [cone_d_apply] at h hst
    have ha : A.d a = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
    have hb : B.d b = -f.f a := eq_neg_of_add_eq_zero_right (congrArg Prod.snd h)
    have hs : -A'.d s = u.f a := congrArg Prod.fst hst
    have ht : g.f s + B'.d t = v.f b := congrArg Prod.snd hst
    obtain ⟨x, hx⟩ := reflects_boundary u hu ha (-s) (by simpa only [map_neg] using hs)
    have hclosed : A'.d (s + u.f x) = 0 := by
      rw [map_add, ← u.comm_apply, hx, ← hs, add_neg_cancel]
    obtain ⟨z, r, hz, hr⟩ := lifts_cycle u hu _ hclosed
    let p := z - x
    have hp : -A.d p = a := by simp [p, hz, hx]
    have hrs : s = u.f p + A'.d r := by
      dsimp only [p]
      rw [map_sub, hr]
      abel
    have hbp : B.d (b - f.f p) = 0 := by
      rw [map_sub, hb, ← f.comm_apply, ← hp, map_neg, neg_neg, sub_self]
    have hboundary : B'.d (g.f r + t) = v.f (b - f.f p) := by
      rw [map_add, ← g.comm_apply, map_sub, ← ht, w, hrs, map_add]
      abel
    obtain ⟨y, hy⟩ := reflects_boundary v hv hbp _ hboundary
    refine (cls_eq_zero_iff_exists _ _ hc).2 ⟨(p, y), ?_⟩
    rw [cone_d_apply, hp, hy]
    exact Prod.ext rfl (add_sub_cancel _ _)
  · intro ξ
    obtain ⟨⟨a', b'⟩, hc, rfl⟩ := exists_cls ξ
    have h := hc
    rw [cone_d_apply] at h
    have ha' : A'.d a' = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
    have hb' : B'.d b' = -g.f a' := eq_neg_of_add_eq_zero_right (congrArg Prod.snd h)
    obtain ⟨a, s, ha, hs⟩ := lifts_cycle u hu _ ha'
    have hfa : B.d (f.f a) = 0 := f.map_closed ha
    have htarget : B'.d (-b' - g.f s) = v.f (f.f a) := by
      rw [map_sub, map_neg, hb', neg_neg, ← g.comm_apply, hs, map_sub, w]
      abel
    obtain ⟨b, hb⟩ := reflects_boundary v hv hfa _ htarget
    have hrest : B'.d (b' + g.f s + v.f b) = 0 := by
      rw [map_add, map_add, hb', ← g.comm_apply, hs, map_sub, ← v.comm_apply, hb, w]
      abel
    obtain ⟨z, t, hz, ht⟩ := lifts_cycle v hv _ hrest
    have hcycle : (cone f).d (a, z - b) = 0 := by
      rw [cone_d_apply, ha, neg_zero, map_sub, hz, hb, zero_sub, add_neg_cancel]
      rfl
    refine ⟨(cone f).cls _ hcycle, ?_⟩
    rw [Hom.mapH_cls]
    refine (cls_eq_of_sub_eq_d _ hc ((coneComparison f g u v w).map_closed hcycle)
      (-s, t) ?_).symm
    rw [cone_d_apply]
    change (-A'.d (-s), g.f (-s) + B'.d t) = (a' - u.f a, b' - v.f (z - b))
    rw [map_neg, neg_neg, hs, map_neg, ht, map_sub]
    congr 1
    abel

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The map of left-module cofibers from a commutative square. -/
def LeftModule.coneComparison {L M L' M' : C.LeftModule} (f : L.Hom M) (g : L'.Hom M')
    (u : L.Hom L') (v : M.Hom M')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x)) :
    (LeftModule.cone f).Hom (LeftModule.cone g) where
  app a := GComplex.coneComparison (f.app a) (g.app a) (u.app a) (v.app a) (w a)
  natural a b r p := by
    obtain ⟨x, y⟩ := p
    exact Prod.ext (u.natural a b ((C.Hom a b).sgn r) x) (v.natural a b r y)

/-- The map of right-module cofibers from a commutative square. -/
def RightModule.coneComparison {L M L' M' : C.RightModule} (f : L.Hom M) (g : L'.Hom M')
    (u : L.Hom L') (v : M.Hom M')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x)) :
    (RightModule.cone f).Hom (RightModule.cone g) where
  app a := GComplex.coneComparison (f.app a) (g.app a) (u.app a) (v.app a) (w a)
  natural a b r p := by
    obtain ⟨x, y⟩ := p
    exact Prod.ext (u.natural a b r x) (v.natural a b r y)

end ExoticS4.DGCat

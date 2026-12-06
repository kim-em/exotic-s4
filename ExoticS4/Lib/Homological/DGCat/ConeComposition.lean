/-
Cofiber bounds under composition for X l.8017–8019 and 8139–8142.
-/
module

public import ExoticS4.Lib.Homological.DGCat.RestrictionBound

/-!
# Cofiber bounds under composition

A cofiber bound is equivalent to the adjacent injectivity and surjectivity
conditions. These conditions compose, including after either bar test.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [Field k] {A B D : GComplex k}

/-- A cofiber bound gives surjectivity on every diagonal degree below the bound. -/
theorem Hom.surjectiveBelow_of_cone (f : Hom A B) {n : ℤ} (hf : (cone f).CohGE n)
    {m : ℤ} (hm : m < n) {η : B.H} (hη : η ∈ B.Hδ m) :
    ∃ ξ ∈ A.Hδ m, f.mapH ξ = η := by
  have hzero := (coneIncl f).mapH_mem_Hδ hη
  rw [hf m hm, Submodule.mem_bot] at hzero
  obtain ⟨ξ, rfl⟩ := exists_mapH_eq_of_coneIncl f hzero
  exact f.exists_mem_Hδ_of_mapH_mem hη

/-- The two adjacent terms of the cofiber sequence detect a lower cohomology bound. -/
theorem Hom.cone_cohGE_of_exact (f : Hom A B) {n : ℤ}
    (hsurj : ∀ m < n, ∀ η ∈ B.Hδ m, ∃ ξ ∈ A.Hδ m, f.mapH ξ = η)
    (hinj : ∀ m ≤ n, ∀ ξ ∈ A.Hδ m, f.mapH ξ = 0 → ξ = 0) :
    (cone f).CohGE n := by
  intro m hm
  rw [eq_bot_iff]
  intro η hη
  rw [Submodule.mem_bot]
  refine eq_zero_of_HProj_eq_zero (cone f) hη fun p hp => ?_
  obtain ⟨⟨a, b⟩, hab, hdeg, heq⟩ :=
    exists_cls_of_mem_Hdeg (cone f) ((cone f).HProj_mem p η)
  rw [← heq, cls_eq_zero_iff_exists]
  obtain ⟨ha, hb⟩ := (mem_cone_deg f).mp hdeg
  rw [cone_d_apply, Prod.mk_eq_zero] at hab
  have hda : A.d a = 0 := neg_eq_zero.mp hab.1
  have hfa : f.mapH (A.cls a hda) = 0 := by
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists]
    exact ⟨-b, by rw [map_neg, eq_neg_of_add_eq_zero_left hab.2]⟩
  have haz : A.cls a hda = 0 := hinj (p.1 + 1 + p.2) (by omega) _
    (Hdeg_le_Hδ A rfl (cls_mem_Hdeg A hda ha)) hfa
  obtain ⟨u, hu⟩ := (cls_eq_zero_iff_exists A a hda).mp haz
  obtain ⟨u, hu_deg, hu⟩ := A.exists_primitive_of_mem_deg ha u hu
  have hu_deg' : u ∈ A.deg p.1 p.2 := by simpa using hu_deg
  have hv_deg := add_mem hb (f.map_mem_deg hu_deg')
  have hv : B.d (b + f.f u) = 0 := by
    rw [map_add, ← f.comm_apply, hu, add_comm]
    exact hab.2
  obtain ⟨ξ, _, hξ⟩ := hsurj m hm _ (Hdeg_le_Hδ B hp (cls_mem_Hdeg B hv hv_deg))
  obtain ⟨z, hz, rfl⟩ := exists_cls ξ
  have hdif : B.d (b + f.f u - f.f z) = 0 := by
    rw [map_sub, hv, ← f.comm_apply, hz, map_zero, sub_zero]
  have hdiff : B.cls (b + f.f u - f.f z) hdif = 0 := by
    have he := (Submodule.mkQ (B.coboundaries.comap B.cocycles.subtype)).map_sub
      (⟨b + f.f u, hv⟩ : B.cocycles) ⟨f.f z, f.map_closed hz⟩
    calc
      _ = B.cls _ hv - B.cls _ (f.map_closed hz) := he
      _ = 0 := by rw [← Hom.mapH_cls f z hz, hξ, sub_self]
  obtain ⟨w, hw⟩ := (cls_eq_zero_iff_exists B _ hdif).mp hdiff
  refine ⟨(z - u, w), ?_⟩
  rw [cone_d_apply, map_sub, hz, hu, zero_sub, neg_neg, map_sub, hw]
  congr 1
  abel

/-- The composite inherits the common lower bound of the two cofibers
(X l.8017–8019, 8139–8142). -/
theorem Hom.cone_comp_cohGE (f : Hom A B) (g : Hom B D) {n : ℤ}
    (hf : (cone f).CohGE n) (hg : (cone g).CohGE n) : (cone (g.comp f)).CohGE n := by
  refine (g.comp f).cone_cohGE_of_exact ?_ ?_
  · intro m hm η hη
    obtain ⟨ζ, hζ, rfl⟩ := g.surjectiveBelow_of_cone hg hm hη
    obtain ⟨ξ, hξ, rfl⟩ := f.surjectiveBelow_of_cone hf hm hζ
    exact ⟨ξ, hξ, Hom.mapH_comp g f ξ⟩
  · intro m hm ξ hξ hz
    rw [Hom.mapH_comp] at hz
    exact injective_of_cone_cohGE f (hf.mono hm) ξ hξ
      (injective_of_cone_cohGE g (hg.mono hm) _ (f.mapH_mem_Hδ hξ) hz)

private theorem Hom.eq_of_f_eq {f g : Hom A B} (h : f.f = g.f) : f = g := by
  obtain ⟨f, hf, hdf⟩ := f
  obtain ⟨g, hg, hdg⟩ := g
  change f = g at h
  subst g
  rfl

end GComplex

namespace DGCat

open GComplex

variable {k : Type} [Field k] {C D : DGCat k}

theorem LeftModule.HasRelativeBound.cone_comp {L P Q : C.LeftModule}
    (f : L.Hom P) (g : P.Hom Q) (u : L.Hom Q)
    (hu : ∀ c x, (g.app c).f ((f.app c).f x) = (u.app c).f x)
    {n : ℤ} (hf : (LeftModule.cone f).HasRelativeBound n)
    (hg : (LeftModule.cone g).HasRelativeBound n) : (LeftModule.cone u).HasRelativeBound n := by
  intro T hT
  have hfu : (barMap T u).f = ((barMap T g).comp (barMap T f)).f := by
    ext x
    simp only [Hom.comp, LinearMap.comp_apply, barMap_f]
    rw [barMapV_comp]
    exact barMapV_congr false T (fun c x => (hu c x).symm) x
  have he : barMap T u = (barMap T g).comp (barMap T f) :=
    Hom.eq_of_f_eq hfu
  apply CohGE.of_surjective _ (leftBarCone_quasiIso T u).2
  rw [he]
  exact (barMap T f).cone_comp_cohGE (barMap T g)
    (CohGE.of_injective _ (leftBarCone_quasiIso T f).1 (hf T hT))
    (CohGE.of_injective _ (leftBarCone_quasiIso T g).1 (hg T hT))

theorem RightModule.HasRelativeBound.cone_comp {L P Q : C.RightModule}
    (f : L.Hom P) (g : P.Hom Q) (u : L.Hom Q)
    (hu : ∀ c x, (g.app c).f ((f.app c).f x) = (u.app c).f x)
    {n : ℤ} (hf : (RightModule.cone f).HasRelativeBound n)
    (hg : (RightModule.cone g).HasRelativeBound n) : (RightModule.cone u).HasRelativeBound n := by
  intro T hT
  have hfu : (barMapRight u T).f = ((barMapRight g T).comp (barMapRight f T)).f := by
    ext x
    exact (barMapRight_comp g f u (fun c x => (hu c x).symm) T x).symm
  have he : barMapRight u T = (barMapRight g T).comp (barMapRight f T) :=
    Hom.eq_of_f_eq hfu
  apply CohGE.of_injective _
    ((rightBarCone u T).quasiIso_of_bijective (rightBarCone_bijective u T)).1
  rw [he]
  exact (barMapRight f T).cone_comp_cohGE (barMapRight g T)
    (CohGE.of_surjective _ ((rightBarCone f T).quasiIso_of_bijective
      (rightBarCone_bijective f T)).2 (hf T hT))
    (CohGE.of_surjective _ ((rightBarCone g T).quasiIso_of_bijective
      (rightBarCone_bijective g T)).2 (hg T hT))

/-- Restrict a left-module map along the same functor on source and target. -/
def DGFunctor.restrictLeftMap (F : DGFunctor C D) {P Q : D.LeftModule} (g : P.Hom Q) :
    (F.restrictLeft P).Hom (F.restrictLeft Q) where
  app c := g.app (F.obj c)
  natural a b f x := g.natural _ _ ((F.map a b).f f) x

/-- Restrict a right-module map along the same functor on source and target. -/
def DGFunctor.restrictRightMap (F : DGFunctor C D) {P Q : D.RightModule} (g : P.Hom Q) :
    (F.restrictRight P).Hom (F.restrictRight Q) where
  app c := g.app (F.obj c)
  natural a b f x := g.natural _ _ ((F.map a b).f f) x

theorem LeftModule.HasRelativeBound.restrictCone (F : DGFunctor C D)
    {P Q : D.LeftModule} (g : P.Hom Q) {n : ℤ}
    (h : (F.restrictLeft (LeftModule.cone g)).HasRelativeBound n) :
    (LeftModule.cone (F.restrictLeftMap g)).HasRelativeBound n := by
  let v : (F.restrictLeft (LeftModule.cone g)).Hom
      (LeftModule.cone (F.restrictLeftMap g)) :=
    { app := fun _ => Hom.id _
      natural := fun a b f => by
        rintro ⟨x, y⟩
        change (P.actL _ _ ((D.Hom _ _).sgn ((F.map a b).f f)) x,
             Q.actL _ _ ((F.map a b).f f) y) =
          (P.actL _ _ ((F.map a b).f ((C.Hom a b).sgn f)) x,
            Q.actL _ _ ((F.map a b).f f) y)
        rw [(F.map a b).sgn_apply] }
  exact (LeftModule.HasRelativeBound.of_quasiIso v
    (fun c => (v.app c).quasiIso_of_bijective Function.bijective_id) n).mp h

theorem RightModule.HasRelativeBound.restrictCone (F : DGFunctor C D)
    {P Q : D.RightModule} (g : P.Hom Q) {n : ℤ}
    (h : (F.restrictRight (RightModule.cone g)).HasRelativeBound n) :
    (RightModule.cone (F.restrictRightMap g)).HasRelativeBound n := by
  let v : (F.restrictRight (RightModule.cone g)).Hom
      (RightModule.cone (F.restrictRightMap g)) :=
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
  exact fun T hT => CohGE.of_surjective _ (barMapRight_quasiIso v T
    (fun c => (v.app c).quasiIso_of_bijective Function.bijective_id)).2 (h T hT)

end DGCat

end ExoticS4

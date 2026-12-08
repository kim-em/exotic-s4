import ExoticS4.Topology.Pi1.FreeBasis
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The group pushout of the marked knot-bar presentation

The inclusion from the attaching circle sends its positive generator to the
ordered word `a b` in the pants and to the named meridian in the knot exterior.
The existing quotient presentation of (2.6) is the pushout of these two maps.
-/

open CategoryTheory Limits

namespace ExoticS4.Pi1.KnotBarGroup

variable {π : Type*} [Group π] (μ : π)

private abbrev relatorSubgroup := Subgroup.normalClosure {knotBarRel π μ}

/-- The two-generator pants group in the knot-bar presentation. -/
def pants : FreeGroup (Fin 2) →* KnotBarGroup π μ :=
  (QuotientGroup.mk' (relatorSubgroup μ)).comp Monoid.Coprod.inl

/-- The knot-exterior group in the knot-bar presentation. -/
def exterior : π →* KnotBarGroup π μ :=
  (QuotientGroup.mk' (relatorSubgroup μ)).comp Monoid.Coprod.inr

/-- The two images of the positive attaching meridian agree in the knot-bar group. -/
theorem pants_ab :
    pants μ (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) = exterior μ μ := by
  have h : (QuotientGroup.mk' (relatorSubgroup μ)) (knotBarRel π μ) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton (knotBarRel π μ)))
  change (QuotientGroup.mk' (relatorSubgroup μ))
    (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) * (Monoid.Coprod.inr μ)⁻¹) = 1 at h
  rw [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- Two maps agreeing on the positive attaching meridian give a map out of the
knot-bar presentation. -/
def lift {G : Type*} [Group G] (f : FreeGroup (Fin 2) →* G) (g : π →* G)
    (h : f (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) = g μ) : KnotBarGroup π μ →* G :=
  QuotientGroup.lift _ (Monoid.Coprod.lift f g) (by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff]
    rw [map_mul] at h
    simp [MonoidHom.mem_ker, knotBarRel, h])

@[simp] theorem lift_pants {G : Type*} [Group G] (f : FreeGroup (Fin 2) →* G) (g : π →* G)
    (h : f (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) = g μ) (x : FreeGroup (Fin 2)) :
    lift μ f g h (pants μ x) = f x := by simp [lift, pants]

@[simp] theorem lift_exterior {G : Type*} [Group G] (f : FreeGroup (Fin 2) →* G) (g : π →* G)
    (h : f (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) = g μ) (x : π) :
    lift μ f g h (exterior μ x) = g x := by simp [lift, exterior]

/-- A homomorphism out of the knot-bar presentation is determined by its two pieces. -/
theorem hom_ext {G : Type*} [Group G] {f g : KnotBarGroup π μ →* G}
    (hl : f.comp (pants μ) = g.comp (pants μ))
    (hr : f.comp (exterior μ) = g.comp (exterior μ)) : f = g := by
  have h : f.comp (QuotientGroup.mk' (relatorSubgroup μ)) =
      g.comp (QuotientGroup.mk' (relatorSubgroup μ)) := Monoid.Coprod.hom_ext hl hr
  exact (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).mp h

/-- The map from the infinite cyclic group with the specified image of its positive generator. -/
def powers {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun n := g ^ n.toAdd
  map_one' := zpow_zero g
  map_mul' a b := zpow_add g a.toAdd b.toAdd

@[simp] theorem powers_apply {G : Type*} [Group G] (g : G) (n : ℤ) :
    powers g (Multiplicative.ofAdd n) = g ^ n := rfl

/-- A homomorphism from the infinite cyclic group is determined by the positive generator. -/
theorem eq_powers {G : Type*} [Group G] (f : Multiplicative ℤ →* G) :
    f = powers (f (Multiplicative.ofAdd (1 : ℤ))) := by
  apply MonoidHom.ext
  intro n
  change f n = f (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd
  rw [← map_zpow]
  congr 1
  rw [← ofAdd_zsmul]
  simp

section Category

variable {G : Type} [Group G] (m : G)

private abbrev positive := Multiplicative.ofAdd (1 : ℤ)

private theorem cocone_agrees
    (s : PushoutCocone (GrpCat.ofHom (powers (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)))
      (GrpCat.ofHom (powers m))) :
    s.inl.hom (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) = s.inr.hom m := by
  have h := DFunLike.congr_fun (congrArg GrpCat.Hom.hom s.condition) positive
  simpa [positive] using h

private def gluingLift
    (s : PushoutCocone (GrpCat.ofHom (powers (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)))
      (GrpCat.ofHom (powers m))) : GrpCat.of (KnotBarGroup G m) ⟶ s.pt :=
  GrpCat.ofHom (lift m s.inl.hom s.inr.hom (cocone_agrees m s))

/-- The knot-bar quotient is the pushout over the two positive attaching-meridian maps. -/
theorem isPushout :
    IsPushout (GrpCat.ofHom (powers (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)))
      (GrpCat.ofHom (powers m)) (GrpCat.ofHom (pants m)) (GrpCat.ofHom (exterior m)) := by
  have h : GrpCat.ofHom (powers (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)) ≫ GrpCat.ofHom (pants m) =
      GrpCat.ofHom (powers m) ≫ GrpCat.ofHom (exterior m) := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro n
    let k : ℤ := Multiplicative.toAdd (n : Multiplicative ℤ)
    change pants m ((FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) ^ k) = exterior m (m ^ k)
    rw [map_zpow, map_zpow, pants_ab]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk h (gluingLift m)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s f hf hg ↦ ?_))
  · apply GrpCat.hom_ext
    exact MonoidHom.ext fun x ↦ lift_pants m s.inl.hom s.inr.hom (cocone_agrees m s) x
  · apply GrpCat.hom_ext
    exact MonoidHom.ext fun x ↦ lift_exterior m s.inl.hom s.inr.hom (cocone_agrees m s) x
  · apply GrpCat.hom_ext
    apply hom_ext m
    · exact (congrArg GrpCat.Hom.hom hf).trans
        (MonoidHom.ext fun x ↦ lift_pants m s.inl.hom s.inr.hom (cocone_agrees m s) x).symm
    · exact (congrArg GrpCat.Hom.hom hg).trans
        (MonoidHom.ext fun x ↦ lift_exterior m s.inl.hom s.inr.hom (cocone_agrees m s) x).symm

end Category

end ExoticS4.Pi1.KnotBarGroup

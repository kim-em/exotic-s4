/-
The peripheral gluing group of the satellite construction in X Section 3.1.
-/
module

public import ExoticS4.Topology.Pi1.FreeBasis
public import Mathlib.Algebra.Group.Commute.Hom

/-!
# The satellite peripheral gluing group

X l.956–961 replaces the crossing-circle neighborhood by the companion exterior with
`μ_J = λ_T` and `λ_J = μ_T`. This file constructs the quotient of the constituent coproduct
by precisely these two relations. The groups and their peripheral elements remain geometric
inputs; no theorem identifies the quotient with a constructed satellite exterior here.

The normal-generation argument explicitly uses that filling the first link meridian kills
the crossing-circle longitude, and that the two link meridians normally generate the link
group. These are geometric input certificates, not consequences of linking number zero alone.
-/

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar.Satellite

open Monoid.Coprod

variable {L T : Type*} [Group L] [Group T]

/-- The two peripheral relators, with exactly the identifications of X l.956–958. -/
def relators (mJ lJ : L) (mT lT : T) : Set (Monoid.Coprod L T) :=
  {inl mJ * (inr lT)⁻¹, inl lJ * (inr mT)⁻¹}

/-- The concrete link-companion gluing group for X l.956–961. -/
abbrev GroupOf (mJ lJ : L) (mT lT : T) :=
  Monoid.Coprod L T ⧸ Subgroup.normalClosure (relators mJ lJ mT lT)

/-- Inclusion of the link group into the peripheral quotient. Injectivity is not assumed. -/
def link (mJ lJ : L) (mT lT : T) : L →* GroupOf mJ lJ mT lT :=
  (QuotientGroup.mk' _).comp inl

/-- Inclusion of the companion group into the peripheral quotient. -/
def companion (mJ lJ : L) (mT lT : T) : T →* GroupOf mJ lJ mT lT :=
  (QuotientGroup.mk' _).comp inr

/-- The crossing-circle meridian becomes the companion longitude. -/
theorem meridian_eq (mJ lJ : L) (mT lT : T) :
    link mJ lJ mT lT mJ = companion mJ lJ mT lT lT := by
  have h : (QuotientGroup.mk' (Subgroup.normalClosure (relators mJ lJ mT lT)))
      (inl mJ * (inr lT)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (by simp [relators]))
  simpa only [link, companion, MonoidHom.comp_apply, map_mul, map_inv, mul_inv_eq_one] using h

/-- The crossing-circle longitude becomes the companion meridian. -/
theorem longitude_eq (mJ lJ : L) (mT lT : T) :
    link mJ lJ mT lT lJ = companion mJ lJ mT lT mT := by
  have h : (QuotientGroup.mk' (Subgroup.normalClosure (relators mJ lJ mT lT)))
      (inl lJ * (inr mT)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (by simp [relators]))
  simpa only [link, companion, MonoidHom.comp_apply, map_mul, map_inv, mul_inv_eq_one] using h

/-- The two constituent images generate the concrete quotient. -/
theorem generated (mJ lJ : L) (mT lT : T) :
    (link mJ lJ mT lT).range ⊔ (companion mJ lJ mT lT).range = ⊤ := by
  rw [link, companion, ← Monoid.Coprod.range_eq, MonoidHom.range_eq_top]
  exact QuotientGroup.mk'_surjective _

/-- The two equations identify every peripheral torus word, swapping meridian and longitude.
Commutation of the companion peripheral pair is retained as an explicit input. -/
theorem torus_word (mJ lJ : L) (mT lT : T) (hT : Commute mT lT) (a b : ℤ) :
    link mJ lJ mT lT (mJ ^ a * lJ ^ b) =
      companion mJ lJ mT lT (mT ^ b * lT ^ a) := by
  simp only [map_mul, map_zpow, meridian_eq, longitude_eq]
  exact ((hT.map (companion mJ lJ mT lT)).zpow_zpow b a).eq.symm

/-- Compatible maps on the two constituents kill the two peripheral relators. -/
theorem relators_le_ker {G : Type*} [Group G] (mJ lJ : L) (mT lT : T)
    (f : L →* G) (g : T →* G) (hmer : f mJ = g lT) (hlong : f lJ = g mT) :
    Subgroup.normalClosure (relators mJ lJ mT lT) ≤ (Monoid.Coprod.lift f g).ker := by
  apply Subgroup.normalClosure_le_normal
  simp only [relators, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp [MonoidHom.mem_ker, hmer, hlong]

/-- The universal map out of the peripheral quotient. -/
def lift {G : Type*} [Group G] (mJ lJ : L) (mT lT : T)
    (f : L →* G) (g : T →* G) (hmer : f mJ = g lT) (hlong : f lJ = g mT) :
    GroupOf mJ lJ mT lT →* G :=
  QuotientGroup.lift _ (Monoid.Coprod.lift f g) (relators_le_ker mJ lJ mT lT f g hmer hlong)

/-- The universal map restricts to the prescribed map on the link. -/
@[simp] theorem lift_link {G : Type*} [Group G] (mJ lJ : L) (mT lT : T)
    (f : L →* G) (g : T →* G) (hmer : f mJ = g lT) (hlong : f lJ = g mT) (x : L) :
    lift mJ lJ mT lT f g hmer hlong (link mJ lJ mT lT x) = f x := by
  simp [lift, link]

/-- The universal map restricts to the prescribed map on the companion. -/
@[simp] theorem lift_companion {G : Type*} [Group G] (mJ lJ : L) (mT lT : T)
    (f : L →* G) (g : T →* G) (hmer : f mJ = g lT) (hlong : f lJ = g mT) (x : T) :
    lift mJ lJ mT lT f g hmer hlong (companion mJ lJ mT lT x) = g x := by
  simp [lift, companion]

/-- Maps out of the quotient are determined by the two constituent maps. -/
@[ext] theorem hom_ext {G : Type*} [Group G] (mJ lJ : L) (mT lT : T)
    {f g : GroupOf mJ lJ mT lT →* G}
    (hL : f.comp (link mJ lJ mT lT) = g.comp (link mJ lJ mT lT))
    (hT : f.comp (companion mJ lJ mT lT) = g.comp (companion mJ lJ mT lT)) : f = g := by
  have hc : f.comp (QuotientGroup.mk' (Subgroup.normalClosure (relators mJ lJ mT lT))) =
      g.comp (QuotientGroup.mk' (Subgroup.normalClosure (relators mJ lJ mT lT))) :=
    Monoid.Coprod.hom_ext hL hT
  exact (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).mp hc

/-- **Satellite meridian normal generation**, conditional on geometric constituent certificates.
Deleting the first component of the link leaves the unknotted crossing circle, so its longitude
must die. This uses more than the linking-number computation at X l.952–954. -/
theorem normallyGenerated (mD mJ lJ : L) (mT lT : T)
    (hlink : Subgroup.normalClosure {mD, mJ} = ⊤)
    (hlong : lJ ∈ Subgroup.normalClosure {mD})
    (hcomp : Subgroup.normalClosure {mT} = ⊤) :
    Subgroup.normalClosure {link mJ lJ mT lT mD} = ⊤ := by
  let N : Subgroup (GroupOf mJ lJ mT lT) :=
    Subgroup.normalClosure {link mJ lJ mT lT mD}
  have hD : link mJ lJ mT lT mD ∈ N := Subgroup.subset_normalClosure rfl
  have hpre : Subgroup.normalClosure {mD} ≤ N.comap (link mJ lJ mT lT) := by
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr hD
  have hlongN : link mJ lJ mT lT lJ ∈ N := hpre hlong
  have hmerN : companion mJ lJ mT lT mT ∈ N :=
    (longitude_eq mJ lJ mT lT) ▸ hlongN
  have hpreT : Subgroup.normalClosure {mT} ≤ N.comap (companion mJ lJ mT lT) :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hmerN)
  have hcompAll : ∀ t : T, companion mJ lJ mT lT t ∈ N :=
    fun t ↦ hpreT (hcomp.symm ▸ Subgroup.mem_top t)
  have hJ : link mJ lJ mT lT mJ ∈ N :=
    (meridian_eq mJ lJ mT lT).symm ▸ hcompAll lT
  have hpreL : Subgroup.normalClosure {mD, mJ} ≤ N.comap (link mJ lJ mT lT) := by
    apply Subgroup.normalClosure_le_normal
    exact Set.insert_subset_iff.mpr ⟨hD, Set.singleton_subset_iff.mpr hJ⟩
  have hlinkAll : ∀ l : L, link mJ lJ mT lT l ∈ N :=
    fun l ↦ hpreL (hlink.symm ▸ Subgroup.mem_top l)
  exact eq_top_iff.mpr ((generated mJ lJ mT lT) ▸
    sup_le (fun _ ⟨l, hl⟩ ↦ hl ▸ hlinkAll l) (fun _ ⟨t, ht⟩ ↦ ht ▸ hcompAll t))

/-- A concrete group candidate for `π₁ H(K(p))`: apply (2.6) to the satellite gluing group.
The geometric comparison with an actual collared knot bar is still required. -/
abbrev BarGroupOf (mD mJ lJ : L) (mT lT : T) :=
  Pi1.KnotBarGroup (GroupOf mJ lJ mT lT) (link mJ lJ mT lT mD)

/-- The two self circles normally generate the concrete satellite knot-bar group,
from precisely the constituent normal-generation certificates. -/
theorem bar_normallyGenerated (mD mJ lJ : L) (mT lT : T)
    (hlink : Subgroup.normalClosure {mD, mJ} = ⊤)
    (hlong : lJ ∈ Subgroup.normalClosure {mD})
    (hcomp : Subgroup.normalClosure {mT} = ⊤) :
    Subgroup.normalClosure
      {(QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2))) :
        BarGroupOf mD mJ lJ mT lT),
       QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2)))} = ⊤ :=
  Pi1.KnotBarGroup.normalClosure_selfCircles _ _
    (normallyGenerated mD mJ lJ mT lT hlink hlong hcomp)

end ExoticS4.KnotBar.Satellite
